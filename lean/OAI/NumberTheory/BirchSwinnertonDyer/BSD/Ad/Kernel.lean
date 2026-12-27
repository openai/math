module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Data
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Defect

/-!
# Quotient kernel and defect

Implementation lemmas. An auxiliary entropy observation means
that to check validity it suffices to control gap with self.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad

namespace World.Sky

variable {S : World} {X Y : Type} [Finite X] [Finite Y]
variable [Nonempty X] [AddCommGroup Y]

/-- A sign-twisted triangle inequality for entropic defects.
Compare H(Y+f(X)) ≤ H(Z−f(X)−Y); then subadditivity for defects.
-/
theorem defect_neg_bound_via (x : S.Sky X) (f : X → Y) (y z : S.Sky Y) :
    x.defect (fun a => -f a) y ≤ x.defect f z + z.defect id y := by
  let A := fun p : X × Y => p.2 - -f p.1
  let B := fun p : (X × Y) × Y => p.2 - (f p.1.1 + p.1.2)
  have k := ((x.ten y).ten z).h_disjoint B Prod.snd (fun p => p.1.1)
    (Function.bijective_iff_has_inverse.mpr
      ⟨fun p => ((p.2,p.1.2 - f p.2 - p.1.1),p.1.2), by
          rintro ⟨⟨a,b⟩,c⟩; simp [B],
        by rintro ⟨⟨a,b⟩,c⟩; simp [B]; abel⟩)
  have c (p q : (X × Y) × Y) :
      (B p,p.2) = (B q,q.2) ↔ Prod.map A id p = Prod.map A id q := by
    change _ ↔ (A p.1,p.2) = (A q.1,q.2)
    simp only [Prod.mk.injEq]
    refine and_congr_left fun h => ?_
    simp [B,A,h,add_comm]
  rw [h_congr _ c,h_prod,h_id,h_snd, add_le_add_iff_right] at k
  have r : ((x.ten y).ten z).h B + z.len ≤ x.defect f z + z.gap y :=
    x.defect_row f z y id
  change (x.ten y).h A + y.len ≤ x.defect f z + y.gap z
  linarith [gap_sub y z]

theorem defect_neg_bound (x : S.Sky X) (f : X → Y) (y : S.Sky Y) :
    x.defect (fun a => -f a) y ≤ x.defect f y + y.gap y :=
  defect_neg_bound_via x f y y

end World.Sky

namespace Macro.Flock

variable {I : Type} {e : Macro I}
variable {X Y Z : I → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]

variable (p : e.Flock X) (q : e.Flock Y) (r : e.Flock Z)

lemma defect_nonneg (f : Wire X Y) : 0 ≤ p.defect f q := by
  rw [defect]
  dscale
  exact Eventually.of_forall fun _ => World.Sky.defect_nonneg ..

lemma defect_comp (f : Wire X Y) (g : Wire Y Z) :
    p.defect (g.comp f) r ≤ p.defect f q + q.defect g r := by
  simp only [defect]
  dscale
  exact Eventually.of_forall fun i => (p i).defect_comp (f i) (q i) (r i) (g i)

@[expose] noncomputable def gap (p p' : e.Flock X) := p'.defect (Wire.id X) p

lemma gap_nonneg (p p' : e.Flock X) : 0 ≤ p.gap p' := defect_nonneg ..

lemma gap_triangle (p p' p'' : e.Flock X) :
    p.gap p'' ≤ p.gap p' + p'.gap p'' := by
  rw [add_comm]
  exact p''.defect_comp p' p (Wire.id _) (Wire.id _)

lemma gap_scale (p p' : e.Flock X) :
    p.gap p' = e.scale (fun i => (p i).gap (p' i)) := rfl

lemma gap_sub (p p' : e.Flock X) :
    p.gap p' - p'.gap p = e.scale (fun i => (p i).len) - e.scale (fun i => (p' i).len) := by
  rw [gap_scale,gap_scale]
  dscale
  exact Eventually.of_forall fun _ => World.Sky.gap_sub ..

lemma defect_neg_bound (f : Wire X Y) : p.defect (-f) q ≤ p.defect f q + q.gap q := by
  rw [gap_scale,defect,defect]
  dscale
  exact Eventually.of_forall fun _ => World.Sky.defect_neg_bound ..

variable {p q}
variable {p' : e.Flock X} {q' : e.Flock Y}

lemma valid_of_gap (hb : p.Bounded) (h : p.gap p = 0) : p.Valid := by
  refine ⟨hb,h,le_antisymm ((p.defect_neg_bound p _).trans ?_) (defect_nonneg ..)⟩
  change p.gap p + p.gap p ≤ 0
  rw [h,add_zero]

lemma Valid.self (hp : p.Valid) : p.gap p = 0 := hp.same

structure Near (p p' : e.Flock X) : Prop where
  fwd : p.gap p' = 0
  bwd : p'.gap p = 0

lemma Valid.near (hp : p.Valid) : Near p p := ⟨hp.self, hp.self⟩

namespace Near

lemma symm (h : p.Near p') : p'.Near p := ⟨h.bwd,h.fwd⟩

lemma self (h : p.Near p') : p.gap p = 0 :=
  le_antisymm ((p.gap_triangle p' p).trans (by rw [h.fwd,h.bwd,add_zero])) (gap_nonneg ..)

lemma valid (h : p.Near p') (hb : p.Bounded) : p.Valid := valid_of_gap hb h.self

private lemma defect_left_le (h : p.Near p') (f : Wire X Y) (q : e.Flock Y) :
    p.defect f q ≤ p'.defect f q := by
  refine (p.defect_comp p' q (Wire.id X) f).trans ?_
  change p'.gap p + _ ≤ _
  rw [h.bwd,zero_add]

private lemma defect_right_le (h : q.Near q') (p : e.Flock X) (f : Wire X Y) :
    p.defect f q ≤ p.defect f q' := by
  refine (p.defect_comp q' q f (Wire.id Y)).trans ?_
  change _ + q.gap q' ≤ _
  rw [h.fwd,add_zero]

lemma defect_left (h : p.Near p') (f : Wire X Y) (q : e.Flock Y) :
    p.defect f q = p'.defect f q :=
  le_antisymm (h.defect_left_le ..) (h.symm.defect_left_le ..)

lemma defect_right (h : q.Near q') (p : e.Flock X) (f : Wire X Y) :
    p.defect f q = p.defect f q' :=
  le_antisymm (h.defect_right_le ..) (h.symm.defect_right_le ..)

lemma defect (h : p.Near p') (k : q.Near q') (f : Wire X Y) :
    p.defect f q = p'.defect f q' :=
  (h.defect_left ..).trans (k.defect_right ..)

lemma len (h : p.Near p') :
    e.scale (fun i => (p i).len) = e.scale (fun i => (p' i).len) := by
  rw [← sub_eq_zero, ← gap_sub,h.fwd,h.bwd,sub_zero]

end Near

lemma kernel_iff (hp : p.Valid) (hp' : p'.Valid) :
    p.obj = p'.obj ↔ p.Near p' := by
  rw [kernel, hp.reset,hp'.reset]
  exact ⟨fun h => ⟨(h p hp).symm.trans hp.self, (h p' hp').trans hp'.self⟩,
    fun h r _ => h.defect_left _ r⟩

variable {x : e.Obj X}

lemma near_of_rep (h : x.Rep p) (h' : x.Rep p') : p.Near p' :=
  (kernel_iff h.valid h'.valid).mp (h.obj_eq.trans h'.obj_eq.symm)

lemma transfer (h : x.Rep p) (hb : p'.Bounded) (hn : p.Near p') : x.Rep p' :=
  let hp' := hn.symm.valid hb
  ⟨hp', ((kernel_iff hp' h.valid).mpr hn.symm).trans h.obj_eq⟩

lemma gap_zero_of_control {p₁ p₂ : e.Flock X} {K : ℝ} (hp : p.Valid)
    (h : ∀ᶠ i in e.filter, (p₁ i).gap (p₂ i) ≤ (p i).gap (p i) + K) :
    p₁.gap p₂ = 0 := by
  refine le_antisymm ?_ (gap_nonneg ..)
  rw [← hp.self, gap_scale,gap_scale]
  conv_rhs => rw [← add_zero (e.scale _), ← e.scale_const K]
  dscale
  exact h

open Topology in
/-- Stability under sufficiently fine approximation from chosen points:
if p′ is the target and p represents x while landing sufficiently near
p′ in each fibre, then p′ also represents x.
-/
theorem neighborhoods (hb : p'.Bounded) :
    ∃ U : ∀ i, Set ((e.s i).Sky (X i)), (∀ i, U i ∈ 𝓝 (p' i)) ∧ ∀ {p : e.Flock X} {x : e.Obj X},
      (∀ᶠ i in e.filter, p i ∈ U i) → x.Rep p → x.Rep p' := by
  refine ⟨(fun i => {a : (e.s i).Sky (X i) | a.gap (p' i) ≤ a.gap a + 1 ∧
    (p' i).gap a ≤ a.gap a + 1}), fun i => ?_, fun h k =>
    transfer k hb ⟨gap_zero_of_control k.valid (h.mono fun _ hi => hi.1),
      gap_zero_of_control k.valid (h.mono fun _ hi => hi.2)⟩⟩
  let u := p' i
  have hi : u.gap u < u.gap u + 1 := lt_add_one _
  change ∀ᶠ a in 𝓝 u, a.gap u ≤ a.gap a + 1 ∧ u.gap a ≤ a.gap a + 1
  have c : Tendsto (fun a => a.gap a + 1) (𝓝 u) (𝓝 (u.gap u + 1)) :=
    (World.Sky.continuous_defect id continuous_id continuous_id).continuousAt.add_const _
  apply Eventually.and
  · exact ((World.Sky.continuous_defect id continuous_const continuous_id).continuousAt
      |>.eventually_lt c hi).mono fun _ ha => ha.le
  · exact ((World.Sky.continuous_defect id continuous_id continuous_const).continuousAt
      |>.eventually_lt c hi).mono fun _ ha => ha.le

end Macro.Flock
end BSD.Ad

end OAI.NumberTheory.BirchSwinnertonDyer

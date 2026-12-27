module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPortTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPortSail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Ticks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Quantitative twisting

Uniform control of dyadic bits together with the static Runs
bounds on steps implies Ticks estimates on all steps of the twisted
pond, hence path estimates via [`OpenPortSail`](P4/OpenPortSail.lean).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  {I J : Type} {u v : I → ℝ}

namespace BSD.Depth.Clock

variable {X : I → PropCat C} {B : ∀ i, Bit (X i)}

/-- Propagation with neutral delay, ε digit weight slope, and
controlled rate budget. -/
def Wind (u v : I → ℝ) (B : ∀ i, Bit (X i)) : Prop :=
  ∃ l, Cruise v (fun _ => 0) (fun _ => 0) l ∧ Bit.Propagation u l ε B

namespace Wind

lemma tame (h : Wind u v B) (i : I) : Tame (B i) :=
  let ⟨_,_,hp⟩ := h; tame_of hp i

lemma reindex (h : Wind u v B) (e : J → I) :
    Wind (u ∘ e) (v ∘ e) (fun j => B (e j)) :=
  let ⟨_,hk,hp⟩ := h; ⟨_,hk.reindex e,hp.reindex e⟩

lemma mono (h : Wind u v B) {u' v' : I → ℝ} (hu : Poly u' u) (hv : Lin v' v) :
    Wind u' v' B :=
  let ⟨_,hk,hp⟩ := h; ⟨_,hk.mono hv,hp.mono hu⟩

lemma format (h : Wind u v B) : Format u (fun i => (X i).toShape) :=
  let ⟨_,_,hp⟩ := h; hp.source

variable [Linear ℝ C] [CostLinear ℝ C]

lemma scaled (h : Wind u v B) :
    Runs (fun p : I × ℕ => |u p.1| + ell p.2) (v ∘ Prod.fst)
      (fun _ => 0) (fun _ => 0)
      (fun p => Real.exp (-(ε * p.2)) • ((B p.1).bit p.2).asHom.mat) := by
  obtain ⟨_,hk,hp⟩ := h
  exact ⟨_,hk.reindex Prod.fst,(hp.bit.smul (e := fun p => -(ε * p.2)) (by simp)).of_le
    (fun _ => (neg_add_cancel _).le)⟩

lemma of_scaled (hv : Poly u v)
    (h : Runs (fun p : I × ℕ => |u p.1| + ell p.2) (v ∘ Prod.fst)
      (fun _ => 0) (fun _ => 0)
      (fun p => Real.exp (-(ε * p.2)) • ((B p.1).bit p.2).asHom.mat)) :
    Wind u v B := by
  obtain ⟨c,_,he⟩ := h.envelope ((hv.comp Prod.fst).mono (by growth_bound))
  refine ⟨_,Cruise.envelope_cruise v (fun _ => le_rfl) c, ε_lt,(fun _ => rfl),(fun _ => rfl),?_⟩
  simpa only [smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul,add_zero] using!
    he.smul (a := fun p => Real.exp (ε * p.2)) (e := fun p => ε * p.2) (by simp)

variable {x : ∀ i, Clock (X i)}

lemma time (h : Wind u v (fun i => (x i).bits))
    (hl : Moderate u (fun i => (x i).face.lo))
    (hw : Moderate u (fun i => (x i).face.width)) :
    Runs u v (fun _ => 0) (fun _ => 0) (fun i => (x i).time.asHom.mat) := by
  obtain ⟨_,hk,hp⟩ := h
  exact ⟨_,hk,(hp.id.smul_moderate hl.abs).add (hp.dtime.smul_moderate hw.abs)⟩

lemma exp (h : Wind u v (fun i => (x i).bits))
    (hw : Moderate u (fun i => (x i).face.width))
    {a b : I → ℝ} (hab : ∀ i, a i < b i)
    (hab' : Moderate u (fun i => (b i - a i)⁻¹))
    (ht : ∀ i, (x i).Touch (a i) (b i)) :
    ∃ l, Cruise v (fun _ => 0) (fun _ => 0) l ∧
      PMWt u l (fun i => (a i, b i)) (fun _ => 0) (fun i => (x i).exp.mat) :=
  let ⟨_,hk,hp⟩ := h; ⟨_,hk,pmwt_exp hp hw hab hab' ht⟩

end Wind
end BSD.Depth.Clock

namespace BSD.P4

open Depth Slice P3.Stars

variable {ι : Type}

lemma Slice.Test.Control.fix (u v : I → ℝ) {p : Aster ι Unit → Prop} (a : Test p) :
    Control u v (fun _ => a) := by
  refine Control.of_leaf (.const ..) ?_
  let s := a.wind '' (a.face : Set ι)
  have hs : s.Finite := a.face.finite_toSet.image a.wind
  exact .of_palette hs (fun z => ⟨_,z.2.property.1,rfl⟩)

namespace Pond

variable [DecidableEq ι] {p : I → Aster ι Unit → Prop} {N : I → Type}
    {W : ∀ i, N i → Window} {X : ∀ i, Pond (p i) (W i) (PropCat C)}
    {a b : ∀ i, Test (p i)}

/-- Uniform bit estimates on controlled stars. -/
structure Blows (u v : I → ℝ) (X : ∀ i, Pond (p i) (W i) (PropCat C)) : Prop where
  laws (i) : (X i).Laws
  wind {J : Type} (t : J → I) {a : ∀ j, Test (p (t j))}
    (s : ∀ j, (a j).Socket) :
    Test.Control (u ∘ t) (v ∘ t) a →
    Clock.Wind (u ∘ t) (v ∘ t) (fun j => (laws (t j)).bits (s j))

lemma Step.lin_width (e : ∀ i, Step (p i) (W i) (a i) (b i)) (hb : Test.Control u v b) :
    Lin v (fun i => (e i).socket.frame.width) := by
  obtain ⟨hl,hr⟩ := lin_range e hb
  exact ((Lin.const v 1).max ((hr.sub hl).const_mul 2)).of_le' fun i => by
    rw [abs_of_pos (ClockFace.width_pos _)]
    exact ClockFace.cover_width _ _

namespace Blows

lemma reindex (h : Blows u v X) (t : J → I) :
    Blows (u ∘ t) (v ∘ t) (fun j => X (t j)) where
  laws j := h.laws (t j)
  wind s := h.wind (t ∘ s)

lemma keepsTime (h : Blows u v X) (i : I) : (X i).KeepsTime where
  laws := h.laws i
  tame s := (h.wind (fun _ : Unit => i) (fun _ => s) (.fix ..)).tame ()

lemma clock (h : Blows u v X) (ha : Test.Control u v a)
    (s : ∀ i, (a i).Socket) :
    Clock.Wind u v (fun i => ((h.keepsTime i).clock (s i)).bits) :=
  h.wind id s ha

lemma relabel (h : Blows u v X) {N' : I → Type} (s : ∀ i, N' i → N i) :
    Blows u v (fun i => (X i).relabel (s i)) where
  laws i := (h.laws i).relabel (s i)
  wind t := h.wind t

lemma restrict (h : Blows u v X) {q : I → Aster ι Unit → Prop} (g : ∀ i, q i ≤ p i) :
    Blows u v (fun i => (X i).restrict (g i)) where
  laws i := (h.laws i).restrict (g i)
  wind t _ s ha := h.wind t (fun j => (s j).incl _) (ha.incl (fun _ => g _))

variable [Linear ℝ C] [CostLinear ℝ C]
    (e : ∀ i, Step (p i) (W i) (a i) (b i))

lemma step_move (h : Blows u v X) (hv : Poly u v) (hb : Test.Control u v b)
    (he : Runs u v (fun i => (e i).lo) (fun i => (e i).upper) (fun i => ((X i).step (e i)).mat))
    (hc : ∀ i, (a i).center ≠ (b i).center) :
    Ticks u v (fun i => (e i).lo) (fun i => (e i).upper)
      (fun i => ((h.keepsTime i).twist.step (e i)).mat) := by
  have hz (i) : 1/2 ≤ (e i).upper - (e i).lo := by
    rw [(e i).upper_move (hc i)]
    linarith [le_max_right (e i).hi ((e i).lo+1/2)]
  have hw := h.clock hb (fun i => (e i).socket)
  have ht (i) := ((h.keepsTime i).touch_step (e i)).mono le_rfl (e i).hi_le_upper
  obtain ⟨_,hk,hx⟩ := hw.exp (((Step.lin_width e hb).poly.mono hv).moderate)
    (fun i => sub_pos.mp (lt_of_lt_of_le (by norm_num) (hz i)))
    ((Moderate.const u 2).of_le' fun i => by
      rw [abs_inv, ← one_div]
      exact (one_div_le_one_div_of_le (by norm_num) ((hz i).trans (le_abs_self _))).trans (by norm_num))
    ht
  simp only [KeepsTime.twist_step]
  exact he.stamp hk hx (Step.lin_range e hb).1.neg.exp

lemma step_same (h : Blows u v X)
    (he : Runs u v (fun i => (e i).lo) (fun i => (e i).upper) (fun i => ((X i).step (e i)).mat))
    (hc : ∀ i, (a i).center = (b i).center) :
    Ticks u v (fun i => (e i).lo) (fun i => (e i).upper)
      (fun i => ((h.keepsTime i).twist.step (e i)).mat) := by
  simp only [KeepsTime.twist_step_same _ _ (hc _)]
  exact he.pmformal' (fun i => ((e i).lo_same (hc i)).le)
    (fun i => ((e i).upper_same (hc i)).ge)

lemma step (h : Blows u v X) (hv : Poly u v) (hb : Test.Control u v b)
    (he : Runs u v (fun i => (e i).lo) (fun i => (e i).upper) (fun i => ((X i).step (e i)).mat)) :
    Ticks u v (fun i => (e i).lo) (fun i => (e i).upper)
      (fun i => ((h.keepsTime i).twist.step (e i)).mat) := by
  apply DRuns.glue (fun i => (a i).center = (b i).center)
  · exact (h.reindex Subtype.val).step_same (fun i => e (Subtype.val i))
      (he.reindex _) (fun i => i.property)
  · exact (h.reindex Subtype.val).step_move (fun i => e (Subtype.val i)) (hv.comp _) (hb.comp _)
      (he.reindex _) (fun i => i.property)

lemma twist (h : Blows u v X) (hv : Poly u v) (hs : Sails (weightSys C) u v X) :
    Sails (pmSys C) u v (fun i => (h.keepsTime i).twist) where
  edge t _ _ e ha hb he := (h.reindex t).step e (hv.comp _) hb (hs.edge t e ha hb he)

end Blows

variable [Linear ℝ C] [CostLinear ℝ C]

/-- Suffices to test digit estimates on proper spokes. -/
lemma Blows.of_leaf (hv : Poly u v) (laws : ∀ i, (X i).Laws)
    (format : ∀ {J : Type} (t : J → I) {a : ∀ j, Test (p (t j))},
      Test.Control (u ∘ t) (v ∘ t) a →
      Format (u ∘ t) (fun j => ((X (t j)).obj (a j)).toShape))
    (leaf : ∀ {J : Type} (t : J → I) {a : ∀ j, Test (p (t j))}
      (s : ∀ j, (a j).Socket) (n : J → ℕ),
      Test.Control (u ∘ t) (v ∘ t) a → (∀ j, (a j).Leaf (s j).j) →
      Runs (fun j => |u (t j)| + ell (n j)) (v ∘ t)
        (fun _ => 0) (fun _ => 0)
        (fun j => Real.exp (-(Clock.ε * n j)) • ((X (t j)).cut (a j) ((s j).stripe (n j))).mat)) :
    Blows u v X where
  laws := laws
  wind {J} t a s ha := by
    apply Clock.Wind.of_scaled (hv.comp t)
    let q (j : J × ℕ) := (s j.1).j = (a j.1).center
    apply DRuns.glue q
    · have f := (format t ha).reindex (fun j : {j // q j} => j.val.1)
        (w := fun j => |u (t j.val.1)| + ell j.val.2) (by
          simp only [Function.comp_apply]
          growth_bound)
      refine (DRuns.zero_const f f le_rfl).congr (fun j => ?_)
      change 0 = _ • ((X _).cut _ _).mat
      rw [Test.Socket.stripe_center _ j.property, (laws _).cut_empty, MatSystem.mat_zero, smul_zero]
    · exact leaf (fun j : {j // ¬ q j} => t j.val.1) (fun j => s j.val.1) (fun j => j.val.2)
        (ha.comp (fun j : {j // ¬ q j} => j.val.1)) (fun j => ⟨(s _).mem,j.property⟩)

end Pond
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer

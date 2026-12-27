module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Valve.Horizontal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.TiltAction.Completion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Power
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Twist

/-!
# Reading the layers and the tilt
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

namespace Valve

open BSD BSD.P3 BSD.P3.Timepiece
open Common.Hodge Cyc WeilGroup Hub Recognition

open scoped Classical

universe u
variable {p : Nat.Primes} {A : Type u} [Ring A] {G : Grid A} (V : Valve (enamel p) G)
variable {P Q : Finset G.Axis} {H K : Level p} {σ : J p}

open scoped LaurentSeries

section Discrete

variable {R : Type*} [Ring R] [Filtered R] {h : ℝ} (hp : 0 < h)

def ticks (hp : 0 < h) : Mesh R where
  ge i := Fil (i*h)
  down hx e := hx.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast e) hp.le)
  zero _ := Fil.zero
  sub := Fil.sub
  one := by simpa using Fil.one (R := R)
  mul a b := by rw [Int.cast_add, add_mul]; exact a.mul b
  separate hx := by
    refine Fil.separated fun r => ?_
    obtain ⟨i, e⟩ := exists_int_gt (r/h)
    exact (hx i).mono ((div_le_iff₀ hp).mp e.le)
  exhaustive x := by
    obtain ⟨r, hx⟩ := Fil.exhaustive x
    obtain ⟨i, e⟩ := exists_int_lt (r/h)
    exact ⟨i, hx.mono ((le_div_iff₀ hp).mp e.le)⟩

lemma ticks_strong (i : ℤ) (x : R) :
    (ticks hp).Strong i x ↔ Strong (i*h) x := by
  simp only [Mesh.Strong, ticks, Strong, Int.cast_neg, neg_mul]
  constructor
  · rintro ⟨a, y, b, c, d⟩; exact ⟨a, y, c, d, b⟩
  · rintro ⟨a, y, b, c, d⟩; exact ⟨a, y, d, b, c⟩

lemma ticks_complete [Filtered.Complete R] : (ticks hp (R := R)).Complete := by
  intro u hu
  have c : Fil.Cauchy u := by
    apply Fil.cauchy_of_step
    intro a
    obtain ⟨i, e⟩ := exists_int_gt (a/h)
    exact (hu i).mono fun _ hn => Fil.mono hn ((div_le_iff₀ hp).mp e.le)
  obtain ⟨x, hx⟩ := c.lim
  exact ⟨x, fun _ => hx _⟩

end Discrete

structure Face where
  e (H : Level p) : LaurentSeries (G.bank ∅) ≃+* V.hor ∅ H
  constant (H : Level p) (c) : e H (HahnSeries.single 0 c) = V.constant _ _ c
  strong (H : Level p) : Strong (pitch H) (e H (Recognition.T _))
  levels (H : Level p) (i x) : Lv i x ↔ Fil (i*pitch H) (e H x)
  exactness (H : Level p) (i x) : Exact i x ↔ Strong (i*pitch H) (e H x)

lemma face (r : Ramified p) : Nonempty V.Face := by
  choose t ht using V.parameter_empty r
  choose e coeff par levels ex using fun H =>
    Mesh.chart (ticks_complete (pitch_pos H)) (V.constant ∅ H)
      (by simpa [ticks] using V.residues (P := ∅) (H := H) |>.1)
      (by simpa [ticks] using V.residues (P := ∅) (H := H) |>.2)
      (t := t H) (by simpa [ticks_strong] using ht H)
      (fun _ => Subtype.ext (V.C_central ..))
  exact ⟨⟨e, coeff, (fun H => by rw [par]; exact ht H), levels,
    fun _ _ _ => (ex ..).trans (ticks_strong ..)⟩⟩

namespace Face

variable {V} (D : V.Face) {g : WeilGroup p}

def op (g : WeilGroup p) (H K : Level p) :
    LaurentSeries (G.bank ∅) →+* LaurentSeries (G.bank ∅) :=
  if h : Cross ⊤ g H K then
    (D.e K).symm.toRingHom.comp ((V.carry ∅ h).comp (D.e H).toRingHom)
  else RingHom.id _

lemma op_eq (h : Cross ⊤ g H K) (x) :
    D.e K (D.op g H K x) = V.carry ∅ h (D.e H x) := by
  unfold op
  rw [_root_.dite_eq_left h]
  exact (D.e K).apply_symm_apply _

lemma substitution (h : Cross ⊤ g H K) :
    Substitution (spanDeg g H K) (D.op g H K) where
  coeff c := by
    apply (D.e K).injective
    rw [D.op_eq h, D.constant, D.constant]
    exact Subtype.ext (V.φ_C ..)
  shift he := by
    rw [D.levels H] at he
    rw [D.levels K, D.op_eq h, Int.cast_mul, Int.cast_natCast]
    exact V.move_fil h _ he
  leading := by
    rw [D.exactness K, D.op_eq h, Int.cast_natCast]
    exact V.move_strong h (D.strong H)

variable [CharP A p]

def diagram (r : Ramified p) : Diagram (enamel p) ⊤ (G.bank ∅) where
  φ := D.op
  parameter := D.substitution
  composition {g H K f L} hg hf x := by
    apply (D.e L).injective
    rw [D.op_eq (Arrow.mul hf hg), D.op_eq hf, D.op_eq hg]
    exact Subtype.ext (V.φ_mul ..)
  trivial {σ H} h x := by
    apply (D.e H).injective
    rw [D.op_eq (Admits.cross_mem (fun _ _ => trivial) h)]
    exact Subtype.ext (V.invariant (D.e _ x).property σ h)
  breaks {H K} h {_} s gen {_} l := by
    rw [D.exactness K, map_sub, D.op_eq (cross_step h s)]
    push_cast
    exact V.breaks r h s gen l (D.strong K)

end Face

open TiltAction

variable {V}

lemma exhaustive (p : Nat.Primes) : Exhaustive (enamel p) := fun _ => exists_stage

lemma Anchor.timely {f} (h : V.Anchor f) : Timely (enamel p) f := fun _ _ => h.fil _ _

namespace Face

variable (D : V.Face)

/-- The unique reader (once recognition is applied) and an anchor agree on layers. -/
def Ties (f : Tilt p →+* V.Fam ∅)
    (ι : ∀ H : Level p, stage H →+* LaurentSeries (G.bank ∅)) : Prop :=
  ∀ H (x : stage H), (D.e H (ι H x) : V.Fam ∅) = f x

def encode {f} (h : V.Anchor f) (H : Level p) : stage H →+* LaurentSeries (G.bank ∅) :=
  (D.e H).symm.toRingHom.comp
    ((f.comp (stage H).subtype).codRestrict _ (fun x => h.mem H _ x.property))

lemma tie {f} (h : V.Anchor f) : D.Ties f (D.encode h) := by
  intro H x
  let y : V.hor ∅ H := ⟨_, h.mem H _ x.property⟩
  exact congrArg Subtype.val ((D.e H).apply_symm_apply y)

variable [CharP A p]

attribute [local instance] cp

lemma encoded (r : Ramified p) {f} (h : V.Anchor f) :
    Recognition.Reads (enamel p) ⊤ (D.diagram r) (D.encode h) where
  valuation H n x ho := by
    rw [D.exactness H, mul_comm, V.strong_hor, D.tie h]
    exact h.timely.strong ho
  constants H x c := by
    obtain ⟨m, pos, e⟩ := c
    exact ⟨_, constant_of_pow p pos (by rw [← map_pow, e])⟩
  equivariant {g H K} a x := by
    refine ⟨⟨_, Arrow.twist_stage a x.property⟩, rfl, ?_⟩
    apply (D.e K).injective
    change D.e K (D.op g H K _) = _
    rw [D.op_eq a]
    apply Subtype.ext
    change V.φ ∅ g ((D.e H _) : V.Fam ∅) = _
    rw [D.tie h, h.equivariant, D.tie h]

include D in
lemma const (r : Ramified p) {f} (h : V.Anchor f) {x : Tilt p} {k : ℕ}
    (pos : 0 < k) (hx : x^((p:ℕ)^k) = x) : ∃ c, f x = V.C ∅ c := by
  obtain ⟨H, m⟩ := exists_stage (const_mem (E := enamel p) pos hx)
  obtain ⟨c, e⟩ := (D.encoded r h).constants H ⟨x, m⟩ ⟨k, pos, Subtype.ext hx⟩
  have z := D.tie h H ⟨x, m⟩
  rw [e, D.constant] at z
  exact ⟨c, z.symm⟩

variable {r : Ramified p} {D} {ι : ∀ H : Level p, stage H →+* LaurentSeries (G.bank ∅)}
    (a : Recognition.Reads (enamel p) ⊤ (D.diagram r) ι)

include a

lemma on_arrow {g : WeilGroup p} (c : Cross ⊤ g H K)
    (x : stage H) (y : stage K) (e : y.val = wind g x) :
    V.φ ∅ g (D.e H (ι H x)) = D.e K (ι K y) := by
  obtain ⟨z, ez, t⟩ := a.equivariant c x
  have : z = y := Subtype.ext (ez.trans e.symm)
  subst z
  change D.op g H K _ = _ at t
  rw [← t, D.op_eq c]
  rfl

omit a in
lemma continuous_wind {g : WeilGroup p} (ng : g.deg ≤ 0) :
    Continuous (wind g) := by
  have e : (wind g : Tilt p → Tilt p) =
      fun x => (gal g • x) ^ ((p : ℕ) ^ (-g.deg).toNat) := funext (twist_eq ng)
  rw [e]
  exact (continuous_const_smul _).pow _

lemma anchored {f} (hf : Timely (enamel p) f) (t : D.Ties f ι) : V.Anchor f := by
  refine ⟨fun _ _ hx => hf hx, fun H x m => ?_, ?_⟩
  · rw [← t H ⟨x, m⟩]
    exact (D.e H _).property
  have small (g : WeilGroup p) (n : g.deg ≤ 0) (x) :
      V.φ ∅ g (f x) = f (wind g x) := by
    refine hf.intertwine (cyclotomic p) (exhaustive p) (continuous_wind n) _ ?_ ?_ x
    · intro a
      let c := (p : ℝ) ^ (-(enamel p).k g)
      have hp : (0:ℝ) < p := by exact_mod_cast p.2.pos
      have q : 0 < c := zpow_pos hp _
      exact ⟨a/c, fun _ m => (V.φ_fil _ g m).mono (mul_div_cancel₀ a q.ne').ge⟩
    · intro H y
      have c := cross_turn (W := ⊤) trivial n H
      have eq := on_arrow a c y ⟨_, c.twist_stage y.property⟩ rfl
      rw [t, t] at eq
      exact eq
  intro (g : WeilGroup p) x
  change _ = f (wind g x)
  rcases le_total g.deg 0 with h|h
  · exact small g h x
  · have e := small g⁻¹ (by rw [deg_inv]; exact neg_nonpos.mpr h) (wind g x)
    have sw : wind g⁻¹ (wind g x) = x := by rw [wind_inv]; exact RingEquiv.symm_apply_apply _ _
    rw [sw] at e
    rw [← e, ← V.φ_mul, mul_inv_cancel, V.φ_one]

lemma decode : ∃ f, V.Anchor f ∧ D.Ties f ι := by
  obtain ⟨f, h, t⟩ := TiltAction.extend (cyclotomic p) (exhaustive p)
    (fun H => (V.hor ∅ H).subtype.comp ((D.e H).toRingHom.comp (ι H)))
    (by
      intro H n x hx
      have s := ((D.exactness H _ _).mp (a.valuation H n x hx)).fil
      rw [mul_comm]
      exact s)
    (by
      intro H K le x y e
      have q := on_arrow a (cross_one ⊤ le) x y (e.trans (twist_one _).symm)
      rw [V.φ_one] at q
      exact q)
  have u : D.Ties f ι := fun H x => (t H x).symm
  exact ⟨f, anchored a h u, u⟩

end Face

attribute [local instance] cp

lemma assemble [Nontrivial A] [CharP A p] (r : Ramified p)
    (recognition : Recognizes.{u} (enamel p)) : V.Anchors := by
  obtain ⟨D⟩ := V.face r
  refine ⟨?_, fun _ h _ _ pos e => D.const r h pos e⟩
  obtain ⟨ι, a, unique⟩ := recognition ⊤ (fun _ _ => trivial) _ (D.diagram r)
  obtain ⟨f, h, t⟩ := Face.decode a
  refine ⟨f, h, fun g hg => ?_⟩
  have e := D.tie hg
  rw [unique _ (D.encoded r hg)] at e
  apply hg.timely.ext h.timely (cyclotomic p) (exhaustive p)
  exact fun H x => (e H x).symm.trans (t H x)

end Valve
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

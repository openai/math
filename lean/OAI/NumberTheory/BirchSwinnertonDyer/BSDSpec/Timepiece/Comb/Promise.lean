module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Setup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Grid.Line
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Unary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Twist
import Mathlib.RingTheory.Localization.FractionRing
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.NetSlot


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

private lemma extend_val {K R : Type*} [Field K] [Ring R] (V : ValuationSubring K)
    (f : V →+* R) (hf : ∀ a, a ≠ 0 → IsUnit (f a)) :
    ∃ g : K →+* R, ∀ a : V, g a = f a := by
  let A := Subring.centralizer (Set.range f)
  let B := Subring.centralizer (A : Set R)
  have h : B ≤ A :=
    Subring.centralizer_le _ _ (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      exact (Commute.all y x).map f)
  let : CommRing B := { (inferInstance : Ring B) with
    mul_comm := fun x y => Subtype.ext (y.property _ (h x.property)) }
  let k : V →+* B := f.codRestrict B fun x _ hy => (hy _ ⟨x, rfl⟩).symm
  have hk (x : nonZeroDivisors V) : IsUnit (k x) := by
    let u := (hf x (nonZeroDivisors.ne_zero x.property)).unit
    refine isUnit_iff_exists_inv.mpr
      ⟨⟨↑u⁻¹, fun y hy => Commute.units_inv_right ((k x).property y hy)⟩, ?_⟩
    exact Subtype.ext (Units.mul_inv u)
  exact ⟨B.subtype.comp (IsLocalization.lift hk),
    fun a => congrArg Subtype.val (IsLocalization.lift_eq (S := K) hk a)⟩

private lemma horizontal_inv {A : Type*} [Ring A] [Calculus A] {G : Grid A}
    {P : G.Pair} {r} (U : Slot P r)
    {X Y X' Y' : LM Bool A} (hx : X' * X = 1) (hy : Y * Y' = 1)
    (hc : Commute X' (U.write true 0)) (h : U.rep * X = U.rep * Y) :
    U.rep * X' = U.rep * Y' := by
  have he := absorb_middle hc (U.rep_write ..) (U.write_rep ..)
  have := congrArg (fun z => U.rep * X' * z) h
  change _ * (_ * X) = _ * (_ * Y) at this
  rw [← mul_assoc, he, ← mul_assoc _ _ Y, he, mul_assoc, hx, mul_one] at this
  conv => rhs; rw [this, mul_assoc, hy, mul_one]

open _root_.CategoryTheory CategoryTheory BSD BSD.P3 WeilGroup P3.Timepiece Common.Hodge SharedCat

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C] {X : C}
  {p : Nat.Primes}

namespace Twist

variable {G : Grid (End X)}
  (T : Twist (enamel p) G)
  (f : G.Chart → TiltInt p →+* LM Unit (End X))

/-- Candidate actions of the integral tilt, with a strong shift condition
(an iff, as would result from having full field actions). -/
structure Promising : Prop where
  support (i : G.Chart) (a) (x y) : G.Admits {i.1} ((f i a).entry x y)
  preserve (P : G.Pair) (m) (g : WeilGroup p) (a) (u) :
    Commute (onAxes (side false) (f (T.turn (P.atChart false) g) a))
      ((T.slot P m).write true u)
  strong (i : G.Chart) (a : TiltInt p) (b : ℝ) : Tilt.v a.val = b →
    ∀ x t, (G.line i).geo.Depth ((f i a).act x) (t + b) ↔ (G.line i).geo.Depth x t
  chart (i : G.Chart) (g : WeilGroup p) (a) : f (T.turn i g) a = f i (g.hatTilt a)
  horizontal (P : G.Pair) (H : Hub.Level p) (a : TiltInt p) : a.val ∈ Hub.stage H →
    (T.prim H P).rep * onAxes (side false) (f (P.atChart false) a) =
      (T.prim H P).rep * onAxes (side true) (f (P.atChart true) a)

private lemma inv_prop (hf : T.Promising f) (i : G.Chart) (a : TiltInt p) {b : ℝ}
    (h : Tilt.v a.val = b) :
    ∃ N, f i a * N = 1 ∧ N * f i a = 1 ∧
      (∀ x y, N.entry x y ∈ G.bank {i.1}) ∧ G.Shift i N (-b) :=
  Grid.exists_inverse (Finset.mem_singleton_self _) (hf.support i a) (hf.strong i a b h)

private lemma scale_cases (a : Tilt p) :
    (∃ c : TiltInt p, a = c.val) ∨ (∃ c : TiltInt p, c.val ≠ 0 ∧ a = c.val⁻¹) := by
  by_cases h : a = 0
  · exact .inl ⟨0, h⟩
  rcases (integers (Tilt p)).mem_or_inv_mem a with ha | ha
  · exact .inl ⟨⟨_, ha⟩, rfl⟩
  · exact .inr ⟨⟨_, ha⟩, inv_ne_zero h, (inv_inv a).symm⟩

private lemma preserved_ext {R : Type*} [Ring R] (f : Tilt p →+* R) {x : R}
    (h : ∀ a : TiltInt p, Commute (f a.val) x) (a) : Commute (f a) x := by
  rcases scale_cases a with ⟨a, rfl⟩ | ⟨a, ha, rfl⟩
  · exact h a
  · let u : Rˣ := Units.map f (Units.mk0 _ ha)
    exact Commute.units_inv_left (u := u) (h a)

private lemma chart_ext {R : Type*} [Ring R] (f k : Tilt p →+* R)
    (h : ∀ a : TiltInt p, f a.val = k a.val) (a) : f a = k a := by
  rcases scale_cases a with ⟨a, rfl⟩ | ⟨a, ha, rfl⟩
  · exact h a
  · apply left_inv_eq_right_inv (a := f a.val)
    · rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    · rw [h, ← map_mul, mul_inv_cancel₀ ha, map_one]

section
variable (hf : T.Promising f) (g : G.Chart → Tilt p →+* LM Unit (End X))
  (e : ∀ i, ∀ a : TiltInt p, g i a.val = f i a)
include hf e

private lemma scale (i : G.Chart) (a : Tilt p) :
    (∀ x y, (g i a).entry x y ∈ G.bank {i.1}) ∧
      ∀ b : ℝ, Tilt.v a = b → G.Shift i (g i a) b := by
  rcases scale_cases a with ⟨a, rfl⟩ | ⟨a, ha, rfl⟩
  · rw [e]; exact ⟨hf.support i a, fun b hb =>
      Grid.shift_iff.mpr (fun x t => (hf.strong i a b hb x t).mpr)⟩
  · obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (Tilt.v.ne_top_iff.mpr ha)
    obtain ⟨N, hN, _, hs, ht⟩ := T.inv_prop f hf i a hb.symm
    rw [← e] at hN
    have hg : g i a.val⁻¹ * g i a.val = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    rw [left_inv_eq_right_inv hg hN]
    refine ⟨hs, fun b' hb' => ?_⟩
    rw [AddValuation.map_inv, ← hb] at hb'
    have hb' : -b = b' := WithTop.coe_inj.mp hb'
    rwa [← hb']

private lemma preserves (P : G.Pair) (m) (γ : WeilGroup p) (a) (u) :
    Commute (onAxes (side false) (g (T.turn (P.atChart false) γ) a))
      ((T.slot P m).write true u) := by
  apply preserved_ext ((onAxes (side false)).comp (g _))
  intro a
  simpa only [RingHom.comp_apply, e] using hf.preserve P m γ a u

private lemma action : T.Action g := by
  constructor
  · exact fun i a => (T.scale f hf g e i a).1
  · exact T.preserves f hf g e
  · intro i a b h
    change (b : WithTop ℝ) ≤ Tilt.v a at h
    by_cases ha : a = 0
    · rw [ha, map_zero]; exact Grid.Shift.zero
    obtain ⟨b', hb⟩ := WithTop.ne_top_iff_exists.mp (Tilt.v.ne_top_iff.mpr ha)
    rw [← hb, WithTop.coe_le_coe] at h
    exact ((T.scale f hf g e i a).2 _ hb.symm).mono h
  · intro i γ a
    apply chart_ext (g _) ((g i).comp (Hub.wind γ).toRingHom)
    intro a
    change _ = g i (Hub.wind γ a.val)
    rw [← Hub.coe_hatTilt, e, e]
    exact hf.chart i γ a
  · intro P H m a hm ha
    have h (a : TiltInt p) (ha : a.val ∈ Hub.stage H) :
        T.Agrees g P m a.val a.val := by
      unfold Agrees
      rw [Slot.rep, ← T.prim_write H P m hm, e, e]
      exact hf.horizontal P H a ha
    rcases scale_cases a with ⟨a, rfl⟩ | ⟨a, hne, rfl⟩
    · exact h a ha
    · have hp := T.preserves f hf g e P m 1 a.val⁻¹ 0
      rw [turn_one] at hp
      have ha' : a.val ∈ Hub.stage H := by
        rw [← inv_inv a.val]; exact (Hub.stage H).inv_mem ha
      refine horizontal_inv _ ?_ ?_ hp (h a ha')
      · rw [← map_mul, ← map_mul, inv_mul_cancel₀ hne, map_one, map_one]
      · rw [← map_mul, ← map_mul, mul_inv_cancel₀ hne, map_one, map_one]
end

/-- Agree with any family of tilt actions, using recovery for this system. -/
theorem agree_of_promising (h : T.Recovers) (g : G.Chart → Tilt p →+* LM Unit (End X))
    (hg : T.Action g) (f : G.Chart → TiltInt p →+* LM Unit (End X))
    (hf : T.Promising f) (i) (a : TiltInt p) : f i a = g i a.val := by
  have e (j) : ∃ k : Tilt p →+* LM Unit (End X), ∀ c : TiltInt p, k c.val = f j c := by
    apply extend_val (integers _) (f j)
    intro a ha
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp
      (Tilt.v.ne_top_iff.mpr (show a.val ≠ 0 from fun h => ha (Subtype.ext h)))
    obtain ⟨N, hN, hN', _⟩ := T.inv_prop f hf j a hb.symm
    exact ⟨⟨_, _, hN, hN'⟩, rfl⟩
  choose k ek using e
  have eq : g = k := h.unique.unique hg (T.action f hf k ek)
  rw [eq, ek]

end Twist
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

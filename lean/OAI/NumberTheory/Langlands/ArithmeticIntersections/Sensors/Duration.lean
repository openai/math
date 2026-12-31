module

public import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight
public import OAI.NumberTheory.Langlands.CompletelySplitBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Family
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Transition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat

/-!
# Sector gap uses only window duration; split-prime specialization

Clarifying lemma for the Picard sensor statement.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open Arith
open scoped Ac

section

variable {R : Arith} (v : R.Place)

private lemma cok_deg {X Y Z : R.C} {f : Mor X Y} {g : Mor Y Z}
    (h : ExactA f g) (e : g.Epic) :
    R.deg Z = R.deg Y - R.deg f.range.obj := by
  have t := R.deg_push g ⊤
  rw [Mor.push_top, e.range, top_inf_eq, ← h.range, R.deg_top, R.deg_top] at t
  exact t

lemma reduction_translate (X) {a b a' b' s : ℝ} (h : a ≤ b)
    (e : a + s = a') (d : b + s = b') :
    R.deg (v.reduce a b X) = R.deg (v.reduce a' b' X) := by
  have g : ExactA (v.trans a' b' X)
      ((v.shiftMul d X).inv ≫ₐ (v.shift s).map (v.proj a b X)) := by
    refine ((v.shift_exact s).map_exact (v.proj_exact h X)).of_iso
      _ _ (.refl _) (v.shift_trans e d h X) ?_
    simp
  have l := cok_deg g ((v.shiftMul d X).inv_isIso.epic.seq
    ((v.shift_exact s).map_epic (v.proj_epic _ _ _)))
  rw [v.deg_shift, show R.rk _ = 0 by simp, zero_mul, add_zero] at l
  exact l.trans (cok_deg (v.proj_exact (by linarith) X) (v.proj_epic _ _ _)).symm

lemma spec_formula (σ : Specialization v) [σ.Good] (A : R.Bundle)
    {X Y : A.Cut} (hx : A.Rational X) (hy : A.Rational Y) (a b : ℝ) :
    gap (σ.sp a b A X) (σ.sp a b A Y) =
      R.deg (v.reduce a b (A.sat Y).quot) -
      R.deg (v.reduce a b (A.sat X ⊔ A.sat Y).quot) := by
  let f := v.reduce a b
  have e (Z : Sb A.obj) : R.deg (v.reduce a b Z.quot) =
      R.deg (f A.obj) - R.deg (f.sub Z).obj :=
    (R.deg_iso ((v.reduce_rightExact a b).quotComp_isIso Z).iso).symm.trans
      (R.deg_quot _)
  rw [σ.sp_of_sat a b hx, σ.sp_of_sat a b hy, gap_eq, e, e]
  erw [(v.reduce_rightExact a b).sub_sup]
  rw [sub_sub_sub_cancel_left]
  rfl

/-- The directed full-place-unit gap depends only on width. -/
lemma spec_translate (σ : Specialization v) [σ.Good] (A : R.Bundle)
    {X Y : A.Cut} (hx : A.Rational X) (hy : A.Rational Y)
    {a b : ℝ} (h : a ≤ b) :
    gap (σ.sp a b A X) (σ.sp a b A Y) =
      gap (σ.sp 0 (b-a) A X) (σ.sp 0 (b-a) A Y) := by
  rw [spec_formula v σ A hx hy, spec_formula v σ A hx hy]
  exact congrArg₂ _ (reduction_translate v _ h (add_neg_cancel a) rfl)
    (reduction_translate v _ h (add_neg_cancel a) rfl)

end

variable {B : Base} {F : GField} (f : Family B F)

lemma sector_width (w : FinPlace F) [(B.place F.toLField (.finite w)).canSpec.Good]
    {X Y : f.register.Cut} (hx : f.register.Rational X) (hy : f.register.Rational Y)
    {a b : ℝ} (h : a ≤ b) :
    let v := B.place F.toLField (.finite w)
    gap (v.canSpec.sp a b f.register X) (v.canSpec.sp a b f.register Y) =
      f.fullDir w (b-a) X Y :=
  spec_translate _ _ _ hx hy h

variable {f} {γ : Additive (PicZero F)} {C : ℝ}

open Real FinPlace

def splitWindow (F : GField) (j : ℝ) : Set Nat.Primes :=
  {p | CompletelySplit F p ∧ log p.val ∈ Set.Ico j (j+1)}

lemma splitWindow_finite (F : GField) (j : ℝ) : (splitWindow F j).Finite := by
  have h := (Set.finite_Iic (⌈exp (j+1)⌉₊)).preimage
    (Subtype.val_injective (p := Nat.Prime)).injOn
  refine h.subset (fun p hp => ?_)
  change p.val ≤ _
  have l := (log_lt_iff_lt_exp (by exact_mod_cast p.property.pos)).mp hp.2.2
  exact_mod_cast l.le.trans (Nat.le_ceil _)

/-- Full power estimate as in manuscript, even omitting factor a. -/
lemma Family.Valid.split_power [B.Regular] (h : f.Valid γ C) (hC : 1 ≤ C)
    (z) {l j : ℝ} (hl : l ∈ Set.Ioc (0 : ℝ) 1) (hj : C ≤ j) (a : ℕ) :
    ∑ p ∈ (splitWindow_finite F j).toFinset,
      log p.val / p.val * (∑ w ∈ placesOver F p, f.fullGap z l w a)^16 ≤
        C * ((j+1) * exp (-j)) := by
  refine h.full_power hC z hl hj _ _ ?_ a
  intro p hp
  obtain ⟨s,b⟩ := (splitWindow_finite F j).mem_toFinset.mp hp
  refine ⟨b, ?_, ?_⟩
  · have t : ∑ _w ∈ placesOver F p, (1 / F.d : ℝ) = 1 := by
      refine (Finset.sum_congr rfl ?_).trans (sum_weight_placesOver F p)
      intro w hw
      rw [Place.weight, split_iff_absDegree.mp (s.split ((mem_placesOver _ _).mp hw)),
        Nat.cast_one]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one,
      div_eq_one_iff_eq (by exact_mod_cast F.d_pos.ne')] at t
    exact_mod_cast t
  · intro w hw
    have pw := (mem_placesOver _ _).mp hw
    exact ⟨pw, (s w pw).1, split_iff_absDegree.mp (s.split pw)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors

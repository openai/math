module

public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Duration
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Grouping
public import OAI.NumberTheory.Langlands.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PartOut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGroups
import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Whole-prime-window reading of the headline Picard sensor theorem
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open Arith Real _root_.Filter Topology
open scoped Ac
variable {B : Base} {F : GField}

/-- Directed sector gap in the whole prime window. Rational inputs.
Use the reductions of the saturations and take the length difference,
sector-$w$ summand of first reduction versus sector-$w$ summand of the meet
(full-place units, i.e., ordinary degree). -/
def charge (A : B.R.Bundle) (w : FinPlace F) (a b : ℝ) (U V : A.Cut) : ℝ :=
  let v := B.place F.toLField (.finite w)
  let red := (B.prime w.p).reduce a b
  let X := red.sub (A.sat U)
  let Y := red.sub (A.sat V)
  B.R.deg (v.part X.obj).obj - B.R.deg (v.part (X ⊓ Y).obj).obj

def loss (f : Family B F) (z : Z F) (l : ℝ) (w : FinPlace F) (a : ℕ) : ℝ :=
  let z' := z + a • Δ w
  let t := time z w
  (charge f.register w 0 (l * t) (f.cut z l) (f.base z') +
    charge f.register w 0 (l * t) (f.cut z' l) (f.base z)) / t

open FinPlace

structure Sensor (f : Family B F) (γ : Additive (PicZero F)) (C : ℝ) : Prop where
  rank : f.register.rank = 1
  neutral : f.register.Neutral
  cut (z) {l} : l ∈ Set.Icc (0 : ℝ) 1 →
    f.register.Rational (f.cut z l) ∧
    f.cut z l ≤ f.base z ∧
    dist (f.cut z l) (f.base z) ≤ C * l ∧
    f.register.d (f.cut z l) ∈ Set.Icc (-(C * exp z.1 : ℝ) : EReal) 0
  cont (ε : ℝ) : 0 < ε → ∀ᶠ t in 𝓝 (0 : Z F), ∀ z, dist (f.base (z + t)) (f.base z) < ε
  sep : f.base (0, γ) ≠ f.base (0, 0)
  power (z : Z F) {l j : ℝ} (hl : l ∈ Set.Ioc (0 : ℝ) 1) (hj : C ≤ j) (a : ℕ) :
    ∑ p ∈ (splitWindow_finite F j).toFinset,
      log p.val / p.val * (∑ w ∈ placesOver F p, loss f z l w a) ^ 16 ≤
        C * ((j + 1) * exp (-j))

structure Headline : Prop where
  sensor (F : GField) (γ : Additive (PicZero F)) : γ ≠ 0 →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (B : Base), B.Valid → ∃ f : Family B F, Sensor f γ C
  sector (B : Base) [B.Valid] (F : GField) (w : FinPlace F) :
    let v := B.place F.toLField (.finite w)
    v.SectorOf (B.prime w.p) ∧ SectorLaw (B.prime w.p) v
  duration {B : Base} [B.Valid] {F : GField} (A : B.R.Bundle) (w : FinPlace F)
    {U V : A.Cut} (hu : A.Rational U) (hv : A.Rational V) {a b : ℝ} (h : a ≤ b) :
    charge A w a b U V = charge A w 0 (b - a) U V

variable [HaveGroupingKit] [HaveCanSpec] [B.Valid]

private theorem reading (A : B.R.Bundle) (w : FinPlace F) {U V : A.Cut}
    (hu : A.Rational U) (hv : A.Rational V) (a b : ℝ) :
    let v := B.place F.toLField (.finite w)
    charge A w a b U V = gap (v.canSpec.sp a b A U) (v.canSpec.sp a b A V) := by
  intro v
  let p := B.prime w.p
  have h : v.SectorOf p := B.subsector_prime rfl
  have hp := h.canSpec
  rw [← hp a b A U, ← hp a b A V, p.canSpec.sp_of_sat a b hu, p.canSpec.sp_of_sat a b hv]
  unfold gap
  rw [← h.partOut_push_inf]
  symm
  exact congrArg₂ (· - ·) (B.R.deg_iso (h.iso_partOut _).some)
    (B.R.deg_iso (h.iso_partOut _).some)

namespace Family

variable {f : Family B F} {γ : Additive (PicZero F)} {C : ℝ}

private lemma read_loss (h : f.Valid γ C) (z : Z F) {l : ℝ} (hl : l ∈ Set.Icc 0 1)
    (w : FinPlace F) (a : ℕ) :
    loss f z l w a = f.fullGap z l w a := by
  have d (z z') (t) : charge f.register w 0 t (f.cut z l) (f.base z') =
      f.fullDir w t (f.cut z l) (f.base z') :=
    reading _ _ (h.rational z hl) (h.rational z' (Set.left_mem_Icc.mpr zero_le_one)) 0 t
  simp only [loss, d, fullGap]

private lemma Valid.sensor (h : f.Valid γ C) (hC : 1 ≤ C) :
    Sensor f γ C where
  rank := h.rank
  neutral := h.neutral
  cut z _ hl := ⟨h.rational z hl, h.le z hl, h.near z hl, h.degree_bound z hl⟩
  cont := h.cont
  sep := h.sep
  power z _ _ hl hj a := by
    simp_rw [read_loss h z ⟨hl.1.le, hl.2⟩]
    exact h.split_power hC z hl hj a

end Family

theorem Picard.headline (p : Picard) : Headline where
  sensor F γ hn := by
    obtain ⟨C, hc, h⟩ := p F γ hn
    refine ⟨C, hc, fun B hb => ?_⟩
    obtain ⟨f, hf⟩ := h B hb
    exact ⟨f, hf.sensor hc⟩
  sector B _ F w :=
    ⟨B.subsector_prime rfl, (B.subsector_prime rfl).api⟩
  duration A w _ _ hu hv _ _ h := by
    rw [reading _ _ hu hv, reading _ _ hu hv]
    exact spec_translate _ _ _ hu hv h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors

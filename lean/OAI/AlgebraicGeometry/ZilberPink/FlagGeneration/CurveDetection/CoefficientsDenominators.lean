module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.RegularEvaluation
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.RationalSections
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreSystem
public import OAI.AlgebraicGeometry.ZilberPink.Transport.BoundaryPair

/-!
# Tests for denominator clearing
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Transport Coefficients

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {Y : BoundaryPair E ι}

omit [FiniteDimensional ℚ E] [Finite ι]

abbrev J (ι : Type) := Option (Option ι)

def xi (i : ι) : J ι := some (some i)

def ti : Bool → J ι
  | false => some none
  | true => none

def foot (x : J ι → ℂ) := splice (x ∘ xi) 0

def aux (i : Bool) (x : J ι → ℂ) (z : ℂ) :=
  2 + x (ti i) * z / (1 + z)^2

lemma aux_zero (i : Bool) (x : J ι → ℂ) : aux i x 0 = 2 := by simp [aux]

lemma aux_two (E : IntermediateField ℚ ℂ) : (fun _ => (2 : ℂ)) ∈ (LegendreFamily.line E).good :=
  (LegendreFamily.good_iff ..).mpr (by norm_num)

structure Pole (Y : BoundaryPair E ι) where
  w : Option ι → ℚ
  good : (fun i => (w i : ℂ)) ∈ Y.open.good

lemma pole_exists (Y : BoundaryPair E ι) : Nonempty (Pole Y) :=
  (exists_rat Y.open).elim fun _ h => ⟨⟨_,h⟩⟩

namespace Pole

variable (W : Pole Y)

def b : ℚ := W.w none

lemma nz : (W.b : ℂ) ≠ 0 := ((Y.good_open _).mp W.good).2

lemma ne : W.b ≠ 0 := by exact_mod_cast W.nz

def here (x : J ι → ℂ) (z : ℂ) (i : Option ι) : ℂ :=
  (foot x i + (W.w i : ℂ)*z)/(1+z)

lemma zero (x) : W.here x 0 = foot x := by funext i; simp [here]

lemma q (x z) : W.here x z none = W.b * z / (1 + z) := by rw [here, show foot x none = 0 from rfl, zero_add]; rfl

structure Safe (x : J ι → ℂ) (z : ℂ) : Prop where
  denom : 1 + z ≠ 0
  here : W.here x z ∈ Y.good
  aux (i) : (fun _ => aux i x z) ∈ (LegendreFamily.line E).good

lemma Safe.ok {W : Pole Y} {x z} (s : W.Safe x z) (hz : z ≠ 0) :
    W.here x z ∈ Y.open.good :=
  (Y.good_open _).mpr ⟨s.here, by rw [W.q]; exact div_ne_zero (mul_ne_zero W.nz hz) s.denom⟩

lemma safe_zero {x} (hx : x ∘ xi ∈ Y.face.good) : W.Safe x 0 where
  denom := by norm_num
  here := by rw [zero]; exact (Y.good_face _).mp hx
  aux i := by simp only [aux_zero]; exact aux_two _

variable {S : Hall} {v : S.Pt → J ι → ℂ} {z : S.Pt → ℂ}
  (hv : ∀ i, Has S (fun s => v s i))
  (hz : Has S z) (d : ∀ s, 1 + z s ≠ 0)

include hv hz d

lemma rep_here (i) : Has S (fun s => W.here (v s) (z s) i) := by
  have h : Has S (fun s => foot (v s) i) := by
    cases i
    · exact Has.zero
    · exact hv _
  exact (h.add ((Has.rat _).mul hz)).div (Has.one.add hz) d

lemma rep_aux (i) : Has S (fun s => aux i (v s) (z s)) :=
  (Has.ofNat 2).add (((hv _).mul hz).div
    ((Has.one.add hz).pow _) fun s => pow_ne_zero _ (d s))

lemma test (le : E ≤ S.E) :
    ∃ p : S.A, ∀ s, W.Safe (v s) (z s) ↔ s p ≠ 0 := by
  obtain ⟨y,ey⟩ := Has.eval Y.toPlain le (v := fun s => W.here (v s) (z s)) (W.rep_here hv hz d)
  choose a ea using fun i => Has.eval (LegendreFamily.line E) le
    (v := fun s _ => aux i (v s) (z s)) (fun _ => rep_aux hv hz d i)
  refine ⟨y * (a false * a true),fun s => ?_⟩
  rw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff,ey,ea,ea]
  exact ⟨fun h => ⟨h.here,h.aux false,h.aux true⟩,fun h =>
    ⟨d s,h.1,fun i => by cases i; exact h.2.1; exact h.2.2⟩⟩

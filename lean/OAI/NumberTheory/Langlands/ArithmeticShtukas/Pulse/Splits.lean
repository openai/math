module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Defs
public import OAI.NumberTheory.Langlands.LatticeModifications.MatrixLocal
public import OAI.NumberTheory.Langlands.AbovePrime
public import OAI.NumberTheory.Langlands.PlacesLocal
public import OAI.NumberTheory.Langlands.PrimeFact

/-!
# Local splitting of lines
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Matrix.GeneralLinearGroup

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [Field E] [NumberField E]

/-- The unit given by a prime in a field. -/
def pUnit (p : Nat.Primes) (K : Type*) [Field K] [CharZero K] : Kˣ :=
  Units.mk0 p.val (Nat.cast_ne_zero.mpr p.property.ne_zero)

namespace Lines

variable (L : Lines ι E) {p : Nat.Primes} (v : AbovePrime E p)

def loc : GL ι v.1.Comp := map (algebraMap _ _) L.coeff

def chart (g : GL ι ℚ_[p.val]) : GL ι v.1.Comp :=
  L.loc v * map (algebraMap _ _) g

def Splits (g : GL ι ℚ_[p.val]) : Prop :=
  ∃ a, Same (L.chart v g) (gdiag a)

/-- Lattice of b fits in lattice of g shrunk coordinatewise by powers k. -/
def Within (g b : GL ι ℚ_[p.val]) (k : ι → ℤ) : Prop :=
  Whole ((gdiag (fun i => pUnit p _ ^ k i) * L.chart v g)⁻¹ * L.chart v b)

/-- Lattice of b equals lattice of g shrunk coordinatewise by powers k. -/
def Matches (g b : GL ι ℚ_[p.val]) (k : ι → ℤ) : Prop :=
  Same (gdiag (fun i => pUnit p _ ^ k i) * L.chart v g) (L.chart v b)

variable {g b : GL ι ℚ_[p.val]}

lemma same_chart : Same (L.chart v g) (L.chart v b) ↔ Same g b := by
  rw [chart, chart, same_mul_left, same_map _ (norm_algebraMap' _)]

lemma within_zero : L.Within v g b 0 ↔ Whole (g⁻¹ * b) := by
  have h : (fun i => pUnit p v.1.Comp ^ (0 : ι → ℤ) i) = 1 :=
    funext (fun _ => zpow_zero _)
  rw [Within, h, map_one, one_mul, chart, chart, mul_inv_rev, mul_assoc, inv_mul_cancel_left,
    ← map_inv, ← map_mul, whole_map _ (norm_algebraMap' _)]

lemma matches_zero : L.Matches v g b 0 ↔ Same g b := by
  have h : (fun i => pUnit p v.1.Comp ^ (0 : ι → ℤ) i) = 1 :=
    funext (fun _ => zpow_zero _)
  rw [Matches, h, map_one, one_mul, same_chart]

variable {L v}

lemma Splits.congr (h : L.Splits v g) (e : Same g b) : L.Splits v b := by
  obtain ⟨a, t⟩ := h
  exact ⟨a, ((L.same_chart v).mpr e.symm).trans t⟩

variable {k : ι → ℤ}

lemma Matches.within (h : L.Matches v g b k) : L.Within v g b k := h.1

lemma Matches.splits (h : L.Matches v g b k) (s : L.Splits v g) : L.Splits v b := by
  obtain ⟨a, t⟩ := s
  refine ⟨(fun i => pUnit p _ ^ k i) * a, ?_⟩
  rw [map_mul]
  exact (Same.symm h).trans (t.mul_left _)

/-- Less shrink need not preserve integrality off the diagonal,
so a splitting hypothesis is used here. -/
lemma Within.mono (h : L.Within v g b k) (s : L.Splits v g)
    {l : ι → ℤ} (le : l ≤ k) : L.Within v g b l := by
  obtain ⟨a, t⟩ := s
  let d : (ι → ℤ) → ι → v.1.Compˣ := fun j i => pUnit p _ ^ j i
  have t' (j : ι → ℤ) : Same (gdiag (d j) * L.chart v g) (gdiag (d j * a)) := by
    rw [map_mul]
    exact t.mul_left _
  have step : Whole ((gdiag (d l * a))⁻¹ * gdiag (d k * a)) := by
    rw [←map_inv, ←map_mul, whole_gdiag]
    intro i
    simp only [Pi.mul_apply, Pi.inv_apply, mul_inv_rev]
    rw [mul_comm (a i)⁻¹, mul_comm (d k i), mul_assoc, inv_mul_cancel_left]
    dsimp only [d]
    rw [mul_comm, ← zpow_sub, Units.val_zpow_eq_zpow_val, norm_zpow]
    have pos := norm_pos_iff.mpr (pUnit p v.1.Comp).ne_zero
    exact zpow_le_one₀ pos (IsUltrametricDist.norm_natCast_le_one _ _)
      (sub_nonneg.mpr (le i))
  unfold Within at h ⊢
  have : Whole ((gdiag (d k) * L.chart v g)⁻¹ * L.chart v b) := h
  change Whole ((gdiag (d l) * L.chart v g)⁻¹ * L.chart v b)
  simpa [mul_assoc] using ((((t' l).left.mul step).mul (t' k).right).mul this)

end Lines

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

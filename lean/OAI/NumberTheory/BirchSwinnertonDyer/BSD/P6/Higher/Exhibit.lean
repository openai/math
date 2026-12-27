module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.See
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Wt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Complex.IsIntegral

/-!
# A field suited for independence via period orbits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped Topology


open Weight (wt Fr)

/-- We seek frequencies near these weights. -/
def target (m : ℕ) : ℝ := 1 - 2 * m

/-- Allowed frequencies for the coefficient field. -/
def ClearOf (b : ℕ) (t : ℝ) : Prop :=
  ∀ m : ℕ, b ≤ m → 1/4 < |t - target m|

variable {M : Type} [AddCommGroup M] [Module ℂ M]

/-- Pairwise weight differences on this endomorphism miss the target zones. -/
def Clear (b q : ℕ) (A : End ℂ M) : Prop :=
  ∀ z w, A.HasEigenvalue z → A.HasEigenvalue w → ClearOf b (wt q z - wt q w)

/-- A complex representation, locally (no continuity needed). -/
structure LocalRep (r : GalAbs ℚ → End ℂ M) : Prop where
  one : r 1 = 1
  mul : ∀ᶠ z : GalAbs ℚ × GalAbs ℚ in 𝓝 (1,1), r (z.1 * z.2) = r z.1 * r z.2

def SpectralGood (b : ℕ) (r : GalAbs ℚ → End ℂ M) : Prop :=
  ∀ᶠ fr in Fr.filter, Clear b fr.q (r fr.g)

/-- A period whose orbit germ can be represented without the target frequencies. -/
def Exhibit (b : ℕ) (z : ℂ) : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (_ : Module.Finite ℂ M)
    (r : GalAbs ℚ → End ℂ M) (e : M →ₗ[ℂ] ℂ) (v : M),
    LocalRep r ∧ SpectralGood b r ∧ See z (fun g => e (r g v))

/-- Our coefficient field. -/
def exhibitField (b : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {z | Exhibit b z}

variable {b : ℕ} {z : ℂ}

theorem exhibit [Module.Finite ℂ M] {r : GalAbs ℚ → End ℂ M}
    (hr : LocalRep r) (hs : SpectralGood b r) (e : M →ₗ[ℂ] ℂ) (v : M)
    (h : See z (fun g => e (r g v))) :
    Exhibit b z :=
  ⟨M,_,_,inferInstance,r,e,v,hr,hs,h⟩

theorem Exhibit.mem (h : Exhibit b z) : z ∈ exhibitField b :=
  IntermediateField.subset_adjoin _ _ h

variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem rhoC_localRep (X : Rzn V) : LocalRep X.rhoC :=
  ⟨X.rhoC_one,X.rhoC_mul⟩

theorem exhibit_period {X : Rzn V} (hx : X.Eligible) (hs : SpectralGood b X.rhoC)
    (h : X.Period z) : Exhibit b z := by
  have := X.finite
  obtain ⟨e,v,hv,rfl⟩ := h
  exact exhibit (rhoC_localRep X) hs (BC.row e) v (see hx e hv)

theorem clearOf_even (b : ℕ) (k : ℤ) : ClearOf b (2*k) := by
  intro m _
  rcases le_or_gt k (-(m : ℤ)) with h|h
  · have h' : (k : ℝ) ≤ -(m : ℝ) := by exact_mod_cast h
    unfold target
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · have h' : 1 - (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 - (m : ℤ) ≤ k by omega)
    unfold target
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

theorem clearOf_zero (b : ℕ) : ClearOf b 0 := by simpa using clearOf_even b 0

theorem clearOf_lower {t : ℝ} (h : target b + 1/4 < t) : ClearOf b t := by
  intro m hm
  apply lt_of_lt_of_le _ (le_abs_self _)
  unfold target at *
  linarith [show (b : ℝ) ≤ m by exact_mod_cast hm]

theorem clear_even {q : ℕ} {A : End ℂ M}
    (h : ∀ z, A.HasEigenvalue z → ∃ k : ℤ, wt q z = 2*k) :
    Clear b q A := by
  intro z w hz hw
  obtain ⟨k,hk⟩ := h z hz
  obtain ⟨j,hj⟩ := h w hw
  rw [hk,hj,←mul_sub,←Int.cast_sub]
  exact clearOf_even _ _

theorem clear_interval {q : ℕ} {A : End ℂ M} (lo hi : ℝ)
    (gap : hi - lo < 2*b - 1 - 1/4)
    (h : ∀ z, A.HasEigenvalue z → lo ≤ wt q z ∧ wt q z ≤ hi) :
    Clear b q A := by
  intro z w hz hw
  apply clearOf_lower
  unfold target
  linarith [(h z hz).1,(h w hw).2]

theorem clear_smul (b q : ℕ) (a : ℂ) :
    Clear b q (a • (1 : End ℂ M)) := by
  have eq (z) (hz : (a • (1 : End ℂ M)).HasEigenvalue z) : a = z := by
    obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
    exact smul_left_injective ℂ hx.2 hx.apply_eq_smul
  intro z w hz hw
  rw [←eq z hz,←eq w hw,sub_self]
  exact clearOf_zero b

theorem spectralGood_tate (b : ℕ) (m : ℤ) :
    SpectralGood b (tate m).rhoC :=
  Eventually.of_forall fun _ => by rw [rhoC_tate]; apply clear_smul

theorem exhibit_tate (b : ℕ) (m : ℤ) {z} (h : tpi^m * z ∈ alg) :
    Exhibit b z := by
  obtain ⟨v,rfl⟩ := (aug ℂ).surjective z
  apply exhibit_period (tate_eligible m) (spectralGood_tate b m)
  exact ⟨LinearMap.id,v,(tate_D m).mpr h,by simp [BC.row]⟩

theorem alg_le_exhibitField (b : ℕ) : alg ≤ exhibitField b :=
  fun _ h => (exhibit_tate b 0 (by simpa)).mem

theorem tpi_mem_exhibitField (b : ℕ) : tpi ∈ exhibitField b :=
  (exhibit_tate b (-1) (by simp [tpi_ne_zero])).mem

theorem I_mem_alg : Complex.I ∈ alg :=
  mem_alg.mpr (_root_.Complex.isIntegral_I ℚ).isAlgebraic

theorem pi_mem_exhibitField (b : ℕ) : (Real.pi : ℂ) ∈ exhibitField b := by
  have e : (Real.pi : ℂ) = tpi / (2 * Complex.I) := by
    rw [eq_div_iff (by simp)]
    unfold tpi; ring
  rw [e]
  exact (exhibitField b).div_mem (tpi_mem_exhibitField b)
    ((exhibitField b).mul_mem (ofNat_mem ..) (alg_le_exhibitField b I_mem_alg))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher

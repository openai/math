module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.FormsSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rational

/-!
# Real and imaginary parts

Small API for forms and blades. Normalize by
Re(a)=(a+bar a)/2, Im(a)=(a-bar a)/(2i).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology

open Matrix
open scoped ContDiff ComplexConjugate


open Plate
open Complex (I)

section Local
variable {E : Type} [AddCommGroup E] [Module ℝ E]


def nacre : Blade E →ₗ[ℝ] Blade E :=
  (2⁻¹ : ℂ) • (LinearMap.id + Blade.bar.toLinearMap)

def azure : Blade E →ₗ[ℝ] Blade E :=
  (2*I)⁻¹ • (LinearMap.id - Blade.bar.toLinearMap)

lemma nacre_def (a : Blade E) : nacre a = (2⁻¹ : ℂ) • (a + Blade.bar a) := rfl

lemma azure_def (a : Blade E) : azure a = (2*I)⁻¹ • (a - Blade.bar a) := rfl

lemma bar_nacre (a : Blade E) : Blade.bar (nacre a) = nacre a := by
  simp [nacre_def, Blade.bar_smul, Blade.bar_bar, map_ofNat, add_comm]

lemma bar_azure (a : Blade E) : Blade.bar (azure a) = azure a := by
  simp [azure_def, Blade.bar_smul, Blade.bar_bar, map_ofNat]
  module

lemma nacre_add_azure (a : Blade E) : nacre a + I • azure a = a := by
  rw [nacre_def, azure_def, smul_smul, mul_inv, mul_left_comm I,
    mul_inv_cancel₀ Complex.I_ne_zero, mul_one]
  module

lemma eval_nacre (vs : List E) (a : Blade E) :
    Blade.eval vs (nacre a) = (Blade.eval vs a).re := by
  rw [nacre_def, map_smul, map_add, Blade.eval_bar, Complex.re_eq_add_conj]
  simp [div_eq_mul_inv, mul_comm]

lemma eval_azure (vs : List E) (a : Blade E) :
    Blade.eval vs (azure a) = (Blade.eval vs a).im := by
  rw [azure_def, map_smul, map_sub, Blade.eval_bar, Complex.im_eq_sub_conj]
  simp [div_eq_mul_inv, mul_comm]

lemma nacre_smul {z : ℂ} (hz : conj z = z) (a : Blade E) :
    nacre (z • a) = z • nacre a := by
  rw [nacre_def, nacre_def, Blade.bar_smul, hz, ← smul_add, smul_comm]

lemma nacre_mul {a : Blade E} (ha : Blade.bar a = a) (b) :
    nacre (a*b) = a * nacre b := by rw [nacre_def, nacre_def, map_mul, ha, mul_smul_comm, mul_add]

lemma nacre_mul' {b : Blade E} (hb : Blade.bar b = b) (a) :
    nacre (a*b) = nacre a * b := by rw [nacre_def, nacre_def, map_mul, hb, smul_mul_assoc, add_mul]

lemma azure_mul {a : Blade E} (ha : Blade.bar a = a) (b) :
    azure (a*b) = a * azure b := by rw [azure_def, azure_def, map_mul, ha, mul_smul_comm, mul_sub]

end Local

section Global

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (M : Stage X) (N : Stage Y)

def rePart : M.Form →ₗ[ℝ] M.Form :=
  (2⁻¹ : ℂ) • (LinearMap.id + M.bar.toLinearMap)

def imPart : M.Form →ₗ[ℝ] M.Form :=
  (2*I)⁻¹ • (LinearMap.id - M.bar.toLinearMap)

lemma rePart_def (a : M.Form) : rePart M a = (2⁻¹ : ℂ) • (a + M.bar a) := rfl

lemma imPart_def (a : M.Form) : imPart M a = (2*I)⁻¹ • (a - M.bar a) := rfl

lemma rePart_apply (a : M.Form) (x) : rePart M a x = nacre (a x) := rfl

lemma imPart_apply (a : M.Form) (x) : imPart M a x = azure (a x) := rfl

lemma rePart_add_imPart (a : M.Form) : rePart M a + I • imPart M a = a :=
  funext fun _ => nacre_add_azure _

lemma d_rePart (a : M.Form) : M.d (rePart M a) = rePart M (M.d a) := by
  simp [rePart_def, Stage.d_bar]

lemma d_imPart (a : M.Form) : M.d (imPart M a) = imPart M (M.d a) := by
  simp [imPart_def, Stage.d_bar]

lemma pull_rePart (f : X → Y) (a) : M.pull N f (rePart N a) = rePart M (M.pull N f a) := by
  simp [rePart_def, Stage.pull_bar]

lemma pull_imPart (f : X → Y) (a) : M.pull N f (imPart N a) = imPart M (M.pull N f a) := by
  simp [imPart_def, Stage.pull_bar]

variable {M} {x : X} {a : M.Form} {n : ℤ}

lemma good_rePart (h : M.Good a x) : M.Good (rePart M a) x :=
  (h.add h.bar).smul _

lemma good_imPart (h : M.Good a x) : M.Good (imPart M a) x :=
  (h.sub h.bar).smul _

lemma deg_rePart (h : M.Deg n a) : M.Deg n (rePart M a) :=
  (h.add h.bar).smul _

lemma deg_imPart (h : M.Deg n a) : M.Deg n (imPart M a) :=
  (h.sub h.bar).smul _

end Global

section Deriv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A derivative rule useful for primitives. -/
lemma d_azure {g : E → Blade E} {x : E} (h : (Room E).Good g x) (u : Cov E) (a : Blade E)
    (hd : ∀ v, fderiv ℝ g x v = azure ((u v) • a)) :
    (Room E).d g x = azure (Blade.of u * a) := by
  let b := Module.finBasis ℝ E
  rw [h.d_room b]
  conv_rhs => rw [← Blade.realDual_sum b u, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd, map_smul Blade.of, smul_mul_assoc, ← mul_smul_comm]
  exact (azure_mul (by simp) _).symm

end Deriv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

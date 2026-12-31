module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolDefs

/-!
# Local symbols and asymmetric quantization

Besides `leftOp`, we use `leftAsym` allowing different input/output
cutoffs. Conversely, one can extract a toral symbol by probing
(`Patch.pullSym`); `meshNear` pastes this data across the cylinder
and `extractSym` extracts the corresponding symbol.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {E I J : Type}

/-- `Symbol` but prescribing estimates at all frequencies. -/
structure GlobalSymbol [HPeriod] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Budget) (A : Hy ℝ) (m : ℝ) (a : Hy (ESU → V 4 → E)) : Prop where
  per : Ev (∀ p, Per (fun q => a q p))
  jet (s : Hy Patch) (x p : Hy (V 4)) (hx : Ev (‖x‖ ≤ 1/4)) :
    SymbolAt b A m (fun z => a (s.pt z.1) z.2) x p

theorem GlobalSymbol.symbol [HPeriod] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (ESU → V 4 → E)}
    (h : GlobalSymbol b A m a) : Symbol b A m a where
  per := h.per.mono fun hp p _ => hp p
  jet s x p hx _ := h.jet s x p hx

variable [Period]

namespace Patch

variable (s : Patch) (d e : V 4 → ℝ)

theorem probe_apply (T : COp I J) (z : PS 4) (j : J) (i : I) :
    s.probe d T z j i = conj (plusExp z.2 z.1) * s.half z.1 *
      toFn (T (s.plane d z.2 (unit i))) (s.pt z.1) j := by rw [probe]; rfl

theorem probe_add (T U : COp I J) :
    s.probe d (T + U) = s.probe d T + s.probe d U := by
  funext z
  refine Matrix.ext fun j i => ?_
  rw [probe_apply, MatOp.add_ap, map_add]
  simp only [Pi.add_apply, Matrix.add_apply, probe_apply, mul_add]

theorem probe_smul (c : ℂ) (T : COp I J) : s.probe d (c • T) = c • s.probe d T := by
  funext z
  refine Matrix.ext fun j i => ?_
  rw [probe_apply, MatOp.smul_ap, map_smul]
  simp only [Pi.smul_apply, Matrix.smul_apply, probe_apply, mul_smul_comm]

/-- `Patch.probe` as a linear map. -/
def probeLin : COp I J →ₗ[ℂ] MSym 4 I J where
  toFun := s.probe d
  map_add' := s.probe_add d
  map_smul' := s.probe_smul d

theorem probe_zero : s.probe d (0 : COp I J) = 0 := map_zero (s.probeLin d)

theorem probe_neg (T : COp I J) : s.probe d (-T) = - s.probe d T :=
  map_neg (s.probeLin d) T

theorem probe_sub (T U : COp I J) :
    s.probe d (T - U) = s.probe d T - s.probe d U :=
  map_sub (s.probeLin d) T U

theorem probe_sum {α : Type*} (t : Finset α) (T : α → COp I J) :
    s.probe d (∑ i ∈ t, T i) = ∑ i ∈ t, s.probe d (T i) :=
  map_sum (s.probeLin d) T t

/-- Left symbol on the torus for `pull d ⊚ T ⊚ (pull e)†`. -/
def pullSym : COp I J →ₗ[ℂ] MSym 4 I J where
  toFun T z := d (intoCube z.1) • s.probe e T (intoCube z.1, z.2)
  map_add' T U := funext fun z => by rw [probe_add, Pi.add_apply, smul_add]; rfl
  map_smul' c T := funext fun z => by rw [probe_smul, Pi.smul_apply, smul_comm]; rfl

theorem pullSym_apply (T : COp I J) (z : PS 4) :
    s.pullSym d e T z = d (intoCube z.1) • s.probe e T (intoCube z.1, z.2) := rfl

open Classical in
/-- Torus symbol pushed to the cylinder, in frame coordinates. -/
def fromTor : MSym 4 I J →ₗ[ℂ] FSym I J where
  toFun a q p :=
    let y := s.focus q
    if s.valid q then d y • a (y, s.cot y *ᵥ p) else 0
  map_add' a c := funext fun q => funext fun p => by
    simp only [Pi.add_apply, ite_add_ite, smul_add, add_zero]
  map_smul' c a := funext fun q => funext fun p => by
    simp only [Pi.smul_apply, smul_ite, smul_zero, RingHom.id_apply]
    rw [smul_comm]

open Classical in
theorem fromTor_apply (a : MSym 4 I J) (q : ESU) (p : V 4) :
    s.fromTor d a q p = if s.valid q then
      d (s.focus q) • a (s.focus q, s.cot (s.focus q) *ᵥ p) else 0 := rfl

end Patch

/-- Mesh quantization with separate output and input bumps, without cutting
low frequencies. -/
def leftAsym (d e : Pane × Bool → V 4 → ℝ) : FSym I J →ₗ[ℂ] COp I J :=
  ∑ i, (meshChart i).implant (d i) (e i) ∘ₗ torLeft ∘ₗ (meshChart i).toTor meshCap

theorem leftRaw_eq :
    (leftRaw : FSym I J →ₗ[ℂ] COp I J) = leftAsym (fun _ => mesh) (fun _ => mesh) := by
  rw [leftRaw, leftAsym]

theorem leftOp_eq (a : FSym I J) : leftOp a = leftRaw (cutLow a) := by
  rw [leftOp]; rfl

theorem leftOp_congr {a c : FSym I J}
    (h : ∀ q p, 1 < ‖p‖ → a q p = c q p) :
    leftOp a = leftOp c := by
  rw [leftOp_eq, leftOp_eq]
  congr 1
  funext q p
  rw [cutLow, cutLow]
  rcases lt_or_ge 1 ‖p‖ with hp|hp
  · rw [h q p hp]
  · have hs : p ⬝ᵥ p ≤ ∑ _i : Fin 4, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : |p i| ≤ 1 := (norm_le_pi_norm p i).trans hp
      simpa only [one_mul, abs_mul_abs_self] using mul_self_le_mul_self (abs_nonneg _) hi
    norm_num at hs
    rw [freqCap, Real.smoothTransition.zero_of_nonpos (by linarith only [hs]), zero_smul, zero_smul]

/-- A mesh-localized piece obtained by pulling back with the two bumps
on both ends, taking the local symbol, and re-quantizing with the same bumps.
Here `mesh` is the output bump in the mesh and `meshCap` an input enlargement.
Thus summed over the mesh this coincides with T near the diagonal. -/
def meshNear : COp I J →ₗ[ℂ] COp I J :=
  ∑ i, (meshChart i).implant mesh meshCap ∘ₗ torLeft ∘ₗ
    (meshChart i).pullSym mesh meshCap

/-- Symbol extraction corresponding to `meshNear`. -/
def extractSym : COp I J →ₗ[ℂ] FSym I J :=
  ∑ i, (meshChart i).fromTor (mesh * meshCap) ∘ₗ (meshChart i).pullSym mesh meshCap

attribute [irreducible] leftAsym meshNear extractSym Patch.fromTor Patch.pullSym

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

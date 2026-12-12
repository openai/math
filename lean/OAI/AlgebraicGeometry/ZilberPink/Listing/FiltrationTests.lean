module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.Stabilizer
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.FixesTensor
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean

/-!
# Tensor weight and Hodge flag tests
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open Set Classical

open Period Groups PeriodBounds Matrix
open Filter _root_.Topology

variable {i : FI} (X : AffineSystem i)

variable (e : TensorExpr)

def weightStep : Submodule ℂ (Tone X e) := FlagInterpolation.std (-wt e X.weight) 0

def hodgeStep (g : GroupGL X) : Submodule ℂ (Tone X e) :=
  FlagInterpolation.push (e.eval g).val (FlagInterpolation.std (wt e X.grade)) 0

variable (s : X.H.Mark)

lemma weight_true (h : X.Good) :
    weightStep X e = ((pan X.V e).fiber s).W 0 := by
  rw [pan_fiber, eval_W_std (h.W s), neg_zero]; rfl

lemma hodge_true (h : X.Good) {g} (k : flag X g = flag X (X.V.P s)) :
    hodgeStep X e g = ((pan X.V e).fiber s).F 0 := by
  rw [pan_fiber, eval_F_push ((h.F s).trans k.symm)]; rfl

lemma hodge_congr (h : X.Good) {g} (k : flag X g = flag X (X.V.P s)) :
    hodgeStep X e g = hodgeStep X e (X.V.P s) :=
  (hodge_true X e s h k).trans (hodge_true X e s h rfl).symm

lemma mem_hodge {g y} : y ∈ hodgeStep X e g ↔
    (e.eval g)⁻¹.val *ᵥ y ∈ FlagInterpolation.std (wt e X.grade) 0 := by
  rw [← mem_glSub, glSub_eq_map]; rfl

lemma ct_eval : Continuous (fun g : GroupGL X => e.eval g) :=
  e.regular_eval.continuous_euclidean

lemma closed_hodge (y : Tone X e) : IsClosed {g | y ∈ hodgeStep X e g} := by
  have := ct_eval X e
  simp only [mem_hodge]
  exact (FlagInterpolation.std _ _).closed_of_finiteDimensional.preimage
    (show Continuous (fun g : GroupGL X => (e.eval g)⁻¹.val *ᵥ y) by fun_prop)

lemma open_near_hodge (z : Tone X e) (r : ℝ) :
    IsOpen {g | ∃ y ∈ hodgeStep X e g, dist z y < r} := by
  have := ct_eval X e
  rw [isOpen_iff_forall_mem_open]
  rintro g ⟨y,⟨a,ha,rfl⟩,d⟩
  exact ⟨{g | dist z ((e.eval g).val *ᵥ a) < r},
    fun g h => ⟨_,⟨a,ha,rfl⟩,h⟩,isOpen_lt (by fun_prop) continuous_const,d⟩

variable [ERep X.n] [Easy X.n]

lemma can_weight : Can (esa (fun y => y ∈ weightStep X e)) := by
  have : Eff e := tensor_hardwire _
  have : Eff (-wt e X.weight) := Can.of_enumerate (by eff) _
  simp only [weightStep, FlagInterpolation.mem_std]
  esa_eff

lemma can_hodge : Can (esa (fun p : Tone X e × GroupGL X =>
    p.1 ∈ hodgeStep X e p.2)) := by
  have : Eff e := tensor_hardwire _
  have : Eff (wt e X.grade) := Can.of_enumerate (by eff) _
  simp only [mem_hodge, FlagInterpolation.mem_std]
  esa_eff

end OAI.AlgebraicGeometry.ZilberPink.Listing

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSymm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Tube
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Linear differential operators for the geometric optics argument

Our adaptation of An2–An3 uses a WKB ansatz made to solve both the linearized reduced
wave equation and the linearized gauge equation to high accuracy. This file gives the
abstract operator hypotheses needed by the construction (in particular a Bianchi identity
for the residuals), and proves Leibniz rules describing the action on amplitudes times an
arbitrary function of the phase.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Filter Set Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise

sb_fix_matrix

open PDE

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Lin

def box (g : V 4 → Mat 4 4) (u : V 4 → E) (x : V 4) : E :=
  wavePrincipal (g x) u x

/-- A linear differential operator of order at most one. -/
structure First (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  coeff : V 4 → (E × (Fin 4 → E)) →L[ℝ] F

namespace First

def act (A : First E F) (u : V 4 → E) (x : V 4) : F :=
  A.coeff x (u x, grad u x)

def symbol (A : First E F) (x : V 4) (ξ : V 4) : E →L[ℝ] F :=
  (A.coeff x).comp
    ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.pi fun i => ξ i • ContinuousLinearMap.id ℝ E))

def phase (A : First E F) (φ : V 4 → ℝ) (u : V 4 → E) (x : V 4) : F :=
  A.symbol x (grad φ x) (u x)

/-- Act by box plus an order ≤1 term. Here g is the principal matrix, usually the inverse
metric. -/
def wave (A : First E E) (g : V 4 → Mat 4 4) (u : V 4 → E) (x : V 4) : E :=
  box g u x + A.act u x

def lower (A : First E E) (g : V 4 → Mat 4 4) (φ : V 4 → ℝ) (x : V 4) : E →L[ℝ] E :=
  box g φ x • ContinuousLinearMap.id ℝ E + A.symbol x (grad φ x)

/-- Geometric optics transport operator associated to `wave` and an eikonal. -/
def transport (A : First E E) (g : V 4 → Mat 4 4) (φ : V 4 → ℝ)
    (u : V 4 → E) (x : V 4) : E :=
  (2 : ℝ) • fderiv ℝ u x (g x *ᵥ grad φ x) + A.lower g φ x (u x)

def Smooth (A : First E F) (I : Set ℝ) : Prop := S I univ A.coeff

end First

structure Pack where
  L : First (Mat 4 4) (Mat 4 4)
  G : First (Mat 4 4) (V 4)
  Q : First (V 4) (V 4)
  B : First (Mat 4 4) (V 4)

/-- Linearized reduced Einstein operator package, over a slab `I` with metric `g`.
`K` is the region of the slab where the reduced and gauge equations hold on the
background. Compatibility identities are tested on smooth perturbations supported there.
For convenience operators are extended to arbitrary matrix inputs, commuting with projection
`symmMat`. -/
structure Pack.Good (P : Pack) (I : Set ℝ) (K : Set (V 4)) (g : V 4 → Mat 4 4) : Prop where
  L_S : P.L.Smooth I
  G_S : P.G.Smooth I
  Q_S : P.Q.Smooth I
  B_S : P.B.Smooth I
  bianchi {u} (hu : S I K u) {x} (hx : x ∈ slab I) :
    P.Q.wave g⁻¹ (P.G.act u) x = P.B.act (fun y => symmMat (P.L.wave g⁻¹ u y)) x
  symbol {x} (hx : x ∈ slab I) (ξ) (h) :
    P.G.symbol x ξ h =
      symmMat h *ᵥ ((g x)⁻¹ *ᵥ ξ) - (((g x)⁻¹ * symmMat h).trace / 2) • ξ
  wave_symm {u} (hu : S I K u) {x} (hx : x ∈ slab I) :
    P.L.wave g⁻¹ (fun y => symmMat (u y)) x = symmMat (P.L.wave g⁻¹ u x)
  act_symm {u} (hu : S I K u) {x} (hx : x ∈ slab I) :
    P.G.act (fun y => symmMat (u y)) x = P.G.act u x

namespace First

variable (g : V 4 → Mat 4 4) {u v : V 4 → E} {x : V 4}

lemma act_congr (A : First E F) (h : u =ᶠ[𝓝 x] v) :
    A.act u x = A.act v x := by
  unfold act
  rw [h.eq_of_nhds, grad_congr h]

lemma wave_congr (A : First E E) (h : u =ᶠ[𝓝 x] v) :
    A.wave g u x = A.wave g v x :=
  congrArg₂ (· + ·) (wavePrincipal_congr _ h) (A.act_congr h)

lemma act_zero (A : First E F) (x : V 4) : A.act (fun _ => 0) x = 0 := by
  rw [act, grad_const]
  exact map_zero (A.coeff x)

lemma wave_zero (A : First E E) (x : V 4) : A.wave g (fun _ => 0) x = 0 := by
  rw [wave, box, wavePrincipal_const, act_zero, add_zero]

private lemma d (hu : ContDiffAt ℝ ∞ u x) : DifferentiableAt ℝ u x :=
  hu.differentiableAt (by simp)

private lemma c₂ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → E} {y} (hf : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ 2 f y :=
  hf.of_le (WithTop.coe_le_coe.mpr le_top)

lemma act_add (A : First E F) (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    A.act (fun y => u y + v y) x = A.act u x + A.act v x := by
  unfold act
  rw [grad_add (d hu) (d hv), ← map_add]
  rfl

lemma wave_add (A : First E E) (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    A.wave g (fun y => u y + v y) x = A.wave g u x + A.wave g v x := by
  unfold wave box
  rw [wavePrincipal_add _ (c₂ hu) (c₂ hv), act_add A hu hv, add_add_add_comm]

lemma symbol_apply (A : First E F) (x : V 4) (ξ : V 4) (e : E) :
    A.symbol x ξ e = A.coeff x (0, fun i => ξ i • e) := rfl

variable {φ : V 4 → ℝ} {f : ℝ → ℝ}

lemma act_profile (A : First E F) (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiffAt ℝ ∞ φ x) (hu : ContDiffAt ℝ ∞ u x) :
    A.act (fun y => f (φ y) • u y) x =
      f (φ x) • A.act u x + deriv f (φ x) • A.phase φ u x := by
  have hfd := (hf.contDiffAt (x := φ x)).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (fun y => f (φ y)) x := hfd.comp _ (d hφ)
  unfold act phase
  rw [grad_smul hc (d hu), grad_comp_deriv hfd (d hφ), symbol_apply,
    ← map_smul, ← map_smul, ← map_add]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
  · funext i
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_assoc]

lemma transport_eq (A : First E E) (φ) (u) (x) :
    A.transport g φ u x = (2 : ℝ) • fderiv ℝ u x (g x *ᵥ grad φ x) +
      (wavePrincipal (g x) φ x • u x + A.phase φ u x) := rfl

lemma wave_profile (A : First E E) (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiffAt ℝ ∞ φ x) (hu : ContDiffAt ℝ ∞ u x)
    (hs : (g x).IsSymm) (h : u x = 0 ∨ grad φ x ⬝ᵥ (g x *ᵥ grad φ x) = 0) :
    A.wave g (fun y => f (φ y) • u y) x =
      f (φ x) • A.wave g u x + deriv f (φ x) • A.transport g φ u x := by
  have hf₀ := hf.contDiffAt (x := φ x)
  have hc : ContDiffAt ℝ ∞ (fun y => f (φ y)) x := hf₀.comp x hφ
  have key : wavePrincipal (g x) (fun y => f (φ y)) x • u x =
      deriv f (φ x) • wavePrincipal (g x) φ x • u x := by
    rcases h with h | h
    · rw [h, smul_zero, smul_zero, smul_zero]
    rw [wavePrincipal_comp_deriv _ (c₂ hf₀) (c₂ hφ), h, mul_zero, add_zero, mul_smul]
  unfold wave box
  rw [A.act_profile hf hφ hu, wavePrincipal_smul _ hs (c₂ hc) (c₂ hu), key,
    grad_comp_deriv (hf₀.differentiableAt (by simp)) (d hφ), mulVec_smul,
    map_smul, smul_comm (2 : ℝ), transport_eq]
  rw [add_assoc (f (φ x) • _), ← smul_add, add_add_add_comm,
    ← smul_add, ← smul_add, add_assoc]

end First

end Lin

open Lin

variable {I : Set ℝ} {K K' : Set (V 4)} {u : V 4 → E} {g : V 4 → Mat 4 4} {φ : V 4 → ℝ}

lemma S.clm_of_apply [FiniteDimensional ℝ E] {a : V 4 → E →L[ℝ] F}
    (h : ∀ e, S I Set.univ (fun x => a x e)) : S I Set.univ a := by
  refine mk_univ (contDiffOn_clm_apply.mpr fun e => (h e).cd) ?_
  intro t ht x n
  exact ContinuousLinearMap.ext fun e => (h e).per t ht x n

lemma S.box (hu : S I K u) (hg : S I K' g) (hI : IsOpen I) :
    S I K (box g u) := by
  unfold Lin.box wavePrincipal
  refine S.sum ?_
  intro i _
  refine S.sum ?_
  intro j _
  have h : S I Set.univ (fun x => g x i j) :=
    hg.comp (g := fun m => m i j) fun _ _ => (contDiff_apply_apply ℝ ℝ i j).contDiffAt
  exact h.smul ((hu.pd hI j).pd hI i)

namespace Lin.First.Smooth

lemma act {A : First E F} (hA : A.Smooth I) (hu : S I K u) (hI : IsOpen I) :
    S I K (A.act u) :=
  S.clm_apply hA (hu.prodMk (hu.grad hI))

lemma wave {A : First E E} (hA : A.Smooth I) (hu : S I K u)
    (hg : S I K' g) (hI : IsOpen I) :
    S I K (A.wave g u) :=
  (hu.box hg hI).add (hA.act hu hI)

lemma phase {A : First E F} (hA : A.Smooth I) (hu : S I K u)
    (hφ : S I K' φ) (hI : IsOpen I) :
    S I K (A.phase φ u) := by
  unfold First.phase
  simp only [symbol_apply]
  exact S.clm_apply hA (S.zero.prodMk (S.pi fun i => (hφ.pd hI i).smul hu))

lemma lower [FiniteDimensional ℝ E] {A : First E E} (hA : A.Smooth I)
    (hg : S I K g) (hφ : S I K' φ) (hI : IsOpen I) :
    S I univ (A.lower g φ) :=
  S.clm_of_apply fun e =>
    ((hφ.box hg hI).smul (S.const e)).add (hA.phase (S.const e) hφ hI)

end Lin.First.Smooth

namespace Tube

variable {q x : V 4} (T : Tube I K g q φ)
include T

lemma S_act {A : First E F} (hA : A.Smooth I) (hu : S I K u) :
    S I K (A.act u) :=
  hA.act hu T.open_I

lemma S_phase {A : First E F} (hA : A.Smooth I) (hu : S I K u) :
    S I K (A.phase φ u) :=
  hA.phase hu T.phi_S T.open_I

lemma S_wave {A : First E E} (hA : A.Smooth I) (hu : S I K u) :
    S I K (A.wave g⁻¹ u) :=
  hA.wave hu T.g_inv_S T.open_I

lemma S_lower [FiniteDimensional ℝ E] {A : First E E} (hA : A.Smooth I) :
    S I univ (A.lower g⁻¹ φ) :=
  hA.lower T.g_inv_S T.phi_S T.open_I

variable {f : ℝ → ℝ}

lemma act_profile (A : First E F) (hf : ContDiff ℝ ∞ f) (hu : S I K u) (hx : x ∈ slab I) :
    A.act (fun y => f (φ y) • u y) x =
      f (φ x) • A.act u x + deriv f (φ x) • A.phase φ u x :=
  A.act_profile hf (T.phi_S.contDiffAt T.open_I hx) (hu.contDiffAt T.open_I hx)

lemma wave_profile (A : First E E) (hf : ContDiff ℝ ∞ f) (hu : S I K u) (hx : x ∈ slab I) :
    A.wave g⁻¹ (fun y => f (φ y) • u y) x =
      f (φ x) • A.wave g⁻¹ u x + deriv f (φ x) • A.transport g⁻¹ φ u x := by
  refine A.wave_profile g⁻¹ hf (T.phi_S.contDiffAt T.open_I hx) (hu.contDiffAt T.open_I hx)
    (T.g_symm x hx).inv ?_
  by_cases hk : x ∈ K
  · exact .inr (T.null x hx hk)
  · exact .inl (hu.eq_zero hx hk)

end Tube

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future

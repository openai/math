module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary.Damping
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz

/-!
# Auxiliary torus solution: abstract nonlinear step

Used to construct the auxiliary expanding field (cf. Ai2.1).
Assume the linearization about the zero state admits strictly damping
currents, through some high finite order. Then we can solve with
uniformly small forcing from zero data in the past, with no restriction
on duration. Moreover we can track a nondecreasing majorant of the
forcing. The estimates are uniform for equilibria whose linearized
coefficients are close to a target profile.

An application can *taper* a desired forcing, setting it to zero before
some past time; we will pass to an ancient limit later. Our existence theorem
has smooth inputs; our continuous dependence statement allows
lower regularity.

See `WPAPI`, proved in `WPProof`. The equation `W.resid p u = r`
is

    q(p,u) ∂∂u = W.F ((p,u), ∂u) + r,

with prescribed parameters `p` and upper principal matrix `q = (W.g)⁻¹`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section

noncomputable section

open SmoothBranching.Extensions

open PDE _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff Matrix.Norms.Elementwise

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Principal matrix (contravariant). -/
def principal (W : Wave P E) (z : P × E) : Mat 4 4 := (W.g z)⁻¹

/-- Derivative of the RHS at the zero state. -/
def stateDrift (W : Wave P E) (z : P) : Jet1 E →L[ℝ] E :=
  fderiv ℝ (fun U => W.F ((z, U.1), U.2)) 0

def principalGrad (W : Wave P E) (z : P × E) (dp : Fin 4 → P) (du : Fin 4 → E)
    (i : Fin 4) : Mat 4 4 :=
  fderiv ℝ (principal W) z (dp i, du i)

/-- Coefficients of the equation linearized at zero. See `background_eq`. -/
def background (W : Wave P E) (z : P) (dz : Fin 4 → P) : Coeff E :=
  (principal W (z, 0), principalGrad W (z, 0) dz 0, stateDrift W z)

/-- Nonlinear solution from a stable target. -/
class WPAPI : Prop where
  solve {P E : Type}
      [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (W : Wave P E) {K : Set P} (hK : IsCompact K)
      (hK' : ∀ z ∈ K, (z, 0) ∈ W.dom ∧ W.F ((z, 0), 0) = 0)
      {M : ℕ} (hM : 30 ≤ M) {c : V 4 → Coeff E}
      (hc : ∀ m ≤ M, Stable c m) (B : ℝ) :
    ∃ ε > 0, ∃ C > 0, ∀ {p : V 4 → P} {r : V 4 → E} {d : ℝ → ℝ} {T : ℝ},
      ContDiff ℝ ∞ p → PerOn univ p → (∀ x, p x ∈ K) → (∀ x, jnorm M p x ≤ B) →
      (∀ x, dist (background W (p x) (grad p x)) (c x) ≤ ε) →
      ContDiff ℝ ∞ r → PerOn univ r → (∀ x, x 0 < T → r x = 0) →
      Monotone d → (∀ t, d t ≤ ε) → (∀ x, jnorm M r x ≤ d (x 0)) →
      ∃ u, ContDiff ℝ ∞ u ∧ PerOn univ u ∧ (∀ x, x 0 < T → u x = 0) ∧
        (∀ x, (p x, u x) ∈ W.dom) ∧ W.resid p u = r ∧
        ∀ x, jnorm (M - 2) u x ≤ C * d (x 0)

  /-- Local continuous dependence in the uniformly small class. Includes
  uniqueness under the same bounds, by taking a constant sequence.
  Here solutions need not be smooth or vanish in a past half-space;
  instead a high derivative bound is assumed on the sequence. -/
  continuity {P E : Type}
      [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (W : Wave P E) {K : Set P} (hK : IsCompact K)
      (hK' : ∀ z ∈ K, (z, 0) ∈ W.dom)
      {c : V 4 → Coeff E} (hc : Stable c 0) (B : ℝ) :
    ∃ ε > 0, ∀ {k : ℕ}, 2 ≤ k → ∀ {ι : Type} {l : Filter ι} [NeBot l]
      {p : ι → V 4 → P} {p₀ : V 4 → P} {u : ι → V 4 → E} {u₀ : V 4 → E},
      ContDiff ℝ 1 p₀ → PerOn univ p₀ → (∀ x, p₀ x ∈ K) → (∀ x, jnorm 1 p₀ x ≤ B) →
      (∀ x, dist (background W (p₀ x) (grad p₀ x)) (c x) ≤ ε) →
      ContDiff ℝ 2 u₀ → PerOn univ u₀ → (∀ x, jnorm 2 u₀ x ≤ ε) →
      (∀ᶠ i in l, ContDiff ℝ (k + 1 : ℕ) (u i) ∧ PerOn univ (u i) ∧
        ∀ x, jnorm (k + 1) (u i) x ≤ ε) →
      (∀ x, Tendsto (fun i => p i x) l (𝓝 (p₀ x))) →
      (∀ x, Tendsto (fun i => W.resid (p i) (u i) x) l (𝓝 (W.resid p₀ u₀ x))) →
      TendsCOn k l u u₀ univ

/-! ## Basic properties of the coefficients -/

variable (W : Wave P E)

lemma good_principal {z} (hz : z ∈ W.dom) : GoodWave (principal W z) :=
  ⟨(W.sliced z hz).toLorentz.inv, (W.sliced z hz).inv_neg⟩

lemma smooth_principal {z} (hz : z ∈ W.dom) :
    ContDiffAt ℝ ∞ (principal W) z :=
  (W.smooth_g.contDiffAt (W.open_dom.mem_nhds hz)).matrix_inv
    (W.sliced z hz).toLorentz.det_ne

lemma smooth_principalGrad {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {z : X → P × E} {dp : X → Fin 4 → P} {du : X → Fin 4 → E}
    (hdm : z x ∈ W.dom) (hz : ContDiffAt ℝ ∞ z x)
    (hp : ContDiffAt ℝ ∞ dp x) (hu : ContDiffAt ℝ ∞ du x) :
    ContDiffAt ℝ ∞ (fun y => principalGrad W (z y) (dp y) (du y)) x :=
  contDiffAt_pi.mpr fun i =>
    (((smooth_principal W hdm).fderiv_right le_rfl).comp x hz).clm_apply
      ((contDiffAt_pi.mp hp i).prodMk (contDiffAt_pi.mp hu i))

/-- RHS with arguments regrouped. -/
def source (x : P × Jet1 E) : E :=
  W.F ((x.1, x.2.1), x.2.2)

lemma smooth_source {x} (hx : (x.1, x.2.1) ∈ W.dom) :
    ContDiffAt ℝ ∞ (source W) x :=
  (W.smooth_F.contDiffAt ((W.open_dom.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)).comp x
    ((contDiffAt_id.fst.prodMk contDiffAt_id.snd.fst).prodMk contDiffAt_id.snd.snd)

lemma smooth_stateDrift {z} (hz : (z, 0) ∈ W.dom) : ContDiffAt ℝ ∞ (stateDrift W) z :=
  ContDiffAt.fderiv (f := fun z U => source W (z, U)) (smooth_source W hz)
    contDiffAt_const le_rfl

lemma smooth_background {z} (hz : (z, 0) ∈ W.dom) (dz) :
    ContDiffAt ℝ ∞ (fun x : Jet1 P => background W x.1 x.2) (z, dz) := by
  have hp : ContDiffAt ℝ ∞ (fun x : Jet1 P => x.1) (z, dz) := contDiffAt_id.fst
  have hi := hp.prodMk (contDiffAt_const (c := (0 : E)))
  refine ((smooth_principal W hz).comp (f := fun x : Jet1 P => (x.1, 0))
    (z, dz) hi).prodMk ?_
  refine ContDiffAt.prodMk ?_ ?_
  · exact smooth_principalGrad W (z := fun x => (x.1, 0)) hz hi contDiffAt_id.snd contDiffAt_const
  · exact (smooth_stateDrift W hz).comp (f := Prod.fst) (z, dz) hp

variable {p : V 4 → P} {x : V 4}

lemma principalGrad_eq {u : V 4 → E} (hdm : (p x, u x) ∈ W.dom)
    (hp : DifferentiableAt ℝ p x) (hu : DifferentiableAt ℝ u x) :
    principalGrad W (p x, u x) (grad p x) (grad u x) =
      grad (fun y => principal W (p y, u y)) x := by
  funext i
  symm
  have he := pd_comp (i := i) ((smooth_principal W hdm).differentiableAt (by simp))
    (hp.prodMk hu)
  rw [pd_prodMk hp hu] at he
  exact he

lemma background_eq (hdm : (p x, 0) ∈ W.dom) (hp : DifferentiableAt ℝ p x) :
    background W (p x) (grad p x) =
      (principal W (p x, 0), grad (fun y => principal W (p y, 0)) x, stateDrift W (p x)) := by
  have hg : grad (fun _ : V 4 => (0 : E)) x = 0 := funext fun _ => pd_zero
  rw [background, ← hg, principalGrad_eq W (u := fun _ => 0) hdm hp (differentiableAt_const _)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary

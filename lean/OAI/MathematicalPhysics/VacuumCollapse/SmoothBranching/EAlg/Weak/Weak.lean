module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Compact testing of the gravitational operators

Integration by parts with compact support, and applications of weak solution
regularity for the adjoint of the divergence on stress densities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Weak

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open WJ _root_.Matrix _root_.Filter _root_.Set MeasureTheory
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ

/-- Support compact inside a set. -/
def Inside {E : Type*} [Zero E] (U : Set X) (f : X → E) : Prop :=
  HasCompactSupport f ∧ tsupport f ⊆ U

variable {E F : Type*} {U : Set X} {x : X}

/-- Pointwise $C^n$. -/
def Reg [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ∞ω) (U : Set X) (f : X → E) : Prop :=
  ∀ x ∈ U, ContDiffAt ℝ n f x

variable {m n : ℕ∞ω}

theorem Reg.of_le [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (hf : Reg n U f) (h : m ≤ n) : Reg m U f := fun x hx => (hf x hx).of_le h

namespace Inside

section
variable [Zero E] [Zero F] {f : X → E} {g : X → F}

theorem of_subset (hf : Inside U f) (h : tsupport g ⊆ tsupport f) : Inside U g :=
  ⟨IsCompact.of_isClosed_subset hf.1 (isClosed_tsupport _) h, h.trans hf.2⟩

theorem transfer (hf : Inside U f) (h : ∀ x, f =ᶠ[𝓝 x] 0 → g x = 0) :
    Inside U g :=
  hf.of_subset <| closure_minimal
    (fun x hx => by_contra fun hn => hx (h x (notMem_tsupport_iff_eventuallyEq.mp hn)))
    (isClosed_tsupport _)

theorem post (hf : Inside U f) (h : ∀ x, f x = 0 → g x = 0) :
    Inside U g :=
  hf.transfer fun x hx => h x hx.self_of_nhds

theorem off (hf : Inside U f) (hx : x ∉ U) : f =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hf.2 h)

theorem off_eq (hf : Inside U f) (hx : x ∉ U) : f x = 0 := (hf.off hx).self_of_nhds

theorem eq (hf : Inside U f) {g : X → E} (hg : Inside U g) (h : EqOn f g U) : f = g := by
  funext x
  by_cases hx : x ∈ U
  · exact h hx
  · rw [hf.off_eq hx, hg.off_eq hx]

end

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}

theorem contDiff (hf : Inside U f) (h : Reg n U f) : ContDiff ℝ n f := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ U
  · exact h x hx
  · exact contDiffAt_const.congr_of_eventuallyEq (hf.off hx)

theorem integrable (hf : Inside U f) (h : Reg n U f) : Integrable f :=
  (hf.contDiff h).continuous.integrable_of_hasCompactSupport hf.1

protected theorem pd (hf : Inside U f) (i) : Inside U (pd i f) :=
  hf.of_subset (tsupport_fderiv_apply_subset ℝ _)

end
end Inside

theorem integral_pd {f : X → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i) :
    ∫ x, pd i f x = 0 := by
  have hi : Integrable (pd i f) :=
    (hf.pd i (m := 0) (by decide)).continuous.integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (v := Pi.single i 1) (f := fun _ => (1 : ℝ)) (g := f)
    (by simp) (by simpa only [one_mul] using! hi)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  simpa [pd] using h

/-- Integrate an identity modulo a current, with compact supports. -/
theorem integral_current {f g : X → ℝ} {w : Ix → X → ℝ}
    (hf : Inside U f) (hg : Inside U g) (hw : ∀ i, Inside U (w i))
    (cf : Reg 0 U f) (cg : Reg 0 U g) (cw : ∀ i, Reg 1 U (w i))
    (h : ∀ x ∈ U, f x - g x = ∑ i, pd i (w i) x) : ∫ x, f x = ∫ x, g x := by
  have hr (x) : f x - g x = ∑ i, pd i (w i) x := by
    by_cases hx : x ∈ U
    · exact h x hx
    simp only [hf.off_eq hx, hg.off_eq hx, fun i => ((hw i).pd i).off_eq hx,
      Finset.sum_const_zero, sub_self]
  have hi (i) : Integrable (pd i (w i)) :=
    ((hw i).pd i).integrable (n := 0) fun x hx => (cw i x hx).pd i (by decide)
  have hz (i) : ∫ x, pd i (w i) x = 0 :=
    integral_pd ((hw i).contDiff (cw i)) (hw i).1 i
  rw [← sub_eq_zero, ← integral_sub (hf.integrable cf) (hg.integrable cg)]
  simp only [hr, integral_finsetSum _ (fun i _ => hi i), hz, Finset.sum_const_zero]

/-- Intersection of supports is compact inside a set. -/
def Met {E F : Type*} [Zero E] [Zero F] (U : Set X) (f : X → E) (g : X → F) : Prop :=
  IsCompact (tsupport f ∩ tsupport g) ∧ tsupport f ∩ tsupport g ⊆ U

section
variable [Zero E] [Zero F] {f : X → E} {g : X → F}

theorem Met.of_left (hf : Inside U f) : Met U f g :=
  ⟨IsCompact.inter_right hf.1 (isClosed_tsupport g), inter_subset_left.trans hf.2⟩

theorem Met.symm (h : Met U f g) : Met U g f := by
  rwa [Met, inter_comm]

theorem Met.of_right (hg : Inside U g) : Met U f g := (Met.of_left hg).symm

theorem Met.post_right {D : Type*} [Zero D] {p : X → D} (h : Met U f g)
    (hq : ∀ x, g x = 0 → p x = 0) : Met U f p := by
  have hs : tsupport f ∩ tsupport p ⊆ tsupport f ∩ tsupport g :=
    inter_subset_inter_right _ (closure_mono (fun x hx h0 => hx (hq x h0)))
  exact ⟨h.1.of_isClosed_subset ((isClosed_tsupport _).inter (isClosed_tsupport _)) hs,
    hs.trans h.2⟩

theorem Met.inside {D : Type*} [Zero D] {p : X → D} (h : Met U f g)
    (hp : ∀ x, f =ᶠ[𝓝 x] 0 → p x = 0) (hq : ∀ x, g =ᶠ[𝓝 x] 0 → p x = 0) :
    Inside U p := by
  have hs : tsupport p ⊆ tsupport f ∩ tsupport g :=
    closure_minimal (fun x hx =>
      ⟨by_contra fun hn => hx (hp x (notMem_tsupport_iff_eventuallyEq.mp hn)),
        by_contra fun hn => hx (hq x (notMem_tsupport_iff_eventuallyEq.mp hn))⟩) h.1.isClosed
  exact ⟨h.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans h.2⟩

end

section

def Healthy (n : ℕ∞ω) (U : Set X) (g : X → G) : Prop :=
  Reg n U g ∧ ∀ x ∈ U, (mat (g x)).det ≠ 0

variable {g s : X → G} {v : X → X}

theorem Healthy.of_le (hg : Healthy n U g) (h : m ≤ n) : Healthy m U g :=
  ⟨hg.1.of_le h, hg.2⟩

def D (g s : X → G) (x : X) : X :=
  dvg (j1 g x) (j1 s x)

def K (g : X → G) (v : X → X) (x : X) : G :=
  killing (j1 g x) (j1 v x)

def J (g : X → G) (v : X → X) (x : X) : G :=
  lie (j1 g x) (j1 v x)

def Lower (g : X → G) (v : X → X) (x : X) : X :=
  mat (g x) *ᵥ v x

theorem Reg.D (hs : Reg (n+1) U s) (hg : Healthy (n+1) U g) :
    Reg n U (D g s) := fun x hx =>
  dvg_cd (j1_cd (hg.1 x hx) le_rfl) (j1_cd (hs x hx) le_rfl) (hg.2 x hx)

theorem Reg.K (hv : Reg (n+1) U v) (hg : Healthy (n+1) U g) :
    Reg n U (K g v) := fun x hx =>
  killing_cd (j1_cd (hg.1 x hx) le_rfl) (j1_cd (hv x hx) le_rfl) (hg.2 x hx)

theorem Reg.lower (hv : Reg n U v) (hg : Reg n U g) : Reg n U (Lower g v) :=
  fun x hx => (mat.contDiff.contDiffAt.comp x (hg x hx)).matrix_mulVec (hv x hx)

theorem J_eq (hg : Healthy 1 U g) (hv : Reg 1 U v) (hx : x ∈ U) :
    J g v x = (-2 : ℝ) • K g (Lower g v) x :=
  lie_killing_j1 ((hg.1 x hx).differentiableAt one_ne_zero) (hg.2 x hx)
    ((hv x hx).differentiableAt one_ne_zero)

theorem D_zero_at (h : s =ᶠ[𝓝 x] 0) : D g s x = 0 := by
  rw [D, j1_congr h]
  simp [dvg, j1, grad, pd]

theorem K_zero_at (h : v =ᶠ[𝓝 x] 0) : K g v x = 0 := by
  rw [K, j1_congr h]
  simp [killing, j1, grad, pd]

theorem J_zero_at (h : v =ᶠ[𝓝 x] 0) : J g v x = 0 := by
  rw [J, j1_congr h]
  simp [lie, j1, grad, pd]

theorem current_D (g : X → G) (hs : DifferentiableAt ℝ s x) (hv : DifferentiableAt ℝ v x) :
    (D g s x) ⬝ᵥ v x - s x ⬝ᵥ K g v x =
      ∑ i, pd i (fun y => (q i *ᵥ s y) ⬝ᵥ v y) x := by
  rw [D, dvg, K, killing, add_dotProduct, dotProduct_sub, mv_dot, sum_dotProduct, dotProduct_sum]
  simp only [j1, grad]
  rw [sub_sub_eq_add_sub, add_assoc, add_sub_cancel_left, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_dotProduct (differentiableAt_const (q i) |>.matrix_mulVec hs) hv,
    pd_matrix_mulVec (differentiableAt_const _) hs, pd_const, zero_mulVec, zero_add, ← mv_dot]

theorem integral_D (hg : Healthy 1 U g) (hs : Reg 1 U s) (hv : Reg 1 U v) (ht : Met U s v) :
    ∫ x, D g s x ⬝ᵥ v x = ∫ x, s x ⬝ᵥ K g v x := by
  have hs' := hs.of_le (show 0 ≤ 1 by decide)
  have hv' := hv.of_le (show 0 ≤ 1 by decide)
  refine integral_current (U := U) (w := fun i y => (q i *ᵥ s y) ⬝ᵥ v y)
    (ht.inside (fun _ h => by rw [D_zero_at h, zero_dotProduct])
      (fun _ h => by rw [h.self_of_nhds, Pi.zero_apply, dotProduct_zero]))
    (ht.inside (fun _ h => by rw [h.self_of_nhds, Pi.zero_apply, zero_dotProduct])
      (fun _ h => by rw [K_zero_at h, dotProduct_zero]))
    ?_ ?_ ?_ ?_ ?_
  · exact fun _ => ht.inside
      (fun _ h => by rw [h.self_of_nhds, Pi.zero_apply, mulVec_zero, zero_dotProduct])
      (fun _ h => by rw [h.self_of_nhds, Pi.zero_apply, dotProduct_zero])
  · exact fun x hx => ((Reg.D (n := 0) hs hg) x hx).dotProduct (hv' x hx)
  · exact fun x hx => (hs' x hx).dotProduct ((Reg.K (n := 0) hv hg) x hx)
  · exact fun _ x hx => (contDiffAt_const.matrix_mulVec (hs x hx)).dotProduct (hv x hx)
  · exact fun x hx => current_D g ((hs x hx).differentiableAt one_ne_zero)
      ((hv x hx).differentiableAt one_ne_zero)

theorem integral_J (hg : Healthy 1 U g) (hs : Reg 1 U s) (hv : Reg 1 U v) (ht : Met U s v) :
    ∫ x, s x ⬝ᵥ J g v x = -2 * ∫ x, D g s x ⬝ᵥ Lower g v x := by
  have hm : Met U s (Lower g v) := ht.post_right fun _ h => by rw [Lower, h, mulVec_zero]
  rw [integral_D hg hs (hv.lower hg.1) hm, ← integral_const_mul]
  congr 1
  refine Inside.eq
    (ht.inside (fun _ h => by simp [h.self_of_nhds]) (fun _ h => by rw [J_zero_at h, dotProduct_zero]))
    (hm.inside (fun _ h => by simp [h.self_of_nhds]) (fun _ h => by simp [K_zero_at h]))
    fun x hx => ?_
  rw [J_eq hg hv hx, dotProduct_smul, smul_eq_mul]

end

/-! ## Compact Green identity for the Einstein linearization -/

def lin (lam : ℝ) (g h : X → G) (x : X) : G :=
  fderiv ℝ (ein lam) (j2 g x) (j2 h x)

def momentum (lam : ℝ) (g h : X → G) (x : X) : Jet1 G :=
  fderiv ℝ (moms lam) (j1 g x) (j1 h x)

def fluxM (m : X → Jet1 G) (k : X → G) (i : Ix) (x : X) : ℝ :=
  (m x).2 i ⬝ᵥ k x

def green (lam : ℝ) (g h k : X → G) (i : Ix) : X → ℝ :=
  fluxM (momentum lam g h) k i - fluxM (momentum lam g k) h i

section
variable {g h k : X → G} {lam : ℝ}

theorem momentum_zero_at (hh : h =ᶠ[𝓝 x] 0) : momentum lam g h x = 0 := by
  have e : j1 h x = 0 := by
    rw [j1_congr hh]
    refine Prod.ext rfl (funext fun j => ?_)
    change pd j (0 : X → G) x = 0
    simp [pd]
  rw [momentum, e, map_zero]

theorem lin_zero_at (hh : h =ᶠ[𝓝 x] 0) : lin lam g h x = 0 := by
  have e : j2 (0 : X → G) x = 0 := by
    refine Prod.ext (Prod.ext rfl (funext fun j => ?_)) (funext fun i => funext fun j => ?_)
    all_goals simp [j2, hess, j1, grad, pd]
    rw [show pd j (0 : X → G) = 0 by funext; simp [pd]]
    simp
  rw [lin, j2_congr hh, e, map_zero]

theorem green_zero_at (hh : h =ᶠ[𝓝 x] 0 ∨ k =ᶠ[𝓝 x] 0) (i) :
    green lam g h k i x = 0 := by
  rcases hh with q|q <;>
    simp [green, fluxM, momentum_zero_at q, q.self_of_nhds]

section

variable (hd : (mat (g x)).det ≠ 0) (hg : ContDiffAt ℝ 2 g x)
  (hh : ContDiffAt ℝ 2 h x) (hk : ContDiffAt ℝ 2 k x)
include hd hg hh

theorem momentum_cd : ContDiffAt ℝ 1 (momentum lam g h) x :=
  have m : ContDiffAt ℝ 2 (moms lam) (j1 g x) :=
    moms_cd contDiffAt_const contDiffAt_id hd
  ((m.fderiv_right le_rfl).comp x (j1_cd hg le_rfl)).clm_apply (j1_cd hh le_rfl)

theorem lin_cd : ContDiffAt ℝ 0 (lin lam g h) x :=
  have m : ContDiffAt ℝ 1 (ein lam) (j2 g x) :=
    ein_cd contDiffAt_const contDiffAt_id hd
  ((m.fderiv_right le_rfl).comp x (j2_cd hg le_rfl)).clm_apply (j2_cd hh le_rfl)

include hk

theorem fluxM_cd (i) : ContDiffAt ℝ 1 (fluxM (momentum lam g h) k i) x :=
  (contDiffAt_pi.mp (momentum_cd hd hg hh).snd i).dotProduct (hk.of_le (by decide))

theorem green_cd (i) : ContDiffAt ℝ 1 (green lam g h k i) x :=
  (fluxM_cd hd hg hh hk i).sub (fluxM_cd hd hg hk hh i)

omit hd hg hh in
theorem product {m : X → Jet1 G} (hm : ContDiffAt ℝ 1 m x) :
    k x ⬝ᵥ divJ m x + (∑ i, pd i (fluxM m k i) x) = dotJ (m x) (j1 k x) := by
  have e (i) : pd i (fluxM m k i) x =
      pd i (fun y => (m y).2 i) x ⬝ᵥ k x + (m x).2 i ⬝ᵥ pd i k x :=
    pd_dotProduct ((contDiffAt_pi.mp hm.snd i).differentiableAt one_ne_zero)
      (hk.differentiableAt (by decide))
  rw [dotProduct_comm, divJ, sub_dotProduct, sum_dotProduct]
  simp only [e, Finset.sum_add_distrib, ← add_assoc, sub_add_cancel]
  rfl

theorem one_side :
    k x ⬝ᵥ lin lam g h x + ∑ i, pd i (fluxM (momentum lam g h) k i) x =
      dotJ (momentum lam g h x) (j1 k x) := by
  rw [lin, fderiv_ein_divJ hg hh hd]
  exact product hk (momentum_cd hd hg hh)

theorem current_lin :
    h x ⬝ᵥ lin lam g k x - k x ⬝ᵥ lin lam g h x =
      ∑ i, pd i (green lam g h k i) x := by
  have e : dotJ (momentum lam g k x) (j1 h x) = dotJ (momentum lam g h x) (j1 k x) :=
    fderiv_moms_symm (z := j1 g x) hd lam _ _
  simp only [green, pd_sub ((fluxM_cd hd hg hh hk _).differentiableAt one_ne_zero)
    ((fluxM_cd hd hg hk hh _).differentiableAt one_ne_zero)]
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, one_side hd hg hk hh,
    add_comm, one_side hd hg hh hk, e]

end

theorem integral_lin (hg : Healthy 2 U g) (hh : Reg 2 U h) (hk : Reg 2 U k)
    (ht : Met U h k) (lam : ℝ) :
    ∫ x, h x ⬝ᵥ lin lam g k x = ∫ x, k x ⬝ᵥ lin lam g h x :=
  integral_current (w := green lam g h k)
    (ht.inside (fun _ hx => by simp [hx.self_of_nhds]) (fun _ hx => by simp [lin_zero_at hx]))
    (ht.symm.inside
      (fun _ hx => by simp [hx.self_of_nhds]) (fun _ hx => by simp [lin_zero_at hx]))
    (fun i => ht.inside (fun _ hx => green_zero_at (.inl hx) i)
      (fun _ hx => green_zero_at (.inr hx) i))
    (fun x hx => ((hh x hx).of_le (by decide)).dotProduct
      (lin_cd (hg.2 x hx) (hg.1 x hx) (hk x hx)))
    (fun x hx => ((hk x hx).of_le (by decide)).dotProduct
      (lin_cd (hg.2 x hx) (hg.1 x hx) (hh x hx)))
    (fun i x hx => green_cd (hg.2 x hx) (hg.1 x hx) (hh x hx) (hk x hx) i)
    (fun x hx => current_lin (hg.2 x hx) (hg.1 x hx) (hh x hx) (hk x hx))

end

/-! ## Consequences of adjoint regularity -/

/-- A uniformly bounded family in $C^n_{loc}$. -/
def LocalBounded [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (n : ℕ) (U : Set X) (f : ι → X → E) : Prop :=
  (∀ i, Reg n U (f i)) ∧ ∀ A, IsCompact A → A ⊆ U →
    ∃ C : ℝ, ∀ i, ∀ x ∈ A, jnorm n (f i) x ≤ C

/--
Two applications of interior regularity for the formal adjoint of the divergence:

* density of the range in the absence of Killing fields;
* extracting pure gauges from inequalities testing against stresses, with
  estimates and support for the gauge generator.
-/
class API : Prop where
  dense {U : Set X} (ho : IsOpen U)
    {g : X → G} (hg : Healthy 50 U g)
    (hw : Coord.NoKilling (fun x => mat (g x)) U)
    {v : X → X} (hv : Continuous v) (hi : Inside U v) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : X → G, ContDiff ℝ ∞ s ∧ Inside U s ∧ ∀ x, ‖D g s x - v x‖ ≤ ε
  pure {U H : Set X} (ho : IsOpen U) (hH : IsOpen (U \ H))
    {g : X → G} (hg : Healthy 5000 U g)
    {ι : Type} {h : ι → X → G} (hh : LocalBounded 5000 U h)
    {C : ℝ}
    (he : ∀ i (s : X → G), ContDiff ℝ ∞ s → Inside U s → ∀ r : ℝ, 0 < r →
      (∀ x ∈ U ∩ H, jnorm 500 (D g s) x ≤ r) →
      |∫ x, s x ⬝ᵥ h i x| ≤ C * r) :
    ∃ v : ι → X → X, LocalBounded 100 U v ∧
      ∀ i, EqOn (J g (v i)) (h i) U ∧ EqOn (v i) 0 (U \ H)

variable {g : X → G} {v w : X → X}

theorem K_sub (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    K g (v-w) x = K g v x - K g w x := by
  simp only [K, killing, j1, grad, pd_sub hv hw, Pi.sub_apply, mulVec_sub, Finset.sum_sub_distrib]
  exact sub_sub_sub_comm ..

theorem K_unique [Coord.KillingAPI] (ho : IsOpen U) (hc : IsPreconnected U)
    (hg : Healthy 2 U g) (hv : Reg 2 U v) (hw : Reg 2 U w)
    (he : EqOn (K g v) (K g w) U)
    (hx : x ∈ U) (h : v =ᶠ[𝓝 x] w) : EqOn v w U := by
  suffices EqOn (v-w) 0 U from fun _ hy => sub_eq_zero.mp (this hy)
  have hz : v-w =ᶠ[𝓝 x] 0 := h.mono fun _ hy => sub_eq_zero.mpr hy
  refine Coord.KillingAPI.propagate (c := 0) ho hc
    (fun y hy => mat_isMetricAt (hg.1 y hy) (hg.2 y hy))
    (fun y hy => (hv y hy).sub (hw y hy)) ?_ hx hz.self_of_nhds (by rw [hz.fderiv_eq]; simp)
  rw [zero_smul]
  intro y hy
  have eq := killing_j1 ((hg.1 y hy).differentiableAt (by decide)) (v-w)
  change mat (K g (v-w) y) = _ at eq
  rw [K_sub ((hv y hy).differentiableAt (by decide)) ((hw y hy).differentiableAt (by decide)),
    he hy, sub_self, map_zero] at eq
  exact (smul_eq_zero.mp eq.symm).resolve_left (by norm_num)

theorem J_unique [Coord.KillingAPI] (ho : IsOpen U) (hc : IsPreconnected U)
    (hg : Healthy 2 U g) (hv : Reg 2 U v) (hw : Reg 2 U w)
    (he : EqOn (J g v) (J g w) U)
    (hx : x ∈ U) (h : v =ᶠ[𝓝 x] w) : EqOn v w U := by
  have le : (1 : ℕ∞ω) ≤ 2 := by decide
  have e : EqOn (Lower g v) (Lower g w) U := by
    refine K_unique ho hc hg (hv.lower hg.1) (hw.lower hg.1) ?_ hx ?_
    · intro y hy
      have ey := he hy
      rw [J_eq (hg.of_le le) (hv.of_le le) hy, J_eq (hg.of_le le) (hw.of_le le) hy] at ey
      exact smul_right_injective _ (show (-2 : ℝ) ≠ 0 by norm_num) ey
    · exact h.mono fun _ hy => by rw [Lower, Lower, hy]
  exact fun y hy => Matrix.mulVec_injective_of_isUnit
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hg.2 y hy))) (e hy)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Weak

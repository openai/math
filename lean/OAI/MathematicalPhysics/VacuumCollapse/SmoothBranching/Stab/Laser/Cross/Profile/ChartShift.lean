module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Profile.Dress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Probe

/-!
# Passage tests: changing charts and regular sites

* Change to and from an aligned chart. Invariance of Hamiltonian trajectories,
  with the limiting chart; return of the actual tests (and transfer of all
  needed shard and readout bounds), with the varying chart.
* Apply crossing at regular (non-tip) sites, producing the regular criterion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Profile

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow

open _root_.Filter Topology Ultra WJ
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open scoped FastInstances.Normed
open Port.HJ (Trajectory Launch Principal)
local notation "X4" => V 4
local notation "∞" => (WithTop.some (⊤ : ℕ∞))

/-- A lens with a standard limit. -/
structure Glass extends Lens where
  X₀ : X4 → X4
  Z₀ : X4 → X4
  tendX : ∀ z, TendsCAt ∞ uf (@X) X₀ z
  tendZ : ∀ x, TendsCAt ∞ uf (@Z) Z₀ x
  continuous : Ev (Continuous X ∧ Continuous Z)

variable (J : Glass) {P : Passage} {x z p q : X4}
namespace Glass

theorem dx : DifferentiableAt ℝ J.X₀ z := (J.tendX _).contDiffAt.differentiableAt (by decide)
theorem dz : DifferentiableAt ℝ J.Z₀ x := (J.tendZ _).contDiffAt.differentiableAt (by decide)

theorem zx (z) : J.Z₀ (J.X₀ z) = z :=
 ((J.tendZ _).near ((J.tendX _).near (.const z))).eq_of_const (J.inv.mono fun h => h.1 _)

theorem xz (x) : J.X₀ (J.Z₀ x) = x :=
 ((J.tendX _).near ((J.tendZ _).near (.const x))).eq_of_const (J.inv.mono fun h => h.2 _)

theorem DJ (z) : jacmat J.Z₀ (J.X₀ z) * jacmat J.X₀ z = 1 := by
  rw [← jacmat_comp J.dz J.dx, show J.Z₀ ∘ J.X₀ = id from funext J.zx, jacmat_id]

theorem JD (z) : jacmat J.X₀ z * jacmat J.Z₀ (J.X₀ z) = 1 :=
  mul_eq_one_comm.mp (J.DJ z)

end Glass

theorem jac_eq (f : X4 → X4) : jacmat f = (matCL 4 4).symm ∘ fderiv ℝ f := by
  funext x
  apply (matCL 4 4).injective
  rw [matCL_jacmat, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]

theorem tend_jac {f : Hy (X4 → X4)} {f₀}
    (h : TendsCAt ∞ uf (@f) f₀ z) :
    TendsCAt ∞ uf (fun i => jacmat (@f i)) (jacmat f₀) z := by
  simp only [jac_eq]
  exact (h.fderiv_right (by decide)).andThen
    (matCL 4 4).symm.contDiff.contDiffAt.tendsCAt

theorem Hess (f : X4 → X4) (x u v : X4) :
    (fderiv ℝ (jacmat f) x u) *ᵥ v = fderiv ℝ (fderiv ℝ f) x u v := by
  have h : matCL 4 4 ∘ jacmat f = fderiv ℝ f := funext (matCL_jacmat f)
  rw [← h, ContinuousLinearEquiv.comp_fderiv]
  rfl

theorem swapM (p q : X4) (A : Mat 4 4) :
    Aᵀ *ᵥ p ⬝ᵥ q = p ⬝ᵥ A *ᵥ q := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

namespace Glass

local notation "L" => jacmat J.Z₀

-- section variable J in notation; don't write variable binders with L.

theorem dL : DifferentiableAt ℝ L x :=
  (tend_jac (J.tendZ _)).contDiffAt.differentiableAt (by decide)

theorem twist (i : Fin 4) (v : X4) :
    (pd i L x)ᵀ *ᵥ q ⬝ᵥ v = ((fderiv ℝ L x v)ᵀ *ᵥ q) i := by
  rw [← dotProduct_single_one ((fderiv ℝ L x v)ᵀ *ᵥ q) i]
  rw [swapM, swapM, pd, Hess, Hess, ((J.tendZ _).contDiffAt.isSymmSndFDerivAt (by simp)).eq]

def quad (A : Principal) (q : X4) : X4 → ℝ :=
  fun x => q ⬝ᵥ A x *ᵥ q

variable {A : Principal}

theorem quad_grad (ha : DifferentiableAt ℝ A x) (hs : (A x).IsSymm) :
    let p := (L x)ᵀ *ᵥ q
    grad (fun y => quad A ((L y)ᵀ *ᵥ q) y) x =
      grad (quad A p) x + (2:ℝ) • ((fderiv ℝ L x (A x *ᵥ p))ᵀ *ᵥ q) := by
  let c (y) := (L y)ᵀ *ᵥ q
  have hc : DifferentiableAt ℝ c x := J.dL.matrix_transpose.matrix_mulVec (differentiableAt_const q)
  let p := c x
  have hp := differentiableAt_const (𝕜 := ℝ) (x := x) p
  funext i
  unfold quad
  simp only [Pi.add_apply, Pi.smul_apply, grad, smul_eq_mul]
  rw [pd_dotProduct hc (ha.matrix_mulVec hc), pd_dotProduct hp (ha.matrix_mulVec hp),
    pd_matrix_mulVec ha hc, pd_matrix_mulVec ha hp, pd_const, zero_dotProduct,
    Matrix.mulVec_zero, add_zero, zero_add, dotProduct_add]
  have T (v) : pd i c x ⬝ᵥ v = ((fderiv ℝ L x v)ᵀ *ᵥ q) i := by
    rw [pd_matrix_mulVec J.dL.matrix_transpose (differentiableAt_const q),
      pd_matrix_transpose J.dL, pd_const, Matrix.mulVec_zero, add_zero, J.twist]
  rw [←swapM _ (pd i c x), hs.eq, dotProduct_comm _ (pd i c x), T]
  ring

theorem hamilton (ha : DifferentiableAt ℝ A (J.X₀ z)) (hs : (A (J.X₀ z)).IsSymm) :
    let x := J.X₀ z
    let p := (L x)ᵀ *ᵥ q
    (L x)ᵀ *ᵥ grad (quad (inChart J.X₀ J.Z₀ A) q) z =
      grad (quad A p) x + (2:ℝ) • ((fderiv ℝ L x (A x *ᵥ p))ᵀ *ᵥ q) := by
  have E : quad (inChart J.X₀ J.Z₀ A) q =
      (fun y => quad A ((L y)ᵀ *ᵥ q) y) ∘ J.X₀ := by
    funext y
    rw [quad, inChart, ←Matrix.mulVec_mulVec, ←Matrix.mulVec_mulVec, ←swapM]
    rfl
  dsimp only
  rw [E, grad_chain _ J.dx, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, J.JD,
    Matrix.transpose_one, Matrix.one_mulVec]
  · exact J.quad_grad ha hs
  · have hc := (J.dL (x := J.X₀ z)).matrix_transpose.matrix_mulVec (differentiableAt_const q)
    exact hc.dotProduct (ha.matrix_mulVec hc)

def send (P : Passage) : Passage where
  H := P.H
  σ := P.σ
  x s := J.X₀ (P.x s)
  p s := (L (J.X₀ (P.x s)))ᵀ *ᵥ P.p s

theorem sent (hp : P.Good) : (J.send P).Good :=
  ⟨hp.pos, hp.sign, fun s hs => J.dx.continuousAt.comp (hp.cont s hs)⟩

theorem send_trajectory {σ I}
    (h : Trajectory (inChart J.X₀ J.Z₀ A) σ P.x P.p I)
    (ha : ∀ s ∈ I, DifferentiableAt ℝ A (J.X₀ (P.x s)) ∧ (A (J.X₀ (P.x s))).IsSymm) :
    Trajectory A σ (J.send P).x (J.send P).p I := by
  intro s hs
  let x := J.X₀ (P.x s)
  let q := P.p s
  let p := (L x)ᵀ *ᵥ q
  obtain ⟨u, v⟩ := h s hs
  have u' := J.dx.hasFDerivAt.comp_hasDerivAt s u
  rw [map_smul, ←jacmat_mulVec, inChart, Matrix.mulVec_mulVec,
    ← mul_assoc, ← mul_assoc, J.JD, one_mul, ←Matrix.mulVec_mulVec] at u'
  refine ⟨u', ?_⟩
  have d := J.dL.hasFDerivAt.comp_hasDerivAt s u'
  have h := (mulVecB.hasFDerivAt.comp_hasDerivAt s
    (transposeL.hasFDerivAt.comp_hasDerivAt s d)).clm_apply v
  change HasDerivAt (J.send P).p
    ((fderiv ℝ L x ((2 * σ) • (A x *ᵥ p)))ᵀ *ᵥ q +
     (L x)ᵀ *ᵥ ((-σ) • grad (quad (inChart J.X₀ J.Z₀ A) q) (P.x s))) s at h
  rw [map_smul, Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
    J.hamilton (ha s hs).1 (ha s hs).2, smul_add, smul_smul, neg_mul, mul_comm σ, neg_smul (2 * σ),
    add_left_comm, add_neg_cancel, add_zero] at h
  exact h

end Glass

section
variable {E F : Type*} [NormedAddCommGroup E]

theorem near_iff {u : Hy E} {o} : Near (𝓝 o) u ↔ ‖u-o‖ ≺ 1 := by
  simp only [near_nhds_iff, dist_eq_norm]

theorem near_sub {u v : Hy E} {o} (hu : Near (𝓝 o) u) (hv : Near (𝓝 o) v) :
    ‖u-v‖ ≺ 1 :=
  near_zero_iff.mp (by simpa using (hu.sub hv).norm)

theorem near_bdd {u : Hy E} {o} (hu : Near (𝓝 o) u) :
    ‖u‖ ≲[.base] 1 := by
  obtain ⟨C, hC, h⟩ := hu.bounded
  exact Budget.bound_base.mpr ⟨C, hC, h.mono fun g => by simpa using g.le⟩

variable [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem tend_all {f : Hy (E → F)} {g o} {u : Hy E}
    (hf : TendsCAt ∞ uf (@f) g o) (hu : Near (𝓝 o) u) :
    AllJetAt .base 1 f u := by
  intro k
  refine JetAt.of_iter ((hf.of_le
      (show (k : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).ev_contDiffAt hu (by simp)) ?_
  intro i hi
  obtain ⟨j, _, hj⟩ := near_of_isCompact (Set.finite_Iic k).isCompact hi
  have e : Ev (i = j) := hj.mem (show {j} ∈ 𝓝 j by simp)
  have t := near_bdd (hf.near_jet (k := j) hu (WithTop.coe_le_coe.mpr le_top))
  ugrow [t, show Ev (‖iteratedFDeriv ℝ i f u‖ = ‖iteratedFDeriv ℝ j f u‖)
    from e.mono fun h => by rw [h]]
end

namespace Glass

/-- Aligned phase-space to Eulerian phase-space. -/
def sendAt (w : X4 × X4) :=
  (J.X₀ w.1, (jacmat J.Z₀ (J.X₀ w.1))ᵀ *ᵥ w.2)

theorem sendAt_cd {w} : ContDiffAt ℝ ∞ J.sendAt w :=
  let h := (J.tendX _).contDiffAt.comp w contDiffAt_fst
  h.prodMk (((tend_jac (J.tendZ _)).contDiffAt.comp w h).matrix_transpose.matrix_mulVec
    contDiffAt_snd)

def phase (w : X4 × X4) : X4 → ℝ :=
  fun y => (J.sendAt w).2 ⬝ᵥ J.X₀ y

theorem grad_plane (p : X4) : grad (fun y => p ⬝ᵥ y) = fun _ => p := by
  funext y i
  change pd i (fun y => p ⬝ᵥ id y) y = _
  rw [pd_dotProduct (differentiableAt_const p) differentiableAt_id, pd_const, pd_id]
  simp

theorem grad_phase (w) (z) :
    grad (J.phase w) z = (jacmat J.X₀ z)ᵀ *ᵥ (J.sendAt w).2 := by
  have h := grad_chain ((differentiableAt_const (J.sendAt w).2).dotProduct differentiableAt_id)
    (J.dx (z := z))
  simp only [id_eq, grad_plane] at h
  exact h

theorem launch (o : X4 × X4) :
    ∃ K, ∀ᶠ w in 𝓝 o, ∀ q : Hy X4, Near (𝓝 (J.sendAt w).2) q →
      Launch K w.1 w.2 (fun y => q ⬝ᵥ J.X y) := by
  have hc : ContDiffAt ℝ ∞ (Function.uncurry (fun w y => grad (J.phase w) y)) (o, o.1) := by
    simp only [grad_phase]
    exact (((tend_jac (J.tendX _)).contDiffAt.comp _ contDiffAt_snd).matrix_transpose).matrix_mulVec
      (J.sendAt_cd.comp _ contDiffAt_fst).snd
  have h := (ContDiffAt.fderiv (m := ∞) hc contDiffAt_fst (by decide)).continuousAt.norm
  refine ⟨‖fderiv ℝ (grad (J.phase o)) o.1‖ + 1,
      (h.eventually (gt_mem_nhds (lt_add_one _))).mono fun w hw q hq => ?_⟩
  have ht : TendsCAt ∞ uf (fun i y => (@q i) ⬝ᵥ (@J.X i) y) (J.phase w) w.1 :=
    ((tendsCAt_const hq).prodMk (J.tendX _)).andThen
      (contDiffAt_fst.dotProduct contDiffAt_snd).tendsCAt
  refine ⟨⟨_, ht.of_le (by decide), ?_, le_of_lt hw⟩, fun y hy => tend_all ht (near_iff.mpr hy)⟩
  change grad (J.phase w) w.1 = _
  rw [grad_phase, sendAt]
  rw [Matrix.mulVec_mulVec, ←Matrix.transpose_mul, J.DJ, Matrix.transpose_one, Matrix.one_mulVec]

end Glass

section
variable {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [Zero C]

theorem supp_comp {g : Hy (A → B)} (hg : Ev (Continuous g)) {f : Hy (B → C)} {u : Hy A}
    (h : Ev (u ∈ tsupport (f ∘ g))) : Ev (g u ∈ tsupport f) :=
 (hg.and h).mono fun ⟨hc, h⟩ => by
   by_contra hn
   exact notMem_tsupport_iff_eventuallyEq.mpr
     (hc.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hn)) h

theorem off {f : Hy (A → C)} {u : Hy A}
    (h : ¬Ev (u ∈ tsupport f)) : Ev (f =ᶠ[𝓝 u] fun _ => 0) :=
 (ev_not.mpr h).mono fun h => notMem_tsupport_iff_eventuallyEq.mp h

end

variable {ι : Type} [Fintype ι] {c : Hy (X4 → ι → ℂ)} {u : Hy X4}
variable {ω : Scale} {b : Hy ℝ} {w : Hy (Wavelet ι)}

namespace Glass

theorem good (hu : Near (𝓝 z) u) : J.Good u :=
  ⟨tend_all (J.tendX _) hu, tend_all (J.tendZ _) ((J.tendX _).near hu)⟩

theorem kick {B : Budget} (hc : Kick B (J.X₀ z) c) : Kick B z (c ∘ J.X) := by
  have H (y : Hy X4) (hy : Ev (y ∈ tsupport (c ∘ J.X))) : Near (𝓝 z) y := by
    have p := hc.supp _ (supp_comp (J.continuous.mono fun h => h.1) hy)
    have h := (J.tendZ _).near (near_iff.mpr p)
    rw [J.zx] at h
    exact h.congr (J.inv.mono fun hi => hi.1 _)
  refine ⟨fun y hy => near_iff.mp (H y hy), fun y => ?_⟩
  by_cases h : Ev (y ∈ tsupport (c ∘ J.X))
  · exact ((J.good (H y h)).X.mono_budget (Budget.base_le _)).comp_left (hc.jets _)
  · exact .congr .zero (off h)

def back : Hy (V 5 → V 5) := fun v => tx (v 0) (J.Z (sp v))

theorem back_tx [UIdx] (s u) : J.back (tx s u) = tx s (J.Z u) := by simp [back]

omit [Fintype ι] in
def wave (w : Hy (Wavelet ι)) : Hy (Wavelet ι) :=
  ⟨w.r ∘ J.back, w.φ ∘ J.back⟩

theorem wave_u [UIdx] : (J.wave w).u (J.send P) b = w.u P b ∘ J.Z := by
  funext y
  have h (s) : (J.wave w).q b (tx s y) = w.q b (tx s (J.Z y)) :=
    show w.q b (J.back (tx s y)) = _ from by rw [back_tx]
  simp only [Wavelet.u, h, Function.comp_apply]
  rfl

end Glass

variable {v : Hy (V 5)}

theorem halo_near (hp : P.Good) (hv : P.Halo v) :
    ∃ s ∈ Set.Icc 0 P.H, Near (𝓝 s) (v 0) ∧ Near (𝓝 (P.x s)) (sp v) :=
 let ⟨s, hs, h⟩ := near_of_isCompact isCompact_Icc hv.1
 ⟨s, hs, h, moveNear (h.map_nhds (hp.cont s hs)) hv.2⟩

namespace Glass

theorem back_cont : Ev (Continuous J.back) :=
 J.continuous.mono fun h => (continuous_apply _).tx (h.2.comp continuous_sp)

theorem back_jet (hp : P.Good) (hv : P.Halo v) : AllJetAt .base 1 J.back v := by
  obtain ⟨s, _, hs, hx⟩ := halo_near hp hv
  have hx' := (hs.prodMk hx).map_nhds (txCLE 4).continuous.continuousAt
  have he : Near (𝓝 (tx s (P.x s))) v := hx'.congr (.of_forall (by
    intro i
    change tx (v 0) (sp v) = _; simp))
  exact (((AllJetAt.id (near_bdd he)).apply 0).prodMk
    (all_pre (spCLM 4) (tend_all (J.tendZ _) hx))).map (txCLE 4).toContinuousLinearMap

theorem back_here (hv : (J.send P).Here v) : P.Here (J.back v) := by
  simp only [Passage.Here, back, tx_zero]
  exact hv

theorem back_halo (hp : P.Good) (hv : P.Halo (J.back v)) : (J.send P).Halo v := by
  obtain ⟨s, hs, ht, hx⟩ := halo_near hp hv
  have h := hv.1
  simp only [Passage.Here, back, tx_zero, sp_tx] at h ht hx
  have near := ((J.tendX _).near hx).congr (J.inv.mono fun hi => hi.2 _)
  exact ⟨h, near_sub near (ht.map_nhds ((J.sent hp).cont s hs))⟩

omit [Fintype ι] in
theorem back_supp (h : Ev (v ∈ tsupport (J.wave w).r)) :
    Ev (J.back v ∈ tsupport w.r) := supp_comp J.back_cont h

theorem clean (hp : P.Good) (hv : P.Halo (J.back v)) (h : Clean ω w (J.back v)) :
    Clean ω (J.wave w) v :=
  let j := (J.back_jet (J.sent hp) (J.back_halo hp hv)).mono_budget (Budget.base_le ω.sub)
  ⟨j.comp_left h.r, fun hm => j.comp_left (h.φ (J.back_supp hm))⟩

theorem cov_slice {f : V 5 → ℝ} {t} (hf : DifferentiableAt ℝ f (tx t x)) :
    cov f (tx t x) = grad (f ∘ tx t) x :=
  funext fun i => (pd_tx_right hf i).symm

theorem cov_back [UIdx] {v : V 5} {f : V 5 → ℝ}
    (hf : DifferentiableAt ℝ f (J.back v)) (hb : DifferentiableAt ℝ J.back v)
    (hz : DifferentiableAt ℝ J.Z (sp v)) :
    cov (f ∘ J.back) v = (jacmat J.Z (sp v))ᵀ *ᵥ cov f (J.back v) := by
  have h := cov_slice (x := sp v) (t := v 0) (f := f ∘ J.back) (by simpa using hf.comp v hb)
  have e : (f ∘ J.back) ∘ tx (v 0) = (f ∘ tx (v 0)) ∘ J.Z := by ext; simp [back_tx]
  change DifferentiableAt ℝ f (tx (v 0) (J.Z (sp v))) at hf
  rw [e, grad_chain (hf.comp _ ((differentiableAt_const (v 0)).tx differentiableAt_id)) hz,
    ← cov_slice hf] at h
  simpa only [show tx (v 0) (sp v) = v by simp, back] using h

end Glass

theorem tiny_of {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ} {r : Hy ℝ} {f : Hy (A → B)} {u : Hy A}
    (hr : r ≺[ω.poly] 1) (hf : JetAt ω.poly n r f u) :
    TinyJet ω n f u := ⟨hf.cd, by ugrow [hr, hf.bound]⟩

theorem of_tiny {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ} {f : Hy (A → B)} {u : Hy A}
    (hf : TinyJet ω n f u) :
    JetAt ω.poly n (jnorm n f u) f u := ⟨hf.cd, .rfl⟩

omit [Fintype ι] in
theorem off_q (h : Ev (w.r =ᶠ[𝓝 v] fun _ => 0)) : Ev (w.q b =ᶠ[𝓝 v] fun _ => 0) :=
 h.mono fun h => h.mono fun _ e => by rw [Wavelet.q, e, smul_zero]

namespace Glass

variable {D : Hy (Set X4)} {e : Hy (X4 → LC ι ℂ)} {n : ℕ} {ξ : Hy (X4 → ℝ)}

/-- Passage test in chart. -/
structure Test (P : Passage) (ω : Scale) (n : ℕ) (D : Hy (Set X4))
    (e : Hy (X4 → LC ι ℂ)) (b : Hy ℝ) (ξ : Hy (X4 → ℝ)) (c : Hy (X4 → ι → ℂ))
    (w : Hy (Wavelet ι)) : Prop where
  good : P.Good
  mom : ∀ s ∈ Set.Icc 0 P.H, ContinuousAt P.p s
  test : Shard ω P false {n} (J.X ⁻¹' D) (J.shift e) b (ξ ∘ J.X) (c ∘ J.X) w

namespace Test

variable {J} (h : J.Test P ω n D e b ξ c w)
include h

local notation "Q" => J.send P
local notation "W" => J.wave w

theorem supp (hv : (J.send P).Here v) (hw : Ev (v ∈ tsupport (J.wave w).r)) : (Q).Halo v :=
 J.back_halo h.good (h.test.supp _ (J.back_here hv) (J.back_supp hw))

theorem supp_u (hu : Ev (u ∈ tsupport ((W).u Q b))) :
    ∃ s : Hy ℝ, (Q).Halo (tx s u) := by
  simp only [wave_u] at hu
  obtain ⟨s, hs⟩ := h.test.supp_u _ (supp_comp (J.continuous.mono fun h => h.2) hu)
  refine ⟨s, J.back_halo h.good ?_⟩
  simpa only [back_tx] using hs

theorem off (hu : ¬ ∃ x, Near (𝓝 x) u) :
    Ev ((W).u Q b =ᶠ[𝓝 u] fun _ => 0) ∧
    Ev ((W).err Q false e b =ᶠ[𝓝 u] fun _ => 0) := by
  have hp := J.sent h.good
  have nh (s : Hy ℝ) (hs : (Q).Halo (tx s u)) : False := by
    obtain ⟨t, _, _, hx⟩ := halo_near hp hs
    simp only [sp_tx] at hx
    exact hu ⟨_, hx⟩
  have a : Ev ((W).u Q b =ᶠ[𝓝 u] fun _ => 0) :=
    Profile.off fun hv => (h.supp_u hv).elim nh
  have r (s : ℝ) (hs : s ∈ Set.Icc 0 (Q).H) :
      Ev ((W).q b ∘ tx s =ᶠ[𝓝 u] fun _ => 0) := by
    have here : (Q).Here (tx s u) := .of_forall (by intro; simpa using hs)
    exact (off_q (b := b) (Profile.off fun hw => nh s (h.supp here hw))).mono fun e =>
      (continuousAt_const (y := s)).tx continuousAt_id |>.eventually e
  refine ⟨a, ?_⟩
  filter_upwards [a, r 0 ⟨le_rfl, hp.pos.le⟩, r _ ⟨hp.pos.le, le_rfl⟩] with i a c d
  filter_upwards [a.eventuallyEq_nhds, c, d] with y a c d
  dsimp only [Function.comp_apply] at c d
  rw [Wavelet.err, c, d, sub_zero, add_zero, crossOp, j2_congr a]
  have z (i : Fin 4) : pd i (fun _ => (0 : ι → ℂ)) = fun _ => 0 := by funext; rw [pd_const]
  simp [LC.resid, LC.lower, j2, j1, boxJet, hess, grad, z]

theorem error (hu : Ev (u ∈ D)) : TinyJet ω n ((W).err Q false e b) u := by
  by_cases hi : ∃ x, Near (𝓝 x) u
  case neg => exact TinyJet.vanish (h.off hi).2
  obtain ⟨x, hx⟩ := hi
  have j := (tend_all (J.tendZ _) hx).mono_budget (Budget.base_le ω.poly)
  have hd : Ev (J.Z u ∈ J.X ⁻¹' D) :=
    (hu.and J.inv).mono fun ⟨hu, _, hi⟩ => by rw [Set.mem_preimage, hi]; exact hu
  have f := h.test.error n rfl _ hd
  refine tiny_of f.tiny (((j n).comp_left (of_tiny f) (.const _)).congr ?_)
  filter_upwards [(j 2).cd, (h.test.jet_u n rfl (J.Z u)).cd, J.inv] with i hj hw hi
  replace hw := hw.of_le (show 2 ≤ (_ : WithTop ℕ∞) by norm_cast; omega)
  filter_upwards [hj.eventually (by decide), hj.continuousAt.eventually (hw.eventually (by decide))]
    with y hj hw
  classical
  rw [Wavelet.err, Wavelet.err, crossOp, crossOp, wave_u, j2_comp hw hj, Lens.shift,
      hi.2, LC.resid_push]
  simp [wave, Wavelet.q, back_tx, show (Q).H = P.H from rfl]

theorem tracks (hv : (Q).Here v) (hw : Ev (v ∈ tsupport (W).r)) :
    ‖cov (W).φ v - (Q).p (v 0)‖ ≺ 1 := by
  have r := J.back_here hv
  have f := J.back_supp hw
  have hp := J.sent h.good
  obtain ⟨s, hs, ht, hx⟩ := halo_near hp (h.supp hv hw)
  have pt := ht.map_nhds (h.mom s hs)
  have k := h.test.tracks _ r f
  simp only [back, tx_zero] at k
  have c := moveNear pt k
  have m := (tend_jac (J.tendZ _)).near hx
  have d := (m.map_nhds transposeL.continuous.continuousAt |>.map_nhds
    mulVecB.continuous.continuousAt).clm_apply c
  refine near_sub (d.congr ?_) (((ht.map_nhds (h.good.cont s hs)).prodMk pt).map_nhds
    J.sendAt_cd.snd.continuousAt)
  filter_upwards [(J.back_jet hp (h.supp hv hw) 1).cd, (h.test.jet_φ n rfl _ r f).cd,
    (tend_all (J.tendZ _) hx 1).cd] with i hb hf hz
  exact (J.cov_back (hf.differentiableAt (by norm_cast))
    (hb.differentiableAt (by decide)) (hz.differentiableAt (by decide))).symm

theorem shard : Shard ω Q false {n} D e b ξ c W := by
  have j (v : Hy (V 5)) (hv : (Q).Here v) (hw : Ev (v ∈ tsupport (W).r)) :=
    (J.back_jet (J.sent h.good) (h.supp hv hw)).mono_budget (Budget.base_le ω.poly)
  constructor
  · filter_upwards [h.test.launch, J.inv] with i hl hi y
    change w.q b (J.back _) = _
    rw [back_tx, hl]
    simp [start, hi.2 _]
  · exact fun _ => h.supp
  · exact fun _ => h.tracks
  · intro m hm v hv
    by_cases hw : Ev (v ∈ tsupport (W).r)
    · exact (j v hv hw _).comp_left (h.test.jet_r m hm _ (J.back_here hv)) (.const _)
    · exact .congr .zero (Profile.off hw)
  · intro m hm v hv
    by_cases hw : Ev (v ∈ tsupport (W).r)
    · exact (j v hv hw _).comp_left (h.test.jet_q m hm _ (J.back_here hv)) (.const _)
    · exact .congr .zero (off_q (Profile.off hw))
  · exact fun m hm v hv hw =>
      (j v hv hw _).comp_left (h.test.jet_φ m hm _ (J.back_here hv) (J.back_supp hw)) (.const _)
  · exact fun _ => h.supp_u
  · intro m hm u
    by_cases hu : ∃ x, Near (𝓝 x) u
    case neg => exact .congr .zero (h.off hu).1
    obtain ⟨x, hx⟩ := hu
    simp only [wave_u]
    exact ((tend_all (J.tendZ _) hx).mono_budget (Budget.base_le ω.poly) _).comp_left
      (h.test.jet_u m hm _) (.const _)
  · rintro _ rfl _
    exact h.error

theorem scaled_read {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Win : Window} {a r : Hy (ℝ → V 5)} {t : Hy ℝ}
    (hv : P.Halo (J.back v))
    (he : Ev (a t = v)) (ha : AllJetAt .base 1 a t)
    (hr : AllJetAt .base 1 r t) (hz : Ev (r t = 0))
    (hs : Ev (∀ s, J.back (a s) = J.back v + Win.L (J.back v) * r s))
    {f : Hy (V 5 → E)}
    (hc : Ev (ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) f (J.back v)))
    (hf : ∀ l : List (Fin 5), l.length ≤ n + 2 →
      Win.ScaledAt ω.sub 1 (pds l f) (J.back v)) :
    Trail ω.sub a t (n + 2) 1 (f ∘ J.back) := by
  have k := ((J.back_jet (J.sent h.good) (J.back_halo h.good hv)).congr_point
    (he.mono fun e => e.symm)).mono_budget (Budget.base_le ω.sub)
  have ha := ha.mono_budget (Budget.base_le ω.sub)
  refine Trail.comp ⟨?_, ?_, fun l hl => ?_⟩ (.of_all ha k)
  · exact (ha.comp_left k 0).cd.mono fun h => h.continuousAt
  · exact (hc.and he).mono fun ⟨h, e⟩ => by rw [Function.comp_apply, e]; exact h
  · exact ((hr.mono_budget (Budget.base_le ω.sub)).comp_left
      (AllJetAt.congr_point (hf l hl) (hz.mono fun e => e.symm))).congr
      (hs.mono fun e => Eventually.of_forall fun s => congrArg _ (e s))

theorem gentle {Win : Window} {a r : Hy (ℝ → V 5)} {t : Hy ℝ}
    (hv : P.Halo (J.back v))
    (hf : Rest ω Win {n} w (J.back v))
    (he : Ev (a t = v)) (ha : AllJetAt .base 1 a t)
    (hr : AllJetAt .base 1 r t) (hz : Ev (r t = 0))
    (hs : Ev (∀ s, J.back (a s) = J.back v + Win.L (J.back v) * r s)) :
    Gentle ω (n + 2) W a t := by
  refine ⟨(h.scaled_read hv he ha hr hz hs (h.test.jet_r n rfl _ hv.1).cd (hf.r n rfl)).jets,
    fun l hl hw => ?_⟩
  have s : Ev (J.back v ∈ tsupport w.r) :=
    J.back_supp ((hw.and he).mono fun ⟨hw, e⟩ => e ▸ hw)
  exact (h.scaled_read hv he ha hr hz hs (h.test.jet_φ n rfl _ hv.1 s).cd
    (fun l hl => hf.φ n rfl l hl s)).jets l hl

end Test
end Glass

/-! ## Changing chart for the equation, up to negligible coefficients -/

open Classical

def pushL (j : Jet2 X4) : LC ι ℂ →L[ℝ] LC ι ℂ :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun e => e.push j, fun _ _ => LC.add_push ..⟩, fun _ _ => LC.smul_push ..⟩

theorem pushL_cd {j} : ContDiffAt ℝ ∞ (pushL (ι := ι)) j := by
  let f x := pushL (ι := ι) x
  have e : pushL (ι := ι) = fun x => fderiv ℝ (f x) 0 :=
    funext fun x => (f x).hasFDerivAt.fderiv.symm
  rw [e]
  refine ContDiffAt.fderiv (n := ∞) ?_ contDiffAt_const (by decide)
  have h := (LC.push_cd (I := ι) (K := ℂ) (n := ∞)).contDiffAt.comp (j, (0 : LC ι ℂ))
      (contDiffAt_snd.prodMk contDiffAt_fst)
  exact h

theorem shift_tiny {M : Lens} {e f : Hy (X4 → LC ι ℂ)} {k : ℕ}
    (hg : M.Good u) (h : TinyJet ω k (e-f) (M.X u)) :
    TinyJet ω k (M.shift e-M.shift f) u := by
  have j := all_j2 hg.Z
  obtain ⟨o, ho⟩ := toLimit j.val
  have l := j.comp_left (.of_near (pushL_cd (ι := ι)) ho)
  have t := (l.mono_budget (Budget.base_le ω.poly) k).clm_apply (of_tiny h) (.const _)
  refine tiny_of ?_ (((hg.X.mono_budget (Budget.base_le ω.poly) k).comp_left t (.const _)).congr ?_)
  · simpa only [one_mul] using h.tiny
  · exact .of_forall (Eventually.of_forall fun x => (map_sub (pushL _) _ _).symm)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Wardrobe.modeled {M : Lens} {R : Profile E ι} {G W χ} {n : ℕ}
    {e : Hy (X4 → LC ι ℂ)} {F : Hy (Set X4)} (h : Wardrobe R M G W)
    (low : ∀ z : Hy (V 5), W.Low z → Ev (¬R.active (M.X (sp z))))
    (cover : ∀ z : Hy (V 5), P.Halo z → Ev (sp z ∈ F) →
       (W.Low z ∨ Allows ω W χ true z) ∧
       TinyJet ω (n + 2) (e - R.model ω) (M.X (sp z))) :
    Modeled ω P W χ {n} F ((R.fast M ω).physical ω (R.slow M G)) (M.shift e) := by
  rintro z hz hF _ rfl
  obtain ⟨c, f⟩ := cover z hz hF
  have g := h.chart z (Or.elim c (·.1) (·.1.1))
  have t := shift_tiny g f
  have j := jet_pre (x := z) (spCLM 4) (of_tiny t)
  rcases c with l | a
  · refine ⟨false, .inl (.inl l), tiny_of t.tiny (j.congr ?_)⟩
    filter_upwards [low z l, h.low z l, (g.X 0).cd] with i ha he hc
    have a : R.eval ω =ᶠ[𝓝 (M.X (sp z))] G := by
      filter_upwards [not_not.mp ha, he] with y hy he
      simp [eval, angle, hy, he]
    filter_upwards [continuous_sp.continuousAt.eventually
      (hc.continuousAt.eventually a.eventuallyEq_nhds)]
      with y hy
    have e : R.coat M G (sp y) = M.shift (R.model ω) (sp y) := by
      simp only [coat, Lens.shift, model, coeff, j2_congr hy]
    rw [physical_under, e]
    rfl
  · exact ⟨true, a, tiny_of t.tiny (j.congr (.of_forall (Eventually.of_forall
      fun y => by dsimp only; rw [physical_true]; rfl)))⟩

/-! ### Reference metric and compatibility in changed coordinates -/

variable {R : Profile E ι} {A : Principal} {y : X4}

/-- Matching at one point, rather than a neighborhood; includes limiting symmetry. -/
structure Mirror (C : Hy Principal) (A : Principal) (x : X4) : Prop where
  tends : TendsCAt 2 uf (@C) A x
  symm : ∀ᶠ z in uf ×ˢ 𝓝 x, (@C z.1 z.2).IsSymm
  symmetric : (A x).IsSymm

theorem mirrors {C : Hy Principal} (h : ∀ᶠ x in 𝓝 y, Mirror C A x) :
    Port.HJ.Matches C A y :=
  h.mono fun _ h => ⟨h.tends, h.symm⟩

structure Pointwise (R : Profile E ι) (A : Principal) (x : X4) : Prop where
  law : law R.F (R.p₀ x, R.g₀ x)
  primary : A =ᶠ[𝓝 x] fun y => R.F.a (R.p₀ y, R.g₀ y)
  p : TendsCAt ∞ uf (@R.p) R.p₀ x
  g : TendsCAt 2 uf (@R.g) R.g₀ x

theorem Standard.point (h : R.Standard A y) : ∀ᶠ x in 𝓝 y, Pointwise R A x := by
  have c := h.tends_p.self_of_nhds.contDiffAt.continuousAt.prodMk
    h.tends_g.self_of_nhds.contDiffAt.continuousAt
  filter_upwards [c.eventually (eventually_eventually_nhds.mpr h.law), h.primary.eventuallyEq_nhds,
    h.tends_p, h.tends_g] with x hx ha hp hg
  exact ⟨hx, ha, hp, hg⟩

theorem Pointwise.mirror (h : Pointwise R A x) : Mirror R.principal A x := by
  have t := (h.p.of_le (by decide)).prodMk h.g
  refine ⟨(t.andThen (h.law.self_of_nhds.1.1.of_le (by decide)).tendsCAt).congr
    (.of_forall fun _ => rfl) h.primary.symm,
    (t.tendsto.eventually h.law).mono (fun _ h => h.2), ?_⟩
  rw [h.primary.self_of_nhds]
  exact h.law.self_of_nhds.2

theorem Pointwise.sound [FiniteDimensional ℝ E] (h : Pointwise R A x) (hu : Near (𝓝 x) u)
    (hg : AllJetAt .base 1 R.g u) : Sound R.F u (R.col R.g) :=
  code_sound ((tend_all h.p hu).prodMk (all_j2 hg))
    ⟨_, (h.p.near hu).prodMk (h.g.near hu), h.law⟩

def metric (R : Profile E ι) (M : Lens) (G : Hy (X4 → ι → ℝ)) : Hy Principal :=
  fun x => (R.coat M G x).a

theorem metric_eq (M : Lens) :
    Eq (α := Hy Principal) (R.metric M R.g) (inChart M.X M.Z R.principal) := rfl

theorem metric_id :
    Eq (α := Hy Principal) (R.metric lensId R.g) R.principal := by
  rw [metric_eq]
  funext k x
  simp [inChart, lensId, jacmat_id]

theorem inChart_symm (X Z : X4 → X4) (h : (A (X z)).IsSymm) : (inChart X Z A z).IsSymm := by
  simp [inChart, Matrix.IsSymm, Matrix.transpose_mul, h.eq, mul_assoc]

theorem Mirror.chart {C : Hy Principal} (h : Mirror C A (J.X₀ z)) :
    Mirror (inChart J.X J.Z C) (inChart J.X₀ J.Z₀ A) z := by
  refine ⟨?_, ?_, inChart_symm _ _ h.symmetric⟩
  · exact ((J.tendX _).of_le (by decide)).andThen
      ((((tend_jac (J.tendZ _)).of_le (by decide)).prodMk h.tends).andThen
        ((contDiffAt_fst.matrix_mul contDiffAt_snd).matrix_mul
          contDiffAt_fst.matrix_transpose).tendsCAt)
  · exact ((tendsto_fst.prodMk ((J.tendX z).tendsto)).eventually h.symm).mono
      fun _ => inChart_symm _ _

theorem slow_lift (M : Lens) (G : Hy (X4 → ι → ℝ)) (C : Hy (Bool → Principal))
    (ht : Eq (α := Hy Principal) (C true) (R.metric M R.g))
    (hf : Eq (α := Hy Principal) (C false) (R.metric M G)) :
    Eq (α := Pair _) (R.slow M G).a (Port.HJ.lift C) := by
  funext k i z
  cases i
  · exact (congrFun (congrFun hf k) (sp z)).symm
  · exact (congrFun (congrFun ht k) (sp z)).symm

theorem near_pair {p q : Hy X4} {a b} {C : Hy (Mat 4 4)} {B}
    (hp : Near (𝓝 a) p) (hc : Near (𝓝 B) C) (hq : Near (𝓝 b) q) :
    Near (𝓝 (a ⬝ᵥ B *ᵥ b)) (p ⬝ᵥ C *ᵥ q) :=
 (hp.map_nhds (dotProductB (n := Fin 4)).continuous.continuousAt).clm_apply
   ((hc.map_nhds (mulVecB (m := Fin 4) (n := Fin 4)).continuous.continuousAt).clm_apply hq)

theorem near_unit {q : Hy ℝ} {a} (hq : Near (𝓝 a) q) (ha : a ≠ 0) : 1 ≲ q :=
  by_contra fun h => ha (hq.unique (near_zero_iff.mpr h))

/-! ### The regular-site adapter -/

open Port.HJ (flatWindow)

namespace Flat

theorem move_angle {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Budget} {r}
    {f : Hy (X4 × ℝ → F)} {θ : Hy ℝ} (hf : AllJetAt B r f (u, θ)) :
    AllJetAt B r (fun y : X4 × ℝ => f (u + y.1, y.2)) (0, θ) :=
  (AllJetAt.comp_add_left (x := (0, θ)) (u, 0)
      (hf.congr_point (.of_forall (by intro; ext <;> simp)))).congr
    (.of_forall (Eventually.of_forall (by rintro ⟨x, t⟩; simp)))

theorem recenter (h : R.Busy ω (sp v) (sp v) id 1 1) :
    R.Busy ω (sp v) 0 (screen lensId (flatWindow P) v) 1 1 := by
  have e : Eq (α := Hy _) (screen lensId (flatWindow P) v) (sp v + ·) := by
    funext k y
    change sp v + 1 * y = _
    rw [one_mul]
  rw [e]
  exact ⟨h.periodic, AllJetAt.comp_add_left _ (h.phase.congr_point (.of_forall (add_zero _).symm)),
    fun θ => move_angle (h.amp θ),
    AllJetAt.comp_add_left _ (h.eik.congr_point (.of_forall (add_zero _).symm)),
    h.del_cd, fun θ => move_angle (h.angle θ)⟩

variable {D : Set X4} {k : X4 → X4} {e : Hy (X4 → LC ι ℂ)} {n : ℕ}

structure Local (R : Profile E ι) (A : Principal) (ω : Scale) (D : Set X4) (k : X4 → X4)
    (n : ℕ) (e : Hy (X4 → LC ι ℂ)) (x : X4) : Prop where
  point : Pointwise R A x
  modeled (u : Hy X4) : Near (𝓝 x) u → TinyJet ω (n + 2) (e - R.model ω) u
  slow (u : Hy X4) : Near (𝓝 x) u → AllJetAt .base 1 R.g u
  active (u : Hy X4) : Near (𝓝 x) u → Ev (R.active u) →
    x ∈ D ∧ Near (𝓝 (k x)) (grad R.φ u) ∧ R.Busy ω u u id 1 1

structure Along (P : Passage) (R : Profile E ι) (A : Principal) (ω : Scale)
    (D : Set X4) (k : X4 → X4) (n : ℕ) (e : Hy (X4 → LC ι ℂ)) : Prop where
  good : P.Good
  mom : ∀ s ∈ Set.Icc 0 P.H, ContinuousAt P.p s
  clean : P.x 0 ∉ D
  trans : ∀ s ∈ Set.Icc 0 P.H, P.x s ∈ D → P.p s ⬝ᵥ A (P.x s) *ᵥ k (P.x s) ≠ 0
  path : ∀ s ∈ Set.Icc 0 P.H, Local R A ω D k n e (P.x s)

namespace Along

local notation "W" => flatWindow P

theorem ord : Ordinary P W := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem low (hv : (W).Low v) : False := ev_const.mp hv.2

variable (h : Along P R A ω D k n e)
include h

theorem lens (hv : P.Halo v) : lensId.Good (sp v) := by
  obtain ⟨_, _, _, hx⟩ := halo_near h.good hv
  exact ⟨.id (near_bdd hx), .id (near_bdd hx)⟩

variable [FiniteDimensional ℝ E]

theorem sound (hv : P.Halo v) : Sound R.F (sp v) (R.col R.g) := by
  obtain ⟨s, hs, _, hx⟩ := halo_near h.good hv
  exact (h.path s hs).point.sound hx ((h.path s hs).slow _ hx)

theorem all (hv : P.Halo v) : AllJetAt .base 1 (R.coat lensId R.g) (sp v) :=
  (h.sound hv).op (all_j2 (h.lens hv).Z)

theorem wardrobe : Wardrobe R lensId R.g W where
  normal := ord.normal
  chart _ := h.lens
  under _ := h.sound
  low _ l := (low l).elim
  gap v _ := by
    refine ⟨0, ?_, ?_, ?_⟩
    · change _ ≲ 1
      ugrow []
    · ugrow []
    · simp only [sub_self]
      exact .zero
  aligned v hv i j := by
    have a := (h.all hv.1).fst.map (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    have z : Eq (α := Hy _) (@zmap W v) (sp v + ·) := by
      funext m y
      change sp v + 1 * y = _
      rw [one_mul]
    rw [z]
    simp only [Window.slen, flatWindow, Pi.one_apply, one_mul, div_one]
    exact AllJetAt.comp_add_left _ (a.congr_point (.of_forall (add_zero _).symm))

omit [FiniteDimensional ℝ E] in
theorem quiet {s} (hs : s ∈ Set.Icc 0 P.H) (hd : P.x s ∉ D)
    (hv : P.Halo v) (ht : Near (𝓝 s) (v 0)) :
    Ev (¬ R.active (sp v)) := by
  have hx := moveNear (ht.map_nhds (h.good.cont s hs)) hv.2
  exact ev_not.mpr fun a => hd ((h.path s hs).active _ hx a).1

theorem signal : Signal ω P W ω.a (R.slow lensId R.g) (R.fast lensId ω) := by
  refine h.wardrobe.signal (fun _ l => (low l).elim) ?_ ?_
  · exact fun _ hv he => h.quiet ⟨le_rfl, h.good.pos.le⟩ h.clean hv.1
      ((Near.const _).congr (he.mono fun e => e.symm))
  · intro v hv ha
    obtain ⟨s, hs, ht, hx⟩ := halo_near h.good hv.1
    obtain ⟨hd, hk, b⟩ := (h.path s hs).active _ hx ha
    refine ⟨recenter b, ?_⟩
    change 1 ≲ 1 * (P.p (v 0) ⬝ᵥ R.metric lensId R.g (sp v) *ᵥ grad R.φ (sp v))
    simp only [one_mul, metric_id]
    exact near_unit (near_pair (ht.map_nhds (h.mom s hs))
      ((h.path s hs).point.mirror.tends.near hx) hk) (h.trans s hs hd)

theorem modeled : Modeled ω P W (fun _ => 1) {n} Set.univ
    ((R.fast lensId ω).physical ω (R.slow lensId R.g)) e := by
  rw [←shift_id e]
  refine h.wardrobe.modeled (fun _ l => (low l).elim) ?_
  intro v hv _
  obtain ⟨s, hs, _, hx⟩ := halo_near h.good hv
  exact ⟨Or.inr (ord.allows _ hv), (h.path s hs).modeled _ hx⟩

end Along

theorem launch {u : Hy X4} (hu : Near (𝓝 p) u) : Launch 0 x p (fun y => u ⬝ᵥ y) := by
  have t := ((tendsCAt_const hu).prodMk (tendsCAt_id (n := ∞) (x := x))).andThen
    (contDiffAt_fst.dotProduct contDiffAt_snd).tendsCAt
  refine ⟨⟨fun y => p ⬝ᵥ y, t.of_le (by decide), ?_, ?_⟩,
    fun _ hy => tend_all t (near_iff.mpr hy)⟩
  · exact congrFun (Glass.grad_plane p) _
  · change ‖fderiv ℝ (grad _) x‖ ≤ _
    simp [Glass.grad_plane]

variable [FiniteDimensional ℝ E]

theorem regular [Crossing] [Port.HJ.FlatAPI]
    (hr : R.Standard A y) (ha : R.Attested ω n Set.univ e y)
    (h : R.Regular ω D k y) : RegularCriterion ω A D k n e y := by
  have l : ∀ᶠ x in 𝓝 y, Local R A ω D k n e x := by
    filter_upwards [hr.point, ha, h] with x p a r
    refine ⟨p, fun u hu => a u (near_iff.mp hu) (.of_forall trivial),
      fun u hu => (r u (near_iff.mp hu)).1, fun u hu ac => ?_⟩
    obtain ⟨d, k, b⟩ := (r u (near_iff.mp hu)).2 ac
    exact ⟨d, near_iff.mpr k, b⟩
  obtain ⟨d, hd, dl⟩ := Metric.eventually_nhds_iff.mp l
  intro p
  obtain ⟨g, hg, flat⟩ := Port.HJ.FlatAPI.flat (mirrors (hr.point.mono fun _ h => h.mirror)) p 0
  refine ⟨min d g, lt_min hd hg, ?_⟩
  intro P hp ht hH close clean trans τ b q c hb hq hc
  have a : Along P R A ω D k n e :=
    ⟨hp, fun s hs => (ht s hs).2.continuousAt, clean, trans,
     fun s hs => dl (lt_of_lt_of_le (close s hs).1 (min_le_left ..))⟩
  obtain ⟨cx, cp⟩ := close 0 ⟨le_rfl, hp.pos.le⟩
  have j (v : Hy (V 5)) (hv : P.Halo v) : AllJetAt .base 1 R.principal (sp v) := by
    rw [← metric_id]
    exact (a.all hv).fst
  have ready := flat P hp ht (lt_min_iff.mp cx).2 (lt_min_iff.mp cp).2
    (hH.trans (min_le_right ..)) j
  have route : Passable (flatWindow P) P (R.slow lensId R.g).a (fun x => q ⬝ᵥ x) ω.sub c := by
    rw [slow_lift _ _ (fun _ => R.principal) metric_id.symm metric_id.symm]
    exact ready _ (launch (near_iff.mpr hq)) _ _ hc
  have o := Along.ord (P := P)
  obtain ⟨w, hw, _, rest⟩ := Crossing.build (τ := τ) hb hc hp o.normal (fun _ => o.flat)
    a.wardrobe.background route a.signal o.patch a.modeled
  refine ⟨w, hw, fun s hs hD v hv ht => ?_⟩
  by_cases hm : Ev (v ∈ tsupport w.r)
  case neg => exact clean_of_out hm
  have g := hw.supp v hv hm
  have ns : Near (𝓝 s) (v 0) := near_iff.mpr (by ugrow [ht])
  exact (rest v g (o.to_band g) (a.quiet hs hD g ns)).clean .rfl

end Flat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Profile

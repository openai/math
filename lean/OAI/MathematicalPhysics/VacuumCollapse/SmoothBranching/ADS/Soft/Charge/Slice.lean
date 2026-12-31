module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.AlgebraSymmetries
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoCartanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyIBP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsChargeSymphony
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraEuler
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# The symplectic pairing, via slice calculus

Moment current and Stokes' theorem for exterior forms on time slabs.
Elementary rules for integration and L² bounds on slices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix PolyFamily VRing

open Set
open Filter hiding map₂
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open MeasureTheory
open scoped Real

abbrev H := {q : S3 | 0 ≤ S3.z q}
abbrev μ := area3.restrict H
abbrev slice (t : ℝ) := iSlab ({t} : Set ℝ)

theorem on_slice {t : ℝ} {q : S3} (h : q ∈ H) : (t, q) ∈ slice t := ⟨rfl, h⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {t : ℝ} {f : ESU → E} {g : ESU → F}

theorem continuous_slice (hf : ContinuousOn f (slice t)) :
    ContinuousOn (fun q => f (t, q)) H :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => on_slice h)

theorem integrable_slice (hf : ContinuousOn f (slice t)) :
    Integrable (fun q => f (t, q)) μ :=
  (continuous_slice hf).integrableOn_compact S3.compact_hemi

theorem aeH : ∀ᵐ q ∂μ, q ∈ H := ae_restrict_mem S3.measurableSet_hemi

theorem north_lpNorm (hf : ContinuousOn f (slice t)) :
    northL2 t f = lpNorm (fun q => f (t, q)) 2 μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp)
    (integrable_slice hf).aestronglyMeasurable]
  simp [northL2, Real.sqrt_eq_rpow]

theorem north_nonneg : 0 ≤ northL2 t f := Real.sqrt_nonneg _

theorem north_sq : northL2 t f ^ 2 = ∫ q, ‖f (t, q)‖ ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem north_le {C : ℝ} (hC : 0 ≤ C) (hg : ContinuousOn g (slice t))
    (h : ∀ p ∈ slice t, ‖f p‖ ≤ C * ‖g p‖) :
    northL2 t f ≤ C * northL2 t g := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hC north_nonneg)
  rw [mul_pow, north_sq, north_sq, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_slice (hg.norm.pow 2)).const_mul _) (aeH.mono fun q hq => ?_)
  dsimp only
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h _ (on_slice hq)) _

theorem memLp_slice (hf : ContinuousOn f (slice t)) :
    MemLp (fun q => f (t, q)) 2 μ := by
  rw [← integrable_norm_rpow_iff (integrable_slice hf).aestronglyMeasurable (by simp) (by simp)]
  simpa using integrable_slice (hf.norm.pow 2)

theorem north_add {k : ESU → E} (hf : ContinuousOn f (slice t))
    (hk : ContinuousOn k (slice t)) :
    northL2 t (f + k) ≤ northL2 t f + northL2 t k := by
  rw [north_lpNorm (hf.add hk), north_lpNorm hf, north_lpNorm hk]
  exact lpNorm_add_le (memLp_slice hf) (by norm_num)

theorem product_le (hf : ContinuousOn f (slice t)) (hg : ContinuousOn g (slice t)) :
    (∫ q, ‖f (t, q)‖ * ‖g (t, q)‖ ∂μ) ≤ northL2 t f * northL2 t g := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := fun q => ‖f (t, q)‖)
    (g := fun q => ‖g (t, q)‖) Real.HolderConjugate.two_two (.of_forall fun _ => norm_nonneg _)
    (.of_forall fun _ => norm_nonneg _)
    (by simpa using (memLp_slice hf).norm) (by simpa using (memLp_slice hg).norm)
  simpa [northL2, Real.sqrt_eq_rpow] using h

/-! ## Slab calculus -/

variable [NormedSpace ℝ E] [NormedSpace ℝ F] {I J : Set ℝ}

def Reg (I : Set ℝ) (f : ESU → E) := ∀ p ∈ iSlab I, CmAt ESU ∞ f p

theorem Reg.cont (h : Reg I f) : ContinuousOn f (iSlab I) :=
  fun _ hp => (h _ hp).continuousAt.continuousWithinAt

theorem Reg.on (h : Reg I f) (hJ : J ⊆ I) : Reg J f :=
  fun _ hp => h _ ⟨hJ hp.1, hp.2⟩

theorem Reg.atSlice (h : Reg I f) (ht : t ∈ I) : Reg {t} f :=
  h.on (singleton_subset_iff.mpr ht)

theorem Reg.one (h : Reg I f) {p : ESU} (hp : p ∈ iSlab I) : CmAt ESU 1 f p :=
  (h _ hp).of_le (by decide)

theorem Reg.add {k : ESU → E} (h : Reg I f) (hk : Reg I k) : Reg I (f + k) :=
  fun _ hp => (h _ hp).add (hk _ hp)

theorem Reg.sub {k : ESU → E} (h : Reg I f) (hk : Reg I k) : Reg I (f - k) :=
  fun _ hp => (h _ hp).sub (hk _ hp)

theorem Reg.smul (h : Reg I f) (c : ℝ) : Reg I (c • f) :=
  fun _ hp => cmAt_const.smul (h _ hp)

theorem Reg.map [FiniteDimensional ℝ E] (h : Reg I f)
    {u : E → F} (hu : IsLinearMap ℝ u) : Reg I (fun p => u (f p)) :=
  fun _ hp => (h _ hp).postcomp (LinearMap.toContinuousLinearMap hu.mk').contDiff.contDiffAt

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E → F → G}

def bil (hb : IsBilinearMap ℝ B) : E →L[ℝ] F →L[ℝ] G :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp hb.toLinearMap).toContinuousLinearMap

theorem Reg.map₂ (h : Reg I f) (hk : Reg I g)
    (hb : IsBilinearMap ℝ B) : Reg I (fun p => B (f p) (g p)) :=
  fun _ hp => (h _ hp).bilin (hk _ hp) (bil hb)

theorem bil_bound (hb : IsBilinearMap ℝ B) (x : E) (y : F) :
    ‖B x y‖ ≤ ‖bil hb‖ * (‖x‖ * ‖y‖) := by
  rw [← mul_assoc]
  exact (bil hb).le_opNorm₂ _ _
end

abbrev TA := Frm TAlg
abbrev TB := Two TAlg
abbrev D₁ := connDiff
abbrev D₂ := connDiff₂

variable {a : ESU → TA} {b : ESU → TB}

structure Wire (I : Set ℝ) (a : ESU → TA) : Prop where
  reg : Reg I a
  wall : ∀ p ∈ iSlab I, ESU.z p = 0 → pull₁ (tangent p) (a p) = 0

theorem Wire.add {c : ESU → TA} (h : Wire I a) (k : Wire I c) : Wire I (a+c) where
  reg := h.reg.add k.reg
  wall p hp hz := by rw [Pi.add_apply, (Sym.pull₁_lin _).map_add, h.wall p hp hz,
    k.wall p hp hz, zero_add]

theorem Wire.sub {c : ESU → TA} (h : Wire I a) (k : Wire I c) : Wire I (a-c) where
  reg := h.reg.sub k.reg
  wall p hp hz := by rw [Pi.sub_apply, (Sym.pull₁_lin _).map_sub, h.wall p hp hz,
    k.wall p hp hz, sub_zero]

theorem Wire.smul (h : Wire I a) (k : ℝ) : Wire I (k • a) where
  reg := h.reg.smul k
  wall p hp hz := by rw [Pi.smul_apply, (Sym.pull₁_lin _).map_smul, h.wall p hp hz,
    smul_zero]

theorem A₁lin : IsLinearMap ℝ (w11 TAlg.br ESU.A₀) := by poly_fam
theorem A₂lin : IsLinearMap ℝ (w12 TAlg.br ESU.A₀) := by poly_fam

section
variable [GeoExterior]

theorem Reg.d₁ (h : Reg I a) : Reg I (D₁ a) :=
  Reg.add (fun _ hp => GeoExterior.cmAt_Ed₁ le_rfl (h _ hp)) (h.map A₁lin)

theorem Reg.d₂ (h : Reg I b) : Reg I (D₂ b) :=
  Reg.add (fun _ hp => GeoExterior.cmAt_Ed₂ le_rfl (h _ hp)) (h.map A₂lin)

variable {p : ESU} {c : ESU → TA} {d : ESU → TB}

theorem d₁_add (h : CmAt ESU 1 a p) (k : CmAt ESU 1 c p) :
    D₁ (a+c) p = D₁ a p + D₁ c p := by
  unfold D₁ connDiff
  rw [GeoExterior.Ed₁_add h k, Pi.add_apply, A₁lin.map_add]
  abel

theorem d₁_sub (h : CmAt ESU 1 a p) (k : CmAt ESU 1 c p) :
    D₁ (a-c) p = D₁ a p - D₁ c p := by
  rw [eq_sub_iff_add_eq, ← d₁_add (a := a-c) (h.sub k) k, sub_add_cancel]

theorem d₁_smul (h : CmAt ESU 1 a p) (r : ℝ) : D₁ (r • a) p = r • D₁ a p := by
  unfold D₁ connDiff
  rw [Pi.smul_apply, A₁lin.map_smul, smul_add, add_left_inj]
  rw [show r • a = (fun x i => r • a x i) from rfl]
  exact GeoExterior.Ed₁_linear (b := (r • ·)) (by poly_fam) h

theorem d₂_add (h : CmAt ESU 1 b p) (k : CmAt ESU 1 d p) :
    D₂ (b+d) p = D₂ b p + D₂ d p := by
  unfold D₂ connDiff₂
  rw [GeoExterior.Ed₂_add h k, Pi.add_apply, A₂lin.map_add]
  abel

theorem d₂_sub (h : CmAt ESU 1 b p) (k : CmAt ESU 1 d p) :
    D₂ (b-d) p = D₂ b p - D₂ d p := by
  rw [eq_sub_iff_add_eq, ← d₂_add (b := b-d) (h.sub k) k, sub_add_cancel]

theorem d₂_smul (h : CmAt ESU 1 b p) (r : ℝ) : D₂ (r • b) p = r • D₂ b p := by
  unfold D₂ connDiff₂
  rw [Pi.smul_apply, A₂lin.map_smul, smul_add, add_left_inj]
  rw [show r • b = (fun x => map₂ (r • ·) (b x)) from rfl]
  exact GeoExterior.Ed₂_linear (b := (r • ·)) (by poly_fam) h
end

/-! ## Currents -/

def slicePair (t : ℝ) (a : ESU → TA) (b : ESU → TB) : ℝ :=
  ∫ q, moment (a (t, q)) (b (t, q)) 0 ∂μ

section
variable [PairingAPI]

theorem reg_moment (h : Reg I a) (g : Reg I b) :
    Reg I (fun p => moment (a p) (b p)) :=
  h.map₂ g PairingAPI.moment_bil

theorem int_moment (h : Reg {t} a) (g : Reg {t} b) :
    Integrable (fun q => moment (a (t, q)) (b (t, q)) 0) μ :=
  integrable_slice ((continuous_apply 0).comp_continuousOn (reg_moment h g).cont)

variable {c : ESU → TA} {d : ESU → TB}
namespace slicePair

theorem add_left (h : Reg {t} a) (k : Reg {t} c) (g : Reg {t} b) :
    slicePair t (a+c) b = slicePair t a b + slicePair t c b := by
  simp only [slicePair, Pi.add_apply, PairingAPI.moment_bil.add_left]
  exact integral_add (int_moment h g) (int_moment k g)

theorem add_right (h : Reg {t} a) (g : Reg {t} b) (k : Reg {t} d) :
    slicePair t a (b+d) = slicePair t a b + slicePair t a d := by
  simp only [slicePair, Pi.add_apply, PairingAPI.moment_bil.add_right]
  exact integral_add (int_moment h g) (int_moment h k)

theorem sub_left (h : Reg {t} a) (k : Reg {t} c) (g : Reg {t} b) :
    slicePair t (a-c) b = slicePair t a b - slicePair t c b := by
  rw [eq_sub_iff_add_eq, ← add_left (h.sub k) k g, sub_add_cancel]

theorem sub_right (h : Reg {t} a) (g : Reg {t} b) (k : Reg {t} d) :
    slicePair t a (b-d) = slicePair t a b - slicePair t a d := by
  rw [eq_sub_iff_add_eq, ← add_right h (g.sub k) k, sub_add_cancel]

variable (t a b)

theorem smul_left (r : ℝ) : slicePair t (r • a) b = r * slicePair t a b := by
  simp only [slicePair, Pi.smul_apply, PairingAPI.moment_bil.smul_left,
    smul_eq_mul, integral_const_mul]

theorem smul_right (r : ℝ) : slicePair t a (r • b) = r * slicePair t a b := by
  simp only [slicePair, Pi.smul_apply, PairingAPI.moment_bil.smul_right,
    smul_eq_mul, integral_const_mul]

end slicePair
end

/-! ## Stokes -/

/-- Outward normal at the equator, in frame slots. -/
def normal (u : S2) : V 4 := vecT 0 u.val

def rim (t : ℝ) (u : S2) : ESU := (t, S3.equator u)

theorem z_rim (t u) : ESU.z (rim t u) = 0 := rfl

theorem rim_mem {t : ℝ} (h : t ∈ I) (u) : rim t u ∈ iSlab I :=
  ⟨h, (z_rim _ _).ge⟩

theorem inward (t u) : (ESU.I₀ (rim t u)).n = - normal u := by
  funext i
  change vecT 0 (-S3.xyz (S3.equator u)) i = _
  cases i using Fin.cases <;> simp [S3.xyz_equator, normal, vecT_succ]

section
variable [GeoExterior]

theorem ed_project {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {f : ESU → X} {b : X → ℝ} {p}
    (hf : CmAt ESU 1 f p) (h : IsLinearMap ℝ b) (i) :
    Ederiv i (fun p => b (f p)) p = b (Ederiv i f p) :=
  congrFun (GeoExterior.Ed_linear h hf) i

theorem Ed₃_eq {f : ESU → Tri ℝ} {p} (hf : CmAt ESU 1 f p) :
    Ed₃ f p = ∑ i, Ederiv i (fun p => f p i) p := by
  rw [Ed₃, d₃, sum4_eq]
  exact Finset.sum_congr rfl fun i _ =>
    (ed_project (b := fun x => x i) hf (by poly_fam) i).symm

theorem stokes₃ {s t : ℝ} (hst : s ≤ t) {f : ESU → Tri ℝ}
    (hf : Reg (Icc s t) f)
    (hf₀ : ∀ x ∈ Icc s t, ∀ u, (ESU.I₀ (rim x u)).n ⬝ᵥ f (rim x u) = 0) :
    (∫ p, Ed₃ f p ∂iSlabVol (Icc s t)) =
      (∫ q, f (t, q) 0 ∂μ) - ∫ q, f (s, q) 0 ∂μ := by
  have h := integral_Ediv_iSlab (f := fun i p => f p i) hst
    (fun i _ hp => (hf.one hp).apply i)
  rw [intervalIntegral.integral_of_le hst,
    setIntegral_eq_zero_of_forall_eq_zero (t := Ioc s t) ?_, add_zero] at h
  · refine Eq.trans ?_ h
    exact setIntegral_congr_fun (SlabLaw.compact_half isCompact_Icc).measurableSet
      (fun p hp => Ed₃_eq (hf.one hp))
  · intro x hx
    refine (integral_congr_ae (g := fun _ => (0:ℝ)) (.of_forall fun u => ?_)).trans (by simp)
    have g := hf₀ x (Ioc_subset_Icc_self hx) u
    rw [inward, neg_dotProduct, neg_eq_zero, dotProduct, Fin.sum_univ_succ] at g
    simpa [normal, vecT_succ, rim] using g

theorem slicePair_change [PairingAPI] [EulerLagrangeAPI] {s t : ℝ} (hst : s ≤ t)
    (h : Wire (Icc s t) a) (g : Reg (Icc s t) b) :
    slicePair t a b - slicePair s a b =
      ∫ p, pair22 (D₁ a p) (b p) - w13 algPair (a p) (D₂ b p) ∂iSlabVol (Icc s t) := by
  have H := stokes₃ hst (reg_moment h.reg g)
    (fun x hx u => Sym.vanishes_moment (z_rim x u)
      (h.wall _ (rim_mem hx u) (z_rim x u)) _)
  refine H.symm.trans ?_
  exact setIntegral_congr_fun (SlabLaw.compact_half isCompact_Icc).measurableSet
    (fun p hp => EulerLagrangeAPI.Ed₃_moment (h.reg.one hp) (g.one hp))

theorem Ed₂_eq {f : ESU → Two ℝ} {p} (hf : CmAt ESU 1 f p) :
    Ed₂ f p 0 = ∑ i : Fin 3, Ederiv i.succ (fun p => (f p).2 i) p := by
  refine Eq.trans (b := ∑ i : Fin 3, (Ederiv i.succ f p).2 i) ?_
    (Finset.sum_congr rfl fun i _ => (ed_project (b := fun x => x.2 i) hf (by poly_fam) i.succ).symm)
  rw [Ed₂, Fin.sum_univ_three]
  vring

def flux (u : S2) (f : Two ℝ) : ℝ := ∑ i, u.val i • f.2 i

theorem stokes₂ {f : ESU → Two ℝ} (hf : Reg {t} f) :
    (∫ q, Ed₂ f (t, q) 0 ∂μ) = ∫ u, flux u (f (rim t u)) ∂area2 := by
  refine Eq.trans ?_ (integral_Qdiv_half (f := fun i q => (f (t, q)).2 i)
    (fun i q hq => (((hf.one (on_slice hq)).slice_right S3.reg).snd).apply i))
  refine setIntegral_congr_fun S3.measurableSet_hemi fun q hq => ?_
  have h := hf.one (on_slice hq)
  exact (Ed₂_eq h).trans (Finset.sum_congr rfl fun i _ =>
    Ederiv_space (h.snd.apply i) i)

end

section
variable [PairingAPI] [GeoExterior] [EulerLagrangeAPI]

def pairCost : ℝ :=
  max 1 (max ‖bil PairingAPI.pair22_bil‖ ‖bil PairingAPI.pair13_bil‖)

omit [GeoExterior] [EulerLagrangeAPI] in
theorem pairCost_pos : 0 < pairCost := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

open SlabLaw in
theorem slicePair_bound (h : Wire (Icc (t-1) t) a) (g : Reg (Icc (t-1) t) b) {K : ℝ}
    (cost : ∀ u ∈ Icc (t-1) t,
      northL2 u (D₁ a) * northL2 u b + northL2 u a * northL2 u (D₂ b) ≤ K) :
    |slicePair t a b - slicePair (t-1) a b| ≤ pairCost * K := by
  let x p := pair22 (D₁ a p) (b p) - w13 algPair (a p) (D₂ b p)
  have hx : Reg (Icc (t-1) t) x :=
    (h.reg.d₁.map₂ g PairingAPI.pair22_bil).sub
      (h.reg.map₂ g.d₂ PairingAPI.pair13_bil)
  have hi : Integrable x ((volume.restrict (Icc (t-1) t)).prod μ) := by
    rw [← iSlabVol_eq_prod]
    exact hx.cont.integrableOn_compact (SlabLaw.compact_half isCompact_Icc)
  rw [slicePair_change (by linarith) h g, iSlabVol_eq_prod, integral_prod _ hi, ← Real.norm_eq_abs]

  refine (norm_setIntegral_le_of_norm_le_const (C := pairCost*K) (by simp) ?_).trans (by simp)
  intro t ht
  have h₁ := (h.reg.d₁.atSlice ht).cont
  have h₂ := (h.reg.atSlice ht).cont
  have h₃ := (g.atSlice ht).cont
  have h₄ := (g.d₂.atSlice ht).cont
  have i₁ := integrable_slice (h₁.norm.mul h₃.norm)
  have i₂ := integrable_slice (h₂.norm.mul h₄.norm)
  refine (norm_integral_le_of_norm_le ((i₁.add i₂).const_mul pairCost)
    (.of_forall fun q => ?_)).trans ?_
  · dsimp only [x, Pi.add_apply]
    rw [mul_add]
    refine (norm_sub_le ..).trans (add_le_add
      ((bil_bound PairingAPI.pair22_bil ..).trans ?_)
      ((bil_bound PairingAPI.pair13_bil ..).trans ?_))
    · exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) (by positivity)
    · exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) (by positivity)
  · rw [integral_const_mul, integral_add' i₁ i₂]
    exact mul_le_mul_of_nonneg_left ((add_le_add (product_le h₁ h₃) (product_le h₂ h₄)).trans
      (cost t ht)) pairCost_pos.le
end

/-! ## Covariant pullback

Pull back forms using the parallel trivialization. This commutes
with the covariant exterior derivative.
-/

abbrev fr := frJac ESU ESU ESU.frame ESU.coframe

section
open ESU

theorem patch (p : ESU) :
    ∃ (g : V 4 → ESU) (x : V 4), CdAt (flat 4) ESU ∞ g x ∧ g x = p ∧
      frameJac g x * frame p = 1 := by
  refine ⟨_, _, cdAt_chart_symm (reg _) (ESU.mem p), (ESU.chart p).left_inv (ESU.mem p), ?_⟩
  rw [frameJac, jac_chart_symm, Matrix.mul_one, (ESU.chart p).left_inv (ESU.mem p)]
  exact isDFrame.co_fr p

variable {f : ESU → ESU} {p : ESU}

theorem fr_comp {g : V 4 → ESU} {x} (hg : CdAt (flat 4) ESU ∞ g x)
    (hf : CdAt ESU ESU ∞ f (g x)) :
    ∀ᶠ y in 𝓝 x, frameJac (f ∘ g) y = fr f (g y) * frameJac g y := by
  have hl : (1 : ℕ∞ω) ≤ ∞ := by decide
  filter_upwards [(hg.of_le hl).eventually reg_flat reg (by simp),
    hg.continuousAt.eventually ((hf.of_le hl).eventually reg reg (by simp))]
    with y h₁ h₂
  unfold frameJac fr frJac
  rw [jac_comp _ h₂ h₁, Matrix.mul_assoc _ (frame _), ← Matrix.mul_assoc (frame _),
    isDFrame.fr_co, Matrix.one_mul, Matrix.mul_assoc]
  rfl

theorem cm_fr (h : CdAt ESU ESU ∞ f p) : CmAt ESU ∞ (fr f) p :=
  h.frJac isDFrame isDFrame (by simp)

theorem parts_congr {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b : V 4 → X} {x} (h : a =ᶠ[𝓝 x] b) : parts a x = parts b x := by
  funext i
  rw [parts, parts, pd, pd, h.fderiv_eq]

theorem cd_pull1 : ContDiff ℝ ∞ (fun x : Mat 4 4 × TA => pull₁ x.1 x.2) := by poly_fam
theorem cd_pull2 : ContDiff ℝ ∞ (fun x : Mat 4 4 × TB => pull₂ x.1 x.2) := by poly_fam

variable [GeoExterior]

theorem fr_one {c : ESU → TA} (hf : CdAt ESU ESU ∞ f p)
    (ha : CmAt ESU 1 a (f p)) (hc : CmAt ESU 1 c p)
    (e : ∀ q, c q = pull₁ (fr f q) (a (f q))) :
    Ed₁ c p = pull₂ (fr f p) (Ed₁ a (f p)) := by
  obtain ⟨g, x, hg, rfl, he⟩ := patch p
  have hl : (2 : ℕ∞ω) ≤ ∞ := by decide
  have ha' : CmAt ESU 1 a ((f ∘ g) x) := ha
  have h : pull₂ (frameJac g x) (Ed₁ c (g x)) =
      pull₂ (frameJac (f ∘ g) x) (Ed₁ a ((f ∘ g) x)) := by
    rw [← parts_pull₁_frameJac hc (hg.of_le hl),
      ← parts_pull₁_frameJac ha' ((hf.comp _ hg).of_le hl)]
    refine congrArg _ (parts_congr ?_)
    filter_upwards [fr_comp hg hf] with y hy
    rw [hy, pull₁_mul, e]; rfl
  rw [(fr_comp hg hf).self_of_nhds, pull₂_mul] at h
  replace h := congrArg (pull₂ (frame (g x))) h
  rw [← pull₂_mul, ← pull₂_mul, he, pull₂_one, pull₂_one] at h
  exact h

theorem fr_two {a : ESU → TB} {c : ESU → TB} (hf : CdAt ESU ESU ∞ f p)
    (ha : CmAt ESU 1 a (f p)) (hc : CmAt ESU 1 c p)
    (e : ∀ q, c q = pull₂ (fr f q) (a (f q))) :
    Ed₂ c p = pull₃ (fr f p) (Ed₂ a (f p)) := by
  obtain ⟨g, x, hg, rfl, he⟩ := patch p
  have hl : (2 : ℕ∞ω) ≤ ∞ := by decide
  have ha' : CmAt ESU 1 a ((f ∘ g) x) := ha
  have h : pull₃ (frameJac g x) (Ed₂ c (g x)) =
      pull₃ (frameJac (f ∘ g) x) (Ed₂ a ((f ∘ g) x)) := by
    rw [← parts_pull₂_frameJac hc (hg.of_le hl),
      ← parts_pull₂_frameJac ha' ((hf.comp _ hg).of_le hl)]
    refine congrArg _ (parts_congr ?_)
    filter_upwards [fr_comp hg hf] with y hy
    rw [hy, pull₂_mul, e]; rfl
  rw [(fr_comp hg hf).self_of_nhds, pull₃_mul] at h
  replace h := congrArg (pull₃ (frame (g x))) h
  rw [← pull₃_mul, ← pull₃_mul, he, pull₃_one, pull₃_one] at h
  exact h

end

open ESU

open Module in
theorem cm_clm [FiniteDimensional ℝ E] {L : ESU → E →L[ℝ] F}
    (h : ∀ x, Cm ESU ∞ (fun p => L p x)) : Cm ESU ∞ L := by
  -- as in mathlib contDiffOn_clm_apply
  let ι := Fin (finrank ℝ E)
  let e : E ≃L[ℝ] (ι → ℝ) := ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ).symm
  let Φ := (e.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing ι)
  rw [← Function.id_comp L, ← Φ.symm_comp_self, Function.comp_assoc]
  intro p
  exact (cmAt_pi.mpr fun i => h _ p).postcomp Φ.symm.contDiff.contDiffAt

variable [GeoCart]

def m₁ (L : TAlg ≃ₗ[ℝ] TAlg) : TA →L[ℝ] TA :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a i => L (a i)
      map_add' := fun _ _ => funext fun _ => L.map_add _ _
      map_smul' := fun _ _ => funext fun _ => L.map_smul _ _ }

def m₂ (L : TAlg ≃ₗ[ℝ] TAlg) : TB →L[ℝ] TB :=
  LinearMap.toContinuousLinearMap
    { toFun := map₂ L
      map_add' := fun _ _ => Prod.ext (funext fun _ => L.map_add _ _) (funext fun _ => L.map_add _ _)
      map_smul' := fun _ _ => Prod.ext (funext fun _ => L.map_smul _ _) (funext fun _ => L.map_smul _ _) }

omit [GeoCart] in
theorem m₁_cancel (L) (x : TA) : m₁ L (m₁ L.symm x) = x :=
  funext fun _ => L.apply_symm_apply _

omit [GeoCart] in
theorem m₂_cancel (L) (x : TB) : m₂ L (m₂ L.symm x) = x :=
  Prod.ext (funext fun _ => L.apply_symm_apply _) (funext fun _ => L.apply_symm_apply _)

theorem cm_m₁ : Cm ESU ∞ (fun p => m₁ (GeoCart.par p)) :=
  cm_clm fun _ => cm_pi.mpr fun _ => cm_par _

theorem cm_m₁' : Cm ESU ∞ (fun p => m₁ (GeoCart.par p).symm) :=
  cm_clm fun _ => cm_pi.mpr fun _ => cm_par_symm _

theorem cm_m₂ : Cm ESU ∞ (fun p => m₂ (GeoCart.par p)) :=
  cm_clm fun _ => (cm_pi.mpr fun _ => cm_par _).prodMk (cm_pi.mpr fun _ => cm_par _)

theorem cm_m₂' : Cm ESU ∞ (fun p => m₂ (GeoCart.par p).symm) :=
  cm_clm fun _ => (cm_pi.mpr fun _ => cm_par_symm _).prodMk (cm_pi.mpr fun _ => cm_par_symm _)

def carry₁ (p q : ESU) (L : Mat 4 4) (x : TA) : TA :=
  m₁ (GeoCart.par p).symm (pull₁ L (m₁ (GeoCart.par q) x))

def carry₂ (p q : ESU) (L : Mat 4 4) (x : TB) : TB :=
  m₂ (GeoCart.par p).symm (pull₂ L (m₂ (GeoCart.par q) x))

def carry₃ (p q : ESU) (L : Mat 4 4) (x : TA) : TA :=
  m₁ (GeoCart.par p).symm (pull₃ L (m₁ (GeoCart.par q) x))

def take₁ (f : ESU → ESU) (a : ESU → TA) (p : ESU) :=
  carry₁ p (f p) (fr f p) (a (f p))

def take₂ (f : ESU → ESU) (b : ESU → TB) (p : ESU) :=
  carry₂ p (f p) (fr f p) (b (f p))

variable {f : ESU → ESU} {p : ESU}

theorem cm_take₁ (hf : CdAt ESU ESU ∞ f p) (ha : CmAt ESU ∞ a (f p)) :
    CmAt ESU ∞ (take₁ f a) p :=
  (cm_m₁' p).clm_apply (((cm_fr hf).prodMk (((cm_m₁ _).clm_apply ha).comp _ hf)).postcomp
    cd_pull1.contDiffAt)

theorem cm_take₂ (hf : CdAt ESU ESU ∞ f p) (hb : CmAt ESU ∞ b (f p)) :
    CmAt ESU ∞ (take₂ f b) p :=
  (cm_m₂' p).clm_apply (((cm_fr hf).prodMk (((cm_m₂ _).clm_apply hb).comp _ hf)).postcomp
    cd_pull2.contDiffAt)

theorem flat₁ (ha : CmAt ESU ∞ a p) :
    Ed₁ (fun p => m₁ (GeoCart.par p) (a p)) p = m₂ (GeoCart.par p) (D₁ a p) :=
  Ed₁_par (ha.of_le (by decide))

theorem flat₂ (hb : CmAt ESU ∞ b p) :
    Ed₂ (fun p => m₂ (GeoCart.par p) (b p)) p = m₁ (GeoCart.par p) (D₂ b p) :=
  funext fun _ => Ed₂_par (hb.of_le (by decide)) _

theorem d_take₁ [GeoExterior] (hf : CdAt ESU ESU ∞ f p) (ha : CmAt ESU ∞ a (f p)) :
    D₁ (take₁ f a) p = carry₂ p (f p) (fr f p) (D₁ a (f p)) := by
  have le : (1 : ℕ∞ω) ≤ ∞ := by decide
  have hc := cm_take₁ hf ha
  have e := fr_one hf (((cm_m₁ _).clm_apply ha).of_le le)
    (((cm_m₁ _).clm_apply hc).of_le le) (fun _ => m₁_cancel _ _)
  rw [flat₁ hc, flat₁ ha] at e
  rw [carry₂, ← e]
  exact (m₂_cancel (GeoCart.par p).symm _).symm

theorem d_take₂ [GeoExterior] (hf : CdAt ESU ESU ∞ f p) (hb : CmAt ESU ∞ b (f p)) :
    D₂ (take₂ f b) p = carry₃ p (f p) (fr f p) (D₂ b (f p)) := by
  have le : (1 : ℕ∞ω) ≤ ∞ := by decide
  have hc := cm_take₂ hf hb
  have e := fr_two hf (((cm_m₂ _).clm_apply hb).of_le le)
    (((cm_m₂ _).clm_apply hc).of_le le) (fun _ => m₂_cancel _ _)
  rw [flat₂ hc, flat₂ hb] at e
  rw [carry₃, ← e]
  exact (m₁_cancel (GeoCart.par p).symm _).symm

omit [GeoCart] in
theorem pull₁_m₁ (L g x) : pull₁ L (m₁ g x) = m₁ g (pull₁ L x) :=
  Sym.pull₁_map g.isLinear _ _

theorem carry₁_self (p L x) : carry₁ p p L x = pull₁ L x := by
  rw [carry₁, pull₁_m₁]
  exact m₁_cancel (GeoCart.par p).symm _

theorem carry₂_self (p L x) : carry₂ p p L x = pull₂ L x := by
  have e : pull₂ L (m₂ (GeoCart.par p) x) = m₂ (GeoCart.par p) (pull₂ L x) :=
    Sym.pull₂_map (GeoCart.par p).isLinear _ _
  rw [carry₂, e]
  exact m₂_cancel (GeoCart.par p).symm _

/-! ### Uniform bounds for covariant pullback -/

omit [GeoCart] in
theorem pull₂_scale (s : ℝ) (L : Mat 4 4) (x : TB) :
    pull₂ (s • L) x = s^2 • pull₂ L x := by
  rw [show s • L = L * (s • 1) by simp, pull₂_mul]
  generalize pull₂ L x = y
  vring

omit [GeoCart] in
theorem pull₃_scale (s : ℝ) (L : Mat 4 4) (x : TA) :
    pull₃ (s • L) x = s^3 • pull₃ L x := by
  rw [show s • L = L * (s • 1) by simp, pull₃_mul]
  generalize pull₃ L x = y
  vring

theorem par_compact (p : ESU) :
    ∃ q ∈ Slab (Icc 0 (2 * π)), GeoCart.par q = GeoCart.par p := by
  have h : Function.Periodic (fun t : ℝ => GeoCart.par (t, p.2)) (2*π) := by
    intro t
    exact par_per (t, p.2)
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico (show 0 < 2*π by positivity) p.1 0).exists
  rw [zero_add] at hn
  exact ⟨(_, p.2), Ico_subset_Icc_self hn, h.zsmul n _⟩

def Costs (k : ℕ) (w : ESU → ESU → Mat 4 4 → E → E) (C : ℝ) : Prop :=
  ∀ p q L x, ‖w p q L x‖ ≤ C * (‖L‖ ^ k * ‖x‖)

omit [GeoCart] in
private theorem factor (x : E) :
    ∃ y ∈ Metric.closedBall (0 : E) 1, x = ‖x‖ • y := by
  refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact inv_mul_le_one
  by_cases h : x = 0
  · simp [h]
  exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _).symm

private theorem coated [FiniteDimensional ℝ E] {k : ℕ} {b : Mat 4 4 → E → E}
    (hb : Continuous (Function.uncurry b))
    (hs : ∀ (r : ℝ) L x, b (r • L) x = r ^ k • b L x)
    (hl : ∀ L, IsLinearMap ℝ (b L))
    {A : (TAlg ≃ₗ[ℝ] TAlg) → E →L[ℝ] E}
    (hf : Cm ESU ∞ (fun p => A (GeoCart.par p)))
    (hg : Cm ESU ∞ (fun p => A (GeoCart.par p).symm)) :
    ∃ C : ℝ, 0 < C ∧ Costs k
      (fun p q L x => A (GeoCart.par p).symm (b L (A (GeoCart.par q) x))) C := by
  let H (z : ESU × ESU × Mat 4 4 × E) :=
    A (GeoCart.par z.1).symm (b z.2.2.1 (A (GeoCart.par z.2.1) z.2.2.2))

  have c : Continuous H :=
    (hg.continuous.comp continuous_fst).clm_apply (hb.comp
      (continuous_snd.snd.fst.prodMk
        ((hf.continuous.comp continuous_snd.fst).clm_apply continuous_snd.snd.snd)))
  have K : IsCompact (Slab (Icc 0 (2*π))) := SlabLaw.compact_slab isCompact_Icc
  obtain ⟨C, h⟩ := (K.prod (K.prod ((isCompact_closedBall 0 1).prod
    (isCompact_closedBall 0 1)))).exists_bound_of_continuousOn c.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun p q L x => ?_⟩
  obtain ⟨p', hp, ep⟩ := par_compact p
  obtain ⟨q', hq, eq⟩ := par_compact q
  obtain ⟨M, hm, em⟩ := factor L
  obtain ⟨y, hy, ey⟩ := factor x
  dsimp only
  rw [← ep, ← eq]
  conv_lhs => rw [em, ey]
  rw [hs, map_smul, map_smul, (hl _).map_smul, map_smul, smul_smul, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left
    ((h (p', q', M, y) ⟨hp, hq, hm, hy⟩).trans (le_max_left C 1))
    (by positivity)).trans_eq (mul_comm _ _)

theorem costs₁ : ∃ C, 0 < C ∧ Costs 1 carry₁ C :=
  coated (b := pull₁) cd_pull1.continuous
    (fun _ _ _ => (by rw [Sym.pull₁_bil.smul_left, pow_one])) Sym.pull₁_lin cm_m₁ cm_m₁'

theorem costs₂ : ∃ C, 0 < C ∧ Costs 2 carry₂ C :=
  coated cd_pull2.continuous pull₂_scale Sym.pull₂_lin cm_m₂ cm_m₂'

theorem costs₃ : ∃ C, 0 < C ∧ Costs 3 carry₃ C := by
  have c : ContDiff ℝ ∞ (fun x : Mat 4 4 × TA => pull₃ x.1 x.2) := by poly_fam
  exact coated c.continuous pull₃_scale (fun _ => by poly_fam) cm_m₁ cm_m₁'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge

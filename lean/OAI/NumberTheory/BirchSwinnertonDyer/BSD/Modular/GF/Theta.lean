module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Forms
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The theta operator

On Mer, q-series and weight-zero packets.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF
open Filter UpperHalfPlane Auto Topology
open scoped Real LaurentSeries MatrixGroups

@[expose] public def rho : ℂ := 2 * π * Complex.I
public lemma rho_ne : rho ≠ 0 := by simp [rho,Real.pi_ne_zero]

namespace Mer

private def D (f : Mer) : Mer :=
  ofMeromorphic (fun z ↦ deriv (f ∘ ofComplex) z / rho) fun z ↦
    (((f.meromorphic z).deriv).div analyticAt_const.meromorphicAt).congr
      (((eventuallyEq_coe_comp_ofComplex z.im_pos).symm.fun_comp
        (fun w ↦ deriv (f ∘ ofComplex) w / rho)).filter_mono nhdsWithin_le_nhds)

private lemma D_germ (f : Mer) (z : ℍ) :
    D f ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] fun w ↦ deriv (f ∘ ofComplex) w / rho :=
  (germ_ofMeromorphic ..).trans (((eventuallyEq_coe_comp_ofComplex z.im_pos).fun_comp
    (fun w ↦ deriv (f ∘ ofComplex) w / rho)).filter_mono nhdsWithin_le_nhds)


private lemma D_add (f g : Mer) : D (f+g) = D f + D g := by
  apply eq_of_germ I
  refine (D_germ ..).trans (EventuallyEq.trans ?_ (add_germ ..).symm)
  filter_upwards [(add_germ f g I).nhdsNE_deriv,D_germ f I,D_germ g I,
    (f.meromorphic I).eventually_analyticAt,(g.meromorphic I).eventually_analyticAt]
    with z e df dg af ag
  rw [e,deriv_add af.differentiableAt ag.differentiableAt, Pi.add_apply,df,dg,add_div]

private lemma D_mul (f g : Mer) : D (f*g) = f * D g + g * D f := by
  apply eq_of_germ I
  refine (D_germ ..).trans (EventuallyEq.trans ?_ (add_germ ..).symm)
  filter_upwards [(mul_germ f g I).nhdsNE_deriv,D_germ f I,D_germ g I,
    (f.meromorphic I).eventually_analyticAt,(g.meromorphic I).eventually_analyticAt,
    mul_germ f (D g) I,mul_germ g (D f) I]
    with z e df dg af ag fg gf
  rw [e,deriv_mul af.differentiableAt ag.differentiableAt, Pi.add_apply,
    fg,gf,Pi.mul_apply,Pi.mul_apply,df,dg]
  ring

private lemma D_c (c : ℂ) : D (algebraMap ℂ Mer c) = 0 := by
  apply eq_of_germ I
  refine (D_germ ..).trans (.of_forall fun z ↦ ?_)
  simp [Function.comp_def]

/-- Normalized derivative on meromorphic functions. -/
public def theta : Derivation ℂ Mer Mer := .mk'
  { toFun := D
    map_add' := D_add
    map_smul' := by
      intros; simp only [RingHom.id_apply,Algebra.smul_def,D_mul,D_c,mul_zero,add_zero] }
  D_mul


public section

lemma theta_germ (f : Mer) (z : ℍ) :
    theta f ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] fun w ↦ deriv (f ∘ ofComplex) w / rho :=
  D_germ ..

variable {f : Mer} {z : ℍ}

lemma Reg.theta_spec (h : f.Reg z) :
    (theta f).Spec z (deriv (f ∘ ofComplex) z / rho) :=
  Reg.of_germ ((AnalyticAt.deriv h).div analyticAt_const rho_ne) (theta_germ ..)

lemma Reg.theta (h : f.Reg z) : (theta f).Reg z := h.theta_spec.reg

lemma Reg.hasDeriv (h : f.Reg z) :
    HasDerivAt (f ∘ ofComplex) (rho * Mer.theta f z) z := by
  rw [h.theta_spec.eq,mul_div_cancel₀ _ rho_ne]
  exact (AnalyticAt.differentiableAt h).hasDerivAt

lemma Hol.theta (h : f.Hol) : (theta f).Hol := fun z ↦ (h z).theta


lemma theta_order {n : ℤ} (hn : n ≠ 0) (h : (expansion z f).orderTop = (↑n : WithTop ℤ)) :
    (expansion z (theta f)).orderTop = (↑(n-1 : ℤ) : WithTop ℤ) := by
  rw [expansion_order] at *
  rw [meromorphicOrderAt_congr (theta_germ f z)]
  change meromorphicOrderAt (deriv _ / fun _ ↦ rho) _ = _
  rw [meromorphicOrderAt_div (f.meromorphic z).deriv analyticAt_const.meromorphicAt,
    meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast hn) h,meromorphicOrderAt_const,
    _root_.ite_eq_right rho_ne, sub_zero]


lemma Reg.theta_slash_apply (g : GQ) (h : (slash g f).Reg z) :
    Mer.theta (slash g f) z = Mer.theta f (g.real • z) *
      (↑(g.real.1.det) / denom g.real z ^ 2) := by
  let w := fun x ↦ ((g.real • ofComplex x : ℍ) : ℂ)
  have eq : slash g f ∘ ofComplex = (f ∘ ofComplex) ∘ w := by
    ext; simp [w,slash_apply]
  have k := (reg_slash ..).mp h
  rw [h.theta_spec.eq,k.theta_spec.eq,eq,
    deriv_comp _ _ (analyticAt_smul g.det_real_pos z).differentiableAt]
  · rw [deriv_smul g.det_real_pos z,ofComplex_apply]
    ring
  · rw [ofComplex_apply]
    exact AnalyticAt.differentiableAt k

lemma nearby (f : Mer) (z : ℍ) : ∀ᶠ w in 𝓝[≠] (z:ℂ), f.Reg (ofComplex w) := by
  filter_upwards [(f.meromorphic z).eventually_analyticAt,
    (eventuallyEq_coe_comp_ofComplex z.im_pos).filter_mono nhdsWithin_le_nhds]
    with w hw ew
  simpa only [Reg,show ↑(ofComplex w) = w from ew]

lemma slash_theta (γ : SL(2,ℤ)) (f : Mer) :
    slash (GQ.int γ) (theta f) = den γ ^ 2 * theta (slash (GQ.int γ) f) := by
  apply eq_of_germ I
  refine EventuallyEq.trans ?_ (mul_germ ..).symm
  filter_upwards [nearby (slash (GQ.int γ) f) I] with w h
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [slash_apply,h.theta_slash_apply,(Reg.of_ne (den_nz _ _)).pow_apply]
  rw [GQ.real_int,den_eq,show (γ.mapGL ℝ).1.det = 1 from
    congrArg Units.val γ.det_mapGL, Complex.ofReal_one]
  field_simp [denom_ne_zero]


end
end Mer

public def qtheta (d : ℕ) (s : ℂ⸨X⸩) : ℂ⸨X⸩ :=
  ⟨fun n ↦ n * s.coeff n / d, s.isPWO_support'.mono (by
    intro n hn
    simp_all)⟩

@[simp] public lemma coeff_qtheta (d s n) : (qtheta d s).coeff n = n * s.coeff n / d := by rfl

public lemma coeffMap_qtheta (σ d s) :
    coeffMap σ (qtheta d s) = qtheta d (coeffMap σ s) := by ext; simp

public lemma qp_deriv (d : ℕ) (z : ℂ) :
    HasDerivAt (qp d) (qp d z * (rho / d)) z := by
  unfold qp Function.Periodic.qParam
  simpa [rho] using ((((hasDerivAt_id' z).const_mul rho).div_const (d:ℂ))).cexp


namespace Mer

public lemma HasQ.theta {d : ℕ} {f : Mer} {s : ℂ⸨X⸩} (h : f.HasQ d s) :
    (theta f).HasQ d (qtheta d s) := by
  refine ⟨h.pos,?_⟩
  have pos (w) : 0 < ‖qp d w‖ := norm_pos_iff.mpr (qp_ne w)
  have small (w) : ∀ᶠ z : ℍ in atImInfty, ‖qp d z‖ < ‖qp d w‖ :=
    ((tendsto_nhdsWithin_iff.mp (qp_lim h.pos)).1.norm.eventually
      (Iio_mem_nhds (by rw [norm_zero]; exact pos w)))
  obtain ⟨a,ha⟩ := h.reads.exists
  filter_upwards [high h.reads,h.growth.reg,small a] with z hz reg za
  obtain ⟨b,hb,bz⟩ := (h.reads.and (small z)).exists
  let F (n : ℤ) (w : ℂ) := s.coeff n * qp d w ^ n
  have eq : (fun w ↦ ∑' n, F n w) =ᶠ[𝓝 (z:ℂ)] f ∘ ofComplex := by
    have t : Tendsto ofComplex (𝓝 (z:ℂ)) (𝓝 z) :=
      isEmbedding_coe.tendsto_nhds_iff.mpr
        (tendsto_id.congr' (eventuallyEq_coe_comp_ofComplex z.im_pos).symm)
    filter_upwards [t.eventually hz,eventuallyEq_coe_comp_ofComplex z.im_pos] with w hw ew
    rw [show ↑(ofComplex w) = w from ew] at hw
    exact HasSum.tsum_eq hw


  have DF (n w) : HasDerivAt (F n) (rho * ((qtheta d s).coeff n * qp d w ^ n)) w := by
    convert! ((hasDerivAt_zpow n _ (.inl (qp_ne _))).comp w
      (qp_deriv d w)).const_mul (s.coeff n) using 1
    rw [coeff_qtheta,zpow_sub_one₀ (qp_ne _)]
    field_simp [qp_ne]
  let S := (fun w ↦ ‖qp d w‖) ⁻¹' Set.Ioo ‖qp d b‖ ‖qp d a‖
  have H : HasSum (fun n ↦ deriv (F n) z) (deriv (fun w ↦ ∑' n, F n w) z) := by
    apply Complex.hasSum_deriv_of_summable_norm
      ((HasSum.summable ha).norm.add (HasSum.summable hb).norm)
      (fun n w _ ↦ (DF n w).differentiableAt.differentiableWithinAt) _ _ (show ↑z ∈ S from ⟨bz,za⟩)
    · exact isOpen_Ioo.preimage (continuous_iff_continuousAt.mpr
        fun w ↦ (qp_deriv d w).continuousAt.norm)
    · intro n w hw
      rcases le_total 0 n with hn|hn
      · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
        simp only [F,norm_mul,norm_zpow]
        gcongr
        exact zpow_le_zpow_left₀ hn (pos _).le hw.2.le
      · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
        simp only [F,norm_mul,norm_zpow]
        gcongr
        simpa only [zpow_neg,inv_inv] using inv_anti₀ (zpow_pos (pos b) (-n))
          (zpow_le_zpow_left₀ (neg_nonneg.mpr hn) (pos _).le hw.1.le)
  rw [reg.theta_spec.eq,← eq.deriv_eq]
  exact (H.div_const rho).congr_fun (fun n ↦ by rw [(DF n z).deriv,mul_div_cancel_left₀ _ rho_ne])


public section
open HahnSeries

/-- Local parameter from a nonconstant meromorphic function with zero
(or pole). -/
lemma theta_param {z : ℍ} {f : Mer} (hf : f ≠ 0) (h : f z = 0) :
    (expansion z (f / theta f)).orderTop = 1 := by
  cases e : (expansion z f).orderTop using WithTop.recTopCoe with
  | top => exact False.elim (hf ((map_eq_zero _).mp (orderTop_eq_top.mp e)))
  | coe n =>
    have hn : n ≠ 0 := fun en ↦ (ne_zero_iff ..).mpr (e.trans (by rw [en,WithTop.coe_zero])) h
    have o := theta_order hn e
    have nt : (expansion z (theta f)).orderTop ≠ ⊤ := by rw [o]; exact WithTop.coe_ne_top
    have nz : theta f ≠ 0 := fun k ↦ nt (by rw [k,map_zero,orderTop_zero])
    apply WithTop.add_left_cancel nt
    rw [← orderTop_mul,← map_mul,mul_div_cancel₀ _ nz,e,o,← WithTop.coe_one,
      ← WithTop.coe_add,sub_add_cancel]

lemma theta_eq_zero {f : Mer} :
    theta f = 0 ↔ ∃ c, algebraMap ℂ Mer c = f := by
  refine ⟨fun h ↦ ?_, by rintro ⟨_,rfl⟩; exact theta.map_algebraMap _⟩
  obtain ⟨w,k⟩ := (nearby f I).exists
  refine ⟨f (ofComplex w), Eq.symm (sub_eq_zero.mp ?_)⟩
  have val := (k.spec.sub (Spec.scalar _)).eq.trans (sub_self _)
  by_contra n
  have o := theta_param n val
  rw [map_sub,h,theta.map_algebraMap,sub_zero,div_zero,map_zero,orderTop_zero] at o
  exact WithTop.coe_ne_top (a := (1:ℤ)) o.symm

end
end Mer


public section

lemma Weight.theta {N : ℕ} [NeZero N] {f} (h : Weight N 0 f) :
    Weight N 2 (fun A ↦ Mer.theta (f A)) where
  slash A γ := by rw [Mer.slash_theta,h.slash,zpow_zero,one_mul,zpow_ofNat]
  q A σ := by
    obtain ⟨_,a,b⟩ := h.q A σ
    exact ⟨_,a.theta,by rw [coeffMap_qtheta]; exact b.theta⟩

lemma F.good_theta : Good (-qtheta 1 (qexp 1 j)) (-1) := by
  refine Good.of_coeff ?_ ?_ (by simp [good_j.coeff])
  · apply CoeffIn.neg
    intro n
    simpa using mul_mem (intCast_mem _ n) (good_j.integral n)
  · intro n hn
    simp [good_j.zero hn]

lemma F.theta_j_ne : Mer.theta j.mer ≠ 0 := fun h ↦
  good_theta.ne (by rw [q_j.theta.zero_iff.mp h,neg_zero])

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF

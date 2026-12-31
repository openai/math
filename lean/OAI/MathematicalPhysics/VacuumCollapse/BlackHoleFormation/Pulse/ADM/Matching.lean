module

import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.AttachCoeff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Sphere.Moment
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADM.Transport
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.SNews.NewsCalculus
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.TankBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPTendsAngle
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADMPredict
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.NewsAPI
-- Reuse tools for transverse tensors.
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsMoments

/-!
# TT parameter at spatial infinity, and the pulse-strength property

## Matching the TT parameter in a rest frame

Spin expression of the trace-free Hessian and Paneitz operator.
This identifies our no-TT condition at scri with the usual news moment
match on a rest sky.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section
section
namespace Pulse
open scoped Extensions.Matrix

open AP AP.Scri Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise ComplexConjugate
sb_fix_matrix

namespace ADM
open AP.Extensions SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open SmoothBranching.News.Power (transverse tx_sky)

namespace Match
open scoped SmoothBranching.TangentTactic SmoothBranching.TensorRing.Gen
open SmoothBranching.NP.Alt SmoothBranching.NP.Alt.Sphere

local notation "Scalar" => V 3 → ℝ
local notation "I" => Fin 3

variable {f : Scalar} {N : V 3} {u : Q}

def cast (f : Scalar) (u : Q) : ℂ := f (n u)
def G (f : Scalar) (N : V 3) : V 3 := fun i => pd i f N

lemma spin_cast (f : Scalar) : Spin 0 (cast f) := by
  intro c u hc hu
  simp [cast, n_smul hc]

lemma cd_cast (hf : Sm f) (hu : u ≠ 0) : ContDiffAt ℝ ∞ (cast f) u :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp u ((hf _ (n_sky hu)).comp u (contDiffAt_n hu))

lemma sm_pd (hf : Sm f) (i) : Sm (pd i f) := fun _ h => (hf _ h).pd _ le_rfl

lemma fd_G (f : Scalar) (N v : V 3) : fderiv ℝ f N v = v ⬝ᵥ G f N :=
  fderiv_apply_eq_sum_pd ..

lemma ethBar_cast (hf : Sm f) (hu : u ≠ 0) :
    ethBar (cast f) u = dyad u (G f (n u)) := by
  have h (v : Q) : fderiv ℝ (cast f) u v =
      (fderiv ℝ n u v ⬝ᵥ G f (n u) : ℝ) := by
    rw [← fd_G]
    change fderiv ℝ (Complex.ofRealCLM ∘ (f ∘ n)) u v = _
    have hn := differentiableAt_n hu
    have hd := hf.df (n_sky hu)
    rw [fderiv_comp u Complex.ofRealCLM.differentiableAt (hd.comp _ hn),
        fderiv_comp _ hd hn, Complex.ofRealCLM.fderiv]
    rfl
  rw [ethBar, h, h]; rfl

lemma grad_G (f : Scalar) (N : V 3) :
    grad f N = G f N + (-(N ⬝ᵥ G f N)) • N := by
  funext i
  rw [grad, da3, fd_G]
  simp only [dotProduct, Matrix.col_apply, proj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  tensor_ring

lemma ethBar_cast' (hf : Sm f) (hu : u ≠ 0) :
    ethBar (cast f) u = dyad u (grad f (n u)) := by
  rw [ethBar_cast hf hu, grad_G, dyad_add, dyad_smul, dyad_n hu, smul_zero, add_zero]

lemma conj_cast (f : Scalar) : (fun u => conj (cast f u)) = cast f :=
  funext fun _ => Complex.conj_ofReal _

lemma eth_cast (hf : Sm f) (hu : u ≠ 0) :
    eth (cast f) u = conj (dyad u (grad f (n u))) := by
  rw [← ethBar_cast' hf hu, ← eth_conj, conj_cast]

lemma eth_sum {X : I → Q → ℂ} (h : ∀ i, DifferentiableAt ℝ (X i) u) :
    eth (fun u => ∑ i, X i u) u = ∑ i, eth (X i) u := by
  unfold eth
  rw [fderiv_fun_sum (fun i _ => h i)]
  simp only [sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_div]

lemma ethBar_sum {X : I → Q → ℂ} (h : ∀ i, DifferentiableAt ℝ (X i) u) :
    ethBar (fun u => ∑ i, X i u) u = ∑ i, ethBar (X i) u := by
  unfold ethBar
  rw [fderiv_fun_sum (fun i _ => h i)]
  simp only [sum_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_div]

lemma df_cast (hf : Sm f) (hu : u ≠ 0) : DifferentiableAt ℝ (cast f) u :=
  (cd_cast hf hu).differentiableAt (by simp)

lemma df_dyad (hu : u ≠ 0) (a) : DifferentiableAt ℝ (fun v => dyad v a) u :=
  ((contDiffAt_dyad hu a).differentiableAt one_ne_zero).comp (f := fun u => (u, a)) u
    (differentiableAt_id.prodMk (differentiableAt_const a))

def field (X : I → Scalar) (u : Q) : ℂ :=
  ∑ j, cast (X j) u * dyad u (Pi.single j 1)

variable {X : I → Scalar}

lemma ethBar_field (hu : u ≠ 0) (hx : ∀ i, Sm (X i)) (a : Mat 3 3)
    (h : ∀ j, ethBar (cast (X j)) u = dyad u (a.col j)) :
    ethBar (field X) u = pack u a := by
  unfold field pack
  rw [ethBar_sum, Finset.sum_comm (f := fun i j => (a i j : ℂ) * _ * _)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [ethBar_mul (df_cast (hx j) hu) (df_dyad hu _), ethBar_dyad hu, mul_zero,
      add_zero, h, dyad_sum u (a.col j), Finset.sum_mul]
    rfl
  · exact fun i => (df_cast (hx i) hu).mul (df_dyad hu _)

lemma twice_field (hu : u ≠ 0) (hx : ∀ i, Sm (X i))
    (ht : ∑ i, n u i * X i (n u) = 0) :
    conj (eth (field X) u) + eth (field X) u = (∑ i, da3 i (X i) (n u) : ℝ) := by
  have he : eth (field X) u =
      ∑ j, conj (dyad u (grad (X j) (n u))) * dyad u (Pi.single j 1) := by
    unfold field
    rw [eth_sum]
    · conv_rhs => rw [← sub_zero (∑ _, _), ← Complex.ofReal_zero, ← ht]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eth_mul (df_cast (hx j) hu) (df_dyad hu _), eth_cast (hx j) hu,
        eth_dyad hu, single_one_dotProduct, mul_neg, cast, ← sub_eq_add_neg, mul_comm (X j _ : ℂ)]
    · exact fun i => (df_cast (hx i) hu).mul (df_dyad hu _)
  rw [he, map_sum, ← Finset.sum_add_distrib, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, starRingEnd_self_apply, dyad_metric hu, tan_grad _ _ (n_sky hu)]
  simp [grad]

lemma ethBar_twice (hf : Sm f) (hu : u ≠ 0) :
    ethBar (ethBar (cast f)) u = pack u (ahess f (n u)) := by
  have e : ethBar (cast f) =ᶠ[𝓝 u] field (fun i => pd i f) := by
    filter_upwards [eventually_ne_nhds hu] with v hv
    rw [ethBar_cast hf hv, dyad_sum]; rfl
  rw [ethBar_congr e]
  exact ethBar_field hu (sm_pd hf) _ (fun j => ethBar_cast (sm_pd hf j) hu)

lemma ethBar_grad (hf : Sm f) (hu : u ≠ 0) :
    ethBar (cast f) =ᶠ[𝓝 u] field (fun i => da3 i f) := by
  filter_upwards [eventually_ne_nhds hu] with v hv
  rw [ethBar_cast' hf hv, dyad_sum]; rfl

lemma pack_HH (hf : Sm f) (hu : u ≠ 0) :
    pack u (HH f (n u)) = 2 * ethBar (ethBar (cast f)) u := by
  have hN := n_sky hu
  let a := Matrix.of fun i j => da3 i (da3 j f) (n u)
  have hess := ethBar_field hu hf.da a (fun j => ethBar_cast' (hf.da j) hu)
  have hh : HH f (n u) =
      (2 : ℝ) • (a + Matrix.vecMulVec (grad f (n u)) (n u)) - lap f (n u) • screen (n u) := by
    ext i j
    simp only [HH, a, da_grad hf hN, proj_def, screen, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec]
    ring
  rw [hh, pack_sub, pack_smul, pack_smul, pack_add, pack_vv, dyad_n hu, pack_screen hu,
    ethBar_congr (ethBar_grad hf hu), hess]
  simp [Complex.real_smul]

lemma eth_lap (hf : Sm f) (hu : u ≠ 0) :
    eth (ethBar (cast f)) u = (1 / 2) * cast (lap f) u := by
  have hN := n_sky hu
  have h := twice_field hu hf.da (tan_grad f _ hN)
  have hl : (∑ i, da3 i (da3 i f) (n u)) = lap f (n u) := by
    simp only [lap, Sphere.Div, da_grad hf hN]
  rw [hl, ← eth_congr (ethBar_grad hf hu), ← ethBar_conj] at h
  have e : (fun v => conj (ethBar (cast f) v)) = eth (cast f) :=
    funext fun v => by rw [← eth_conj, conj_cast]
  have he := (spin_cast f).eth_comm hu ((cd_cast hf hu).of_le (by decide))
  rw [Int.cast_zero, zero_mul, sub_eq_zero] at he
  rw [e, ← he] at h
  rw [cast, ← h]
  ring

lemma eth_shift (hf : Sm f) (hu : u ≠ 0) :
    eth (ethBar (ethBar (cast f))) u = (1 / 2) * ethBar (cast (shifted f)) u := by
  have he := (spin_cast f).ethBar.eth_comm hu (contDiffAt_ethBar (cd_cast hf hu) (by decide))
  have e : eth (ethBar (cast f)) =ᶠ[𝓝 u] fun v => (1 / 2) * cast (lap f) v :=
    (eventually_ne_nhds hu).mono fun _ => eth_lap hf
  have s : cast (shifted f) = fun v => cast (lap f) v + 2 * cast f v := by
    funext v; simp [cast, shifted]
  rw [sub_eq_iff_eq_add, ethBar_congr e, ethBar_const_mul] at he
  rw [he, s, ethBar_add (df_cast hf.lap hu) ((df_cast hf hu).const_mul 2), ethBar_const_mul]
  push_cast; ring

lemma eth2_shift (hf : Sm f) (hu : u ≠ 0) :
    eth (eth (ethBar (ethBar (cast f)))) u = (1 / 4) * dd (HH f) (n u) := by
  have e : eth (ethBar (ethBar (cast f))) =ᶠ[𝓝 u]
      fun v => (1 / 2) * ethBar (cast (shifted f)) v :=
    (eventually_ne_nhds hu).mono fun _ => eth_shift hf
  rw [eth_congr e, eth_const_mul, eth_lap hf.shift hu, cast, dd_HH hf (n_sky hu), paneitz]
  ring

/-! ## Relate matching to predicted charges -/

variable {B : Bridge} {g : News} {m : ℝ} (hB : B.Good)
include hB

lemma sm_decode : Sm (B.decode 0) := fun N hN =>
  (hB.cd_decode 0 hN).comp (f := Prod.mk 0) N (contDiffAt_const.prodMk contDiffAt_id)

lemma sm_α : Sm B.restSky.α := fun N hN => contDiffAt_const.mul (sm_decode hB N hN)

lemma hess_α (hu : u ≠ 0) :
    ethBar (ethBar (cast B.restSky.α)) u = -(B.R : ℂ) * B.baseShear u := by
  have e₀ : cast B.restSky.α = fun u => B.R * cast (B.decode 0) u :=
    funext fun u => Complex.ofReal_mul ..
  have e₁ : ethBar (cast B.restSky.α) = fun u => B.R * ethBar (cast (B.decode 0)) u :=
    e₀ ▸ funext fun _ => ethBar_const_mul ..
  rw [e₁, ethBar_const_mul, ethBar_twice (sm_decode hB) hu, Bridge.baseShear, neg_mul_neg]

lemma baseMass (hu : u ≠ 0) :
    B.R * B.baseMass u = 1 / 4 * dd (HH B.restSky.α) (n u) := by
  have h := eth2_shift (sm_α hB) hu
  have e : eth (fun u => -(B.R : ℂ) * B.baseShear u) =
      fun u => -(B.R : ℂ) * eth B.baseShear u := funext fun _ => eth_const_mul ..
  have he : ethBar (ethBar (cast B.restSky.α)) =ᶠ[𝓝 u] fun u => -(B.R : ℂ) * B.baseShear u :=
    (eventually_ne_nhds hu).mono fun _ => hess_α hB
  rw [Spatial.Attach.eth_eth_congr he, e, eth_const_mul] at h
  apply_fun Complex.re at h
  simpa [Bridge.baseMass] using h

lemma equation (h : (B.predict g).Sch m) : B.restSky.Equation g (B.R * m) B.restSky.α := by
  intro N hN
  obtain ⟨u, hu, rfl⟩ := exists_n hN
  rw [← baseMass hB hu, ← (predict_sch.mp h).2 u hu, Bridge.balance, mul_add,
    ← mul_assoc, mul_div_cancel₀ _ hB.unit.ne', add_comm]
  rfl

lemma memory_tt (hg : g.Smooth) (hN : N ∈ News.sky) :
    TT N (B.restSky.memory g N) := by
  exact (transverse N).smul_mem (B.ratio N)⁻¹
    (TT.image hB hN (hg.memory_tensor (hB.turn_sky hN)))

lemma memory (hg : g.Smooth) (h : (B.predict g).Sch m) (hN : N ∈ News.sky) :
    B.restSky.memory g N = HH B.restSky.α N := by
  obtain ⟨u, hu, rfl⟩ := exists_n hN
  have h' := tt_HH (sm_α hB)
  apply TT.pack_inj hu (memory_tt hB hg hN) ⟨h'.symm _ hN, h'.tangent _ hN, h'.trace _ hN⟩
  have e := (predict_sch.mp h).1 u hu
  rw [Bridge.finish] at e
  rw [pack_HH (sm_α hB) hu, hess_α hB hu, RestSky.memory, pack_smul, eq_neg_of_add_eq_zero_left e]
  change (B.ratio (n u))⁻¹ • pack u
      ((B.jac (n u))ᵀ * g.memory (B.turn (n u)) * B.jac (n u)) = _
  rw [Complex.real_smul]
  push_cast
  have hp := hB.pos hN
  field_simp [Complex.ofReal_ne_zero.mpr hB.unit.ne', Complex.ofReal_ne_zero.mpr hp.ne']

omit hB

/-! ## Moments and uniqueness in the TT criterion -/

variable {R : RestSky}

lemma moments (hs : Sm R.α) (he : R.Equation g m R.α) :
    ContinuousOn (R.energy g) News.sky ∧ mom (R.energy g) = tx m 0 := by
  have h N (hn : N ∈ News.sky) :
      R.energy g N = m - 1 / 4 * dd (HH R.α) N :=
    eq_sub_of_add_eq (he N hn)
  refine ⟨(continuousOn_const.sub (continuousOn_const.mul hs.hh.dd.co)).congr (fun _ => h _), ?_⟩
  have hd := mom_dd (tt_HH hs)
  have hz : mom (fun N => 1 / 4 * dd (HH R.α) N) = 0 := by
    ext i
    rw [mom]
    simp_rw [mul_left_comm _ (1 / 4 : ℝ)]
    rw [M_smul, show M _ = 0 from congrFun hd i, mul_zero]; rfl
  rw [mom_congr h, mom_sub (fun _ => m) (fun N => 1 / 4 * dd (HH R.α) N), hz, sub_zero,
      mom_const, Sphere.e, ← tx_smul]
  simp

lemma unique {a b : Scalar} (ha : Sm a) (hb : Sm b)
    (ea : R.Equation g m a) (eb : R.Equation g m b) (hN : N ∈ News.sky) :
    HH a N = HH b N := by
  have hd N (h : N ∈ News.sky) : dd (HH a) N = dd (HH b) N :=
    mul_left_cancel₀ (by norm_num : (1 : ℝ) / 4 ≠ 0)
      (add_left_cancel ((ea N h).trans (eb N h).symm))
  have hp (f : Scalar) (hf : Sm f) :
      M (fun N => ∑ i, ∑ j, HH f N i j * (HH a N i j - HH b N i j)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, M_sub, sub_eq_zero]
    apply (div_left_inj' two_ne_zero).mp
    rw [← M_dd hf (tt_HH ha), ← M_dd hf (tt_HH hb)]
    exact M_congr fun N h => by rw [hd N h]
  let d := fun N => News.Power.sq (HH a N - HH b N)
  have hm : M d = 0 := by
    simp only [d, News.Power.sq, Matrix.sub_apply, sq, sub_mul, Finset.sum_sub_distrib, M_sub]
    rw [hp a ha, hp b hb, sub_self]
  have hc : ContinuousOn d News.sky :=
    News.Power.sq_cd.continuous.comp_continuousOn (ha.hh.co.sub hb.hh.co)
  by_contra e
  exact (M_pos hc (fun _ _ => News.Power.sq_nonneg' _) hN
    (News.Power.sq_pos (sub_ne_zero.mpr e))).ne' hm

include hB

/-- Conformality gives a Lorentz frame by testing isometry on the null
cone; cf. the analogous frame-change argument in II. -/
lemma good : B.restSky.Good := by
  refine ⟨hB.diffeo, fun _ hn => hB.pos hn, ?_, sm_α hB⟩
  let k := fun N => (B.ratio N)⁻¹
  have ck : Sm k := fun _ hn => (hB.cd_ratio hn).inv (hB.pos hn).ne'
  let U := fun N => k N • ray (B.turn N)
  have h : Rigid.Iso U := by
    constructor <;> intro N hn
    · exact (ck _ hn).smul (contDiffAt_const.tx (hB.diffeo.2.1 _ hn))
    · intro e
      have : k N * 1 = 0 := congrFun e 0
      simp [k, (hB.pos hn).ne'] at this
    · dsimp only [U]
      rw [bil_smul_left, bil_smul_right, ray_null (hB.turn_sky hn), mul_zero, mul_zero]
    · have d i : da3 i U N = k N • tx 0 (da3 i B.turn N) + da3 i k N • ray (B.turn N) := by
        unfold U ray
        tangent_deriv (along := da3)
        · exact add_comm ..
        · exact ck.df hn
        · exact hB.diff_turn hn
      have pr : screen N = NP.Alt.proj N := by
        simp [screen, NP.Alt.proj, NP.q]
      have di i : da3 i B.turn N = (B.jac N).col i := by
        rw [← Matrix.mulVec_single_one, B.jac_apply, pr, Matrix.mulVec_single_one]; rfl
      have t i : B.turn N ⬝ᵥ (B.jac N).col i = 0 := by
        rw [← Matrix.mulVec_single_one, hB.jac_tangent hn]
      have t' i := (dotProduct_comm ..).trans (t i)
      intro i j
      have q : (B.jac N).col i ⬝ᵥ (B.jac N).col j = B.ratio N ^ 2 * NP.Alt.proj N i j :=
        congrArg (fun m : Mat 3 3 => m i j)
          ((hB.conformal hn).trans (congrArg (fun m => B.ratio N ^ 2 • m) pr))
      simp only [d, di, bil_add_left, bil_add_right, bil_smul_left, bil_smul_right,
        ray_null (hB.turn_sky hn)]
      simp [ray, bil_eta_tx, q, t, t', k]
      field_simp [(hB.pos hn).ne']
  exact ⟨_, h.lorentz, fun _ hn => (h.align hn).symm⟩

theorem rest (hg : g.Smooth) (h : (B.predict g).Sch m) :
    B.restSky.Matches g (B.R * m) where
  good := good hB
  moments := moments (sm_α hB) (equation hB h)
  equation := equation hB h
  zero _ hb eb _ hN :=
    (memory hB hg h hN).trans (unique (sm_α hB) hb (equation hB h) eb hN)

end Match

/-! ## Observations on the Schwarzschild profile -/

section

variable {B : Bridge} {q : Q} (hB : B.Good) {N : V 3} {f g : News}
include hB

lemma price_pos (hN : N ∈ News.sky) : 0 < B.price N :=
  div_pos hB.unit (pow_pos (hB.pos (hB.sky_ray (by rw [sp_tx]; exact sky_ne hN))) _)

lemma price_cd (hN : N ∈ News.sky) : ContDiffAt ℝ ∞ B.price N := by
  have hr : sp (tx 0 N) ≠ 0 := by rw [sp_tx]; exact sky_ne hN
  have h := hB.sky_ray hr
  exact contDiffAt_const.div
    (((hB.cd_ratio h).comp (f := B.ray ∘ tx 0) _
      ((hB.cd_ray hr).comp _ (contDiffAt_const.tx contDiffAt_id))).pow _)
    (pow_ne_zero _ (hB.pos h).ne')

lemma turn_exists (hN : N ∈ News.sky) : ∃ q : Q, q ≠ 0 ∧ B.turn (n q) = N := by
  obtain ⟨q, hq, e⟩ := exists_n (hB.sky_ray (p := tx 0 N) (by rw [sp_tx]; exact sky_ne hN))
  exact ⟨q, hq, by rw [e, hB.turn_ray (tx_sky 0 hN), sp_tx]⟩

lemma price_turn (hq : q ≠ 0) :
    factor B q * B.price (B.turn (n q)) = 1 := by
  have hs := n_sky hq
  have hr := hB.turn_sky hs
  have e : B.ray (tx 0 (B.turn (n q))) = n q :=
    hB.turn_inj (hB.sky_ray (by rw [sp_tx]; exact sky_ne hr)) hs
      (by rw [hB.turn_ray (tx_sky 0 hr), sp_tx])
  rw [factor, Bridge.price, e]
  field_simp [(hB.pos hs).ne', hB.unit.ne']

lemma energy_shift {m r : ℝ} (h : (B.predict f).Sch m) (k : (B.predict g).Sch r)
    (hN : N ∈ News.sky) :
    f.energy N - g.energy N = B.price N * (m - r) := by
  obtain ⟨q, hq, rfl⟩ := turn_exists hB hN
  rw [← (predict_sch.mp h).2 q hq, ← (predict_sch.mp k).2 q hq, Bridge.balance, Bridge.balance,
    add_sub_add_left_eq_sub, ← mul_sub, ← mul_assoc]
  change _ = B.price _ * factor B q * _
  rw [mul_comm _ (factor B q), price_turn hB hq, one_mul]

lemma memory_eq {m r : ℝ} (hf : f.Smooth) (hg : g.Smooth)
    (h : (B.predict f).Sch m) (k : (B.predict g).Sch r)
    (hN : N ∈ News.sky) :
    f.memory N = g.memory N := by
  obtain ⟨sf, tf, -⟩ := hf.memory_tensor hN
  obtain ⟨sg, tg, -⟩ := hg.memory_tensor hN
  obtain ⟨q, hq, rfl⟩ := turn_exists hB hN
  have hs := n_sky hq
  exact hB.pull_inj hs tf (by rwa [sf.eq]) tg (by rwa [sg.eq])
    (smul_right_injective _ (inv_ne_zero (hB.pos hs).ne')
      ((Match.memory hB hf h hs).trans (Match.memory hB hg k hs).symm))

lemma facts : Prediction B where
  price_pos _ := price_pos hB
  price_cd _ := price_cd hB
  memory hf hg h k := by
    funext N
    by_cases hs : N = 0
    · rw [hs, hf.toSmooth.memory_zero, hg.toSmooth.memory_zero]
    rw [← hf.toSmooth.memory_dir, ← hg.toSmooth.memory_dir]
    exact memory_eq hB hf.toSmooth hg.toSmooth h k (rad_dir hs)
  energy hf hg h k := by
    funext N
    by_cases hs : N = 0
    · rw [hs, hf.toSmooth.energy_zero, hg.toSmooth.energy_zero]
    rw [← hf.toSmooth.energy_dir, ← hg.toSmooth.energy_dir, ← sub_eq_zero,
      energy_shift hB h k (rad_dir hs), sub_self, mul_zero]
  shift h hm he := by
    rw [predict_sch] at h ⊢
    constructor
    · simp only [Bridge.finish, hm]
      exact h.1
    · intro q hq
      rw [← h.2 q hq, Bridge.balance, Bridge.balance, he _ (hB.turn_sky (n_sky hq)),
        mul_add, ← mul_assoc _ (B.price _)]
      rw [← factor, price_turn hB hq, one_mul, add_assoc]

end

/-!
## Stability of strict pulse-strength inequalities

The argument has two layers. First we prove stability for any momentum
functional smooth on plots. This only uses plots of dimension two
(variation in b and a sequence interpolator).

Then we verify the two hypotheses (smooth on plots; strict unperturbed
inequalities) for our actual momentum. It's here that the prediction
and meter formulas pay off: we don't need to differentiate the family
of AF metrics.
-/

abbrev Point := ℝ × ℝ

public theorem offset : OffsetAPI := offsetProof

lemma cd_restMass {q : V 4} (h : rad (sp q) < q 0) : ContDiffAt ℝ 1 restMass q := by
  have h0 := rad_nonneg (sp q)
  refine ContDiffAt.sqrt ((((contDiff_apply ℝ ℝ (0 : Fin 4)).pow 2).sub
    (contDiff_id.sp.dotProduct contDiff_id.sp)).contDiffAt) ?_
  rw [← rad_sq]
  exact sub_ne_zero.mpr ((sq_lt_sq₀ h0 (h0.trans h.le)).mpr h).ne'

lemma positive_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} {b : E → ℝ} (hb : ContDiffAt ℝ 0 b z)
    (f : E → ℝ → ℝ) (hf : ContDiffAt ℝ 1 (Function.uncurry f) (z, b z))
    (h : 0 < deriv (f z) (b z)) :
    ∀ᶠ y in 𝓝 z, 0 < deriv (f y) (b y) :=
  ((hf.fderiv hb (by simp)).continuousAt.clm_apply continuousAt_const).eventually
    (eventually_gt_nhds h)

lemma strength_near {f : Point → SNews} (hf : SNews.PlotOn f univ)
    {p : Point → V 4} (hp : ContDiff ℝ 1 p)
    {z : Point}
    (h : StrengthAt (fun t => (f (t, z.2)).val) (fun t => p (t, z.2)) z.1) :
    ∀ᶠ y in 𝓝 z, StrengthAt (fun t => (f (t, y.2)).val) (fun t => p (t, y.2)) y.1 := by
  have ht : ∀ᶠ y in 𝓝 z, rad (sp (p y)) < p y 0 :=
    (isOpen_lt (continuous_rad.comp hp.sp.continuous)
      ((continuous_apply 0).comp hp.continuous)).mem_nhds h.timelike
  have hm := positive_near (z := z) contDiffAt_fst (fun y t => restMass (p (t, y.2)))
    (((cd_restMass h.timelike).comp (f := p) z hp.contDiffAt).comp
      (f := fun t : Point × ℝ => (t.2, t.1.2)) (z, z.1)
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)) h.mass
  have he : ∀ᶠ y in 𝓝 z, ∀ N ∈ News.sky,
      0 < deriv (fun t => (f (t, y.2)).val.energy N) y.1 := by
    apply compact_sky.eventually_forall_of_forall_eventually
    intro N hN
    exact positive_near (z := (z, N)) contDiffAt_fst.fst
      (fun y t => (f (t, y.1.2)).val.energy y.2)
      (((hf.energy isOpen_univ (mem_univ z) (sky_ne hN)).of_le (by simp)).comp
        (f := fun t : (Point × V 3) × ℝ => ((t.2, t.1.1.2), t.1.2)) ((z, N), z.1)
        ((contDiffAt_snd.prodMk contDiffAt_fst.fst.snd).prodMk contDiffAt_fst.snd))
      (h.energy N hN)
  filter_upwards [ht, hm, he] with _ t m e using ⟨t, m, e⟩

lemma compact_stable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K)
    {P : News → E → Prop}
    (h : ∀ (s : ℝ → SNews) (γ : ℝ → E), SNews.PlotOn s univ → ContDiff ℝ ∞ γ →
      s 0 = 0 → γ 0 ∈ K → ∀ᶠ t in 𝓝 0, P (s t).val (γ t)) :
    ∀ᶠ s in newsSmall, ∀ z ∈ K, P s z := by
  by_contra! bad
  obtain ⟨s, hs, hbad⟩ := frequently_iff_seq_forall.mp
    (bad.and_eventually eventually_newsSmall_schwartz)
  let a : ℕ → SNews := fun i => ⟨_, (hbad i).2⟩
  have ha : Tendsto a atTop (𝓝 0) := by
    rw [SNews.tendsto_iff]
    simpa [a] using hs
  choose z hz hb using fun i => (hbad i).1
  obtain ⟨x, hx, k, hk, hz'⟩ := hK.tendsto_subseq hz
  obtain ⟨c, t, l, hc, h0, ht, -, e, -⟩ :=
    curve ((ha.comp hk.tendsto_atTop).prodMk_nhds hz')
  have hp : SNews.PlotOn (fun t => (c t).1) univ :=
    fun _ _ _ L => (hc (L.comp (ContinuousLinearMap.fst ..))).contDiffOn
  have hd : ContDiff ℝ ∞ (fun t => (c t).2) := hc (ContinuousLinearMap.snd ..)
  obtain ⟨i, hi⟩ := (ht.eventually (h _ _ hp hd (by rw [h0]) (by rwa [h0]))).exists
  rw [e] at hi
  exact hb _ hi

public theorem stability : StrengthAPI where
  stable {Y} _ _ _ {K} hK {f} hf {p} hp h := by
    apply compact_stable hK
    intro s γ hs hγ h0 hc
    let F := fun x => (⟨f x, hf.schwartz (mem_univ x)⟩ : SNews)
    have hF : SNews.PlotOn F univ := SNews.plotOn (f := F) hf isOpen_univ
    let g := fun z : Point => F (z.1, (γ z.2).2) + s z.2
    have hg : SNews.PlotOn g univ :=
      SNews.PlotOn.add
        (hF.comp (contDiff_fst.prodMk (hγ.comp contDiff_snd).snd).contDiffOn (mapsTo_univ ..))
        (hs.comp contDiff_snd.contDiffOn (mapsTo_univ ..))
    have ht : Tendsto (fun t => ((γ t).1, t)) (𝓝 0) (𝓝 ((γ 0).1, 0)) :=
      (hγ.fst.continuous.tendsto 0).prodMk_nhds tendsto_id
    exact ht.eventually <| strength_near hg (hp g hg) <| by simpa [g, F, h0] using h _ hc

variable {B : Bridge} {q : Q}

/-! ## Plot regularity of ADM four-momentum -/

variable (hB : B.Good)
include hB

lemma cd_base (hq : q ≠ 0) : ContDiffAt ℝ ∞ B.baseShear q := by
  have hf := Match.sm_decode hB
  have cd := contDiffAt_ethBar
    (contDiffAt_ethBar (Match.cd_cast hf hq) (m := ∞) le_rfl) (m := ∞) le_rfl
  refine cd.neg.congr_of_eventuallyEq ?_
  exact (eventually_ne_nhds hq).mono fun _ hr => congrArg Neg.neg (Match.ethBar_twice hf hr).symm

lemma cd_baseMass (hq : q ≠ 0) : ContDiffAt ℝ ∞ B.baseMass q :=
  (Complex.reCLM.contDiff.comp_contDiffAt q
    (contDiffAt_eth (contDiffAt_eth (cd_base hB hq) (m := ∞) le_rfl) le_rfl)).neg

lemma cd_predict {f : Point → SNews} (hf : SNews.PlotOn f univ) (z : Point) (hq : q ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => B.predict (f y.1).val y.2) (z, q) := by
  have dn : ContDiffAt ℝ ∞ (n ∘ Prod.snd) (z, q) :=
    (contDiffAt_n hq).comp _ contDiffAt_snd
  have hn := n_sky hq
  have ht := sky_ne (hB.turn_sky hn)
  have dt := contDiffAt_fst.prodMk ((hB.cd_turn hn).comp (z, q) dn)
  have dj := (hB.cd_jac hn).comp (z, q) dn
  have dr := (hB.cd_ratio hn).comp (z, q) dn
  have dm := (hf.memory isOpen_univ (mem_univ z) ht).comp
    (f := fun y => (y.1, B.turn (n y.2))) (z, q) dt
  have de := (hf.energy isOpen_univ (mem_univ z) ht).comp
    (f := fun y => (y.1, B.turn (n y.2))) (z, q) dt
  have ds : ContDiffAt ℝ ∞ (fun y => B.finish (f y.1).val y.2) (z, q) :=
    ((cd_base hB hq).comp (f := Prod.snd) (z, q) contDiffAt_snd).add
      (cd_div_real (Bridge.cd_pack contDiffAt_snd hq
        ((dj.matrix_transpose.matrix_mul dm).matrix_mul dj))
        (contDiffAt_const.mul dr)
        (mul_ne_zero (mul_ne_zero two_ne_zero hB.unit.ne') (hB.pos hn).ne'))
  have db : ContDiffAt ℝ ∞ (fun y => B.balance (f y.1).val y.2) (z, q) :=
    ((cd_baseMass hB hq).comp (f := Prod.snd) (z, q) contDiffAt_snd).add
      (((dr.pow 3).div contDiffAt_const hB.unit.ne').mul de)
  have dw := (ds.ap_eth (k := ∞)).ap_eth (k := ∞)
  have h := ds.prodMk ((cd_conj dw).add (cd_ofReal db))
  exact h

lemma cd_four (w : Voltmeter) (f : Point → SNews) (hf : SNews.PlotOn f univ) :
    ContDiff ℝ 1 (fun z => B.four w (f z).val) := by
  let c := fun z => B.predict (f z).val
  have hd := w.smooth (c := c) (fun z _ => cd_predict hB hf z)
  exact (contDiff_const (c := B.R)).smul hd

/-! ## Strict derivatives on the center family -/

omit hB

lemma congr_deriv {b : ℝ} (hb : b ∈ Icc (-2) 2) (f : ℝ → ℝ)
    (df : DifferentiableAt ℝ f b) {g : ℝ → ℝ} {s : ℝ} (dg : HasDerivAt g s b)
    (e : EqOn f g (Icc (-2) 2)) : deriv f b = s :=
  (uniqueDiffOn_Icc (by norm_num : (-2 : ℝ) < 2) b hb).eq_deriv _
    df.hasDerivAt.hasDerivWithinAt (dg.hasDerivWithinAt.congr e (e hb))

lemma sch_rest {g : News} {m : ℝ} (w : Voltmeter)
    (h : (B.predict g).Sch m) (hp : 0 < B.R * m) :
    rad (sp (B.four w g)) < B.four w g 0 ∧ restMass (B.four w g) = B.R * m := by
  rw [B.four_sch h]
  simp [restMass, hp, Real.sqrt_sq hp.le]

public theorem prediction [StrengthAPI] : PredictionAPI where
  rest h := (fun hg hs => Match.rest h hg hs)
  facts := facts
  of_flux h hl hab := Reading.of_flux h hl hab
  matches_tank := fun hA hr => fun hz => fun h => matches_tank hA hr hz h
  strength {B} hB {f} hf {m} hm hp hi sch w := by
    apply StrengthAPI.stable isCompact_params hf (cd_four hB w)
    rintro ⟨b, y⟩ ⟨hb, hy⟩
    have s t (ht : t ∈ Icc (-2) 2) := sch (t, y) ⟨ht, hy⟩
    have r t ht := sch_rest w (s t ht) (mul_pos hB.unit (hp t ht))
    let F : Param → SNews := fun z => ⟨f z, hf.schwartz (mem_univ z)⟩
    have hF : SNews.PlotOn F univ := SNews.plotOn hf isOpen_univ
    let G := fun x : Point => F (x.1, y)
    have hG : SNews.PlotOn G univ :=
      hF.comp (contDiff_fst.prodMk contDiff_const).contDiffOn (mapsTo_univ ..)
    have dm := (hm.differentiable (by simp) b).hasDerivAt
    refine ⟨(r b hb).1, ?_, fun N hN => ?_⟩
    · have dq : ContDiffAt ℝ 1 (fun t => B.four w (f (t, y))) b :=
        ((cd_four hB w G hG).comp
          (show ContDiff ℝ 1 (fun t : ℝ => (t, b)) from
            contDiff_id.prodMk contDiff_const)).contDiffAt
      have dr := ((cd_restMass (r b hb).1).comp b dq).differentiableAt one_ne_zero
      exact (mul_pos hB.unit (hi b hb)).trans_eq
        (congr_deriv hb _ dr (dm.const_mul B.R) (fun t ht => (r t ht).2)).symm
    · have de : ContDiffAt ℝ ∞ (fun t => (f (t, y)).energy N) b :=
        (hG.energy isOpen_univ (mem_univ (b, b)) (sky_ne hN)).comp (f := fun t => ((t, b), N)) b
          ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const)
      exact (mul_pos (price_pos hB hN) (hi b hb)).trans_eq
        (congr_deriv hb _ (de.differentiableAt (by simp))
          (((dm.sub_const (m b)).const_mul (B.price N)).add_const ((f (b, y)).energy N))
          (fun t ht => sub_eq_iff_eq_add.mp (energy_shift hB (s t ht) (s b hb) hN))).symm

end ADM
end Pulse
end

namespace Assembly.Main
attribute [scoped instance]
  BlackHoleFormation.Pulse.ADM.offset
  BlackHoleFormation.Pulse.ADM.stability
  BlackHoleFormation.Pulse.ADM.prediction
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

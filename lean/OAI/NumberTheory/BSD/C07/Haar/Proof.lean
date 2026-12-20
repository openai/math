module

public import OAI.NumberTheory.BSD.C07.Haar.Spec
public import OAI.NumberTheory.BSD.WindowPNT
import OAI.NumberTheory.BSD.C07.Haar.Active
import OAI.NumberTheory.BSD.C07.Haar.Geometry
import Mathlib.NumberTheory.Real.Irrational
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
set_option autoImplicit false
open Filter Topology Set MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD
namespace RotLaw

variable {G : PhaseGroup} {S : Set Nat.Primes} (R : RotLaw G S)
  {l : Ultrafilter ℝ}

theorem taper (b : G → ℝ) (hb : Continuous b) (hn : ∀ g, 0 ≤ b g)
    (a d : ℝ) (h : a ≤ d) :
    ∃ P : Profile G, Continuous P ∧
      (∀ z, z.t ∈ Icc a d → P z = b z.g) ∧
      P.mass ≤ (d-a+2) * ∫ g, b g ∂G.haar := by
  have hs : Icc a d ⊆ Ioo (a-1) (d+1) :=
    fun x hx => ⟨by cash [hx.1], by cash [hx.2]⟩
  obtain ⟨q,hq,hq₁,hq₂,he,hq₃⟩ := bump isCompact_Icc isOpen_Ioo hs
  have hf : Test (fun z : Z G => q z.t * b z.g) :=
    ⟨hq.time.cont.mul (hb.comp Z.continuous_g), hq.time.compact.mul_right⟩
  refine ⟨hf.profile (fun _ => mul_nonneg (hq₁ _) (hn _)), hf.cont, ?_, ?_⟩
  · intro z hz
    change q z.t * _ = _
    rw [he _ hz, one_mul]
  change (∫ z : Z G, q z.t * b z.g ∂κ G) ≤ _
  rw [Z.integral_κ hf.integrable]
  simp only [Z.t_mk, Z.g_mk, integral_const_mul]
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg hn)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (a-1) (d+1))
    (f := q) (fun x hx => by_contra fun he => hx (hq₃ (subset_tsupport _ he)))]
  calc
    _ ≤ ∫ _x in Ioo (a-1) (d+1), (1 : ℝ) :=
      setIntegral_mono_on hq.integrable.integrableOn (integrableOn_const (by simp))
        measurableSet_Ioo (fun _ _ => hq₂ _)
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul]
      cash

theorem bounded_words {W : Set (Z G)} (hd : Dense (Z.g '' W)) (r : ℝ) (hr : 0 < r) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ g : G, ∃ s ∈ W, |s.t| ≤ T ∧ dist g s.g < r := by
  suffices ∃ T : ℝ, 0 ≤ T ∧ ∀ g ∈ (univ : Set G), ∃ s ∈ W, |s.t| ≤ T ∧ dist g s.g < r by
    simpa using this
  refine isCompact_univ.induction_on (p := fun K =>
    ∃ T : ℝ, 0 ≤ T ∧ ∀ g ∈ K, ∃ s ∈ W, |s.t| ≤ T ∧ dist g s.g < r) ?_ ?_ ?_ ?_
  · exact ⟨0,le_rfl,by simp⟩
  · rintro _ _ h ⟨T,hT,h'⟩
    exact ⟨T,hT,fun _ hg => h' _ (h hg)⟩
  · rintro _ _ ⟨T,hT,h⟩ ⟨T',hT',h'⟩
    refine ⟨max T T',le_max_of_le_left hT,?_⟩
    rintro g (hg|hg)
    · obtain ⟨s,hs,ht,hd⟩ := h g hg
      exact ⟨s,hs,le_max_of_le_left ht,hd⟩
    · obtain ⟨s,hs,ht,hd⟩ := h' g hg
      exact ⟨s,hs,le_max_of_le_right ht,hd⟩
  · intro g _
    obtain ⟨_,⟨s,hs,rfl⟩,h⟩ := hd.exists_mem_open Metric.isOpen_ball
      ⟨g,Metric.mem_ball_self hr⟩
    exact ⟨Metric.ball s.g r, mem_nhdsWithin_of_mem_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball'.mpr h)),
      |s.t|, abs_nonneg _, fun x hx => ⟨s,hs,le_rfl,hx⟩⟩

variable [WindowPNT]

theorem excess_long (hS : S ∈ cofinite) (hl : (l : Filter ℝ) ≤ atTop)
    (c : Nat.Primes → ℝ) (M L : ℝ) (hL : 0 < L)
    (hsum : ∀ᶠ Y in (l : Filter ℝ),
      (∑ p ∈ primesOC (Y-L) Y, primeMass p * c p) ≤ 0)
    (P : Profile G) (hc : Continuous P) (z : Z G)
    (hP : ∀ t ∈ Ioc (-L) 0, ∀ p : S, ∀ᵐ h ∂(R.μ p),
      M - c p ≤ P (z * (Z.mk t h)⁻¹))
    (w : ℝ) (hw : w < M*L) :
    z ∈ R.excess l w P := by
  have hm := WindowPNT.mass (-L) 0
  rw [zero_sub, neg_neg, max_eq_left hL.le] at hm
  obtain ⟨ε,hε,hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ w+ε < M*L :=
    ⟨(M*L-w)/2,by cash,by cash⟩
  refine ⟨ε,hε,?_⟩
  filter_upwards [hsum, (eventually_sum_near hS (-L) 0).filter_mono hl,
    ((hm.const_mul M).mono_left hl).eventually (lt_mem_nhds hε')] with Y hy he hlt
  rw [D_eq]
  let f (y : Z G) := P (z*y⁻¹)
  have hf : Test f := (test hc).rev z
  calc
    w + ε < ∑ p ∈ near S Y (-L) 0, primeMass p * (M - c p) := by
      rw [he (fun p => primeMass p * (M-c p))]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [mul_comm _ M]
      apply hlt.trans_le
      rw [add_zero, ← sub_eq_add_neg]
      cash only [hy]
    _ ≤ ∑ p ∈ near S Y (-L) 0, R.term Y f p := by
      refine Finset.sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_left ?_ (primeMass_pos _).le
      simpa using integral_mono_ae (integrable_const (M-c p))
        (R.term_integrable hf _ p) (hP _ (mem_near.mp hp) p)
    _ ≤ _ := (R.summable hf Y).sum_le_tsum _ (fun _ _ => R.term_nonneg (f := f)
      (fun _ => P.nonneg _) _ _)

omit [WindowPNT] in
theorem ultra_late {p : ℝ → Prop} (h : ∀ B, ∃ Y, B < Y ∧ p Y) :
    ∃ l : Ultrafilter ℝ, (l : Filter ℝ) ≤ atTop ∧ ∀ᶠ Y in (l : Filter ℝ), p Y := by
  choose f hf hp using h
  refine ⟨(Ultrafilter.of atTop).map f, ?_, ?_⟩
  · change Tendsto f _ _
    exact (tendsto_atTop_mono (fun x => (hf x).le) tendsto_id).mono_left (Ultrafilter.of_le _)
  · exact show ∀ᶠ x in (Ultrafilter.of (atTop : Filter ℝ) : Filter ℝ), p (f x) from .of_forall hp

variable (hS : S ∈ cofinite) (hd : R.DenseRotation)
  {k : ℝ → Profile G → ℝ} (hk : KernelLaw k) (hp : R.Propagation k)
include hS hd hk hp

/-- Suppose `b` evaluated on inverse rotations is bounded below by
`M - c p`, where `c` has nonpositive weighted mean in final segments
along arbitrarily late times. Then the Haar mean of `b` is at least `M`. -/
theorem long (b : G → ℝ) (hb : Continuous b) (hn : ∀ g, 0 ≤ b g)
    (M : ℝ) (c : Nat.Primes → ℝ)
    (hsum : ∀ B, ∃ Y, B < Y ∧ ∀ t < Y, (∑ p ∈ primesOC t Y, primeMass p * c p) ≤ 0)
    (hc : ∀ p : S, ∀ᵐ h ∂(R.μ p), M - c p ≤ b h⁻¹) :
    M ≤ ∫ g, b g ∂G.haar := by
  let m := ∫ g, b g ∂G.haar
  have hm : 0 ≤ m := integral_nonneg hn
  by_contra! hM
  change m < M at hM
  obtain ⟨v,hv,hv'⟩ := exists_between hM
  let ε := (M-v)/2
  have hε : 0 < ε := by cash
  obtain ⟨r,hr,hr'⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hb) ε hε
  obtain ⟨l,hl,hs⟩ := ultra_late hsum
  obtain ⟨T,hT,hword⟩ := bounded_words (R.dense_angle_words hS hd hl) r hr
  obtain ⟨L,hL,hL'⟩ : ∃ L, 0 < L ∧ (L+T-(-T)+2)*m < v*L :=
    ⟨((2*T+2)*m+1)/(v-m), by cash, by cash⟩
  obtain ⟨P,hP,he,hmass⟩ := taper b hb hn (-T) (L+T) (by cash)
  refine hL'.not_ge ((R.mass_cover hk hp hl (by cash : 0 < v*L) hP ?_).trans hmass)
  intro g
  obtain ⟨s,hws,ht,hg⟩ := hword g
  refine ⟨s,hws, R.excess_long hS hl c (M-ε) L hL (hs.mono fun Y hy =>
    hy (Y-L) (by cash)) P hP _ ?_ _ (by cash)⟩
  intro t ht' p
  filter_upwards [hc p] with h hh
  rw [he]
  · simp only [Z.g_mul, Z.g_inv, Z.g_mk]
    have := hr' (show dist (g * s.g⁻¹ * h⁻¹) h⁻¹ < r by
      rw [← one_mul h⁻¹, ← mul_assoc, mul_one, dist_mul_right,
        ← dist_mul_right _ _ s.g, one_mul, inv_mul_cancel_right]
      exact hg)
    cash -zeta only [this, hh]
  · simp only [Z.t_mul, Z.t_inv, Z.t_mk]
    constructor <;> cash only [ht, ht'.1, ht'.2]

variable (a : Nat.Primes → ℤ)
  (htrace : ∀ p : S, ∀ᵐ g ∂(R.μ p),
      2 * Real.sqrt p.val.val * ((g : G) : ℍ).re = a p)

include htrace

theorem not_finite [Finite G] : False := by
  classical
  let b (g : G) : ℝ := if g = 1 then 0 else 1
  have hb : Continuous b := continuous_of_discreteTopology
  have hi : Integrable b G.haar :=
    hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlt : 0 < ∫ g, 1 - b g ∂G.haar :=
    integral_pos_of_integrable_nonneg_nonzero (x := 1) (continuous_const.sub hb)
      ((integrable_const _).sub hi) (fun g => by
        change 0 ≤ 1 - b g; unfold b; split <;> norm_num) (by simp [b])
  rw [integral_sub (integrable_const _) hi] at hlt
  simp at hlt
  refine hlt.not_ge (R.long hS hd hk hp b hb
    (fun g => by unfold b; split <;> norm_num) 1 (fun _ => 0) ?_ ?_)
  · exact fun B => ⟨B+1,by cash,fun _ _ => by simp⟩
  intro p
  filter_upwards [htrace p] with g hg
  have hne : g ≠ 1 := by
    rintro rfl
    apply p.val.property.irrational_sqrt.ne_rat (a p / 2)
    push_cast
    have hr : ((1 : G) : ℍ).re = 1 := rfl
    cash
  simp [b,hne]

variable (hsecond : ∀ B : ℝ, ∃ Y, B < Y ∧ ∀ t < Y,
  (∑ p ∈ primesOC t Y, primeMass p * ((a p : ℝ)^2 / p.val - 3/2)) ≤ 0)
include hsecond

theorem not_torus (he : G = torus) : False := by
  let b (g : G) := 4 - 4 * (g : ℍ).re ^ 2
  have hb : Continuous b := continuous_const.sub (continuous_const.mul
    ((Quaternion.continuous_re.comp (by fun_prop)).pow _))
  have hn (g : G) : 0 ≤ b g := by cash [UQuat.abs_re_le g]
  have hkmean : (∫ g, b g ∂G.haar) = 2 := by
    let i : G := ⟨qbU 1, he.symm ▸ qb_one_mem_torus⟩
    have e (g : G) : b g + b (i*g) = 4 := by
      have hr : ((i*g : G) : ℍ).re = -(g : ℍ).imI := by
        change ((qbU 1 : ℍ) * g).re = _
        simp [coe_qbU,qb_one]
      have hg : (g : UQuat) ∈ torus := he ▸ g.property
      cash [UQuat.torus_sq g hg]
    have hi : Integrable b G.haar :=
      hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi' : Integrable (fun g => b (i*g)) G.haar :=
      (hb.comp (continuous_const.mul continuous_id')).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have := integral_add hi hi'
    rw [integral_mul_left_eq_self] at this
    simp [e] at this
    cash
  have hlt : (∫ g, b g ∂G.haar) < 5/2 := by rw [hkmean]; norm_num
  refine hlt.not_ge (R.long hS hd hk hp b hb hn (5/2)
    (fun p => (a p : ℝ)^2 / p.val - 3/2) hsecond ?_)
  intro p
  filter_upwards [htrace p] with g hg
  have hp : 0 < (p.val.val : ℝ) := by exact_mod_cast p.val.property.pos
  unfold b
  rw [show ((g⁻¹ : G) : ℍ).re = (g : ℍ).re from UQuat.re_inv g, ← hg,
    mul_pow, mul_pow, Real.sq_sqrt hp.le]
  apply le_of_eq
  field_simp
  ring

theorem classify (hG : Finite G ∨ torus ≤ G) : G.Standard ∧ R.EqDist := by
  have hs : G.Standard := by
    rcases hG with h | h
    · exact (R.not_finite hS hd hk hp a htrace).elim
    · exact UQuat.standard_of_torus_lt
        (lt_of_le_of_ne h (Ne.symm (R.not_torus hS hd hk hp a htrace hsecond)))
  exact ⟨hs, R.eqDist_of_standard hk hp hS hd hs⟩

end RotLaw

public theorem fillHaar [WindowPNT] : C07.Haar where
  prepare := UQuat.prepare
  cosetPNT_of_mem hS R := R.cosetPNT_of_mem hS
  classify hS R hG hd a hsecond htrace _k hk hp :=
    R.classify hS hd hk hp a htrace hsecond hG
  shave R := R.shave
  excess_univ := RotLaw.excess_univ
  finite_support := RotLaw.D_finite

end OAI.NumberTheory.BSD

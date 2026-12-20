module

public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Ingredients
import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.TwoProbe
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EIDegree
import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Rotation

/-!
# Sharp Gaussian estimate for frames
-/

noncomputable section
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy

universe u
namespace OAI.NumberTheory.BSD.RADCOM.FrameBridge

open Gauss MeasureTheory Filter Topology

theorem reverseFatou
    {Ω : Type} [NormedAddCommGroup Ω] [MeasurableSpace Ω] {μ : Measure Ω} [Nice μ]
    {J : Type} {l : Filter J} [l.IsCountablyGenerated] [l.NeBot]
    {T : Type} [NormedAddCommGroup T] {t : J → T} {K : ℝ} (ht : ∀ᶠ j in l, ‖t j‖ ≤ K)
    {f : Ω → ℝ} {F : J → Ω → ℝ} (hf : Pleasant f) (hF : ∀ j, Pleasant (F j))
    {H : T × Ω → ℝ} (hH : Pleasant H)
    (hdom : ∀ᶠ j in l, ∀ x, F j x ≤ H (t j, x))
    (hlim : ∀ x r, f x < r → ∀ᶠ j in l, F j x < r)
    {r : ℝ} (heq : ∀ᶠ j in l, avg μ (F j) = r) :
    r ≤ avg μ f := by
  let G j x := max (f x) (F j x)
  have hG (j) : Pleasant (G j) := hf.max (hF j)
  have hg (x) : Tendsto (fun j ↦ G j x) l (𝓝 (f x)) :=
    tendsto_order.mpr ⟨fun _ ha ↦ .of_forall fun _ ↦ ha.trans_le (le_max_left ..),
      fun b hb ↦ (hlim x b hb).mono fun _ hj ↦ max_lt hb hj⟩
  obtain ⟨C,n,hC,hbound⟩ := hH.growth
  simp only [dist_zero_right] at hbound
  let B x := max |f x| (C * (1 + max K ‖x‖)^n)
  have hB : Pleasant B := by unfold B; fun_prop
  have hdom' : ∀ᶠ j in l, ∀ᵐ x ∂μ, ‖G j x‖ ≤ B x := by
    filter_upwards [hdom, ht] with j h hj
    refine .of_forall fun x ↦ abs_le.mpr ⟨?_, max_le ?_ ?_⟩
    · exact (neg_le.mpr ((neg_le_abs (f x)).trans (le_max_left ..))).trans (le_max_left ..)
    · exact (le_abs_self _).trans (le_max_left ..)
    · refine (h x).trans ((le_abs_self _).trans ((hbound _).trans ?_))
      refine le_max_of_le_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ?_ _) hC)
      exact add_le_add le_rfl (max_le_max hj le_rfl)
  have hi := tendsto_integral_filter_of_dominated_convergence B
    (.of_forall fun j ↦ (hG j).integrable.aestronglyMeasurable)
    hdom' hB.integrable (.of_forall hg)
  rw [avg_eq hf.integrable]
  apply ge_of_tendsto hi
  filter_upwards [heq] with j hj
  rw [← hj, ← avg_eq (hG j).integrable]
  exact avg_mono (hF j) (hG j) (fun _ ↦ le_max_right ..)

namespace SharpCalc

variable {B : Energy.Blocks} {v : Dims B} {L : Type u} [RankLat L]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : SharpCalc v L E)
variable [FiniteDimensional ℝ E]

@[local fun_prop] theorem pleasant_X : Pleasant s.X := by
  change Pleasant (fun x ↦ Form.xy v s.i (s.g x) (s.g x))
  fun_prop

@[local fun_prop] theorem pleasant_P : Pleasant s.P := by
  obtain ⟨c,hc⟩ := s.hd.bound
  refine Pleasant.mono_continuous (g := fun x ↦ c * (s.X x).dot 1)
    (by fun_prop) s.continuous_P (fun x ↦ ?_)
  change size (s.d.test (s.X x)).opt ≤ _
  rw [(s.hd.test (s.X_nn x)).size_opt]
  exact (hc.test (s.X_nn x)).sigma_le

@[local fun_prop] theorem pleasant_m : Pleasant s.m := by
  unfold m size; fun_prop

theorem pleasant_fd : Pleasant (fun x ↦ s.d.fd (s.P x)) := by
  borelize E (Form v)
  obtain ⟨C,_,h⟩ := s.hd.norm_fd_opt_test
  refine Pleasant.mono (g := fun x ↦ C * (s.X x).dot 1) (by fun_prop)
    (s.hd.stronglyMeasurable_fd_opt_test s.pleasant_X.measurable s.X_nn) (fun x ↦ ?_)
  rw [dist_zero_right]
  exact h _ (s.X_nn x)

@[local fun_prop] theorem pleasant_dxy : Pleasant s.dxy := by
  unfold dxy
  exact Pleasant.bilinear _ (by fun_prop) (s.pleasant_fd.comp (by fun_prop))

theorem pleasant_H : Pleasant (fun z : (ℝ × ℝ) × E × E ↦ s.H z.1.1 z.1.2 z.2) := by
  unfold H size rot
  fun_prop

@[local fun_prop] theorem pleasant_side (b) : Pleasant (s.side b) := by
  unfold side; fun_prop

theorem pleasant_R (c h) : Pleasant (s.R c h) := by
  unfold R rot; fun_prop

variable [MeasurableSpace E] [BorelSpace E] [Std E] [Centered (gauss E)]

def T := avg (gauss E) s.X

theorem T_nn : 0 ≤ s.T := by
  refine Form.nonneg_iff_dot.mpr fun Y hY ↦ ?_
  rw [T, ← avg_linear]
  exact avg_nonneg (by fun_prop) (fun x ↦ Form.dot_nonneg hY (s.X_nn x))

local notation "μ" => gauss E
local notation "ν" => gauss (E × E)

theorem avg_m : avg ν (fun z ↦ s.m z.1) = avg μ s.m := by
  rw [gauss_fubini (by fun_prop)]
  simp only [avg_pull]

theorem avg_side (b : ℝ) {c h} (hc : c^2 + h^2 = 1) :
    avg ν (fun z ↦ s.side b (rot c h z)) =
      (b / 2 + s.k / 2) * avg μ s.m + s.p * avg ν s.dxy := by
  rw [avg_comp (g := rot c h) (preserving_rotation hc) _ (s.pleasant_side _)]
  unfold side
  simp only [avg_pull, avg_m]

theorem avg_e : avg ν (fun z ↦ s.e (s.X z.1) (s.X z.2)) = s.e s.T s.T := by
  rw [gauss_fubini (by fun_prop)]
  simp only [avg_pull, T]

theorem avg_R {c h} (hc : c^2 + h^2 = 1) :
    avg ν (s.R c h) = s.e s.T s.T + s.k / 2 * avg μ s.m + s.p * avg ν s.dxy := by
  unfold R
  have hc' : c^2 + (-h)^2 = 1 := by rwa [neg_sq]
  simp only [avg_pull, s.avg_side _ hc, s.avg_side _ hc', avg_e, avg_m]
  ring

theorem fatou :
    s.e s.T s.T + s.k / 2 * avg μ s.m + s.p * avg ν s.dxy ≤
      (1 + s.a) * avg ν s.dxy := by
  let l := 𝓝[>] (0 : ℝ)
  let c := fun h : ℝ ↦ √(1 - h^2)
  have th : Tendsto (fun h ↦ h) l (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have tc : Tendsto c l (𝓝 1) := by
    simpa using ((th.pow 2).const_sub 1).sqrt
  have he : ∀ᶠ h in l, h ≠ 0 ∧ c h ^ 2 + h ^ 2 = 1 := by
    filter_upwards [self_mem_nhdsWithin, th.eventually (gt_mem_nhds zero_lt_one)] with h hh h1
    change 0 < h at hh
    refine ⟨hh.ne', ?_⟩
    rw [show c h ^ 2 = _ from Real.sq_sqrt (by nlinarith : 0 ≤ 1-h^2)]
    ring
  have hk : ∀ᶠ h in l, ‖(c h, h)‖ ≤ ‖((1:ℝ),(0:ℝ))‖ + 1 :=
    (tc.prodMk_nhds th).norm.eventually (ge_mem_nhds (lt_add_one _))
  conv_rhs => rw [← avg_const_mul]
  refine reverseFatou hk (by fun_prop) (fun h ↦ s.pleasant_R (c h) h)
    s.pleasant_H ?_ (fun z _ hr ↦ s.eventually_R tc th he z hr) ?_
  · filter_upwards [he] with h hh
    exact s.le_H hh.1 hh.2
  · filter_upwards [he] with h hh
    exact s.avg_R hh.2

theorem support_avg :
    avg ν s.dxy ≤ avg μ (fun x ↦ pair (s.d.test s.T).opt (s.P x)) := by
  rw [gauss_fubini s.pleasant_dxy]
  refine avg_mono (by fun_prop) ?_ (fun x ↦ ?_)
  · unfold pair size
    fun_prop
  · simp only [dxy, avg_pull]
    rw [← (s.adm_P x).fd_test]
    exact (s.hd.test s.T_nn).support ((s.adm_P x).test s.T)

theorem sharp :
    s.k / 2 * avg μ s.m + s.e s.T s.T ≤
      (1 + s.k / 2) * avg μ (fun x ↦ pair (s.d.test s.T).opt (s.P x)) := by
  have h := s.fatou
  unfold a at h
  have hk : 0 ≤ 1 + s.k / 2 := add_nonneg zero_le_one (half_pos s.k_pos).le
  exact (show _ ≤ (1 + s.k / 2) * avg ν s.dxy by linear_combination h).trans
    (mul_le_mul_of_nonneg_left s.support_avg hk)

end SharpCalc

public theorem sharp : Sharp.{u} where
  bound {_ _ L _ d e} hd i {_ _ _ _ _ _ _ _} g :=
    SharpCalc.sharp (L := L) ⟨d,e,hd,i,g⟩

public theorem attainment : Attainment.{u} where
  side hd _ _ _ ha _ hf := ⟨hd.adm_opt hf ha, hd.isOpt hf ha⟩

end OAI.NumberTheory.BSD.RADCOM.FrameBridge

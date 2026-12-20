module

public import OAI.NumberTheory.BSD.C05.Frame.Bench
public import OAI.NumberTheory.BSD.C05.Frame.Steps.Spin
public import OAI.NumberTheory.BSD.C05.Frame.Steps.Wallet
import OAI.NumberTheory.BSD.C05.Frame.Central.Gain
import OAI.NumberTheory.BSD.C05.Frame.Saturation
import OAI.NumberTheory.BSD.C05.Frame.GapStage
import OAI.NumberTheory.BSD.C05.Frame.Perturb.Theorem
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.GFrame

open Filter
open scoped BSD.GFrame.Studio.Fast

private theorem calibrated [Palette] [Refinery] [Studio.State.Spin] :
    Calibrated := by
  intro κ H δ hd
  by_contra! hc
  choose B s hk he hr bad using hc
  have steady := steady_of_ready s ⟨κ, hk⟩ ⟨H, he⟩ hr
  have fits := eventually_all.mpr fun b => (steady.saturation b).eventually (ge_mem_nhds hd)
  have scale := ((steady.size_trace true).pow 2).eventually
    (ge_mem_nhds (by simpa using hd : (0 : ℝ)^2 < δ))
  obtain ⟨n, hf, hs, ht⟩ := (fits.and (scale.and (steady.defect hd))).exists
  exact bad n ⟨hf, hs, ht⟩

open Matrix
open scoped Matrix.Norms.Frobenius
variable {m : ℕ} {κ H δ ε : ℝ}

namespace Bench

variable (B : Bench) (s : B.State) (F : Frame B.ι m)

private lemma C_trace (hm : 0 < m) (hH : 1 ≤ H) (h : (B.compress F).Capped H m) :
    wnorm B.w (B.C F 1) ≤ H * √m := by
  have h' := h.bias
  rw [B.compress_bias] at h'
  have pos : (0 : ℝ) < m := by positivity
  field_simp at h'
  have : 0 < H := zero_lt_one.trans_le hH
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt pos.le]
  cash only [h', hH, pos]

private abbrev charge := (wEuclidean B.w).comp (B.C F)

private lemma norm_charge (A) : ‖B.charge F A‖ = wnorm B.w (B.C F A) :=
  norm_wEuclidean B.w_nonneg _

private lemma charge_hs (hm : 0 < m) (hH : 1 ≤ H) (h : (B.compress F).Capped H m) :
    ∑ i, ∑ j, ‖B.charge F (single i j 1)‖ ^ 2 ≤ (4 * H * m)^2 := by
  simp_rw [B.norm_charge, B.hs F hm]
  rw [mul_pow, mul_comm ((4 * H)^2)]
  exact mul_le_mul_of_nonneg_left (h.energy.trans (by cash only [hH])) (sq_nonneg _)

private lemma C_bound (hm : 0 < m) (hH : 1 ≤ H) (h : (B.compress F).Capped H m)
    (A : Coin m) :
    wnorm B.w (B.C F A) ≤ ‖A‖ * (4 * H * m) := by
  have : 0 < H := zero_lt_one.trans_le hH
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← B.norm_charge]
  exact (Perturb.hs_bound ..).trans (mul_le_mul_of_nonneg_left
    (B.charge_hs F hm hH h) (sq_nonneg _))

private def feeAt (x : Coin m × Coin m) := B.defect s (B.C F x.1) (B.C F x.2)

private lemma fee_lip [Palette] {L R : ℝ} (hL : 0 ≤ L)
    (h : ∀ A, wnorm B.w (B.C F A) ≤ ‖A‖ * L)
    {x y : Coin m × Coin m} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    B.feeAt s F x ≤ B.feeAt s F y + 4 * R * L^2 * dist x y := by
  have bound {A D P : Coin m} (ha : dist A D ≤ dist x y) (hp : ‖P‖ ≤ R) :
      B.defect s (B.C F A) (B.C F P) - B.defect s (B.C F D) (B.C F P)
      ≤ 2 * (dist x y * L) * (R * L) := by
    refine (abs_le.mp (B.abs_defect_sub_left ..)).2.trans ?_
    rw [← map_sub]
    rw [dist_eq_norm] at ha
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      ((h _).trans (mul_le_mul_of_nonneg_right ha hL)) (by norm_num))
      ((h _).trans (mul_le_mul_of_nonneg_right hp hL)) (wnorm_nonneg ..) (by positivity)
  rw [Prod.norm_def, max_le_iff] at hx hy
  have both : dist x.1 y.1 ≤ dist x y ∧ dist x.2 y.2 ≤ dist x y :=
    max_le_iff.mp Prod.dist_eq.ge
  have second := bound both.2 hy.1
  rw [B.defect_comm, B.defect_comm s (B.C F y.2)] at second
  unfold feeAt
  linarith only [bound both.1 hx.2, second]

end Bench

variable [Palette]

private lemma cheap_lower (hd : 0 < δ) :
    Cheap κ H m (fun B s F => ∀ v,
      -δ * wnorm B.w v ≤ s.D (B.pc s v) (B.compress F).K) := by
  obtain ⟨l, hl⟩ := uniform_lower hd
  exact (Cheap.pass l).mono fun B s F h v =>
    (hl _ h v).trans (B.le_D_pc s (B.compress F).K_nonneg v)

namespace Calibrated
variable (cal : Calibrated)
include cal

private lemma slope_bound (hm : 0 < m) (hH : 1 ≤ H) :
    Cheap κ H m (fun B s F => (B.compress F).Capped H m →
      (B.compress F).slope s ≤ (4 * H)/√m) := by
  refine cal.slope.mono fun B s F h cap => h.trans ?_
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have sq : √m ^ 2 = m := Real.sq_sqrt (by positivity)
  have big : (1 : ℝ) ≤ H * √m := one_le_mul_of_one_le_of_one_le hH (Real.one_le_sqrt.mpr hm')
  field_simp
  cash only [hm', hH, sq, big, Real.sqrt_nonneg (m:ℝ), B.C_trace F hm hH cap]

private def tests (m : ℕ) : Set (Coin m × Coin m) :=
  {x | ‖x‖ ≤ 4 * m ∧ SplitPair x.1 x.2}

omit [Palette] cal in
private lemma mem_tests (hm : 0 < m) {u : Fin m → ℝ} {A : Coin m}
    (hu : u ⬝ᵥ u = 1) (hs : Aᵀ = A) (hz : A *ᵥ u = 0) (hA : ‖A‖ ≤ 4*m) :
    (vecMulVec u u, A) ∈ tests m := by
  refine ⟨?_, u, u, hu, hu, rfl, by rw [hs, hz], hz⟩
  rw [Prod.norm_def, Perturb.norm_outer, hu]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact max_le (by linarith only [hm']) hA

private lemma orth (hm : 0 < m) (hH : 1 ≤ H) (hd : 0 < δ) :
    Cheap κ H m (fun B s F => (B.compress F).Capped H m →
      ∀ x ∈ tests m, B.feeAt s F x ≤ δ) := by
  have : 0 < H := zero_lt_one.trans_le hH
  have tb : TotallyBounded (tests m) :=
    (isCompact_closedBall 0 (4 * (m : ℝ))).totallyBounded.subset fun _ hx =>
      mem_closedBall_zero_iff.mpr hx.1
  exact Cheap.net tb (fun B s F => B.feeAt s F)
    (by positivity : 0 < 4 * (4 * m) * (4 * H * m)^2) hd
    (fun _ hx => cal.split hx.2 (half_pos hd))
    (fun B s F h _ hx _ hy => B.fee_lip s F (by positivity)
      (B.C_bound F hm hH h) hx.1 hy.1)

variable [Refinery]

private theorem centralize (hH : 1 ≤ H) (he : 0 < ε) :
    ∀ᶠ m in atTop, Cheap κ H m (fun B s F => (B.compress F).Capped H m →
      ∃ t, Nonempty (Travel s t) ∧
        (B.compress F).slope t ≤ ε ∧ (B.compress F).residueP t ≤ ε) := by
  have hb : 1 ≤ 4 * H := by linarith only [hH]
  filter_upwards [eventually_gt_atTop 0, Perturb.perturb.{0} hb he] with m hm h
  obtain ⟨δ, hd, perturb⟩ := h
  refine ((cal.slope_bound hm hH).and ((cheap_lower hd).and (cal.orth hm hH hd))).mono ?_
  rintro B s F ⟨slope, lower, orth⟩ cap
  obtain ⟨t, r, ht, hav⟩ := perturb s (B.compress F).K (B.compress F).K_nonneg (slope cap)
    (B.charge F) (fun A => B.pc s (B.C F A)) (B.charge_hs F hm hH cap)
    (by
      rw [B.norm_charge]
      exact (B.C_trace F hm hH cap).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hH]) (Real.sqrt_nonneg _)))
    (fun A => by rw [B.norm_charge, B.size_pc])
    (fun A D => by
      rw [← map_sub, B.norm_charge, map_sub]
      exact B.dist_pc_le ..)
    (fun a ha A => by rw [map_smul, B.pc_smul s ha])
    (fun _ => B.ok_pc ..)
    (fun _ => by rw [B.norm_charge]; exact lower _)
    (fun u A hu hs hz hA => by
      simp only [Bench.charge, LinearMap.comp_apply, inner_wEuclidean B.w_nonneg]
      exact orth cap (vecMulVec u u, A) (mem_tests hm hu hs hz hA))
  refine ⟨t, ⟨r⟩, ht, le_of_eq_of_le ?_ hav⟩
  exact av_congr fun x => by rw [B.move_pc, twin, B.compress_c_vecMulVec, map_smul]; rfl

private theorem boostable : Boostable := by
  intro κ H hH n ε he
  obtain ⟨δ, hd, drop⟩ := drop_bound hH he
  obtain ⟨l, tuned⟩ := cal κ H δ hd
  have small₁ : ∀ᶠ m : ℕ in atTop, H / m ≤ δ :=
    (tendsto_natCast_atTop_atTop.const_div_atTop H).eventually (ge_mem_nhds hd)
  have small₂ : ∀ᶠ m : ℕ in atTop, (4 * H)/√m ≤ tol l :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (4 * H)).eventually
      (ge_mem_nhds (tol_pos l))
  filter_upwards [eventually_gt_atTop 0, small₁, small₂,
    cal.centralize (κ := κ) hH (lt_min hd (tol_pos n))] with m hm h₁ h₂ cheap
  refine (cheap.and ((Cheap.pass n).and ((Cheap.pass l).and
    ((cal.slope_bound hm hH).and (cal.pairedErr hd))))).mono ?_
  rintro B s F ⟨center, pass, pass', slope, hp⟩ hk cap
  have ht := tuned (B.compress F) s hk cap.energy ⟨pass', (slope cap).trans h₂⟩
  obtain ⟨t, ⟨r⟩, hs, hr⟩ := center cap
  refine ⟨t, ⟨r⟩, ⟨pass, hs.trans (min_le_right ..)⟩,
    drop _ r cap.energy (le_trans ?_ h₁) ht hp (hr.trans (min_le_left ..))⟩
  exact (le_div_iff₀' (by positivity : (0:ℝ) < m)).mpr cap.bias

end Calibrated

public theorem zeroResidual [Refinery] [Studio.State.Spin] [Studio.Wallet] [Studio.Dial] :
    ZeroResidual :=
  calibrated.boostable.zeroResidual fun _ h => h.gain

end OAI.NumberTheory.BSD.GFrame

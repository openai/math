module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Sector.Window

/-!
# Sector recovery
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

namespace Sector
open Note
open scoped Real

/-- n+1 equally spaced centers for sampling every n'th coefficient:
this slack ensures a strict separation even at sector boundaries. -/
def offset (n : ℕ) (j : Fin (n+1)) : ℝ :=
  -π + (2*j.val + 1) * (π / ((n:ℝ) + 1))


def arc (n : ℕ) : ℝ := π / n

def level (a : ℝ) : ℝ := √((1 + Real.cos a) / 2)

def height (n : ℕ) : ℝ := level (arc n)

variable {n : ℕ}

lemma arc_pos (hn : 0 < n) : 0 < arc n := by unfold arc; positivity

lemma arc_pi (hn : 0 < n) : arc n ≤ π :=
  div_le_self Real.pi_pos.le (by exact_mod_cast hn)

lemma arc_strict (hn : 0 < n) : arc (n+1) < arc n :=
  div_lt_div_of_pos_left Real.pi_pos (by positivity) (by exact_mod_cast n.lt_succ_self)

lemma mul_arc (hn : 0 < n) : n * arc n = π :=
  mul_div_cancel₀ _ (by positivity)

lemma strictAnti_level : StrictAntiOn level (Set.Icc 0 π) := by
  intro x hx y hy h
  exact Real.sqrt_lt_sqrt (by linarith [Real.neg_one_le_cos y])
    (by linarith [Real.strictAntiOn_cos hx hy h])

lemma height_nonneg (n) : 0 ≤ height n := Real.sqrt_nonneg _

lemma height_strict (hn : 0 < n) : height n < height (n+1) :=
  strictAnti_level ⟨(arc_pos n.succ_pos).le,arc_pi n.succ_pos⟩
    ⟨(arc_pos hn).le,arc_pi hn⟩ (arc_strict hn)

lemma height_pos (hn : 0 < n) : 0 < height (n+1) :=
  (height_nonneg n).trans_lt (height_strict hn)

lemma height_lim : Tendsto height atTop (𝓝 1) := by
  have a : Tendsto arc atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have c : Continuous level := by unfold level; fun_prop
  have ha : level 0 = 1 := by norm_num [level]
  rw [← ha]
  exact (c.tendsto 0).comp a


lemma base_level (θ a : ℝ) :
    ‖base θ (phase (θ+a))‖ = level a := by
  rw [base,phase_add,mul_div_cancel_left₀ _ (phase_ne θ),level,
    ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm, Complex.normSq_add,
    Complex.normSq_one, ← Complex.sq_norm, norm_phase, one_mul, Complex.conj_re,
    phase, Complex.exp_ofReal_mul_I_re]
  ring

lemma level_near (hn : 0 < n) {a} (ha : |a| ≤ arc n) :
    height n ≤ level a := by
  rw [show level a = level |a| by simp [level]]
  exact strictAnti_level.antitoneOn ⟨abs_nonneg _,ha.trans (arc_pi hn)⟩
    ⟨(arc_pos hn).le,arc_pi hn⟩ ha

lemma level_far (hn : 0 < n) {a} (ha : arc n ≤ a) (hb : arc n ≤ 2*π - a) :
    level a ≤ height n := by
  have k {b} (h : arc n ≤ b) (h' : b ≤ π) : level b ≤ height n :=
    strictAnti_level.antitoneOn ⟨(arc_pos hn).le,arc_pi hn⟩
      ⟨(arc_pos hn).le.trans h,h'⟩ h
  rcases le_total a π with h | h
  · exact k ha h
  · simpa [level] using k hb (by linarith)


lemma offset_near {a} (ha : a ∈ Set.Ioc (-π) π) (n : ℕ) :
    ∃ j : Fin (n+1), |a - offset n j| ≤ arc (n+1) := by
  let r := (a + π) / (2 * arc (n+1))
  have hp := mul_pos (by norm_num : (0:ℝ) < 2) (arc_pos n.succ_pos)
  have c : 0 < ⌈r⌉₊ := Nat.ceil_pos.mpr (div_pos (by linarith [ha.1]) hp)
  have d : ⌈r⌉₊ ≤ n+1 :=
    Nat.ceil_le.mpr ((div_le_iff₀ hp).mpr (by linarith [ha.2,mul_arc n.succ_pos]))
  let j : Fin (n+1) := ⟨⌈r⌉₊ - 1, by omega⟩
  have je : j.val = ⌈r⌉₊ - 1 := rfl
  have lo : j.val < r := Nat.lt_ceil.mp (by omega)
  have up : r ≤ (j.val : ℝ) + 1 := (Nat.le_ceil r).trans (by
    exact_mod_cast (show ⌈r⌉₊ ≤ j.val + 1 by omega))
  rw [show r = _ from rfl, lt_div_iff₀ hp] at lo
  rw [show r = _ from rfl, div_le_iff₀ hp] at up
  refine ⟨j,?_⟩
  rw [offset, show π / ((n:ℝ) + 1) = arc (n+1) by simp [arc], abs_le]
  constructor <;> linarith


lemma separates (hn : 0 < n) (θ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ j : Fin (n+1),
      height (n+1) ≤ ‖base (θ + offset n j) z‖ ∧
      ∀ k : Fin n, 0 < k.val →
        ‖base (θ + offset n j) (z * rotation n k)‖ ≤ height n := by
  let a := (z / phase θ).arg
  obtain ⟨j,hj⟩ := offset_near (a:=a) (Complex.arg_mem_Ioc _) n
  let b := a - offset n j
  have hab : phase a = z / phase θ := by
    simpa [hz,a,phase, show ‖Complex.exp (θ * Complex.I)‖ = 1 from norm_phase θ]
      using Complex.norm_mul_exp_arg_mul_I (z / phase θ)
  have hz' : z = phase ((θ + offset n j) + b) := by
    rw [show (θ + offset n j) + b = θ + a by unfold b; ring,phase_add,hab,
      mul_div_cancel₀ _ (phase_ne θ)]
  refine ⟨j,?_,fun k hk => ?_⟩
  · rw [hz',base_level]
    exact level_near n.succ_pos hj
  · rw [hz',rotation, ← phase_add, add_assoc _ b, base_level,
      show 2 * π * k.val / n = 2 * (k.val * arc n) by unfold arc; ring]
    have bh : |b| ≤ arc n := hj.trans (arc_strict hn).le

    rw [abs_le] at bh
    have l : 1 * arc n ≤ k.val * arc n := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hk) (arc_pos hn).le
    have h : ((k.val : ℝ) + 1) * arc n ≤ n * arc n := mul_le_mul_of_nonneg_right
      (by exact_mod_cast k.isLt) (arc_pos hn).le
    exact level_far hn (by linarith) (by linarith [mul_arc hn])

variable {L M K : ℕ}

def Focus (n K : ℕ) : Prop := 2 * (n:ℝ) * height n ^ K ≤ height (n+1) ^ K

lemma eventually_focus (hn : 0 < n) : ∀ᶠ K in atTop, Focus n K := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (height_nonneg n) (height_pos hn).le)
    ((div_lt_one (height_pos hn)).mpr (height_strict hn))).const_mul (2 * (n:ℝ))
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds one_pos)] with K hk
  rw [div_pow, ← mul_div_assoc, div_le_one (pow_pos (height_pos hn) _)] at hk
  exact hk


lemma recover (hn : 0 < n) (hl : 0 < L) (hf : Focus n K)
    (v : Band L M → ℂ) (θ : ℝ) {B : ℝ}
    (h : ∀ i j, ‖extract K n (θ + offset n i) v j‖ ≤ B) :
    ‖v‖ ≤ (((L+M+K : ℕ) : ℝ) * ((2 * (n:ℝ)) * (height (n+1))⁻¹ ^ K)) * B := by
  have cont : Continuous (fun z => (poly v).eval z) := by
    simp_rw [poly_eval]
    fun_prop
  obtain ⟨z,hz,hmax⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn
    ⟨1, by simp⟩ cont.norm.continuousOn
  rw [Metric.mem_sphere, dist_zero_right] at hz
  let b := ‖(poly v).eval z‖
  have bp : 0 ≤ b := norm_nonneg _
  have hb (w : ℂ) (hw : ‖w‖ = 1) : ‖(poly v).eval w‖ ≤ b :=
    hmax (by simpa using hw)
  refine (poly_lower v hl hb).trans ?_
  obtain ⟨i,hi,hj⟩ := separates hn θ hz
  let p := window K (θ + offset n i) v
  have low : b * height (n+1)^K ≤ ‖p.eval z‖ := by
    rw [show p = _ from rfl,window_eval,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (height_nonneg _) hi _) bp

  let f (j : Fin n) := p.eval (z * rotation n j)
  let o : Fin n := ⟨0,hn⟩
  have far (j : Fin n) (hj' : j ∈ Finset.univ.erase o) :
      ‖f j‖ ≤ b * height n ^ K := by
    unfold f p
    rw [window_eval,norm_mul,norm_pow]
    have jp : 0 < j.val := Nat.pos_of_ne_zero (fun he =>
      (Finset.mem_erase.mp hj').1 (Fin.ext he))
    exact mul_le_mul (hb _ (by simp [hz]))
      (pow_le_pow_left₀ (norm_nonneg _) (hj j jp) _) (by positivity) bp
  have tail : ‖∑ j ∈ Finset.univ.erase o, f j‖ ≤ n * (b * height n ^ K) := by
    refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ far).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg bp (pow_nonneg (height_nonneg _) _))
    exact_mod_cast Finset.card_erase_le.trans (show (Finset.univ (α:=Fin n)).card ≤ n by simp)

  have mid : b * height (n+1)^K ≤
      ((L+M+K : ℕ) : ℝ) * (n * B) + n * (b * height n ^ K) := by
    refine low.trans ?_
    rw [show p.eval z = f o by simp [f,o],
      eq_sub_iff_add_eq.mpr (Finset.add_sum_erase _ f (Finset.mem_univ o))]
    exact (norm_sub_le ..).trans (add_le_add (extract_sum _ _ _ hl hn hz (h i)) tail)
  rw [inv_pow]
  have hp := pow_pos (height_pos hn) K
  field_simp
  unfold Focus at hf
  linear_combination 2*mid + b*hf


lemma base_sq (θ : ℝ) {u : ℂ} (hu : ‖u‖ = 1) (r : ℝ) :
    4 * ‖base θ (circleMap 0 r θ * u)‖^2 =
      (1+r)^2 - r * dist 1 u ^ 2 := by
  rw [circleMap_zero, base, ← phase,
    show ((r:ℂ) * phase θ) * u / phase θ = r * u by
      rw [mul_right_comm, mul_div_cancel_right₀ _ (phase_ne θ)]]
  have one : Complex.normSq u = 1 := by rw [← Complex.sq_norm,hu]; norm_num
  rw [norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm,
    dist_eq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
  simp [one]
  ring

/-- Off-sector exponential cutoff, at any desired cost slope. -/
lemma cutoff {η : ℝ} (hη : 0 < η) (c : ℝ) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ (θ : ℝ) (u : ℂ), ‖u‖ = 1 → η ≤ dist 1 u →
      ‖base θ (circleMap 0 (Real.exp s) θ * u)‖ ≤ Real.exp (c*s) := by
  have hf : Continuous fun s => (1 + Real.exp s)^2 - Real.exp s * η^2 := by fun_prop
  have hg : Continuous fun s => 4 * Real.exp (c*s) ^ 2 := by fun_prop
  filter_upwards [(hf.tendsto 0).eventually_lt (hg.tendsto 0) (by simp; nlinarith)]
    with s hs θ u hu hd
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  have he := base_sq θ hu (Real.exp s)
  have hp := sq_le_sq' (show -(dist 1 u) ≤ η by linarith) hd

  linear_combination he/4 + hs/4 + Real.exp s * hp / 4

end Sector
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound

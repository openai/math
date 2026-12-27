module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Rig

/-! # Two-point local transmission

Source a, target b. Use the coordinate
`(z-b) / (δ*(z-a)^2)`. Its powers either create large-order
target zeroes or large-order source poles (in the sense that
we will read between these mode windows), yet are exponentially
tiny on a large circle.

Input mixer extracts negative coefficients at the source.
Output mixer uses a Taylor jet in this coordinate at the target.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open Set Filter Topology Metric RS
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]

open Laurent Note
open Real (exp)
variable {p : Gauge X} {x y : X} {f g : X → ℂ} {z w : ℂ}
variable {ι : Type} {H : Config X ι}


structure Seed (a b : ℂ) where
  ha : ‖a‖ ≤ 1
  hb : ‖b‖ ≤ 1
  gap : ‖b-a‖ = 1
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ 1
  t : ℂ → ℂ
  zero : t 0 = b
  close : ∀ w, ‖w‖ ≤ 1 → ‖t w - b‖ ≤ 1/2
  ét : ∀ w, ‖w‖ ≤ 1 → ÉtAt t w
  spec : ∀ w, ‖w‖ ≤ 1 → (t w - b) / (t w - a)^2 = δ*w

lemma ét_mul_left {u : ℂ} (hu : u ≠ 0) (z : ℂ) : ÉtAt (u * ·) z := by
  rw [étAt_complex]
  exact ⟨analyticAt_const.mul analyticAt_id, by simpa⟩

lemma ét_div_right {u : ℂ} (hu : u ≠ 0) (z : ℂ) : ÉtAt (· / u) z := by
  rw [étAt_complex]
  exact ⟨analyticAt_id.div analyticAt_const hu, by simp [hu]⟩

variable {a b : ℂ}

lemma seed_exists (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (gap : ‖b-a‖ = 1) :
    Nonempty (Seed a b) := by
  have hn : (b-a)^2 ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp (by rw [gap]; norm_num))
  have hg : HolAt (fun z => (z-a)^2) b :=
    holAt_complex.mpr ((analyticAt_id.sub analyticAt_const).pow _)
  have he : ÉtAt (fun z => (z-b)/(z-a)^2) b := by
    apply (((ét_sub_right b b).holAt.div hg hn).ét_iff (by simp)).mpr
    exact ((ét_sub_right b b).sharp (by simp)).div (hg.sharp hn)
  obtain ⟨c,hc,e⟩ := he
  have h0 : c b = 0 := by rw [e]; simp
  have ht : 0 ∈ c.target := h0 ▸ c.map_source hc
  have he : c.symm 0 = b := by rw [← h0,c.left_inv hc]
  have h : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ c.target ∧ ‖c.symm z - b‖ ≤ 1/2 := by
    refine (eventually_mem_set.mpr (c.target_mem_nhds ht)).and ?_
    exact ((c.symm.continuousAt ht).sub continuousAt_const).norm.eventually
      (ge_mem_nhds (by norm_num [he]))
  obtain ⟨d,hd,h⟩ := nhds_basis_closedBall.mem_iff.mp h
  let r := min d 1
  have hr : 0 < r := by unfold r; positivity
  have hs w (hw : ‖w‖ ≤ 1) : (r:ℂ)*w ∈ c.target ∧ ‖c.symm (r*w) - b‖ ≤ 1/2 := by
    apply h
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le hw).trans (min_le_left ..)
  refine ⟨ha,hb,gap,r,hr,min_le_right ..,fun w => c.symm (r*w),by simpa,
    fun w hw => (hs w hw).2,
    fun w hw => (c.symm.étAt (hs w hw).1).comp (ét_mul_left (by exact_mod_cast hr.ne') _),
    fun w hw => ?_⟩
  have h := c.right_inv (hs w hw).1
  rwa [e] at h

def zoom (a : ℂ) (r : ℝ) (w : ℂ) := a + r*w

@[simp] lemma zoom_zero (a : ℂ) (r : ℝ) : zoom a r 0 = a := by simp [zoom]

variable {R r C : ℝ} {N : ℕ}

lemma ét_zoom (a : ℂ) (hr : 0 < r) (w : ℂ) : ÉtAt (zoom a r) w :=
  (ét_add_left a _).comp (ét_mul_left (by exact_mod_cast hr.ne') w)

lemma norm_zoom_sub (a : ℂ) (hr : 0 < r) (w : ℂ) : ‖zoom a r w - a‖ = r*‖w‖ := by
  simp [zoom,abs_of_pos hr]

namespace Seed
variable (s : Seed a b)

lemma cast_ne : (s.δ:ℂ) ≠ 0 := by exact_mod_cast s.pos.ne'

lemma target_small (hw : ‖w‖ ≤ 1) : ‖s.t w‖ ≤ 2 :=
  (norm_le_norm_sub_add (s.t w) b).trans (by linarith [s.close w hw,s.hb])

lemma wt_soft : Soft 1 (fun w => s.t w-a) 3 := by
  refine soft_analytic fun w hw => ⟨(holAt_complex.mp (s.ét w hw).holAt).sub analyticAt_const, ?_⟩
  exact (norm_sub_le ..).trans (by linarith [s.target_small hw,s.ha])

def u (z : ℂ) := (z-b)/(z-a)^2/s.δ

def model (m : ℕ) (z : ℂ) := (z-a)⁻¹ * s.u z ^ m

lemma depth (m : ℕ) : Depth a (-2*m-1) (s.model m) := by
  have ha := (ét_sub_right a a).sharp (by simp)
  have hu : Depth a (-2) s.u :=
    ((ét_sub_right b a).holAt.depth.div (ha.pow 2)).div (sharp_const s.cast_ne)
  rw [show -2*(m:ℤ)-1 = -1+m*(-2) by ring]
  exact ha.inv.depth.mul (hu.pow m)

lemma hol (m : ℕ) (hz : z ≠ a) : AnalyticAt ℂ (s.model m) z := by
  have ha := analyticAt_id (𝕜:=ℂ) (z:=z)
  have hn := sub_ne_zero.mpr hz
  have hu : AnalyticAt ℂ s.u z :=
    ((ha.sub analyticAt_const).div ((ha.sub analyticAt_const).pow 2) (pow_ne_zero _ hn)).div
      analyticAt_const s.cast_ne
  exact ((ha.sub analyticAt_const).inv hn).mul (hu.pow m)

lemma direct (m : ℕ) (hw : ‖w‖ ≤ 1) : (s.t w-a) * s.model m (s.t w) = w^m := by
  have h : s.t w-a ≠ 0 := by
    intro he
    have := s.close w hw
    rw [sub_eq_zero.mp he,norm_sub_rev,s.gap] at this
    norm_num at this
  rw [model,u,s.spec w hw,mul_inv_cancel_left₀ h,mul_div_cancel_left₀ _ s.cast_ne]

def cost := 2/s.δ

lemma cost_ge : 2 ≤ s.cost := by
  rw [cost,le_div_iff₀ s.pos]
  linarith [s.small]

lemma norm_u (z : ℂ) : ‖s.u z‖ = ‖z-b‖/‖z-a‖^2/s.δ := by
  simp [u,abs_of_pos s.pos]

include s in
lemma target_le (z : ℂ) : ‖z-b‖ ≤ ‖z-a‖ + 1 := by
  simpa only [dist_eq_norm_sub,norm_sub_rev a b,s.gap] using dist_triangle z a b

def seam := 1+s.cost * exp 1

lemma decay (hz : s.seam ≤ ‖z‖) : 1 ≤ ‖z-a‖ ∧ ‖s.u z‖ ≤ exp (-1) := by
  have hz' : s.cost * exp 1 ≤ ‖z-a‖ := by
    unfold seam at hz
    linarith [norm_le_norm_sub_add z a,s.ha]
  have h1 : 1 ≤ ‖z-a‖ := (one_le_mul_of_one_le_of_one_le
    (by linarith [s.cost_ge] : 1 ≤ s.cost) (Real.one_le_exp (by norm_num))).trans hz'
  have hp : 0 < ‖z-a‖ := by linarith
  refine ⟨h1,?_⟩
  calc
    _ ≤ (2*‖z-a‖)/‖z-a‖^2/s.δ := by
      rw [s.norm_u]; have := s.pos; gcongr
      linarith [s.target_le z]
    _ = s.cost / ‖z-a‖ := by dsimp [cost]; field_simp
    _ ≤ _ := by rw [Real.exp_neg,← one_div,div_le_div_iff₀ hp (Real.exp_pos _),one_mul]; exact hz'

lemma collar (R : ℝ) (m : ℕ) : Collar R s.seam (s.model m) (exp (-m)) := by
  refine ⟨(Real.exp_pos _).le,
    fun _ hz => s.hol m (sub_ne_zero.mp (norm_pos_iff.mp
      (zero_lt_one.trans_le (s.decay hz.1).1))),fun z hz => ?_⟩
  rw [model,norm_mul,norm_inv,norm_pow]
  refine (mul_le_mul (inv_le_one_of_one_le₀ (s.decay hz.1).1)
    (pow_le_pow_left₀ (norm_nonneg _) (s.decay hz.1).2 m)
    (by positivity) (by norm_num)).trans ?_
  rw [one_mul,pow_exp,neg_one_mul]

/-- Input mixer. -/
def send (r : ℝ) (m k : ℕ) := coeff (minus k) (s.model m ∘ zoom a r)

lemma growth (hr : 0 < r) (hr' : r ≤ 1) (hc : s.cost ≤ C) :
    r⁻¹ ≤ s.cost/r^2 ∧ s.cost/r^2 ≤ exp (C * (1-Real.log r)) := by
  have h2 := s.cost_ge.trans hc
  have hlog : Real.log r ≤ 0 := Real.log_nonpos hr.le hr'
  constructor
  · rw [← one_div,div_le_div_iff₀ hr (by positivity)]
    nlinarith [s.cost_ge]
  · calc
      _ ≤ exp C/r^2 := by gcongr; linarith [Real.add_one_le_exp C]
      _ = exp (C - 2*Real.log r) := by rw [Real.exp_sub,two_mul,Real.exp_add,Real.exp_log hr,sq]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

lemma send_bound (hr : 0 < r) (hr' : r ≤ 1) (hc : s.cost ≤ C) (m k : ℕ) :
    ‖s.send r m k‖ ≤ r⁻¹ * exp (C*(1-Real.log r)*m) := by
  have ha w (hw : w ≠ 0) : zoom a r w ≠ a :=
    sub_ne_zero.mp (norm_pos_iff.mp (by rw [norm_zoom_sub a hr]; positivity))
  unfold send
  trans (1:ℝ)^(-minus k)*(r⁻¹ * exp (C*(1-Real.log r)*m))
  swap; · simp
  refine norm_coeff_le _ one_pos (fun w hw _ => (s.hol m (ha w hw)).comp
    (holAt_complex.mp (ét_zoom _ hr _).holAt)) (fun w hw => ?_)
  let z := zoom a r w
  have h : ‖z-a‖ = r := by rw [norm_zoom_sub a hr,hw,mul_one]
  have hle : ‖z-b‖ ≤ 2 := by linarith [s.target_le z]
  change ‖s.model m z‖ ≤ _
  rw [model,norm_mul,norm_inv,h,norm_pow,← pow_exp]
  gcongr
  refine le_trans ?_ (s.growth hr hr' hc).2
  rw [s.norm_u,h,cost,div_right_comm]
  have := s.pos
  gcongr

def sub (r : ℝ) (w : ℂ) := (s.t w - b)/r

@[simp] lemma sub_zero (r : ℝ) : s.sub r 0 = 0 := by simp [sub,s.zero]

lemma ét_sub (hr : 0 < r) (hw : ‖w‖ ≤ 1) : ÉtAt (s.sub r) w :=
  (ét_div_right (by exact_mod_cast hr.ne') _).comp ((ét_sub_right b _).comp (s.ét w hw))

lemma zoom_sub (hr : 0 < r) (w : ℂ) : zoom b r (s.sub r w) = s.t w := by
  rw [zoom,sub,mul_div_cancel₀ _ (by exact_mod_cast hr.ne'),add_sub_cancel]

/-- Weighted substitution on output germs. -/
def read (r : ℝ) : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) where
  toFun f := fun w => (s.t w-a) * f (s.sub r w)
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

lemma read_starts (hr : 0 < r) {f : ℂ → ℂ} {n : ℤ} (hf : Starts n f) :
    Starts n (s.read r f) := by
  have h0 : ‖(0:ℂ)‖ ≤ 1 := by simp
  exact depth_complex.mp ((s.wt_soft 0 h0).1.reg_mul (Depth.comp
    (by simpa using depth_complex.mpr hf) (s.ét_sub hr h0)))

/-- Output mixer. -/
def hear (r : ℝ) (n k : ℕ) := coeff n (s.read r (fun z => z^k))

lemma hear_bound (hr : 0 < r) (hr' : r ≤ 1) (hc : s.cost ≤ C) (n k : ℕ) :
    ‖s.hear r n k‖ ≤ 3 * exp (C*(1-Real.log r)*n) := by
  unfold hear
  by_cases h : k ≤ n
  swap
  · rw [(s.read_starts hr (by simpa using starts_zpow (k:ℤ))).coeff_eq_zero (by omega),norm_zero]
    positivity
  have hsoft : Soft 1 (fun w => s.sub r w ^ k) (exp (C*(1-Real.log r)*n)) := by
    refine soft_analytic fun w hw =>
      ⟨(holAt_complex.mp (s.ét_sub hr hw).holAt).pow _,?_⟩
    rw [norm_pow,sub,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,← pow_exp]
    trans (r⁻¹)^k
    · gcongr; rw [← one_div]; gcongr; linarith [s.close w hw]
    have hg := s.growth hr hr' hc
    exact (pow_le_pow_right₀ ((one_le_inv₀ hr).mpr hr') h).trans
      (pow_le_pow_left₀ (by positivity) (hg.1.trans hg.2) n)
  exact (s.wt_soft.mul hsoft).cauchy_one le_rfl n

lemma hear_sum (hr : 0 < r) {f : ℂ → ℂ} (hf : Starts 0 f) {n : ℕ} (hn : n < N) :
    coeff n (s.read r f) = ∑ k : Fin N, s.hear r n k * coeff k f := by
  have h := s.read_starts hr (taylor_tail hf N)
  rw [map_sub] at h
  have e : taylor N f = ∑ k : Fin N, coeff k f • fun z => z^k.val := by
    ext; simp [taylor_eq,mul_comm]
  rw [h.coeff_ext (by omega : (n:ℤ) < N),e]
  simp [hear,mul_comm]

/-- Weight after substitution on the large disk. -/
def rx : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) where
  toFun f := fun w => (s.t w-a) * f (s.t w)
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

lemma rx_direct (n m : ℕ) : coeff n (s.rx (s.model m)) = if n=m then 1 else 0 := by
  have e : s.rx (s.model m) =ᶠ[𝓝[≠] 0] fun z => z^(m:ℤ) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0:ℂ) zero_lt_one)]
      with z hz using (s.direct m (mem_closedBall_zero_iff.mp hz)).trans (by simp)
  rw [coeff_congr _ e,coeff_power]
  simp [eq_comm]

lemma rx_bound (hR : 2 ≤ R) {f : ℂ → ℂ} (hf : Soft R f C) (n : ℕ) :
    ‖coeff n (s.rx f)‖ ≤ 3*C :=
  (s.wt_soft.mul (hf.comp (fun w hw => ⟨s.ét w hw,(s.target_small hw).trans hR⟩))).cauchy_one le_rfl n

lemma relay (hr : 0 < r) {f g : ℂ → ℂ}
    (h : f =ᶠ[𝓝 0] g ∘ zoom b r) (n : ℕ) :
    coeff n (s.read r f) = coeff n (s.rx g) := by
  have ht : Tendsto (s.sub r) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (s.ét_sub hr (w:=0) (by simp)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))
  refine coeff_congr _ ?_
  filter_upwards [ht.eventually h] with w hw
  change _ * f (s.sub r w) = _ * g (s.t w)
  rw [hw,Function.comp_apply,s.zoom_sub hr]

end Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR

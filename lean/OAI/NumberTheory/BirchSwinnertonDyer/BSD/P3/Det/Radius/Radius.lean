module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Omega


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Radius

open Filter MeasureTheory Real
open scoped Topology

noncomputable section

open scoped ENNReal

lemma integrable_width {H : ℝ → ℝ} (h : Monotone H) {R a b : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun x => H (R * x)) volume a b :=
  Monotone.intervalIntegrable (fun _ _ hx => h (mul_le_mul_of_nonneg_left hx hR))

open intervalIntegral in
/-- On averaging, short shifts cost little. -/
lemma avg_add_le {H : ℝ → ℝ} (h : Monotone H) (h0 : ∀x, 0 ≤ H x)
    {R d : ℝ} (hR : 0 < R) (hd : 0 ≤ d) :
    avg (fun x => H (x+d)) R ≤ avg H R + d / R * H (2*R+d) := by
  let F := fun x => H (R*x)
  have hf : ∀a b, IntervalIntegrable F volume a b := fun _ _ => integrable_width h hR.le
  have e : (fun x => H (R * x + d)) = fun x => F (x + d/R) := by
    funext x; unfold F; rw [mul_add, mul_div_cancel₀ _ hR.ne']
  unfold avg
  rw [e, integral_comp_add_right]
  have hge : 0 ≤ ∫ x in (1:ℝ)..(1+d/R), F x :=
    integral_nonneg (by simpa using div_nonneg hd hR.le) fun _ _ => h0 _
  calc
    _ ≤ ∫ x in (1:ℝ)..(2+d/R), F x := by
      linarith [integral_add_adjacent_intervals (hf 1 (1+d/R)) (hf _ (2+d/R))]
    _ = (∫ x in (1:ℝ)..2, F x) + ∫ x in (2:ℝ)..(2+d/R), F x :=
      (integral_add_adjacent_intervals (hf _ _) (hf _ _)).symm
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      calc
        _ ≤ ∫ _ in (2:ℝ)..(2+d/R), H (2*R+d) := by
          refine integral_mono_on (by simpa using div_nonneg hd hR.le) (hf _ _)
            intervalIntegrable_const (fun x hx => h ?_)
          calc
            _ ≤ R * (2 + d/R) := by gcongr; exact hx.2
            _ = _ := by rw [mul_add, mul_div_cancel₀ _ hR.ne', mul_comm R]
        _ = _ := by simp

lemma avg_le_sub {H : ℝ → ℝ} (h : Monotone H) (h0 : ∀x, 0 ≤ H x)
    {R d : ℝ} (hR : 0 < R) (hd : 0 ≤ d) :
    avg H R ≤ avg (fun x => H (x-d)) R + d / R * H (2*R) := by
  have h' : Monotone (fun x => H (x-d)) := fun _ _ hx => h (by linarith)
  simpa using avg_add_le h' (fun _ => h0 _) hR hd

/-- Before and after widths. -/
structure Pair where
  src : ℝ → ℝ
  tgt : ℝ → ℝ

def Pair.diff (p : Pair) (R : ℝ) := avg p.tgt R - avg p.src R
def Pair.limit (p : Pair) := limUnder atTop p.diff

/-- A bound on the *target* width; only monotonicity needed on source. -/
structure Bound (p : Pair) (M : ℝ) : Prop where
  mono_src : Monotone p.src
  mono_tgt : Monotone p.tgt
  nonneg : ∀x, 0 ≤ p.tgt x
  bound : ∀x, 1 ≤ x → p.tgt x ≤ root x * M

def Rel (p q : Pair) (c ε : ℝ) : Prop :=
  ∀ v t s : ℝ, 0 < s → 0 < t → s*t < v →
    q.tgt ((v - s*t) / (1 + s*c)) + p.src t ≤ q.src v + p.tgt (t + 1/s) + ε

structure Good (p : Pair) (M : ℝ) : Prop extends Bound p M where
  rel : Rel p p 1 0

variable {p q : Pair} {M N c ε : ℝ}

lemma Bound.nonneg_const (hp : Bound p M) : 0 ≤ M := by
  simpa using (hp.nonneg 1).trans (hp.bound 1 le_rfl)

lemma Bound.at_le (hp : Bound p M) {R v : ℝ} (hR : 1 ≤ R) (hv : v ≤ 16*R) :
    p.tgt v ≤ 2 * root R * M := by
  calc
    _ ≤ _ := hp.mono_tgt hv
    _ ≤ _ := hp.bound _ (by linarith)
    _ = _ := by rw [root_mul (by norm_num), root_sixteen]

/-- Compare at a common large scale. -/
lemma Rel.point (h : Rel p q c ε) (hq : Bound q N) (hc : 1 ≤ c) {R v t : ℝ}
    (hR : 1 ≤ R) (hv : R ≤ v) (hv' : v ≤ 4*R) (ht : R ≤ t) (ht' : t ≤ 4*R) :
    q.tgt (v - c*√R) + p.src t ≤ q.src v + p.tgt (t + 8*√R) + ε := by
  have hR0 : 0 < R := by linarith
  have hc0 : 0 < c := by linarith
  have hrt : 1 ≤ √R := by simpa using sqrt_le_sqrt hR
  let s := 1 / (8 * √R)
  have hs : 0 < s := by unfold s; positivity
  have hrtsq : s * (4*R) = √R / 2 := by
    unfold s
    field_simp
    rw [sq_sqrt hR0.le]; ring
  have hst : s*t ≤ √R / 2 := (mul_le_mul_of_nonneg_left ht' hs.le).trans_eq hrtsq
  have hsv : s*v ≤ √R / 2 := (mul_le_mul_of_nonneg_left hv' hs.le).trans_eq hrtsq
  have hstv : s*t < v := by nlinarith [sq_sqrt hR0.le]
  have hh := h v t s hs (by linarith) hstv
  rw [show 1/s = 8*√R by simp [s]] at hh
  refine le_trans (add_le_add (hq.mono_tgt ?_) le_rfl) hh
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hst, mul_le_mul_of_nonneg_left hsv hc0.le,
    mul_le_mul_of_nonneg_right hc (sqrt_nonneg R),
    show 0 ≤ c*√R*(s*c) by positivity]

private lemma Bound.error (hp : Bound p M) {R v x : ℝ} (hR : 1 ≤ R)
    (hv : R ≤ v) (hx : x ≤ 16*R) (hc : 0 ≤ c) :
    c*√R/v * p.tgt x ≤ c * p.tgt (16 * R) / √R := by
  have hR0 : 0 < R := by linarith
  calc
    _ ≤ c * √R / R * p.tgt (16 * R) := by
      have := hp.nonneg x
      gcongr
      exact hp.mono_tgt hx
    _ = _ := by field_simp; rw [sq_sqrt hR0.le]

open intervalIntegral in
private lemma Rel.point_avg (h : Rel p q c ε) (hp : Bound p M) (hq : Bound q N)
    (hc : 1 ≤ c) {R v t : ℝ}
    (hR : 1 ≤ R) (hv : R ≤ v) (hv' : v ≤ 2*R) (ht : R ≤ t) (ht' : t ≤ 2*R) :
    avg (fun x => q.tgt (x - c*√R)) v + avg p.src t ≤
      avg q.src v + avg (fun x => p.tgt (x + 8*√R)) t + ε := by
  have hv0 : 0 ≤ v := by linarith
  have ht0 : 0 ≤ t := by linarith
  have h₁ : IntervalIntegrable (fun x => q.tgt (v*x - c*√R)) volume 1 2 :=
    Monotone.intervalIntegrable (fun _ _ hx => hq.mono_tgt (by gcongr))
  have h₂ : IntervalIntegrable (fun x => p.tgt (t*x + 8*√R)) volume 1 2 :=
    Monotone.intervalIntegrable (fun _ _ hx => hp.mono_tgt (by gcongr))
  have hconst : (∫ _ in (1:ℝ)..2, ε) = ε := by norm_num
  unfold avg
  rw [← integral_add h₁ (integrable_width hp.mono_src ht0),
      ← integral_add (integrable_width hq.mono_src hv0) h₂, ← hconst,
      ← integral_add ((integrable_width hq.mono_src hv0).add h₂) intervalIntegrable_const]
  apply integral_mono_on (by norm_num)
    (h₁.add (integrable_width hp.mono_src ht0))
    (((integrable_width hq.mono_src hv0).add h₂).add intervalIntegrable_const)
  intro x hx
  exact h.point hq hc hR (by nlinarith [hx.1]) (by nlinarith [hx.2])
    (by nlinarith [hx.1]) (by nlinarith [hx.2])

lemma Rel.adjacent (h : Rel p q c ε) (hp : Bound p M) (hq : Bound q N)
    (hc : 1 ≤ c) {R v t : ℝ}
    (hR : 1 ≤ R) (hv : R ≤ v) (hv' : v ≤ 2*R) (ht : R ≤ t) (ht' : t ≤ 2*R) :
    q.diff v ≤ p.diff t + ε + (8 * p.tgt (16 * R) + c * q.tgt (16 * R)) / √R := by
  have hR0 : 0 < R := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hrt : 1 ≤ √R := by simpa using sqrt_le_sqrt hR
  have hbound : 2*t + 8*√R ≤ 16*R := by nlinarith [sq_sqrt hR0.le]
  unfold Pair.diff
  rw [add_div]
  linarith only [h.point_avg hp hq hc hR hv hv' ht ht',
    avg_le_sub hq.mono_tgt hq.nonneg (hR0.trans_le hv) (show 0 ≤ c*√R by positivity),
    avg_add_le hp.mono_tgt hp.nonneg (hR0.trans_le ht) (show 0 ≤ 8*√R by positivity),
    hp.error hR ht hbound (show (0:ℝ) ≤ 8 by norm_num),
    hq.error hR hv (show 2*v ≤ 16*R by linarith) hc0]

private lemma Good.adjacent (hp : Good p M) {R t : ℝ} (hR : 1 ≤ R) (ht : R ≤ t)
    (ht' : t ≤ 2*R) : |p.diff t - p.diff R| ≤ 9 * p.tgt (16 * R) / √R := by
  have h := hp.rel
  have hab := h.adjacent hp.toBound hp.toBound le_rfl hR le_rfl (by linarith) ht ht'
  have hba := h.adjacent hp.toBound hp.toBound le_rfl hR ht ht' le_rfl (by linarith)
  rw [abs_le]
  ring_nf at hab hba ⊢
  constructor <;> linarith

def Pair.dyadic (p : Pair) (R : ℝ) : ℝ≥0∞ :=
  dyadicSum (fun x => ENNReal.ofReal (p.tgt (x * (16 * R))))

def Pair.err (p : Pair) (R : ℝ) : ℝ := (p.dyadic R).toReal

lemma Bound.dyadic_le (hp : Bound p M) {R : ℝ} (hR : 1 ≤ R) :
    p.dyadic R ≤ ENNReal.ofReal (14 * root R * M) := by
  rw [show 14 * root R * M = 7 * (2 * root R * M) by ring,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  refine dyadicSum_growth_le (fun x hx => ?_)
  rw [← ENNReal.ofReal_mul (root_nonneg _)]
  refine ENNReal.ofReal_le_ofReal
    ((hp.bound _ (one_le_mul_of_one_le_of_one_le hx (by linarith))).trans_eq ?_)
  rw [root_mul (by linarith), root_mul (by norm_num), root_sixteen, mul_assoc]

lemma Bound.dyadic_ne_top (hp : Bound p M) {R : ℝ} (hR : 1 ≤ R) :
    p.dyadic R ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hp.dyadic_le hR)

lemma Bound.err_le (hp : Bound p M) {R : ℝ} (hR : 1 ≤ R) :
    p.err R ≤ 14 * root R * M :=
  ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg (by norm_num) (root_nonneg _)) hp.nonneg_const) (hp.dyadic_le hR)

lemma Bound.err_le' (hp : Bound p M) {R : ℝ} (hR : 1 ≤ R) :
    9 * p.err R / √R ≤ 126 * M / root R := by
  have hr := root_pos (show 0 < R by linarith)
  calc
    _ ≤ 9 * (14 * root R * M) / √R := by gcongr; exact hp.err_le hR
    _ = _ := by rw [← root_sq]; field_simp; ring

lemma Bound.err_eq (hp : Bound p M) {R : ℝ} (hR : 1 ≤ R) :
    p.err R = p.tgt (16 * R) + (√2)⁻¹ * p.err (2 * R) := by
  have h : p.dyadic R =
      ENNReal.ofReal (p.tgt (16 * R)) + ENNReal.ofReal ((√2)⁻¹) * p.dyadic (2 * R) := by
    unfold Pair.dyadic
    rw [dyadicSum_split, one_mul]
    congr 2
    refine dyadicSum_congr (fun x _ => ?_)
    rw [show 2 * x * (16 * R) = x * (16 * (2 * R)) by ring]
  unfold Pair.err
  rw [h, ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp.dyadic_ne_top (by linarith))),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp.nonneg _), ENNReal.toReal_ofReal (by positivity)]

lemma Bound.le_err (hp : Bound p M) {R : ℝ} (hR : 1 ≤ R) :
    p.tgt (16 * R) ≤ p.err R := by
  rw [hp.err_eq hR]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) ENNReal.toReal_nonneg)

private lemma Bound.error_step (hp : Bound p M) {R : ℝ} (hR : 1 ≤ R) :
    9 * p.err (2 * R) / √(2 * R) + 9 * p.tgt (16 * R) / √R ≤ 9 * p.err R / √R := by
  rw [hp.err_eq hR, sqrt_mul (by norm_num)]
  exact le_of_eq (by ring)

lemma Good.far (hp : Good p M) {R t : ℝ} (hR : 1 ≤ R) (ht : R ≤ t) :
    |p.diff t - p.diff R| ≤ 9 * p.err R / √R := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, t ≤ 2^k * (2*R) := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt t (show (1:ℝ)<2 by norm_num)
    exact ⟨k, hk.le.trans (le_mul_of_one_le_right (by positivity) (by linarith))⟩
  have hclose {r : ℝ} (hr : 1 ≤ r) (ht : r ≤ t) (ht' : t ≤ 2*r) :
      |p.diff t - p.diff r| ≤ 9 * p.err r / √r :=
    (hp.adjacent hr ht ht').trans (by gcongr; exact hp.le_err hr)
  induction k generalizing R with
  | zero => exact hclose hR ht (by simpa using hk)
  | succ k ih =>
    rcases le_total t (2*R) with h|h
    · exact hclose hR ht h
    refine (abs_sub_le _ (p.diff (2*R)) _).trans ?_
    refine (add_le_add (ih (by linarith) h ?_) (hp.adjacent hR (by linarith) le_rfl)).trans
      (hp.error_step hR)
    rwa [pow_succ, mul_assoc] at hk

lemma Good.tendsto (hp : Good p M) : Tendsto p.diff atTop (𝓝 p.limit) := by
  have hc : CauchySeq p.diff := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨R,hR,hr⟩ :=
      ((eventually_ge_atTop (1:ℝ)).and ((tendsto_root.const_div_atTop (126*M)).eventually
        (gt_mem_nhds (show 0 < ε/2 by positivity)))).exists
    change 126*M/root R < ε/2 at hr
    refine ⟨R, fun a ha b hb => (dist_triangle _ (p.diff R) _).trans_lt ?_⟩
    rw [dist_comm _ (p.diff b), Real.dist_eq, Real.dist_eq]
    linarith [hp.far hR ha, hp.far hR hb, hp.err_le' hR]
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  rwa [Pair.limit, hx.limUnder_eq]

lemma Good.error (hp : Good p M) {R : ℝ} (hR : 1 ≤ R) :
    |p.limit - p.diff R| ≤ 9 * p.err R / √R :=
  le_of_tendsto (hp.tendsto.sub_const _).abs
    ((eventually_ge_atTop R).mono (fun _ h => hp.far hR h))

lemma Rel.limit_le (h : Rel p q c ε) (hp : Good p M) (hq : Good q N) (hc : 1 ≤ c) :
    q.limit ≤ p.limit + ε := by
  rw [← add_zero (p.limit + ε)]
  refine le_of_tendsto_of_tendsto hq.tendsto ((hp.tendsto.add_const _).add
    (tendsto_root.const_div_atTop (16*M+2*c*N))) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  refine (h.adjacent hp.toBound hq.toBound hc hR le_rfl (by linarith) le_rfl
    (by linarith)).trans (add_le_add le_rfl ?_)
  have hc0 : 0 ≤ c := by linarith
  have hr := root_pos (show 0 < R by linarith)
  calc
    _ ≤ (8 * (2 * root R * M) + c * (2 * root R * N)) / √R := by
      gcongr
      · exact hp.at_le hR le_rfl
      · exact hq.at_le hR le_rfl
    _ = _ := by rw [← root_sq]; field_simp; ring

open intervalIntegral in
private lemma avg_bounds {H : ℝ → ℝ} (h : Monotone H) {R a b : ℝ}
    (hR : 0 ≤ R) (ha : a ≤ H R) (hb : H (2*R) ≤ b) :
    a ≤ avg H R ∧ avg H R ≤ b := by
  constructor
  · rw [show a = ∫ _ in (1:ℝ)..2, a by norm_num]
    exact integral_mono_on (by norm_num) intervalIntegrable_const (integrable_width h hR)
      (fun x hx => ha.trans (h (by nlinarith [hx.1])))
  · rw [show b = ∫ _ in (1:ℝ)..2, b by norm_num]
    exact integral_mono_on (by norm_num) (integrable_width h hR) intervalIntegrable_const
      (fun x hx => (h (by nlinarith [hx.2])).trans hb)

/-- At unit scale the limit is approximately minus the source width. -/
lemma Good.at_one (hp : Good p M) : |p.limit + p.src 1| ≤ 10 * p.err 1 := by
  have hsrc : p.src (2*1) ≤ p.src 1 + p.err 1 := by
    have h := hp.rel.point hp.toBound le_rfl (show (1:ℝ) ≤ 1 by norm_num)
      (show (1:ℝ) ≤ 1 by norm_num) (by norm_num) (show (1:ℝ) ≤ 2*1 by norm_num) (by norm_num)
    norm_num at h ⊢
    have hb : p.tgt 10 ≤ p.err 1 :=
      (hp.mono_tgt (by norm_num)).trans (hp.le_err le_rfl)
    linarith [hp.nonneg 0]
  have htgt : p.tgt (2*1) ≤ p.err 1 :=
    (hp.mono_tgt (by norm_num)).trans (hp.le_err le_rfl)
  have h₁ := avg_bounds hp.mono_src zero_le_one le_rfl hsrc
  have h₂ := avg_bounds hp.mono_tgt zero_le_one (hp.nonneg _) htgt
  have h₃ := hp.error (show (1:ℝ) ≤ 1 by norm_num)
  rw [sqrt_one, div_one, Pair.diff, abs_le] at h₃
  rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Radius

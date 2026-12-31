module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StairAPI

@[expose] public section

noncomputable section

/-!
# Grid for a staircase

Level i uses score score(i+1), i=0..count−1. Profiles vary linearly.
Here: numerical parameters and comparisons (score, vertical exponent,
depth). Horizontal exponents separately.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StairPlan

open Digit OrdFrame First Filter Topology

variable {F : GField} {p : ℕ} [Fact p.Prime]
variable (b : StairPlan F p)

def denom (n : ℕ) : ℝ := n.factorial * b.r.b

def count (n : ℕ) : ℕ := ⌊b.S * b.denom n⌋₊

def score (n j : ℕ) : ℝ := j / b.denom n

/-- Desired vertical thickness. -/
def idx (s : ℝ) := b.taper.indexAt s / logP p

/-- Monotone level vertical exponent. -/
def powV (n i : ℕ) : ℕ :=
  min (b.vertical 0 n) ⌈n.factorial * b.idx (b.score n (i+1))⌉₊

/-- Moving multiplicity. -/
def mult (n i : ℕ) : ℕ :=
  ⌈n.factorial * (b.r.a - b.r.b * b.score n (i+1))⌉₊

/-- Rational lower approximation. -/
def approx (N : ℕ) (x : ℝ) :
    {q : ℚ // 0 ≤ x → 0 ≤ q ∧ ↑q ≤ x ∧ x - 1 / (N+1) ≤ q} := by
  by_cases h : 0 < x
  · have hx : max 0 (x-1/(N+1)) < x := max_lt h (sub_lt_self _ (by positivity))
    exact Classical.choice (by
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hx
      refine ⟨q,fun _ ↦ ⟨?_,hq'.le,le_trans (le_max_right ..) hq.le⟩⟩
      exact_mod_cast le_trans (le_max_left ..) hq.le)
  · refine ⟨0, fun hx ↦ ⟨le_rfl, by simpa, ?_⟩⟩
    simp only [Rat.cast_zero]
    exact sub_nonpos.mpr ((not_lt.mp h).trans (by positivity))

def target (t : ℝ) (n : ℕ) : ℝ :=
  (t / b.r.b) / (1 + logP p / (n.factorial+1))

def coeff (t : ℝ) (n : ℕ) : ℚ :=
  (approx n.factorial (b.target t n)).1

def scaled (t : ℝ) (n : ℕ) : ℝ := b.r.b * b.coeff t n

def stride (t : ℝ) (n : ℕ) (u : ℝ) : ℚ :=
  b.coeff t n * roundRadius p n.factorial u

def depth (t : ℝ) (n : ℕ) (u : ℝ) (j : ℕ) : ℚ :=
  j * b.stride t n u

lemma tends_vertical (s : ℝ) :
    Tendsto (fun n ↦ (b.vertical s n : ℝ) / n.factorial) atTop (𝓝 (b.idx s)) := by
  have := tends_ticks ⟨p,Fact.out⟩ (b.taper.indexAt s)
  rw [max_eq_left (show 0 ≤ b.taper.indexAt s from le_max_right _ _)] at this
  exact this

private lemma fact_top : Tendsto (fun n : ℕ ↦ (n.factorial : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono Nat.self_le_factorial tendsto_id)

namespace Good

variable {b} (g : b.Good)
include g

lemma slope : 0 < b.r.b := g.fit.choose_spec.slope
lemma S_pos : 0 < (b.S:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt g.one_lt
lemma S_sub : 0 < (b.S:ℝ)-1 := sub_pos.mpr (by exact_mod_cast g.one_lt)

lemma denom_pos (n) : 0 < b.denom n := mul_pos (by positivity) g.slope

lemma denom_top : Tendsto b.denom atTop atTop :=
  fact_top.atTop_mul_const g.slope

lemma score_mono (n) : Monotone (b.score n) :=
  fun _ _ h ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (g.denom_pos n).le

lemma score_nonneg (n i) : 0 ≤ b.score n i :=
  div_nonneg (by positivity) (g.denom_pos n).le

lemma count_spec (n j) : j ≤ b.count n ↔ b.score n j ≤ b.S :=
  (Nat.le_floor_iff (mul_nonneg (by positivity) (g.denom_pos n).le)).trans
    (div_le_iff₀ (g.denom_pos n)).symm

lemma moving_eq (n j) :
    n.factorial * (b.r.a - b.r.b * b.score n j) = n.factorial * b.r.a - j := by
  rw [mul_sub, ← mul_assoc, ← denom, score, mul_div_cancel₀ _ (g.denom_pos n).ne']

lemma mult_eq (n i) :
    b.mult n i = ⌈n.factorial * b.r.a⌉₊ - (i+1) := by
  rw [mult,g.moving_eq,Nat.ceil_sub_natCast]

lemma mult_drop (n i k) : b.mult n (i+k) = b.mult n i - k := by
  rw [g.mult_eq,g.mult_eq]
  omega

lemma mult_anti (n) : Antitone (b.mult n) := by
  intro i j h
  rw [g.mult_eq,g.mult_eq]
  omega

lemma taper_b : 0 ≤ b.taper.b := div_nonneg g.nonneg g.S_sub.le

lemma idx_anti : Antitone b.idx := fun _ _ h ↦
  div_le_div_of_nonneg_right
    (max_le_max (add_le_add_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_left h _) g.taper_b) _) le_rfl) (logP_pos p).le

lemma powV_anti (n) : Antitone (b.powV n) := fun _ _ h ↦
  min_le_min le_rfl (Nat.ceil_mono (mul_le_mul_of_nonneg_left
    (g.idx_anti (g.score_mono n (Nat.succ_le_succ h))) (by positivity)))

lemma idx_lt (ht : 0 < b.t) {s r : ℝ} (hs : s < (b.S:ℝ)) (h : s < r) :
    b.idx r < b.idx s := by
  have pos : 0 < b.taper.b := div_pos ht g.S_sub
  apply div_lt_div_of_pos_right _ (logP_pos p)

  have vary {r : ℝ} (hr : s < r) :
      b.taper.t + (1-r) * b.taper.b < b.taper.t + (1-s) * b.taper.b :=
    by gcongr
  have eq : b.taper.t + (1-b.S) * b.taper.b = 0 := by
    rw [← neg_sub (b.S:ℝ), neg_mul]
    change b.t + -((b.S-1)*(b.t/(b.S-1))) = 0
    rw [mul_div_cancel₀ _ g.S_sub.ne',add_neg_cancel]
  exact (max_lt (vary h) (eq ▸ vary hs)).trans_le (le_max_left ..)

set_option backward.isDefEq.respectTransparency.types false in
omit g in
lemma vertical_zero (ht : b.t = 0) (s : ℝ) (n) : b.vertical s n = 0 := by
  simp [vertical,Taper.indexAt,taper,Taper.stair,ht]

lemma lower_vertical {s r : ℝ} (hr : 0 ≤ r) (h : r < s) (hs : s ≤ b.S) :
    ∀ᶠ n in atTop, ∀ i, b.score n (i+1) ≤ r → b.vertical s n ≤ b.powV n i := by
  rcases g.nonneg.eq_or_lt with ht|ht
  · simp [vertical_zero ht.symm]
  have lt := g.idx_lt ht (h.trans_le hs) h
  filter_upwards [(b.tends_vertical s).eventually_lt (b.tends_vertical 0)
    (lt.trans_le (g.idx_anti hr)), (b.tends_vertical s).eventually (gt_mem_nhds lt)]
      with n hn hn' i hi
  refine le_min ((Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right (by positivity)).mp hn)).le) ?_
  apply Nat.cast_le (α := ℝ) |>.mp

  refine le_trans ?_ (Nat.le_ceil _)
  apply (div_le_iff₀' (by positivity)).mp
  exact (le_of_lt hn').trans (g.idx_anti hi)

lemma upper_vertical {s : ℝ} (hs : s < b.S) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, (s = 0 ∨ s + ε ≤ b.score n (i+1)) →
      b.powV n i ≤ b.vertical s n := by
  rcases g.nonneg.eq_or_lt with ht|ht
  · exact Eventually.of_forall fun n i _ ↦ (min_le_left _ _).trans
      ((vertical_zero ht.symm 0 n).trans_le (Nat.zero_le _))
  filter_upwards [(b.tends_vertical s).eventually (lt_mem_nhds
    (g.idx_lt ht hs (lt_add_of_pos_right _ pos)))] with n hn i hi
  rcases hi with rfl|hi
  · exact min_le_left ..
  · refine le_trans (min_le_right ..) (Nat.ceil_le.mpr ?_)
    apply (le_div_iff₀' (by positivity)).mp
    exact (g.idx_anti hi).trans (le_of_lt hn)

variable {t : ℝ}

lemma coeff_bounds (ht : 0 ≤ t) (n) :
    0 ≤ b.coeff t n ∧ b.coeff t n ≤ b.target t n ∧
      b.target t n - 1/(n.factorial+1) ≤ b.coeff t n :=
  (approx _ _).2 (by
    have := g.slope; have := logP_pos p; unfold target; positivity)

lemma scaled_nonneg (ht : 0 ≤ t) (n) : 0 ≤ b.scaled t n :=
  mul_nonneg g.slope.le (by exact_mod_cast (g.coeff_bounds ht n).1)

lemma stride_nonneg (ht : 0 ≤ t) (n u) : 0 ≤ b.stride t n u :=
  mul_nonneg (g.coeff_bounds ht n).1 (roundRadius_pos p _ _).le

lemma stride_le (ht : 0 ≤ t) (n u) :
    b.stride t n u * logP p ≤ t / b.r.b * Real.exp (-u) := by
  rw [stride,Rat.cast_mul,mul_assoc]
  have hp := logP_pos p
  have hc : (0:ℝ) ≤ b.coeff t n := by exact_mod_cast (g.coeff_bounds ht n).1
  refine (mul_le_mul_of_nonneg_left (roundRadius_bounds p _ _).2 hc).trans ?_
  rw [mul_comm (Real.exp _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (by positivity)).mp (g.coeff_bounds ht n).2.1) (Real.exp_pos _).le

lemma stride_zero (n u) : b.stride 0 n u = 0 := by
  have h := g.stride_le le_rfl n u
  rw [zero_div,zero_mul] at h
  exact le_antisymm (by exact_mod_cast nonpos_of_mul_nonpos_left h (logP_pos p))
    (g.stride_nonneg le_rfl _ _)

lemma depth_le (ht : 0 ≤ t) (n u j) (hj : j ≤ b.count n) :
    b.depth t n u j * logP p ≤ n.factorial * (b.S * t) * Real.exp (-u) := by
  have hj := (div_le_iff₀ (g.denom_pos n)).mp ((g.count_spec _ _).mp hj)
  rw [depth,Rat.cast_mul,Rat.cast_natCast,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (g.stride_le ht n u) (by positivity)).trans ?_
  have hb := g.slope
  refine (mul_le_mul_of_nonneg_right hj (by positivity)).trans_eq ?_
  unfold denom
  field_simp

lemma depth_eq (t n u j) :
    (b.depth t n u j : ℝ) =
      n.factorial * (b.score n j * b.scaled t n) * roundRadius p n.factorial u := by
  simp only [depth,stride,score,denom,scaled,Rat.cast_mul,Rat.cast_natCast]
  have := g.slope
  field_simp

lemma tends_scaled (ht : 0 ≤ t) : Tendsto (b.scaled t) atTop (𝓝 t) := by
  have div (x : ℝ) := tendsto_const_nhds.div_atTop (a := x)
    (tendsto_atTop_add_const_right _ 1 fact_top)
  have ht' : Tendsto (b.target t) atTop (𝓝 (t / b.r.b)) := by
    simpa only [add_zero, div_one] using! tendsto_const_nhds.div
      (a := t / b.r.b) ((div (logP p)).const_add 1) (by norm_num)
  have lo := ht'.sub (div 1)
  rw [sub_zero] at lo
  have hc := tendsto_of_tendsto_of_tendsto_of_le_of_le
    lo ht'
    (fun n ↦ (g.coeff_bounds ht n).2.2) (fun n ↦ (g.coeff_bounds ht n).2.1)

  simpa only [mul_div_cancel₀ _ g.slope.ne'] using! hc.const_mul b.r.b

omit g in
private lemma tends_temp (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (roundTemp n.factorial x : ℝ)) atTop (𝓝 x) :=
  (tendsto_roundTemp x).comp (tendsto_atTop_mono Nat.self_le_factorial tendsto_id)

lemma lower_mesh (ht : 0 ≤ t) {s y : ℝ} (hs : s ∈ Set.Ioc 0 (b.S:ℝ))
    (hy : y ∈ Set.Ico 0 (s*t)) :
    ∀ᶠ n in atTop, ∃ i < b.count n, b.score n (i+1) ≤ s ∧
      b.vertical s n ≤ b.powV n i ∧
      ∀ u, roundDepth p n.factorial y u ≤ b.depth t n u (i+1) := by
  have pos : 0 < t := pos_of_mul_pos_right (hy.1.trans_lt hy.2) hs.1.le
  obtain ⟨a,ha,has⟩ := exists_between ((div_lt_iff₀ pos).mpr hy.2)
  obtain ⟨r,har,hrs⟩ := exists_between has
  have apos := (div_nonneg hy.1 ht).trans_lt ha
  filter_upwards [g.lower_vertical (apos.trans har).le hrs hs.2,
    g.denom_top.eventually (eventually_gt_atTop (1/(r-a))),
    (tends_temp y).eventually_lt ((g.tends_scaled ht).const_mul a) ((div_lt_iff₀ pos).mp ha)]
    with n hver hgap hlt
  let i := ⌊a*b.denom n⌋₊

  have low : a ≤ b.score n (i+1) := (le_div_iff₀ (g.denom_pos n)).mpr (by
    push_cast; exact (Nat.lt_floor_add_one _).le)
  have high : b.score n (i+1) ≤ r := by
    apply (div_le_iff₀ (g.denom_pos n)).mpr
    push_cast
    have hi : (i:ℝ) ≤ a*b.denom n := Nat.floor_le (mul_nonneg apos.le (g.denom_pos n).le)
    linarith [(div_lt_iff₀ (sub_pos.mpr har)).mp hgap]
  have sc := high.trans hrs.le
  refine ⟨i,(g.count_spec n (i+1)).mpr (sc.trans hs.2),sc,hver _ high,fun u ↦ ?_⟩
  apply (Rat.cast_le (K := ℝ)).mp
  rw [g.depth_eq, roundDepth]
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hlt.le.trans (mul_le_mul_of_nonneg_right low (g.scaled_nonneg ht n))) (by positivity))
    (by exact_mod_cast (roundRadius_pos p _ u).le)

lemma upper_mesh (ht : 0 < t) {ε : ℝ} (he : 0 < ε) :
    ∃ ss : Finset ℝ, ss.Nonempty ∧ (∀ s ∈ ss, s ∈ Set.Ico 0 (b.S:ℝ)) ∧
      ∀ᶠ n in atTop, ∀ i < b.count n, ∃ s ∈ ss, s ≤ b.score n i ∧
        b.powV n i ≤ b.vertical s n ∧
        ∀ u, b.depth t n u (i+1) ≤ roundDepth p n.factorial ((s+ε)*t) u := by
  classical
  let S : Set ℝ := Set.Ico 0 b.S
  let U (s : S) := {x : ℝ | (s.val = 0 ∨ s.val + ε/4 < x) ∧ x < s.val + 3*ε/4}
  have op (s : S) : IsOpen (U s) := by
    by_cases h : s.val = 0
    · simp only [U,h,true_or,true_and]
      exact isOpen_Iio
    · simp only [U,h,false_or]
      exact isOpen_Ioo
  have cov : Set.Icc 0 (b.S:ℝ) ⊆ ⋃ s, U s := by
    intro x hx
    rcases le_or_gt x (ε/2) with h|h
    · exact Set.mem_iUnion.mpr ⟨⟨0,le_rfl,g.S_pos⟩,.inl rfl,
        show x < 0 + _ by linarith⟩
    · exact Set.mem_iUnion.mpr ⟨⟨x-ε/2, by constructor <;> linarith [hx.2]⟩,
        .inr (show x-ε/2+_ < x by linarith), show x < x-ε/2+_ by linarith⟩

  obtain ⟨ss,cover⟩ := isCompact_Icc.elim_finite_subcover U op cov
  obtain ⟨z,hz,_⟩ := Set.mem_iUnion₂.mp (cover (Set.left_mem_Icc.mpr g.S_pos.le))
  refine ⟨ss.image Subtype.val, Finset.Nonempty.image ⟨z,hz⟩ _, ?_, ?_⟩
  · intro s hs
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hs; exact x.2
  have pos : 0 < ε/4 := by positivity
  filter_upwards [(eventually_all_finset ss).mpr (fun s (_ : s ∈ ss) ↦
      (g.upper_vertical s.2.2 pos).and
      (((g.tends_scaled ht.le).const_mul (s.val + 3*ε/4)).eventually_lt
        (tends_temp ((s.val+ε)*t)) (mul_lt_mul_of_pos_right (by linarith) ht))),
    g.denom_top.eventually (eventually_gt_atTop (1/(ε/4)))] with n hn hgap i hi
  obtain ⟨s,hs,Ulo,Uhi⟩ := Set.mem_iUnion₂.mp (cover
    ⟨g.score_nonneg _ _,(g.count_spec n (i+1)).mp hi⟩)
  obtain ⟨hver,hlt⟩ := hn s hs
  refine ⟨s.val, Finset.mem_image_of_mem _ hs, ?_, hver _ (Ulo.imp_right le_of_lt), fun u ↦ ?_⟩
  · rcases Ulo with e|h
    · rw [e]; exact g.score_nonneg _ _
    · apply (le_div_iff₀ (g.denom_pos n)).mpr
      have hi := (lt_div_iff₀ (g.denom_pos n)).mp h
      push_cast at hi
      linarith [(div_lt_iff₀ pos).mp hgap]

  · apply (Rat.cast_le (K := ℝ)).mp
    rw [g.depth_eq, roundDepth]
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right Uhi.le (g.scaled_nonneg ht.le n)).trans hlt.le)
      (by positivity)) (by exact_mod_cast (roundRadius_pos p _ u).le)

end Good
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StairPlan

/-!
# Horizontal multiplicities on staircase grid
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StairPlan

open Digit OrdFrame First Filter Topology

variable {F : GField} {p : ℕ} [Fact p.Prime]
variable (b : StairPlan F p)

def rib (u : ℝ) : ℤ := -toIocDiv (logP_pos p) b.r.x u

lemma rib_iff (j : ℤ) (u : ℝ) :
    b.rib u = j ↔ u + j * logP p ∈ Set.Ioc b.r.x (b.r.x + logP p) := by
  rw [rib, neg_eq_iff_eq_neg, toIocDiv_eq_iff, neg_smul, sub_neg_eq_add,zsmul_eq_mul]

lemma rib_step : StepOn b.rib (slit p) := by
  refine ((Profile.step_bar (G := F.G) b.r.x (b.r.x+logP p) MeasurableSet.univ 1).roll p).of_fiber ?_
  intro x _ y _ e
  have e := DFunLike.congr_fun e (b.rib y,b.r.g)
  by_contra ne
  rw [Profile.roll_apply,Profile.roll_apply,Profile.bar_notMem (hz := ?_),
    Profile.bar_mem (hz := ?_)] at e
  · norm_num at e
  · exact ⟨(b.rib_iff _ _).mp rfl,trivial⟩
  · exact fun h ↦ ne ((b.rib_iff _ _).mpr h.1)

def active (u : ℝ) : Prop := u + b.rib u * logP p ≤ b.r.x + b.r.ℓ

open Classical in
def c (n : ℕ) (u : ℝ) (i : ℕ) := if b.active u then b.mult n i else 0

lemma active_step : StepOn b.active (slit p) := by
  let s := b.rib '' slit p
  have : Finite s := b.rib_step.finite_image
  have h : StepOn (fun x (j : s) ↦ x ≤ b.r.x + b.r.ℓ - j.val * logP p) (slit p) :=
    StepOn.pi (fun _ ↦ StepOn.mem_Iic _)
  refine (b.rib_step.pair h).of_fiber fun x hx y _ e ↦ ?_
  simp only [Prod.mk.injEq] at e
  rw [active,active,← e.1,← le_sub_iff_add_le,← le_sub_iff_add_le]

  exact congrFun e.2 ⟨b.rib x,x,hx,rfl⟩

lemma c_step (n) : StepOn (b.c n) (slit p) :=
  by
    classical
    exact b.active_step.map (fun a i ↦ if a then b.mult n i else 0)

def base (s : ℝ) := b.taper.base b.r s

def staticRoll (n : ℕ) (u : ℝ) (i : ℕ) := rollN (b.base (b.score n (i+1))) p u n.factorial

def splitRoll (k : ℤ) (h : F.G) (n : ℕ) (u : ℝ) (i : ℕ) :=
  b.staticRoll n u i + Finsupp.single (b.rib u + k,h) (b.c n u i)

namespace Good

variable {b} (g : b.Good)
include g

lemma c_drop (n u i k) : b.c n u (i+k) ≤ b.c n u i - k := by
  unfold c
  split
  · exact (g.mult_drop n i k).le
  · exact Nat.zero_le _

lemma c_anti (n u) : Antitone (b.c n u) := by
  intro i j hij
  unfold c
  split
  · exact g.mult_anti n hij
  · exact le_rfl

lemma base_anti : Antitone b.base := by
  intro s t h z
  change (b.taper.age t:ℝ) * b.r.A z ≤ (b.taper.age s:ℝ) * b.r.A z
  simp only [Taper.age,Real.coe_toNNReal']
  have hc : 0 ≤ b.taper.c := inv_nonneg.mpr g.S_pos.le
  have := b.r.A.nonneg_apply z
  gcongr

lemma static_anti (n u) : Antitone (b.staticRoll n u) :=
  fun _ _ h ↦ rollN_mono p _ _ (g.base_anti (g.score_mono _ (Nat.succ_le_succ h)))

lemma static_step (n) : StepOn (b.staticRoll n) (slit p) := by
  refine (g.fit.choose_spec.step.roll p).of_fiber fun x _ y _ e ↦ ?_
  funext i
  refine Finsupp.ext fun z ↦ ?_
  simp only [staticRoll,rollN_apply]
  have eq (u : ℝ) (s : ℝ) : (b.base s).roll p u z = b.taper.age s * b.r.A.roll p u z := rfl
  rw [eq,eq,e]

lemma stride_contact (u : ℝ) (n : ℕ) {d : ℚ} {t : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d)
    (fee : t ≤ b.r.rate p * d) :
    b.stride t n u ≤ (p:ℚ)^b.rib u * d := by
  have hb := g.slope
  have hp := logP_pos p
  have pd : (0:ℝ) ≤ d := by exact_mod_cast hd
  have ex : Real.exp b.r.x * Real.exp (-u) ≤ (p:ℝ)^b.rib u := by
    have hp' : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    rw [← Real.exp_log (zpow_pos hp' (b.rib u)), Real.log_zpow, ← Real.exp_add, Real.exp_le_exp]
    linarith [((b.rib_iff _ u).mp rfl).1]
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  apply le_of_mul_le_mul_right _ hp
  refine (g.stride_le ht n u).trans ?_
  calc
    _ ≤ b.r.rate p * d / b.r.b * Real.exp (-u) := by gcongr
    _ = Real.exp b.r.x * Real.exp (-u) * d * logP p := by
      unfold Request.rate logP
      field_simp
    _ ≤ _ := by gcongr

open Classical in
lemma leg_roll (u k h s z) :
    (b.r.leg p k h s).roll p u z =
      if z = (b.rib u + k,h) ∧ b.active u then max (b.r.a - b.r.b*s) 0 else 0 := by
  rcases z with ⟨j,h'⟩
  rw [Request.leg,Profile.roll_apply,Profile.colored]
  split

  next he =>
    obtain ⟨e,ha⟩ := he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    apply Profile.bar_mem
    refine ⟨?_,rfl⟩
    change u + ((b.rib u+k:ℤ):ℝ) * logP p ∈ Set.Ioc _ _
    push_cast
    unfold active at ha
    constructor <;> linarith [((b.rib_iff _ u).mp rfl).1]
  next he =>
    apply Profile.bar_notMem
    intro hm
    have em : h' = h := hm.2
    have hm : u + (j:ℝ) * logP p ∈ Set.Ioc _ _ := hm.1
    have eq : b.rib u = j-k := by
      rw [rib_iff]
      push_cast
      constructor <;> linarith [hm.1,hm.2,g.fit.choose_spec.short]
    apply he
    rw [active,eq,sub_add_cancel,em]
    push_cast
    exact ⟨rfl,by linarith [hm.2]⟩

lemma lower_roll (u k h n i) {s} (hs : b.score n (i+1) ≤ s) :
    rollN (b.piece k h s) p u n.factorial ≤ b.splitRoll k h n u i := by
  classical
  intro z
  rw [piece,Taper.piece, ← base,rollN_apply,Profile.roll_add,Finsupp.add_apply,mul_add,
    splitRoll,Finsupp.add_apply,staticRoll,rollN_apply]
  apply Nat.ceil_le.mpr
  rw [Nat.cast_add]
  refine add_le_add ((mul_le_mul_of_nonneg_left (g.base_anti hs _) (by positivity)).trans
    (Nat.le_ceil _)) ?_
  rw [g.leg_roll]
  split
  next he =>
    rw [he.1,Finsupp.single_eq_same,c,ite_eq_left he.2,mult, mul_max_of_nonneg _ _ (by positivity),
      mul_zero]
    have hb := g.slope
    refine max_le (le_trans ?_ (Nat.le_ceil _)) (by positivity)
    gcongr
  · rw [mul_zero]; positivity

lemma upper_roll (u k h n i) {s} (hs : s ≤ b.score n i) :
    b.splitRoll k h n u i ≤ rollN (b.piece k h s) p u n.factorial := by
  classical
  intro z
  rw [piece,Taper.piece, ← base,rollN_apply,Profile.roll_add,Finsupp.add_apply,mul_add,
    splitRoll,Finsupp.add_apply,staticRoll,rollN_apply,
    ← Nat.ceil_add_natCast (mul_nonneg (by positivity) (Profile.roll_nonneg _ _ _ z))]
  refine Nat.ceil_mono (add_le_add (mul_le_mul_of_nonneg_left
    (g.base_anti (hs.trans (g.score_mono n (Nat.le_succ i))) _) (by positivity)) ?_)
  rw [g.leg_roll]

  by_cases he : z = (b.rib u+k,h)
  · rw [he,Finsupp.single_eq_same,c]
    split
    next ha =>
      rw [ite_eq_left ⟨rfl,ha⟩,mult, mul_max_of_nonneg _ _ (by positivity),mul_zero]
      rcases le_total (n.factorial * (b.r.a - b.r.b * b.score n (i+1))) 0 with hn|hn
      · rw [Nat.ceil_eq_zero.mpr hn,Nat.cast_zero]; exact le_max_right ..
      refine (Nat.ceil_lt_add_one hn).le.trans (le_max_of_le_left ?_)
      rw [g.moving_eq,Nat.cast_add,Nat.cast_one, ← sub_sub, sub_add_cancel,
        ← g.moving_eq]
      have hb := g.slope
      gcongr
    next ha => simp [ha]
  · rw [Finsupp.single_eq_of_ne he,ite_eq_right (fun h ↦ he h.1),mul_zero,Nat.cast_zero]

end Good
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StairPlan

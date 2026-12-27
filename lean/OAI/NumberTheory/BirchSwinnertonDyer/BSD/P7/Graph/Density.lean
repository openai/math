module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Comb


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph

open P2 Real

open Set MeasureTheory

/-! ## Test bounds and sampling -/

variable {u : ℕ} {ψ : Fin u → ℝ → ℂ} {c C R : ℝ}

structure TestBounds (c R : ℝ) (ψ : Fin u → ℝ → ℂ) : Prop where
  support (i) : Function.support (ψ i) ⊆ Icc (-c) c
  sup (i t) : ‖ψ i t‖ ≤ c * √R
  integral (i) : ∫ t, ‖ψ i t‖ ^ 2 ≤ c
  lip (i x y) : dist (ψ i x) (ψ i y) ≤ c * (√R * R) * dist x y

/-- Unnormalized density at translated argument t. -/
def thickness (ψ : Fin u → ℝ → ℂ) (t : ℝ) := √(1 + ∑ i, ‖ψ i t‖^2)

lemma thick_lower (ψ : Fin u → ℝ → ℂ) (t) : 1 ≤ thickness ψ t :=
  one_le_sqrt.mpr (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

lemma le_thick (ψ : Fin u → ℝ → ℂ) (i t) : ‖ψ i t‖ ≤ thickness ψ t :=
  le_sqrt_of_sq_le ((Finset.single_le_sum (f:=fun j => ‖ψ j t‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

namespace TestBounds

variable (h : TestBounds c R ψ)
include h

lemma high (hr : 1 ≤ R) (t) :
    thickness ψ t ≤ √(1+u*c^2) * √R := by
  have hr' := zero_le_one.trans hr
  rw [← sqrt_mul (by positivity)]
  refine sqrt_le_sqrt ?_
  rw [add_mul, one_mul]
  refine add_le_add hr ?_
  calc
    _ ≤ ∑ _ : Fin u, (c * √R)^2 := Finset.sum_le_sum (fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h.sup i t) _)
    _ = _ := by simp [mul_pow, sq_sqrt hr', mul_assoc]

variable (hc : 0 ≤ c) (hr : 0 ≤ R)
include hc hr

lemma integrable (i) : Integrable (fun t => ‖ψ i t‖^2) := by
  have hl : LipschitzWith ⟨c*(√R * R), by positivity⟩ (ψ i) :=
    LipschitzWith.of_dist_le_mul (h.lip i)
  apply (hl.continuous.norm.pow 2).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (Subset.trans ?_ (h.support i))
  intro t ht hzero
  exact ht (by simp [hzero])

lemma sample_slot (z : Slot) (hz : c*(√R * R) * z.dur ≤ 1) (i) :
    ‖ψ i z.mid‖^2 * z.dur ≤ 2 * (∫ t in z.core, ‖ψ i t‖^2) + 2*z.dur := by
  let v := ‖ψ i z.mid‖
  have hs : (∫ _ in z.core, (v^2/2 - 1)) ≤ ∫ t in z.core, ‖ψ i t‖^2 := by
    refine setIntegral_mono_on (integrableOn_const (by simp [Slot.core]))
      ((h.integrable hc hr i).integrableOn) measurableSet_Ioo (fun t ht => ?_)
    have hd := (h.lip i z.mid t).trans ((mul_le_mul_of_nonneg_left
      (z.abs_sub_le z.mid_box (z.sub ht)) (by positivity)).trans hz)
    rw [dist_eq_norm] at hd
    have he : v ≤ ‖ψ i t‖ + 1 := by
      linarith only [show v - ‖ψ i t‖ ≤ 1 from (norm_sub_norm_le _ _).trans hd]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) he 2, sq_nonneg (‖ψ i t‖ - 1)]
  have : volume.real z.core = z.dur := by
    simp [Slot.core, Slot.dur, Measure.real, z.lt.le]
  rw [setIntegral_const, this, smul_eq_mul] at hs
  change v^2 * _ ≤ _
  linarith only [hs]

variable (g : Grid) (hg : c*(√R * R) ≤ g.F)
include hg

lemma sample (a : ℝ) (i) :
    ∑ t, ‖ψ i (g.slot a t).mid‖^2 * g.d ≤ 2*c + 2*g.w := by
  have smp (t : Fin g.n) := h.sample_slot hc hr (g.slot a t) (by
    rw [g.dur]
    exact (mul_le_mul hg g.d_upper g.dpos.le g.fpos.le).trans
      (mul_one_div_cancel g.fpos.ne').le) i
  simp_rw [g.dur] at smp
  refine (Finset.sum_le_sum (fun t _ => smp t)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, g.n_mul]
  have hi := h.integrable hc hr i
  gcongr
  rw [← integral_iUnion_fintype]
  · exact (setIntegral_le_integral hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).trans
      (h.integral i)
  · exact fun _ => measurableSet_Ioo
  · exact fun _ _ => g.apart a
  · exact fun _ => hi.integrableOn

lemma moment (a b : ℝ) :
    ∑ t, thickness ψ ((g.slot a t).mid - b)^2 * g.d ≤ g.w + u*(2*c+2*g.w) := by
  have he (t) : (g.slot a t).mid - b = (g.slot (a-b) t).mid := by
    simp only [Slot.mid, Grid.slot]
    ring
  have ht (t) : thickness ψ t ^ 2 = 1 + ∑ i, ‖ψ i t‖^2 := sq_sqrt (by positivity)
  simp only [he, ht, add_mul, one_mul, Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, g.n_mul,
    Finset.sum_comm]
  refine add_le_add le_rfl ((Finset.sum_le_sum
    (fun i _ => h.sample hc hr g hg (a-b) i)).trans ?_)
  simp [mul_add]

end TestBounds

/-! ## Sink grids -/

namespace Grid

variable (g : Grid) (L : ℝ) {m : ℕ}

def base (j : Fin m) := log L - g.w/2 + 2*g.w*j.val

def stop (x : Fin m × Fin g.n) := g.slot (g.base L x.1) x.2

lemma disjointStop (x y : Fin m × Fin g.n) (h : x.1 ≠ y.1) :
    Disjoint (g.stop L x).box (g.stop L y).box := by
  have sep {i j : Fin m} (h : i < j) : g.base L i + g.w < g.base L j := by
    have he : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    unfold base
    linarith only [mul_le_mul_of_nonneg_left he g.wpos.le,g.wpos]
  refine Set.disjoint_left.mpr fun t hx hy => ?_
  have hx' := g.box (g.base L x.1) x.2 hx
  have hy' := g.box (g.base L y.1) y.2 hy
  rcases lt_or_gt_of_ne h with h|h
  · exact (sep h).not_ge (hy'.1.trans hx'.2)
  · exact (sep h).not_ge (hx'.1.trans hy'.2)

lemma stop_cover [NeZero m] {t} (hc : c < g.w/2) (ht : |t-log L| ≤ c) :
    ∃ i, t ∈ (g.stop L ((0:Fin m),i)).box := by
  refine g.cover (g.base L (0:Fin m)) ?_
  rw [base, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]
  rw [abs_le] at ht
  constructor <;> linarith only [hc,ht.1,ht.2]

lemma stop_range (hL : 0 < L) {M} (hm : (m : ℝ) ≤ M)
    (hc : 2 * exp (g.w + 2*g.w*M) ≤ C)
    {x : Fin m × Fin g.n} {t} (ht : t ∈ (g.stop L x).box) :
    exp t ∈ Icc (2*(L/C)) (C*L/2) := by
  have hc' : 0 < C := lt_of_lt_of_le (by positivity) hc
  obtain ⟨ha,hb⟩ := g.box (g.base L x.1) x.2 ht
  have hi := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) g.wpos.le)
    (Nat.cast_nonneg (α:=ℝ) x.1.val)
  have hj := mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr x.1.isLt.le).trans hm)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) g.wpos.le)
  have bnd {s} (h : s ≤ g.w + 2*g.w*M) : exp s ≤ C/2 :=
    (exp_le_exp.mpr h).trans (by linarith only [hc])
  unfold base at ha hb
  constructor
  · have h := bnd (s:=log L - t) (by linarith only [ha,g.wpos,hi,hj])
    rw [exp_sub, exp_log hL, div_le_div_iff₀ (exp_pos _) (by norm_num)] at h
    rw [← mul_div_assoc, div_le_iff₀ hc']
    linarith only [h]
  · have h := bnd (s:=t - log L) (by linarith only [hb,g.wpos,hj])
    rw [exp_sub, exp_log hL, div_le_iff₀ hL] at h
    linarith only [h]

lemma stop_width (j : Fin m) :
    ∑ t, (g.stop L (j,t)).dur = g.w := by
  simp [stop, g.dur, g.n_mul]

variable (light : Fin m → Bool)

/-- Density chosen by the tests on the selected sides; 1 elsewhere.
Actual vertex densities will include normalization per side. -/
def weightOf (ψ : Fin u → ℝ → ℂ) (x : Fin m × Fin g.n) :=
  if light x.1 then thickness ψ ((g.stop L x).mid - log L) else 1

def sink (ψ : Fin u → ℝ → ℂ) : Comb (Fin m) where
  T := Fin g.n
  slot := g.stop L
  wide j := (g.stop_width L j).symm ▸ g.wpos
  apart _ _ _ := g.apart _
  d := g.weightOf L light ψ
  lower _ := by unfold weightOf; split; exact thick_lower ..; exact le_rfl

@[mk_iff]
structure Space (u : ℕ) (M c w C : ℝ) : Prop where
  width : w ≤ C
  range : 2 * exp (w + 2*w*M) ≤ C
  height : √(1+u*c^2) ≤ C
  moment : w + u*(2*c+2*w) ≤ C

lemma exists_space (u : ℕ) (M c w D : ℝ) : ∃ C, D ≤ C ∧ Space u M c w C := by
  simp only [space_iff, ← max_le_iff]
  exact ⟨_,le_rfl⟩

lemma sink_ok {X M} (b : Band R L X C) (hc : 0 ≤ c) (hw : c ≤ g.w)
    (hs : Space u M c g.w C) (hm : (m:ℝ) ≤ M)
    (hd : g.d ∈ Icc (1/X^C) (1/X^6)) (hg : c * (√R * R) ≤ g.F)
    (h : TestBounds c R ψ) :
    (g.sink L light ψ).SinkOk c R L X C where
  range _ _ := g.stop_range L b.l0 hm hs.range
  fine x := by
    change (g.slot (g.base L x.1) x.2).dur ∈ _
    rwa [g.dur]
  wide j := hw.trans (g.stop_width L j).ge
  width j := (g.stop_width L j).le.trans hs.width
  sep x y hn := (g.disjointStop L x y hn).mono (Slot.sub _) (Slot.sub _)
  sup x := by
    change g.weightOf L light ψ x ≤ _
    unfold weightOf
    split
    · exact (h.high b.r1 _).trans (mul_le_mul_of_nonneg_right hs.height (sqrt_nonneg _))
    exact one_le_mul_of_one_le_of_one_le b.c1 (one_le_sqrt.mpr b.r1)
  moment j := by
    change ∑ t, g.weightOf L light ψ (j,t)^2 * (g.stop L (j,t)).dur ≤ C
    by_cases hj : light j = true
    · simp only [weightOf, hj, ↓reduceIte, stop, g.dur]
      exact (h.moment hc b.r0.le g hg _ _).trans hs.moment
    · simpa [weightOf, hj, g.stop_width] using hs.width

end Grid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph

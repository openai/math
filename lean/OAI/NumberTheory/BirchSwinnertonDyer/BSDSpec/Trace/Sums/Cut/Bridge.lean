module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Cut.Strength
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Cut.Multi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

namespace Cut

variable {α r Z β X a b : ℝ} {d : ℕ → ℂ} {M : ℂ}
open WindowSum

private def initial (X : ℝ) := {n : ℕ | 2 ≤ n ∧ (n:ℝ) ≤ X}

private def cut (a b t : ℝ) := (exp t:ℂ) * tick (Ioc a b) t

private lemma test_cut (hX : 0 < X) (d : ℕ → ℂ) (a b : ℝ) :
    X * test d X (cut a b) =
    ∑ᶠ n ∈ (initial (X * exp b) \ initial (X * exp a)), (log n : ℂ) * d n := by
  let s := initial (X * exp b) \ initial (X * exp a)
  have hs : s.Finite := (finite_initial _).subset sdiff_subset
  have e (n : ℕ) (hn : 2 ≤ n) : logAt X n ∈ Ioc a b ↔ n ∈ s := by
    simp only [s,initial,mem_sdiff,_root_.Set.mem_ofPred,hn,true_and,not_le,mem_Ioc]
    rw [← exp_lt_exp, ← exp_le_exp, logAt_exp hX hn,
        lt_div_iff₀ hX, div_le_iff₀ hX, mul_comm X, mul_comm X, and_comm]
  have hu (n : ℕ) (hn : n ∈ hs.toFinset) : 2 ≤ n :=
    (hs.mem_toFinset.mp hn).1.1
  rw [test_eq_sum d hs.toFinset hu, Finset.mul_sum, finsum_mem_eq_finite_toFinset_sum _ hs]
  · refine Finset.sum_congr rfl (fun n hn => ?_)
    have hm := hu n hn
    rw [cut,tick,indicator_of_mem ((e n hm).mpr (hs.mem_toFinset.mp hn)),
        logAt_exp hX hm,weight]
    have hx : (X:ℂ) ≠ 0 := by exact_mod_cast hX.ne'
    have hnn : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    push_cast
    field_simp
  · intro n hn hz
    rw [cut,tick,indicator_of_notMem, mul_zero]
    rwa [e _ hn, ← hs.mem_toFinset]

private lemma int_cut (hr : 0 ≤ r) (hab : a ≤ b) :
    (∫ t : ℝ, (exp (r*t):ℂ) * cut a b t) =
      ↑(exp ((r+1)*b)/(r+1) - exp ((r+1)*a)/(r+1)) := by
  have hi : (∫ t in a..b, exp ((r+1)*t)) =
      exp ((r+1)*b)/(r+1) - exp ((r+1)*a)/(r+1) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
      (Continuous.intervalIntegrable (by fun_prop) ..)
    intro t _
    convert! ((hasDerivAt_id' t).const_mul (r+1)).exp.div_const (r+1) using 1
    field_simp
  rw [← hi,intervalIntegral.integral_of_le hab, ← integral_complex_ofReal,
      ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioc a b
  · rw [cut,tick,indicator_of_mem hx,indicator_of_mem hx,
      add_mul,one_mul,exp_add,Complex.ofReal_mul,mul_one]
  · rw [cut,tick,indicator_of_notMem hx,indicator_of_notMem hx,mul_zero,mul_zero]

private lemma discrepancy (hr : 0 ≤ r) (hX : 0 < X) (hab : a ≤ b) :
    S d r M (X * exp b) - S d r M (X * exp a) = X * L d r M X (cut a b) := by
  have hs : initial (X * exp a) ⊆ initial (X * exp b) :=
    fun _ hn => ⟨hn.1,hn.2.trans (by gcongr)⟩
  have f (t) : (initial (X * exp t)).Finite := finite_initial _
  have e (t) : S d r M (X * exp t) =
      ∑ᶠ n ∈ initial (X * exp t), (log n : ℂ) * d n -
      M * ↑(X * X^r * (exp ((r+1)*t)/(r+1))) := by
    have p : (X * exp t) ^ (r+1) / (r+1) = X * X^r * (exp ((r+1)*t)/(r+1)) := by
      rw [mul_comm _ t, exp_mul, mul_rpow hX.le (by positivity),
          rpow_add hX, rpow_one]; ring
    rw [S,p]; rfl
  rw [e,e, ← sdiff_union_of_subset hs,
      finsum_mem_union disjoint_sdiff_left ((f _).subset sdiff_subset) (f _),
      L,int_cut hr hab, mul_sub (X:ℂ), test_cut hX,
      Complex.ofReal_sub]
  simp only [Complex.ofReal_mul]
  ring

lemma discrepancy_interval (hr : 0 ≤ r) (hX : 0 < X) (hab : a ≤ b) :
    S d r M (X * exp b) - S d r M (X * exp a) =
      X * L d r M X ((Ioc a b).indicator fun t => (exp t : ℂ)) := by
  have h : (Ioc a b).indicator (fun t => (exp t : ℂ)) = cut a b := by
    funext t
    by_cases ht : t ∈ Ioc a b <;> simp [ht,cut,tick]
  exact h ▸ discrepancy hr hX hab

private lemma pick :
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ x ∈ Icc (-1) 1, f x = exp x) ∧ (∀ x : ℝ, x ≤ -2 → f x = 0) := by
  let u : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hc : HasCompactSupport (fun x => (u x : ℂ)) :=
    u.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  refine ⟨fun x => (u x : ℂ) * exp x,
    (Complex.ofRealCLM.contDiff.comp u.contDiff).mul (Complex.ofRealCLM.contDiff.comp contDiff_exp),
    hc.mul_right, ?_,?_⟩
  · intro x hx; dsimp only
    rw [u.one_of_mem_closedBall, Complex.ofReal_one,one_mul]
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact abs_le.mpr hx
  · intro x hx; dsimp only
    rw [u.zero_of_le_dist,Complex.ofReal_zero,zero_mul]
    rw [dist_zero_right,Real.norm_eq_abs]
    exact le_abs.mpr (.inr (show 2 ≤ -x by linarith))

def Reads (d : ℕ → ℂ) (r : ℝ) (M : ℂ) (X : ℝ) (g : ℝ → ℂ) : Prop :=
  ∀ a b : ℝ, -1 ≤ a → a ≤ b → b ≤ 1 →
    S d r M (X * exp b) - S d r M (X * exp a) = X * (g b - g a)

private lemma read_error (hr : 0 ≤ r) (hX : 0 < X)
    {f : ℝ → ℂ} (hf : ∀ x ∈ Icc (-1) 1, f x = exp x)
    (hz : ∀ x : ℝ, x ≤ -2 → f x = 0)
    (w : WindowSum) (hw : w.Represents d r M X f) :
    Reads d r M X w.primitive := by
  intro a b ha hab hb
  have e : (fun t => f t * tick (Ioc a b) t) = cut a b := by
    funext t
    by_cases ht : t ∈ Ioc a b
    · rw [cut,hf _ ⟨ha.trans ht.1.le,ht.2.trans hb⟩]
    · rw [cut,tick,indicator_of_notMem ht,mul_zero,mul_zero]
  have e' : (fun t => f t * tick (Ioc (a + -10) (b + -10)) t) = fun _ => 0 := by
    funext t
    by_cases ht : t ∈ Ioc (a + -10) (b + -10)
    · rw [hz _ (by linarith [ht.2]), zero_mul]
    · rw [tick,indicator_of_notMem ht,mul_zero]
  have he : L d r M X (fun _ => 0) = 0 := by simp [L,test]
  rw [primitive,primitive,sub_sub_sub_comm,cumul_sub w hab,cumul_sub w (by linarith),
      ← hw, ← hw, e,e',he,sub_zero, discrepancy hr hX hab]

def LocalEstimates (d : ℕ → ℂ) (α r : ℝ) (M : ℂ) (Z β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X →
    ∃ g : ℝ → ℂ, Reads d r M X g ∧
      Strength Z β X g (C * X^(α+ε)) ∧ Total g (C * X^(α+ε))

lemma bridge (hr : 0 ≤ r) (hle : r ≤ α) (hz : Range Z β) (hg : Growth d α)
    (h : Band d α r M Z β) : LocalEstimates d α r M Z β := by
  intro ε hε
  obtain ⟨f,hf,hs,h1,h0⟩ := pick
  obtain ⟨A,_,hg⟩ := hg.witness
  obtain ⟨E,hE,hw⟩ := window_log A M hle hf.continuous hs
  obtain ⟨D,hD,hd⟩ := h _ (half_pos hε) f hf hs
  obtain ⟨C,hC,hc⟩ := multiscale
  let J := max (E/(ε/2)) D
  have hJ : 0 < J := by unfold J; positivity
  refine ⟨C*J/(ε/2), by positivity, fun X hX => ?_⟩
  have hx : 0 < X := by positivity
  obtain ⟨w,N,hN,hrep,hl⟩ := hw d hg X hX
  let W := J * X^(α+ε/2)
  have hW : 0 < W := by unfold W; positivity
  have hL : w.Limited N W := by
    apply hl.mono
    apply (absorb_log hx hE.le (half_pos hε)).trans
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  have hS : Spectral w Z β X W := by
    intro Y hy I hI
    rw [← hrep.ft]
    apply (hd X hX Y hy I hI).mono
    unfold W
    rw [mul_assoc J, ← rpow_add hx, show α+ε/2 + -(1/2) = α-1/2+ε/2 by ring]
    gcongr
    exact le_max_right ..
  obtain ⟨hstr,htot⟩ := hc w _ _ X W N hz hX hW hS hN hL
  have hi : C * W * log X ≤ C*J/(ε/2) * X^(α+ε) := by
    unfold W
    rw [← mul_assoc C]
    apply (absorb_log hx (by positivity) (half_pos hε)).trans
    rw [show α+ε/2+ε/2 = α+ε by ring]
  exact ⟨w.primitive, read_error hr hx h1 h0 w hrep, hstr.mono hx.le hi, htot.mono hi⟩

/-! ### Variation and oscillation -/

def coord (X t : ℝ) := log (t/X)

lemma coord_inv (hx : 0 < X) (ha : X ≤ a) : X * exp (coord X a) = a := by
  rw [coord,exp_log (div_pos (hx.trans_le ha) hx)]
  field_simp

lemma coord_mono (hx : 0 < X) (ha : X ≤ a) (hab : a ≤ b) : coord X a ≤ coord X b :=
  log_le_log (div_pos (hx.trans_le ha) hx) (by gcongr)

lemma log_two_small : log 2 ≤ 1 := by
  apply (log_le_sub_one_of_pos (by norm_num)).trans; norm_num

variable {g : ℝ → ℂ}

lemma Reads.inc (h : Reads d r M X g) (hx : 0 < X)
    (ha : X ≤ a) (hab : a ≤ b) (hb : b ≤ 2*X) :
    S d r M b - S d r M a = X * (g (coord X b) - g (coord X a)) := by
  have hlo : -1 ≤ coord X a :=
    (by norm_num : (-1:ℝ) ≤ 0).trans (log_nonneg ((le_div_iff₀ hx).mpr (by simpa)))
  have hhi : coord X b ≤ 1 :=
    (log_le_log (div_pos ((hx.trans_le ha).trans_le hab) hx)
      ((div_le_iff₀ hx).mpr hb)).trans log_two_small
  simpa only [coord_inv hx ha, coord_inv hx (ha.trans hab)] using h _ _ hlo (coord_mono hx ha hab) hhi

variable {k : ℕ} {l u : Fin k → ℝ}

lemma coord_apart (hx : 0 < X) (h : Apart l u) (hl : ∀ i, X ≤ l i) :
    Apart (coord X ∘ l) (coord X ∘ u) := by
  have hu (i) := (hl i).trans (h.1 i)
  have e (i) (t) (ht : t ∈ Ioc (coord X (l i)) (coord X (u i))) :
      X * exp t ∈ Ioc (l i) (u i) := by
    constructor
    · conv_lhs => rw [← coord_inv hx (hl i)]
      gcongr
      exact ht.1
    · conv_rhs => rw [← coord_inv hx (hu i)]
      gcongr
      exact ht.2
  exact ⟨fun i => coord_mono hx (hl i) (h.1 i), fun i j hij =>
    disjoint_left.mpr (fun t ti tj => disjoint_left.mp (h.2 hij) (e i t ti) (e j t tj))⟩

lemma size_inc (h : Reads d r M X g) (hx : 0 < X) {s : ℝ} (hs : 0 < s)
    (hl : ∀ i, X ≤ l i) (ho : ∀ i, l i ≤ u i) (hu : ∀ i, u i ≤ 2*X) :
    size s (inc (S d r M) l u) =
      X * size s (inc g (coord X ∘ l) (coord X ∘ u)) := by
  have e : inc (S d r M) l u = fun i => (X:ℂ) * inc g (coord X ∘ l) (coord X ∘ u) i :=
    funext fun i => h.inc hx (hl i) (ho i) (hu i)
  rw [e, size_mul hs, Complex.norm_of_nonneg hx.le]

lemma rescale (hx : 0 < X) (C α σ ε : ℝ) :
    X * (C * X^(α+ε) * X^(-σ)) = C * X^(α+1-σ+ε) := by
  rw [show α+1-σ+ε = 1 + ((α+ε) + -σ) by ring, rpow_add hx 1, rpow_add hx (α+ε), rpow_one]
  ring

lemma LocalEstimates.variation (h : LocalEstimates d α r M Z β) (hz : Range Z β)
    (s : ℝ) (hs : 1 ≤ s) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ X : ℝ, 2 ≤ X →
      ∀ (k : ℕ) (l u : Fin k → ℝ), Apart l u → (∀ i, X ≤ l i) → (∀ i, u i ≤ 2*X) →
        size s (inc (S d r M) l u) ≤ C * X^(α+1-delta Z β s+ε) := by
  obtain ⟨C,hC,he⟩ := h ε hε
  refine ⟨C,hC,fun X hX k l u ha hl hu => ?_⟩
  have hx : 0 < X := by positivity
  obtain ⟨g,hg,w,ht⟩ := he X hX
  rw [size_inc hg hx (by positivity) hl ha.1 hu, ← rescale hx]
  exact mul_le_mul_of_nonneg_left (w.all_variation ht hz (by linarith) (by positivity) hs
    k _ _ (coord_apart hx ha hl)) hx.le

private lemma width (hx : 0 < X) (ha : X ≤ a) (hb : b ≤ 2*X)
    {n : ℝ} (hn : 0 < n) (hw : b - a = X/n) :
    coord X b - coord X a ∈ Icc (1/(2*n)) (1/n) := by
  have hw' := (div_pos hx hn)
  have ha0 := hx.trans_le ha
  have hb0 : 0 < b := by linarith
  have e : coord X b - coord X a = log (b/a) := by
    rw [coord,coord,log_div hb0.ne' hx.ne',log_div ha0.ne' hx.ne',log_div hb0.ne' ha0.ne']
    ring
  rw [e]
  constructor
  · apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
    calc
      _ ≤ (b - a) / b := by
        rw [hw]
        field_simp; linarith
      _ = _ := by rw [inv_div,sub_div,div_self hb0.ne']
  · apply (log_le_sub_one_of_pos (by positivity)).trans
    calc
      _ = (b - a) / a := by rw [sub_div,div_self ha0.ne']
      _ ≤ _ := by rw [hw]; field_simp; exact ha

lemma coord_grid (hx : 0 < X) (hk : 0 < k) (ho : ∀ i, l i ≤ u i)
    (hl : ∀ i, l i ∈ cell X i) (hu : ∀ i, u i ∈ cell X i) :
    (∀ i, X ≤ l i) ∧ (∀ i, u i ≤ 2*X) ∧ Grid k (coord X ∘ l) (coord X ∘ u) := by
  let p (i : Fin k) := X + (i.val:ℝ)*X/k
  let q (i : Fin k) := X + ((i.val:ℝ)+1)*X/k
  have hk' : 0 < (k:ℝ) := by positivity
  have hp (i) : X ≤ p i := le_add_of_nonneg_right (by positivity)
  have hq (i) : q i ≤ 2*X := by
    have hi : (i.val:ℝ)+1 ≤ k := by exact_mod_cast i.isLt
    calc q i ≤ X + (k:ℝ)*X/k := by unfold q; gcongr
         _ = _ := by field_simp; ring
  have lo (i) := (hp i).trans (hl i).1
  refine ⟨lo, fun i => (hu i).2.trans (hq i), ?_⟩
  have ha : Apart p q := by
    have e {i j : Fin k} (h : i < j) : Disjoint (Ioc (p i) (q i)) (Ioc (p j) (q j)) := by
      have hj : q i ≤ p j := by
        unfold q p
        gcongr
        exact_mod_cast (show i.val + 1 ≤ j.val from h)
      exact disjoint_left.mpr (fun t ti tj => (ti.2.trans hj).not_gt tj.1)
    refine ⟨fun i => (hl i).1.trans (hl i).2, fun i j h => ?_⟩
    rcases lt_or_gt_of_ne h with h|h
    · exact e h
    · exact (e h).symm
  have hm (i) (t) (ht : t ∈ cell X i) :
      coord X t ∈ Icc (coord X (p i)) (coord X (q i)) :=
    ⟨coord_mono hx (hp i) ht.1, coord_mono hx ((hp i).trans ht.1) ht.2⟩
  have hw (i) := width hx (hp i) (hq i) hk' (by unfold q p; ring)
  exact ⟨hk, fun i => coord_mono hx (lo i) (ho i),
    ⟨_,_,coord_apart hx ha hp, fun i => (hw i).1, fun i => hm _ _ (hl i), fun i => hm _ _ (hu i)⟩,
    fun i => (sub_le_sub (hm _ _ (hu i)).2 (hm _ _ (hl i)).1).trans (hw i).2⟩

lemma LocalEstimates.rms (h : LocalEstimates d α r M Z β)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X →
      ∀ k : ℕ, 0 < k → ∀ a b : Fin k → ℝ,
      (∀ i, a i ≤ b i) → (∀ i, a i ∈ cell X i) → (∀ i, b i ∈ cell X i) →
        √((∑ i, ‖inc (S d r M) a b i‖^2) / (k : ℝ)) ≤
          C * X ^ (α + 1 + ε) * oscBudget Z β X k := by
  obtain ⟨C,hC,he⟩ := h ε hε
  refine ⟨C,hC,fun X hX k hk a b ho ha hb => ?_⟩
  have hx : 0 < X := by positivity
  obtain ⟨g,hg,w,_⟩ := he X hX
  obtain ⟨hl,hu,hw⟩ := coord_grid hx hk ho ha hb
  rw [sqrt_div (by positivity), div_le_iff₀ (by positivity), ← size_two,
      size_inc hg hx (by norm_num) hl ho hu]
  apply (mul_le_mul_of_nonneg_left (w.osc k _ _ hw) hx.le).trans
  rw [show α+1+ε = 1+(α+ε) by ring, rpow_add hx 1, rpow_one]
  exact le_of_eq (by ring)

end Cut
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

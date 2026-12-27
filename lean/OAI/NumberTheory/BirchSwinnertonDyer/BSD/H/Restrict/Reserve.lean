module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Path
import Mathlib.MeasureTheory.Integral.Layercake
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round.Number
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap

@[expose] public noncomputable section

/-! ## Banks: joins and reserves -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open Real SharedCat P2

variable {ι : Type} [Fintype ι] {r : Round ι}

open Filter Topology

namespace Move.Bank

variable {X : Type} [CompleteLattice X]
variable {Y : Type} [CompleteLattice Y]
variable (P : Bank X) (s : Stage r) (G : Score X → Score Y)

/-- Tiny allowance, one per witness plus one. -/
def dust : ℝ := (P.set.card + 1) * s.τ

lemma dust_nonneg (hr : r.Ready) : 0 ≤ P.dust s :=
  mul_nonneg (by positivity) (hr.τ_pos s).le

lemma τ_le_dust (hr : r.Ready) : s.τ ≤ P.dust s :=
  le_mul_of_one_le_left (hr.τ_pos s).le (le_add_of_nonneg_left (by positivity))

lemma sum_τ (hr : r.Ready) : ∑ _F ∈ P.set, s.τ ≤ P.dust s := by
  simpa only [Finset.sum_const, nsmul_eq_mul, dust] using
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : (P.set.card:ℝ) ≤ _)
      (hr.τ_pos s).le

attribute [irreducible] dust

lemma hi_le_join {F} (h : F ∈ P.set) (j) : s.hi G F j ≤ P.join s G j := by
  rw [join]; exact le_iSup₂_of_le F h le_rfl

lemma join_anti (hr : r.Ready) : Antitone (P.join s G) := by
  intro _ _ h
  rw [join,join]
  exact iSup₂_mono fun _ _ =>
    (s.zoom G _).antitone ((hr.threshold_mono s).monotone h)

lemma join_sum (j) (f : Y → ℝ) (hf : f ⊥ ≤ 0) (hs : ∀ x y, f (x ⊔ y) ≤ f x + f y) :
    f (P.join s G j) ≤ ∑ F ∈ P.set, f (s.hi G F j) := by
  classical
  rw [join]
  induction P.set using Finset.induction_on with
  | empty => simpa using hf
  | @insert F t h ih =>
    rw [Finset.sum_insert h, Finset.iSup_insert]
    exact (hs _ _).trans (add_le_add le_rfl ih)

variable [MetricSpace Y] [LengthLattice Y]

lemma gap_sum (j) (x : Y) :
    dirDist (P.join s G j) x ≤ ∑ F ∈ P.set, dirDist (s.hi G F j) x := by
  apply P.join_sum s G j (fun y => dirDist y x)
  · simp
  · intro y z; simpa using dirDist_sup_le y z x x

lemma gap_dust (hr : r.Ready) (j) (x : Y)
    (h : ∀ F ∈ P.set, dirDist (s.hi G F j) x ≤ s.τ) :
    dirDist (P.join s G j) x ≤ P.dust s :=
  (P.gap_sum s G j x).trans ((Finset.sum_le_sum h).trans (P.sum_τ s hr))

section
variable (hr : r.Ready)
include hr

lemma reserve_nn : 0 ≤ P.reserve s := by
  rw [reserve]; exact mul_nonneg (by positivity) (mul_nonneg (hr.q_pos s).le hr.L_pos.le)

lemma pay_dust {a} (h : a ≤ r.fee*s.T^8) :
    a * P.dust s ≤ r.fee * P.reserve s := by
  apply (mul_le_mul_of_nonneg_right h (P.dust_nonneg s hr)).trans
  rw [mul_assoc]
  rw [reserve,dust, mul_left_comm (s.T^8)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr.tax_τ s) (by positivity)) hr.fee_pos.le

lemma pay_one : P.dust s ≤ r.fee * P.reserve s :=
  (one_mul _).ge.trans (P.pay_dust s hr (hr.tax_one s))

lemma pay_N : 10*r.N * P.dust s ≤ r.fee * P.reserve s :=
  P.pay_dust s hr (hr.tax_N s)

end

lemma hit_eq (G : Score X → Score Y) (f t z) :
    (P.profile s G f).m z - (P.profile s G f).gap t z =
      size (P.join s G z ⊓ (s.zoom G f).level t) / P.target := by
  simp only [profile,dirDist,← sub_div,sub_sub_cancel]

variable [MetricSpace X] [LengthLattice X]

namespace Good

variable {P s G} (hp : P.Good s)
include hp

lemma sound (hr : r.Ready) (G : Score X → Score Y) (f) :
    (P.profile s G f).Sound := by
  have mono : Monotone (fun a => a / P.target) :=
    fun _ _ h => div_le_div_of_nonneg_right h hp.pos.le
  have j := P.join_anti s G hr
  exact {
    mass := mono.comp_antitone (size_mono.comp_antitone j)
    anti := fun _ _ _ h => mono (dirDist_mono (j h) le_rfl)
    nn := fun _ _ => div_nonneg (dirDist_nonneg ..) hp.pos.le
    le := fun _ _ => mono (dirDist_le_size ..)
    mono := fun h _ => mono (dirDist_mono le_rfl ((s.zoom G f).antitone h))
    hit := fun _ _ _ h => by
      dsimp only
      rw [hit_eq,hit_eq]
      exact mono (size_mono (inf_le_inf (j h) le_rfl))
  }

lemma charge (hr : r.Ready) {k : ℝ} (hk : k ≤ 1000) :
    k*r.fee * P.reserve s ≤ r.ε*P.target := by
  have := hp.pos
  have := P.reserve_nn s hr
  have := hr.fee_pos
  linear_combination r.fee * P.reserve s * hk + 1000*r.fee * hp.card +
    1000*P.target * hr.fee_overhead

variable [CompleteSpace Y]

lemma sum_le (hr : r.Ready) (ht : s.Tails G) {j : ℝ} (hj : |j| ≤ log r.L) :
    ∑ F ∈ P.set, size (s.hi G F j) ≤ P.reserve s := by
  apply (Finset.sum_le_sum (fun _ hF => ht.mass (hp.std hF) hj)).trans
  rw [Finset.sum_const, nsmul_eq_mul,reserve]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg (hr.q_pos s).le hr.L_pos.le)

lemma size_le (hr : r.Ready) (ht : s.Tails G) {j : ℝ} (hj : |j| ≤ log r.L) :
    size (P.join s G j) ≤ P.reserve s := by
  apply le_trans _ (hp.sum_le hr ht hj)
  simpa using P.gap_sum s G j ⊥

/-- Pass a common predicted score lower bound through the join. -/
lemma predict_gap (hr : r.Ready) (ht : s.Tails G) {j : ℝ} (hj : |j| ≤ log r.L) {f : Score X}
    (lo : Score.const (- (r.N:ℝ)) ≤ f) (hi : f ≤ Score.const r.N) {u : ℝ}
    (h : ∀ F ∈ P.set, u ≤ s.pred F f - r.tol) :
    dirDist (P.join s G j) ((s.zoom G f).level u) ≤ P.dust s := by
  apply P.gap_dust s G hr
  intro F hF
  exact (dirDist_mono le_rfl ((s.zoom G f).antitone (h F hF))).trans
    (ht.prediction (hp.std hF) lo hi hj).1

lemma terminal (hr : r.Ready) (ht : s.Tails G) {f : Score X}
    (lo : 0 ≤ f) (hi : f ≤ Score.const 1) (h : ∀ F ∈ P.set, 1-r.fee ≤ s.pred F f)
    (j : ℝ) (hj : |j| ≤ log r.L) (u : ℝ) (hu : u + r.ε ≤ 1) :
    (P.profile s G f).gap u j ≤ r.ε := by
  simp only [profile,div_le_iff₀ hp.pos]
  apply le_trans _ (hp.charge hr (by norm_num : (1:ℝ) ≤ 1000))
  rw [one_mul]
  refine (hp.predict_gap hr ht hj
    ((Score.const_mono (neg_nonpos.mpr hr.N_pos.le)).trans lo)
    (hi.trans (Score.const_mono hr.one_le_N)) ?_).trans (P.pay_one s hr)
  intro F hF
  linarith only [h F hF, hu, r.ε_pos, hr.fee_small, hr.tol_fee]

end Good

end Move.Bank
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]

variable {s : Stage r}

omit [CompleteSpace X] in
lemma Stage.Standard.bounded {F : Score X} (hF : s.Standard F) :
    F.Bounded := ⟨0,1,hF.lo,hF.hi⟩

lemma Stage.Standard.pred_lb (hr : r.Ready) {F : Score X} (hF : s.Standard F)
    {f : Score X} (hf : f.Bounded) {a : ℝ} (ha : Score.const a ≤ f) : a ≤ s.pred F f := by
  rw [Stage.pred, le_div_iff₀ (mul_pos hr.W_pos (hr.m_pos s)), ← hF.trace,
    ← Score.const_inner, Score.inner_comm F]
  exact Score.inner_mono (Score.Bounded.const _).l2 hf.l2 hF.bounded.l2 ha hF.lo

namespace Move.Bank.Good

variable {G : Score X → Score Y} {P : Bank X}
variable {V : Type} {e : Primary.Effects X V}

/-- Lower prediction survives addition; each step costs one dusty gap. -/
private lemma order_step (hr : r.Ready) (ht : Trusted s e G) (hp : P.Good s)
    {j : ℝ} (hj : |j| ≤ log r.L) (f p : Score X) (hf : f.Bounded) {a : ℝ}
    (ha : - (r.N:ℝ) ≤ a) (lo : Score.const a ≤ p) (hi : p ≤ Score.const r.N)
    (t u : ℝ) (h : t ≤ u + (a - r.tol)) :
    dirDist (P.join s G j) ((s.zoom G (f+p)).level t) ≤
      dirDist (P.join s G j) ((s.zoom G f).level u) + P.dust s := by
  have hb : p.Bounded := ⟨_,_,lo,hi⟩
  rw [ht.add hf hb]
  apply (dirDist_mono le_rfl (Score.inf_le_level_add h)).trans
  rw [dirDist_inf]
  refine add_le_add le_rfl ((dirDist_mono inf_le_left le_rfl).trans ?_)
  exact hp.predict_gap hr ht.tails hj ((Score.const_mono ha).trans lo) hi
    (fun F hF => sub_le_sub_right ((hp.std hF).pred_lb hr hb lo) _)

lemma order (hr : r.Ready) (ht : Trusted s e G) (hp : P.Good s)
    {j : ℝ} (hj : |j| ≤ log r.L) {f g : Score X} (lo : 0 ≤ f) (hi : g ≤ Score.const 1)
    (h : f ≤ g) (hc : ∀ t, IsComplemented (f.strict t)) (t : ℝ) :
    dirDist (P.join s G j) ((s.zoom G g).level t) ≤
      dirDist (P.join s G j) ((s.zoom G f).level (t+r.ε)) + 2*r.N * P.dust s := by
  obtain ⟨k,p,h0,hN,hk,hstep⟩ := Score.exists_path
    ((Score.hasOpp_iff_strict f).mpr hc) h (r.N+1) (a := 0) lo hi
    (one_div_pos.mpr hr.N_pos).le (by
      push_cast
      rw [add_mul, mul_one_div_cancel hr.N_pos.ne']; simp)
  have h1 : 1/(r.N:ℝ) ≤ (r.N:ℝ) :=
    hr.one_div_fee.trans <| hr.fee_le.trans <| r.ε_lt.le.trans hr.one_le_N
  have hg : g.Bounded := ⟨0,_,lo.trans h,hi⟩
  have kb (i) : (k i).Bounded :=
    let ⟨_,a,_,ha⟩ := hg.shift (1 / (r.N:ℝ))
    ⟨0,a,lo.trans (hk i).1,(hk i).2.trans ha⟩
  let u (i : ℕ) := t + r.ε - i * r.tol

  have ind (i : ℕ) :
      dirDist (P.join s G j) ((s.zoom G (k i)).level (u i)) ≤
        dirDist (P.join s G j) ((s.zoom G f).level (t+r.ε)) + i * P.dust s := by
    induction i with
    | zero => simp [u,h0]
    | succ i ih =>
      rw [← (hstep i).2.2]
      refine (hp.order_step hr ht hj (k i) (p i) (kb i) (a := 0)
        (neg_nonpos.mpr hr.N_pos.le) (hstep i).1
        ((hstep i).2.1.trans (Score.const_mono h1)) _ (u i) ?_).trans ?_
      · dsimp [u]; push_cast; exact le_of_eq (by ring)
      · rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
        exact add_le_add ih le_rfl
  have he : g = k (r.N+1) + Score.const (-(1/(r.N:ℝ))) := by
    rw [hN, Score.add_const]
    ext a
    simp
  rw [he]
  refine (hp.order_step hr ht hj _ _ (kb _) (neg_le_neg h1) le_rfl
    (Score.const_mono ?_) t (u (r.N+1)) ?_).trans <| (add_le_add (ind _) le_rfl).trans ?_
  · exact le_trans (neg_nonpos.mpr (one_div_pos.mpr hr.N_pos).le) hr.N_pos.le
  · dsimp [u]
    push_cast
    linarith only [hr.tol_mul_N, hr.tol_fee, hr.fee_small, hr.one_div_fee, r.ε_pos]
  · rw [add_assoc, ← add_one_mul]
    push_cast
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith only [hr.thousand_N])
      (P.dust_nonneg s hr))

open MeasureTheory

private lemma int_loss {f : Score Y} (hf : f.L2) (y : Y) (a : ℝ) :
    Integrable (fun x => (max (a-x) 0)^2) (f.restrict y).law := by
  have h := ((memLp_const a).sub (hf.restrict y)).sup (memLp_const 0)
  simp_rw [sq]; exact h.integrable_mul h

private lemma area {μ : Measure ℝ} {a : ℝ} (h : Integrable (fun x => (max (a-x) 0)^2) μ) :
    ENNReal.ofReal (∫ x, (max (a-x) 0)^2 ∂μ) =
      ∫⁻ t : ℝ in Set.Ioi 0, μ {x | t < (max (a-x) 0)^2} := by
  have n := Eventually.of_forall (f := ae μ) (fun x => sq_nonneg (max (a-x) 0))
  exact (ofReal_integral_eq_lintegral_ofReal h n).trans
    (lintegral_eq_lintegral_meas_lt μ n h.aestronglyMeasurable.aemeasurable)

private lemma deficit (f : Score Y) (y : Y) (b : ℝ) :
    ((f.restrict y).law (Set.Iio b)).toReal = dirDist y (f.level b) := by
  rw [← Measure.real,← Set.compl_Ici,measureReal_compl measurableSet_Ici,
    Score.law_univ, Score.law_Ici, Score.level_restrict,dirDist,inf_comm]
  rfl

omit [MetricSpace X] [LengthLattice X] [CompleteSpace X] in
private lemma loss_join (P : Bank X) (s : Stage r) (G : Score X → Score Y)
    {f : Score Y} (hf : f.L2) (j a : ℝ) :
    ∫ x, (max (a-x) 0)^2 ∂(f.restrict (P.join s G j)).law ≤
      ∑ F ∈ P.set, ∫ x, (max (a-x) 0)^2 ∂(f.restrict (s.hi G F j)).law := by
  have h := fun F (_ : F ∈ P.set) => int_loss hf (s.hi G F j) a
  rw [← integral_finsetSum_measure h]
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun x => sq_nonneg _))).mp
  rw [area (int_loss hf _ _), area (integrable_finsetSum_measure.mpr h)]
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  have e : {x | t < (max (a-x) 0)^2} = Set.Iio (a - √t) := by
    ext x; rw [_root_.Set.mem_ofPred, ← sqrt_lt (le_of_lt ht) (le_max_right ..),
      lt_max_iff, or_iff_left (not_lt_of_ge (sqrt_nonneg _)), lt_sub_comm]; rfl
  rw [e, Measure.finsetSum_apply, ← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _)),
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp_rw [deficit]
  exact P.gap_sum ..

/-- Lower predictions also through the join, in second mean. -/
lemma loss (hr : r.Ready) (ht : s.Tails G) (hp : P.Good s)
    {j : ℝ} (hj : |j| ≤ log r.L) {f : Score X} {a : ℝ}
    (ha : -(r.N:ℝ) ≤ a) (lo : Score.const a ≤ f) (hi : f ≤ Score.const r.N)
    (hl : (s.zoom G f).L2) :
    ∫ x, (max (a-x) 0)^2 ∂((s.zoom G f).restrict (P.join s G j)).law ≤ r.ε * P.target := by
  apply (loss_join P s G hl j a).trans
  have pred := fun F hF => ht.prediction (hp.std (F := F) hF)
    ((Score.const_mono ha).trans lo) hi hj
  apply le_trans _ (hp.charge hr (by norm_num : (2:ℝ) ≤ 1000))
  calc
    _ ≤ ∑ F ∈ P.set, (s.τ + r.tol * size (s.hi G F j)) := by
      refine Finset.sum_le_sum fun F hF => le_trans ?_ (pred F hF).2.2
      refine integral_mono (int_loss hl _ _) (int_loss hl _ _) fun _ => ?_
      gcongr
      exact (hp.std hF).pred_lb hr (show f.Bounded from ⟨_,_,lo,hi⟩) lo
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,mul_assoc,two_mul]
      exact add_le_add ((P.sum_τ s hr).trans (P.pay_one s hr)) (mul_le_mul hr.tol_fee
        (hp.sum_le hr ht hj) (Finset.sum_nonneg fun _ _ => size_nonneg _) hr.fee_pos.le)

end Move.Bank.Good
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

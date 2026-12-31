module

public import OAI.NumberTheory.Langlands.Degree.Capacity
public import Mathlib.Topology.Instances.EReal.Lemmas
import OAI.NumberTheory.Langlands.Supermodular.Penalty
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Optimizers of a degree on an interval

Extremal optimizers exist on each nonempty interval. Penalties enforce the
endpoints of the interval. In particular any closed sublattice retaining
unconstrained optimizers for all such penalties also retains constrained
optimizers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

open Filter
open scoped Topology

variable {L : Type*} [CompleteLattice L] [Ranked L]
variable (D : Degree L)

/-- Optimum reward. May be `⊥` (only when there is no finite-degree cut
on the interval). -/
def optVal (a b : L) (v : ℝ) : EReal :=
  ⨆ x ∈ Set.Icc a b, D.reward v x

/-- Optimizers on an interval of cuts. -/
def opts (a b : L) (v : ℝ) : Set L :=
  {x ∈ Set.Icc a b | D.reward v x = D.optVal a b v}

/-- Greatest optimizer. -/
def topOpt (a b : L) (v : ℝ) : L := sSup (D.opts a b v)

/-- Least optimizer. -/
def botOpt (a b : L) (v : ℝ) : L := sInf (D.opts a b v)

variable {a b x : L} {v : ℝ}

lemma reward_le_optVal (hx : x ∈ Set.Icc a b) (v : ℝ) :
    D.reward v x ≤ D.optVal a b v :=
  le_iSup₂_of_le x hx le_rfl

lemma mem_opts :
    x ∈ D.opts a b v ↔
      x ∈ Set.Icc a b ∧ ∀ y ∈ Set.Icc a b, D.reward v y ≤ D.reward v x :=
  ⟨fun h => ⟨h.1, fun _ hy => (D.reward_le_optVal hy v).trans h.2.ge⟩,
    fun h => ⟨h.1, le_antisymm (D.reward_le_optVal h.1 v) (iSup₂_le h.2)⟩⟩

lemma le_topOpt (hx : x ∈ D.opts a b v) : x ≤ D.topOpt a b v := le_sSup hx
lemma botOpt_le (hx : x ∈ D.opts a b v) : D.botOpt a b v ≤ x := sInf_le hx

lemma optVal_ne_bot (hx : x ∈ Set.Icc a b) (hd : D x ≠ ⊥) (v : ℝ) :
    D.optVal a b v ≠ ⊥ :=
  ne_bot_of_le_ne_bot (mt D.reward_eq_bot.mp hd) (D.reward_le_optVal hx v)

/-- Constraint expressed as vanishing of a nonpositive supermodular function. -/
def fence (a b x : L) : EReal :=
  ↑(-(gap a x + gap x b))

lemma fence_nonpos (a b x : L) : fence a b x ≤ 0 :=
  EReal.coe_nonpos.mpr (neg_nonpos.mpr (add_nonneg (gap_nonneg ..) (gap_nonneg ..)))

lemma fence_zero : fence a b x = 0 ↔ x ∈ Set.Icc a b := by
  rw [fence, EReal.coe_eq_zero, neg_eq_zero, add_eq_zero_iff_of_nonneg
    (gap_nonneg ..) (gap_nonneg ..), gap_eq_zero, gap_eq_zero, Set.mem_Icc]

lemma fence_supermod (a b : L) : Supermodular (fence a b) := by
  intro x y
  simp only [fence, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have h := gap_sup_add_gap_inf a a x y
  have k := gap_sup_add_gap_inf x y b b
  simp only [sup_idem, inf_idem] at h k
  linarith only [h, k]

lemma fence_usc [MetricSpace L] [RankMetric L] (a b : L) :
    UpperSemicontinuous (fence a b) :=
  (continuous_coe_real_ereal.comp ((continuous_gap.comp (continuous_const.prodMk continuous_id')).add
    (continuous_gap.comp (continuous_id'.prodMk continuous_const))).neg).upperSemicontinuous

variable [CutOK L]

lemma reward_usc [MetricSpace L] [RankMetric L] (v : ℝ) :
    UpperSemicontinuous (D.reward v) := by
  rw [reward_eq_net, net_eq]
  exact upperSemicontinuous _

lemma reward_bdd (v : ℝ) : ∃ c : ℝ, ∀ x, D.reward v x ≤ c :=
  ⟨_, fun _ => D.reward_le_capacity _ le_top⟩

lemma optVal_ne_top (a b : L) (v : ℝ) : D.optVal a b v ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (iSup₂_le fun x hx =>
    D.reward_le_capacity _ (hx : x ∈ Set.Icc a b).2)

lemma optVal_bot (a : L) (v : ℝ) : D.optVal ⊥ a v = ↑(D.capacity a v) := by
  simp only [optVal, Set.mem_Icc, bot_le, true_and, coe_capacity]

lemma opt_extrema_mem (hab : a ≤ b) (v : ℝ) :
    D.topOpt a b v ∈ D.opts a b v ∧ D.botOpt a b v ∈ D.opts a b v := by
  let := Ranked.metricSpace L
  have h := (D.reward_supermod v).constrained_opt (D.reward_usc v) (D.reward_bdd v)
    (fence_supermod a b) (fence_usc a b) (fence_nonpos a b) ⟨a, fence_zero.mpr ⟨le_rfl, hab⟩⟩
  simp only [fence_zero] at h
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h
  change IsGreatest (D.opts a b v) x at hx
  change IsLeast (D.opts a b v) y at hy
  rw [topOpt, botOpt, hx.csSup_eq, hy.csInf_eq]
  exact ⟨hx.1, hy.1⟩

lemma topOpt_mem (hab : a ≤ b) (v : ℝ) : D.topOpt a b v ∈ D.opts a b v :=
  (D.opt_extrema_mem hab v).1

lemma botOpt_mem (hab : a ≤ b) (v : ℝ) : D.botOpt a b v ∈ D.opts a b v :=
  (D.opt_extrema_mem hab v).2

lemma tendsto_fence (a b : L) (v : ℝ) :
    Tendsto (fun t : ℝ => ⨆ x, D.reward v x + (t : EReal) * fence a b x)
      atTop (𝓝 (D.optVal a b v)) := by
  let := Ranked.metricSpace L
  simpa only [optVal, fence_zero] using (D.reward_supermod v).tendsto_penalty (D.reward_usc v)
    (D.reward_bdd v) (fence_supermod a b) (fence_usc a b) (fence_nonpos a b)

variable [MetricSpace L] [RankMetric L]

/-- Retention of optima by a closed sublattice after imposing constraints.
It suffices to check retention for all large penalty problems, unconstrained. -/
lemma opts_mem_of_penalty {S : Set L} (hS : IsClosed S)
    (hin : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) (hsu : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S)
    (hab : a ≤ b) (hval : D.optVal a b v ≠ ⊥)
    (h : ∀ᶠ (t : ℝ) in atTop, ∃ x ∈ S, ∀ y,
      D.reward v y + (t : EReal) * fence a b y ≤ D.reward v x + (t : EReal) * fence a b x) :
    ∃ x ∈ S, x ∈ D.opts a b v := by
  classical
  let f x := if x ∈ S then D.reward v x else ⊥
  have hf x : f x ≤ D.reward v x := by unfold f; split <;> simp
  have sm : Supermodular f := by
    intro x y
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · simpa only [f, ite_eq_left hx, ite_eq_left hy, ite_eq_left (hsu x hx y hy), ite_eq_left (hin x hx y hy)]
          using D.reward_supermod v x y
      · simp [f, hy]
    · simp [f, hx]
  have usc : UpperSemicontinuous f := by
    intro x c hc
    by_cases hx : x ∈ S
    · rw [show f x = _ from ite_eq_left hx] at hc
      exact (D.reward_usc v x c hc).mono fun y hy => (hf y).trans_lt hy
    · exact (hS.isOpen_compl.eventually_mem hx).mono fun y hy => by
        simpa [f, hx, (show y ∉ S from hy)] using hc
  have bdd : ∃ c : ℝ, ∀ x, f x ≤ c :=
    (D.reward_bdd v).imp fun _ hb x => (hf x).trans (hb x)
  have g := fence_supermod a b
  have equality : D.optVal a b v = ⨆ x, ⨆ _ : fence a b x = 0, f x := by
    refine tendsto_nhds_unique_of_eventuallyEq (D.tendsto_fence a b v)
      (sm.tendsto_penalty usc bdd g (fence_usc a b) (fence_nonpos a b)) ?_
    filter_upwards [h] with t ht
    obtain ⟨x,hx,h⟩ := ht
    exact le_antisymm
      (iSup_le fun y => le_iSup_of_le x (by simpa only [f, ite_eq_left hx] using h y))
      (iSup_mono fun x => add_le_add (hf x) le_rfl)
  obtain ⟨x,hx⟩ := (sm.constrained_opt usc bdd g (fence_usc a b) (fence_nonpos a b)
    ⟨a, fence_zero.mpr ⟨le_rfl, hab⟩⟩).1
  obtain ⟨h0,heq⟩ := hx.1
  rw [← equality] at heq
  have hxS : x ∈ S := by
    by_contra h
    exact hval (heq.symm.trans (ite_eq_right h))
  exact ⟨x, hxS, fence_zero.mp h0, by simpa [f, hxS] using heq⟩

end OAI.NumberTheory.Langlands.Degree

namespace OAI.NumberTheory.Langlands.Degree

open Filter
open scoped Topology RankMetric

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable (D : Degree L) {a b b' x y : L} {v w : ℝ}

omit [CutOK L] in
lemma reward_cancel_of_opts (hx : x ∈ D.opts a b v) (ha : D a ≠ ⊥) (w : ℝ) :
    AddLECancellable (D.reward w x) := by
  have hi := D.optVal_ne_bot ⟨le_rfl, hx.1.1.trans hx.1.2⟩ ha v
  rw [← hx.2, ne_eq, reward_eq_bot] at hi
  rw [← EReal.coe_toReal (D.reward_ne_top w x) (mt D.reward_eq_bot.mp hi)]
  exact EReal.addLECancellable_coe _

lemma reward_le_sup_of_opts (hx : x ∈ D.opts a b v) (ha : D a ≠ ⊥) (hy : a ≤ y) :
    D.reward v y ≤ D.reward v (y ⊔ x) :=
  (D.reward_cancel_of_opts hx ha v).add_le_add_iff_right.mp <|
    (D.reward_supermod v y x).trans (add_le_add le_rfl ((D.mem_opts.mp hx).2 _
      ⟨le_inf hy hx.1.1, inf_le_right.trans hx.1.2⟩))

lemma le_of_opts (hx : x ∈ D.opts a b v) (ha : D a ≠ ⊥) (hy : y ∈ D.opts a b' w)
    (h : b ≤ b') (hvw : v < w) : x ≤ y := by
  have hi := (D.mem_opts.mp hy).2 (y ⊔ x) ⟨hy.1.1.trans le_sup_left,
    sup_le hy.1.2 (hx.1.2.trans h)⟩
  rw [D.reward_shift _ v, D.reward_shift w v] at hi
  have hlo := D.reward_le_sup_of_opts hx ha hy.1.1
  have hh := (D.reward_cancel_of_opts hy ha v).add_le_add_iff_left.mp <|
    (add_le_add hlo le_rfl).trans hi
  rw [EReal.coe_le_coe_iff, mul_le_mul_iff_right₀ (sub_pos.mpr hvw)] at hh
  exact le_sup_right.trans_eq (eq_of_le_of_rk_ge le_sup_left hh).symm

lemma topOpt_mono (ha : D a ≠ ⊥) (hab : a ≤ b) (h : b ≤ b') (v : ℝ) :
    D.topOpt a b v ≤ D.topOpt a b' v := by
  obtain hy := D.topOpt_mem (hab.trans h) v
  obtain hx := D.topOpt_mem hab v
  have hs : D.topOpt a b' v ⊔ D.topOpt a b v ∈ Set.Icc a b' :=
    ⟨hy.1.1.trans le_sup_left, sup_le hy.1.2 (hx.1.2.trans h)⟩
  have hv := D.reward_le_sup_of_opts hx ha hy.1.1
  exact le_sup_right.trans (D.le_topOpt ⟨hs,
    le_antisymm (D.reward_le_optVal hs v) (hy.2.ge.trans hv)⟩)

variable [MetricSpace L] [RankMetric L] {ι : Type*} {l : Filter ι}

lemma le_reward_of_tendsto [l.NeBot] {f : ι → L} {g : ι → EReal} {c : EReal}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 c))
    (h : ∀ᶠ i in l, g i ≤ D.reward v (f i)) : c ≤ D.reward v x := by
  by_contra! hc
  obtain ⟨d, hd, hdc⟩ := exists_between hc
  obtain ⟨i, hi, hfi, hgi⟩ := (h.and ((hf.eventually (D.reward_usc v x d hd)).and
    (hg.eventually (lt_mem_nhds hdc)))).exists
  exact not_lt_of_ge hi (lt_trans hfi hgi)

lemma mem_opts_of_tendsto [l.NeBot] {f : ι → L} {g : ι → ℝ}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 v))
    (h : ∀ᶠ i in l, f i ∈ D.opts a b (g i)) : x ∈ D.opts a b v := by
  rw [mem_opts]
  refine ⟨isClosed_Icc.mem_of_tendsto hf (h.mono fun _ hi => hi.1), fun y hy => ?_⟩
  let r (i : ι) := (g i - v) * (rk y - rk (f i))
  have hr : Tendsto r l (𝓝 0) := by
    simpa using (hg.sub_const v).mul
      (tendsto_const_nhds (x := rk y) |>.sub ((continuous_rk.tendsto _).comp hf))
  have hr' : Tendsto (fun i => D.reward v y + ↑(r i)) l (𝓝 (D.reward v y)) := by
    nth_rw 2 [← add_zero (D.reward v y)]
    have ht : Tendsto (fun i => (D.reward v y, (↑(r i) : EReal))) l (𝓝 (_,0)) :=
      tendsto_const_nhds.prodMk_nhds (by
        simpa only [Function.comp_def, EReal.coe_zero] using (continuous_coe_real_ereal.tendsto _).comp hr)
    exact (EReal.continuousAt_add (by simp) (by simp)).tendsto.comp ht
  apply D.le_reward_of_tendsto hf hr'
  filter_upwards [h] with i hi
  rw [D.reward_shift v (g i) (f i)]
  refine le_trans ?_ (add_le_add ((D.mem_opts.mp hi).2 y hy) le_rfl)
  rw [D.reward_shift (g i) v y, add_assoc, ← EReal.coe_add]
  exact le_of_eq (by dsimp only [r]; congr 2; ring)

lemma tendsto_topOpt (ha : D a ≠ ⊥) (hab : a ≤ b) {g : ℕ → ℝ}
    (hga : StrictAnti g) (hgt : ∀ n, v < g n) (hg : Tendsto g atTop (𝓝 v))
    {f : ℕ → L} (hf : ∀ n, f n ∈ D.opts a b (g n)) :
    Tendsto f atTop (𝓝 (D.topOpt a b v)) := by
  have hm : Antitone f := antitone_nat_of_succ_le fun _ =>
    D.le_of_opts (hf _) ha (hf _) le_rfl (hga (Nat.lt_succ_self _))
  have ht := tendsto_atTop_iInf hm
  rwa [le_antisymm (D.le_topOpt (D.mem_opts_of_tendsto ht hg (.of_forall hf)))
    (le_iInf fun n => D.le_of_opts (D.topOpt_mem hab v) ha (hf n) le_rfl (hgt n))] at ht

lemma tendsto_botOpt (ha : D a ≠ ⊥) (hab : a ≤ b) {g : ℕ → ℝ}
    (hgm : StrictMono g) (hgt : ∀ n, g n < v) (hg : Tendsto g atTop (𝓝 v))
    {f : ℕ → L} (hf : ∀ n, f n ∈ D.opts a b (g n)) :
    Tendsto f atTop (𝓝 (D.botOpt a b v)) := by
  have hm : Monotone f := monotone_nat_of_le_succ fun _ =>
    D.le_of_opts (hf _) ha (hf _) le_rfl (hgm (Nat.lt_succ_self _))
  have ht := tendsto_atTop_iSup hm
  rwa [le_antisymm
    (iSup_le fun n => D.le_of_opts (hf n) ha (D.botOpt_mem hab v) le_rfl (hgt n))
    (D.botOpt_le (D.mem_opts_of_tendsto ht hg (.of_forall hf)))] at ht

lemma extreme_opts_mem {S : Set L} (hS : IsClosed S) (ha : D a ≠ ⊥) (hab : a ≤ b)
    (h : ∀ w, ∃ x ∈ S, x ∈ D.opts a b w) (v : ℝ) :
    D.topOpt a b v ∈ S ∧ D.botOpt a b v ∈ S := by
  choose f hf hopt using h
  constructor
  · obtain ⟨g, hg⟩ := exists_seq_strictAnti_tendsto v
    exact hS.mem_of_tendsto
      (D.tendsto_topOpt ha hab hg.1 hg.2.1 hg.2.2 (fun n => hopt (g n)))
      (.of_forall fun n => hf (g n))
  · obtain ⟨g, hg⟩ := exists_seq_strictMono_tendsto v
    exact hS.mem_of_tendsto
      (D.tendsto_botOpt ha hab hg.1 hg.2.1 hg.2.2 (fun n => hopt (g n)))
      (.of_forall fun n => hf (g n))

end OAI.NumberTheory.Langlands.Degree

module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Glass
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Float
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Beam
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Distribution

/-! Projected slab readings: exhaustion and patchwise convergence. -/


noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam Model _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}


variable {C : FlagChain F.Generic n}

private theorem upper_chain (hc : RegularFlag C) (i) :
    ∃ n, ∃ D : FlagChain F.Generic n, RegularFlag D ∧ ∃ j, D.lo j = ⊥ ∧ D.hi j = C.hi i := by
  have bot : F.Regular ⊥ := by simpa using hc.1 0
  have top : F.Regular ⊤ := by simpa using hc.1 (Fin.last _)
  have t : ⊥ < C.hi i := bot_le.trans_lt ((C.mass_pos).mp (hc.2 i))
  rcases eq_or_lt_of_le (show C.hi i ≤ ⊤ from le_top) with eq | lt
  · refine ⟨_,.one,⟨?_,?_⟩,0,rfl,eq.symm⟩
    · intro j; fin_cases j
      exact bot
      exact top
    · intro j; rw [FlagChain.mass_pos]; fin_cases j; exact t.trans_le le_top
  · refine ⟨_,.two (C.hi i),⟨?_,?_⟩,0,rfl,rfl⟩
    · intro j; fin_cases j
      exact bot
      exact hc.1 i.succ
      exact top
    · intro j; rw [FlagChain.mass_pos]; fin_cases j
      exact t
      exact lt

namespace Shadow
variable {o : Shadow F} {s : ℝ} {Y : ℝ → F} {i : Fin n}

private structure Lens (o : Shadow F) (s : ℝ) (Y : ℝ → F)
    (C : FlagChain F.Generic n) (i : Fin n) (fee : ℝ → ℝ) : Prop where
  b : Berth o.g o.p (o.space C i) (o.fragmentAt Y C i) s (C.mass i) (o.step s Y C i)
  rolls : F.Rolls o.p s Y
  tail (d) : Trail s (fun t => o.g (Y t ⊓ o.M.tip (C.hi i))
    (F.triangle o.p s (t-d) (o.M.tip (C.hi i)))) 0 (fee d)
  free : Tendsto fee atTop (𝓝 0)
  law : o.Displacement s Y C

namespace Lens
variable {fee : ℝ → ℝ} (l : Lens o s Y C i fee)
include l

local notation "e" => o.step s Y C i
local notation "pay" => o.call s Y C i
local notation "r" => C.mass i
local notation "sig" => o.signed s Y C i
local notation "net" => o.surplusAt s Y C i

private lemma sig_low {K d} (le : d ≤ K) (a) : e - fee d ≤ sig K a := by
  have floor : r*a+e ≤ pay a := (le_max_right ..).trans (l.b.floor a)
  unfold signed; linarith only [floor,chop l.b l.rolls le (l.tail _) a]

private lemma lower (K) : Tendsto (sig K) atTop (𝓝 (net K)) := by
  have bd : BddBelow (Set.range (sig K)) := ⟨e - fee K,by rintro _ ⟨a,rfl⟩; exact l.sig_low le_rfl a⟩
  have t := tendsto_atTop_ciInf (signed_anti l.b l.rolls K) bd
  rwa [surplusAt,t.limUnder_eq]

private lemma net_low {d K} (le : d ≤ K) : e - fee d ≤ net K :=
  ge_of_tendsto' (l.lower K) (l.sig_low le)

private lemma net_high (K) : net K ≤ e :=
  le_of_tendsto_of_tendsto' (l.lower K) (l.law.right i)
    (fun a => sub_le_sub (shine_le l.b l.rolls K a) le_rfl)

private lemma reflects [F.Sound] [AxisAPI] [BasicAPI] : o.Reflects s Y C i := by
  have squeeze (v : ℝ) : Tendsto (fun K => v - fee K) atTop (𝓝 v) := by
    simpa using (tendsto_const_nhds (x := v)).sub l.free
  exact ⟨view_pole,through_finite l.b,slab_trail l.b l.rolls,
    fun a => tendsto_of_tendsto_of_tendsto_of_le_of_le (squeeze _) tendsto_const_nhds
      (fun _ => sub_le_iff_le_add.mpr (chop l.b l.rolls le_rfl (l.tail _) a))
      (fun K => shine_le l.b l.rolls K a),
    l.lower,
    tendsto_of_tendsto_of_tendsto_of_le_of_le (squeeze _) tendsto_const_nhds
      (fun _ => l.net_low le_rfl) l.net_high⟩

private lemma sig_high (K) {a} (ha : 0 ≤ a) : sig K a ≤ pay 0 := calc
  _ ≤ sig K 0 := signed_anti l.b l.rolls K ha
  _ ≤ _ := by rw [signed,mul_zero,sub_zero]; exact shine_le l.b l.rolls K 0

end Lens
end Shadow

private theorem Patchwise.of_between {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℝ → X → ℝ} {g lo hi} (meas : ∀ t, AEStronglyMeasurable (f t) μ)
    (li : Integrable lo μ) (hi' : Integrable hi μ) (a : ℝ)
    (bound : ∀ᵐ z ∂μ, ∀ t, a < t → lo z ≤ f t z ∧ f t z ≤ hi z)
    (lim : ∀ᵐ z ∂μ, Tendsto (fun t => f t z) atTop (𝓝 (g z))) :
    Patchwise μ f g := by
  have r : ∀ᵐ z ∂μ, ∀ t, a < t → ‖f t z‖ ≤ ‖lo z‖ + ‖hi z‖ := by
    filter_upwards [bound] with z h t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_le.mpr ⟨(neg_le_neg (le_add_of_nonneg_right (abs_nonneg _))).trans
      ((neg_abs_le _).trans (h t ht).1),
      (h t ht).2.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
  let bd z := ‖lo z‖ + ‖hi z‖
  have bi : Integrable bd μ := li.norm.add hi'.norm
  have e : ∀ᶠ t in atTop, ∀ᵐ z ∂μ, ‖f t z‖ ≤ bd z :=
    (eventually_gt_atTop a).mono fun _ ht => r.mono fun _ h => h _ ht
  refine ⟨bi.mono' (aestronglyMeasurable_of_tendsto_ae _ meas lim) ?_,
    e.mono (fun t => bi.mono' (meas t)),fun _ => ?_⟩
  · filter_upwards [lim,r] with z l h
    exact le_of_tendsto l.norm ((eventually_gt_atTop a).mono fun _ ht => h _ ht)
  · exact tendsto_integral_filter_of_dominated_convergence bd
      (Eventually.of_forall fun _ => (meas _).restrict)
      (e.mono fun _ => ae_restrict_of_ae) bi.restrict (ae_restrict_of_ae lim)

namespace Basin
open Shadow Lens
variable {R : Radar F} {M : F.Model} {p : Nat.Primes} {b : Basin F p}
    {s : b.m.Index} {i : Fin n}
    [F.Sound] [AxisAPI] [BasicAPI]

local notation "o" => shadow R M p
local notation "leg" => legMeasure G p

private theorem mirrors (h : b.Level R M) (mo : b.Moments R M C s i)
    {fee : ℝ → PhasePair G p → ℝ} (int : ∀ d, Integrable (fee d) leg)
    (ae : ∀ᵐ z ∂leg, Lens (o z) s.val (b.Y z s) C i (fun d => fee d z)) :
    b.Mirrors R M C s i := by
  let f := b.shine R M C s i
  have slab K a : Patchwise leg (b.raw R M C s i K a) (f K a) := by
    refine Patchwise.of_between (fun t => ?_) (integrable_const 0) ((mo.payoff a).const_mul 2)
      |a| (ae.mono fun _ l t ht => ?_) (ae.mono fun _ l => ?_)
    · exact (aemeasurable_const.mul ((h.gaps s t).lhs
        (F.triangle p s.val (t-K) (M.tip (C.hi i))) (F.rep (C.lo i))
        (F.triangle p s.val (t+a) (M.sect (C.lo i) (C.hi i)))).ennreal_toReal).aestronglyMeasurable
    · exact ⟨mul_nonneg (div_nonneg s.pos.le ((abs_nonneg _).trans ht.le)) ENNReal.toReal_nonneg,
        (le_abs_self _).trans (raw_bound l.b l.rolls K ht)⟩
    · simpa only [zero_mul,zero_div,sub_zero] using! (l.reflects.slab K a).limit
  have step := mo.step.integrable (by norm_num)
  have low K : Patchwise leg (b.signed R M C s i K) (b.net R M C s i K) :=
    Patchwise.of_between
      (fun a => (slab K a).integrable.1.sub aestronglyMeasurable_const)
      (step.sub (int K)) (mo.payoff 0) 0
      (ae.mono fun _ l a ht => ⟨l.sig_low le_rfl a,l.sig_high K ht.le⟩)
      (ae.mono fun _ l => l.lower K)
  exact ⟨ae.mono (fun _ l => l.reflects),slab,
    fun a => Patchwise.of_between (fun K => (slab K a).integrable.1)
      (integrable_const 0) (mo.payoff a) 0
      (ae.mono fun _ l K _ => ⟨shine_nonneg l.b l.rolls K a,shine_le l.b l.rolls K a⟩)
      (ae.mono fun _ l => l.reflects.call_limit a),
    low,
    Patchwise.of_between (fun K => (low K).integrable.1)
      (step.sub (int 0)) step 0
      (ae.mono fun _ l K ht => ⟨l.net_low ht.le,l.net_high K⟩)
      (ae.mono fun _ l => l.reflects.exhaust)⟩

end Basin

public theorem mirrorFacts [F.Sound] [AxisAPI] [BasicAPI] [RRAPI]
    {R : Radar F} (jet : R.JetLaws) {M : F.Model} (hm : M.Admissible) : MirrorFacts R M := by
  intro p hp b h k n C hc s i
  obtain ⟨_,D,hd,j,lo,hi⟩ := upper_chain hc i
  have bi := moments jet hm p hp b h C hc (k C hc) s i
  have bj := moments jet hm p hp b h D hd (k D hd) s j
  refine Basin.mirrors h bi (fee := fun d => b.payoff R M D s j (-d)) (fun d => bj.payoff (-d)) ?_
  filter_upwards [Shadow.clean_ae jet hm hc hp,h.floats,
    (k C hc).displacement,(k D hd).displacement] with z c fl e f
  refine ⟨c.berth (fl s) s.pos i,(fl s).rolls,fun d => ?_,(f s).left j,e s⟩
  simpa only [Shadow.fragmentAt,fragment,Shadow.space,hi,lo,F.basic.rep_bot,sup_bot_eq,
    sect_tip,← sub_eq_add_neg] using! (f s).calls j (-d)

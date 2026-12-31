module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio.PulseCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff

/-!
# Ordinary-point limit tools for schedules [V] F2

Behind MessageAPI (audience geometry at ordinary points)
and MessageReg (index decay, regularity of sums, bounds on
a Cue).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio

set_option autoImplicit false

open scoped Accelerate FastAdditive

public section
noncomputable section

open Set Filter Topology Cyl Wedge

/-! ## Geometry at ordinary points -/

section
open scoped Dominance

variable {c : Config}

variable {B : Set (X 3)}
  {v : ℋ Rates} {L t : ℋ ℝ} {x : ℋ (X 3)} {n : ℋ ℤ}
  {v₀ : Rates} {L₀ t₀ : ℝ} {x₀ : X 3}

/-- Ordinary tight supports give bounded stages. -/
lemma stage (hB : Tight B)
    (hg : Good c v₀) (hl : 0 < L₀) (hv : Cv v v₀) (hL : Cv L L₀) :
    StageScale ordinary c v L B := by
  have hk : Cv v.κ v₀.κ := hv.post (continuousAt_apply ..)
  refine ⟨⟨hv.ev ((isOpen_good c).mem_nhds hg), hv.dom, Cv.lower_dom hk hg.pos.ne'⟩,
    hL.ev (lt_mem_nhds hl), Cv.lower_dom hL hl.ne', Ev.all hB, ?_, ?_⟩
  · intro y hy
    obtain ⟨_, _, hc⟩ := exists_cv_mem hB.compact hy
    exact hc.dom
  · intro y hy
    obtain ⟨y₀, hy₀, hc⟩ := exists_cv_mem hB.compact hy
    have ht : Cv (X.tail y) (X.tail y₀) := hc.post (X.tailL 2).continuous.continuousAt
    exact Cv.lower_dom ht.norm (norm_ne_zero_iff.mpr (hB.offAxis _ hy₀))

section

variable {d : ℋ ℝ}
  (hs : StageLevel ordinary c v L B)
  (hd : Ev (d = depth v (n * L) t))

include hs hd

/-- Any polynomial time-index cost can be paid with depth. -/
lemma index_loss (ht : ordinary.Dom t 1) (hb : ordinary.Dom d 1)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ordinary.Dom ((1 + |(n : ℝ)|) ^ m) (d ^ (-ε)) := by
  refine Gauge.Dom.trans ?_ (time_loss hs.toCalibrated hd hb m hε)
  have e : Ev (n * L = t - (t - n * L)) := Ev.all (sub_sub_cancel _ _).symm
  dominance! only [ht, hs.step, e]

variable (hn : Ev (n ∈ audience B v L t x)) (hx : Cv x x₀)

include hn hx

lemma depth_away (he : x₀ ≠ focus) : ordinary.Dom (1 : ℋ ℝ) d :=
  (hs.box_lo (Cv.lower_dom (hx.sub_const focus).norm
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)))).trans (hs.depth_box hn hd).2

/-- Inverse-square index decay if the limiting exponent is positive
(or no condition off center, where the depth stays macroscopic). -/
lemma depth_decay {r : ℋ ℝ} {r₀ : ℝ} (ht : ordinary.Dom t 1)
    (hr : Cv r r₀) (h : x₀ = focus → 0 < r₀) :
    ordinary.Dom (d ^ r) (((1 + |(n : ℝ)|) ^ 2)⁻¹) := by
  have hp : Ev (0 < d) := hd.mono fun e => e ▸ depth_pos ..
  have hb := hs.depth_dom hn hd hx.dom
  by_cases he : x₀ = focus
  · obtain ⟨ε, hε, hgap⟩ := exists_between (h he)
    refine (power_anti hp hb hr.dom (.const ε) (hr.ev (le_mem_nhds hgap))).trans ?_
    dominance! only [index_loss hs hd ht hb 2 hε, hp]
  · have hlo := depth_away hs hd hn hx he
    refine (power_small hp hb hr.dom (.inr hlo)).trans ?_
    dominance! only [index_loss hs hd ht hb 2 zero_lt_one, hlo, hp]

end

/-- Dichotomy for limits along points of the audience relation. -/
lemma active_limit (hB : Tight B)
    (hg : Good c v₀) (hl : 0 < L₀) (hv : Cv v v₀) (hL : Cv L L₀)
    (ht : Cv t t₀) (hx : Cv x x₀)
    (hn : Ev (n ∈ audience B v L t x)) :
    (x₀ = focus ∧ ∀ i : ℤ, Ev (i ≤ n)) ∨
      (x₀ ≠ focus ∧ ∃ i ∈ audience B v₀ L₀ t₀ x₀, Ev (n = i)) := by
  let d : ℋ ℝ := depth v (n * L) t
  have hd : Ev (d = depth v (n * L) t) := Ev.all rfl
  have hp : Ev (0 < d) := Ev.all (depth_pos ..)
  have hs := (stage hB hg hl hv hL).level
  have hb := hs.depth_dom hn hd hx.dom
  by_cases hlo : ordinary.Dom (1 : ℋ ℝ) d
  case neg =>
    -- Microscopic depth: compare to any fixed-index depth.
    have ha : Cv d 0 := cv_zero_iff.mpr (by dominance only [hlo])
    left
    refine ⟨by_contra fun e => hlo (depth_away hs hd hn hx e), ?_⟩
    have hk : Cv v.κ v₀.κ := hv.post (continuousAt_apply ..)
    intro i
    have hi : Cv (depth v (i * L) t) (depth v₀ (i * L₀) t₀) :=
      (hk.mul (ht.sub (hL.const_mul (i : ℝ)))).rexp
    evt [ha.eventually_lt hi (depth_pos ..), hs.good, hs.pos] with e g l
    have h₁ : t - n * L < t - i * L := lt_of_mul_lt_mul_left
      (Real.exp_lt_exp.mp e) g.pos.le
    have h₂ := lt_of_mul_lt_mul_right ((sub_lt_sub_iff_left _).mp h₁) l.le
    exact_mod_cast h₂.le
  -- Macroscopic depth: index bounded too; pass to limit in the audience condition.
  have hb : ordinary.Dom (n : ℋ ℝ) 1 := by
    dominance! only [index_loss hs hd ht.dom hb 1 zero_lt_one, hlo, hp]
  obtain ⟨b, hb⟩ := hb.exists_cv
  have emb := Int.isClosedEmbedding_coe_real
  obtain ⟨i, he⟩ := hb.mem_closed emb.isClosed_range (Ev.all (mem_range_self _))
  rw [← he] at hb
  have hi : Cv n i := emb.tendsto_nhds_iff.mpr hb
  have hd' : Cv (t - n * L) (t₀ - i * L₀) := ht.sub (hb.mul hL)
  have hr : CAt 0 (fun z : Rates × ℝ × X 3 => locate z.1 z.2.1 z.2.2) (v₀, t₀ - i * L₀, x₀) :=
    remap_reg hg.pos.ne' contDiffAt_fst contDiffAt_snd.fst (contDiffAt_snd.snd.sub contDiffAt_const)
  have hm := Cv.post (hv.prodMk_nhds (hd'.prodMk_nhds hx)) hr.continuousAt
  have hb' : locate v₀ (t₀ - i * L₀) x₀ ∈ B := hm.mem_closed hB.compact.isClosed hn
  refine .inr ⟨?_, i, hb', hi.ev (p := (· = i)) (by simp)⟩
  intro e
  exact hB.offAxis _ hb' (by simp [locate, e])

/-- Audience upper bound, with escape to the right at center. -/
lemma upper (hB : Tight B) (hg : Good c v₀) (hl : 0 < L₀) (m : ℤ) :
    ∀ᶠ z in 𝓝 (v₀, L₀, t₀, x₀), audience B z.1 z.2.1 z.2.2.1 z.2.2.2 ⊆
      if x₀ = focus then Ici m else audience B v₀ L₀ t₀ x₀ := by
  refine eventually_of_follows fun z hz => Ev.forall_iff.mpr fun n => Ev.imp_iff.mpr fun hn => ?_
  rw [Follows, nhds_prod_eq, nhds_prod_eq, nhds_prod_eq] at hz
  rcases active_limit hB hg hl hz.fst hz.snd.fst hz.snd.snd.fst hz.snd.snd.snd hn with
    ⟨hx, h⟩ | ⟨hx, i, h, hi⟩
  · simp only [ite_eq_left hx]; exact h m
  · simp only [ite_eq_right hx]
    exact hi.mono fun e => e ▸ h

end

open Gauge

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {k : ℕ∞}

/-! ## Summing with regularity on a neighborhood -/

/-- Regularity on summing a series dominated by `b` (including derivatives)
on the monad. Uniformize the bounds and differentiate under the sum. -/
lemma smooth_series [Axes P ι] [Finite ι]
    {I E : Type} [Countable I] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : P} {N : ℕ} {f : P → I → E} {b : I → ℝ}
    (hb : Summable b)
    (h : ∀ q : ℋ P, Cv q p → ∀ i : ℋ I,
      ordinary.Sym N (fun x => f x i) q (fun _ => 1) (b i)) :
    SumJet N f p := by
  have hr : ∀ᶠ q in 𝓝 p, ∀ i, CAt N (fun x => f x i) q :=
    eventually_of_follows fun q hq => Ev.forall_iff.mpr fun i => (h q hq i).uc.ev_nat
  have hu (w : List ι) (hw : w.length ≤ N) :
      ∃ C : ℝ, ∀ᶠ z in 𝓝 p ×ˢ (⊤ : Filter I), ‖pds w (fun x => f x z.2) z.1‖ ≤ C * |b z.2| := by
    apply uniform_of_follows
    · exact fun _ _ le _ h => h.trans (mul_le_mul_of_nonneg_right le (abs_nonneg _))
    · intro z hz
      simpa using! (h _ hz.fst (Prod.snd z)).bound w (by simpa)
  choose! C hC using hu
  have hd : ∀ᶠ q in 𝓝 p, ∀ w : List ι, w.length ≤ N →
      ∀ i, ‖pds w (fun x => f x i) q‖ ≤ C w * |b i| :=
    (eventually_all_finite (List.finite_length_le ι N)).mpr fun w hw =>
      (hC w hw).curry.mono fun _ => eventually_top.mp
  exact sumJet_dominated (hr.and hd) (fun i _ h => h.1 i)
    (fun w hw => ⟨_, hb.abs.mul_left (C w), fun i _ h => h.2 w (by exact_mod_cast hw) i⟩)

/-- For a local schedule family with finite menu: at any point above
the base parameter's monad, an individual profile (varying index)
either vanishes locally or can be compared to a standard index. -/
lemma cue_cases {p : P} {φ : P → Schedule} (hf : Cue k φ p)
    {q : ℋ P} (hq : Cv q p) (n : ℋ ℤ) (x : ℋ (X 3)) :
    Ev ((fun z : P × X 3 => φ z.1 n z.2) =ᶠ[𝓝 (q, x)] fun _ => 0) ∨
      ∃ y j, Cv x y ∧
        Ev ((fun z : P × X 3 => φ z.1 n z.2) =ᶠ[𝓝 (q, x)] fun z => φ z.1 j z.2) := by
  obtain ⟨B, hB, h⟩ := hf.tight
  by_cases e : Ev (x ∈ B)
  · obtain ⟨y, _, hc⟩ := exists_cv_mem hB.compact e
    obtain ⟨_, ⟨j, rfl⟩, he⟩ := Ev.exists_mem_const hf.finite (Ev.all (mem_range_self n))
    exact .inr ⟨y, j, hc, he.mono fun e => .of_forall fun z => congrFun (congrFun e z.1) z.2⟩
  left
  evt [Ev.not_iff.mpr e, hq.ev h.eventually_nhds] with hx h
  filter_upwards [continuousAt_fst.eventually h,
    continuousAt_snd.eventually (hB.compact.isClosed.isOpen_compl.mem_nhds hx)] with z h hz
  exact image_eq_zero_of_notMem_tsupport (fun he => hz (h n he))

lemma cue_regular {p : P} {φ : P → Schedule} {k : ℕ} (hf : Cue k φ p)
    {q : ℋ P} (hq : Cv q p) (n : ℋ ℤ) (x : ℋ (X 3)) :
    Ev (CAt k (fun z : P × X 3 => φ z.1 n z.2) (q, x)) := by
  rcases cue_cases hf hq n x with e | ⟨y, j, hy, hj⟩
  · exact e.mono fun he => contDiffAt_const.congr_of_eventuallyEq he
  evt [Cv.ev (hq.prodMk_nhds hy) (hf.reg j y).ev_nat, hj] with hr he
  exact hr.congr_of_eventuallyEq he

lemma cue_sym [Axes P ι] {p : P} {φ : P → Schedule} (hf : Cue k φ p)
    {q : ℋ P} (hq : Cv q p) (n : ℋ ℤ) (x : ℋ (X 3)) :
    ordinary.Sym k (fun z : P × X 3 => φ z.1 n z.2)
      (q, x) (Sum.elim (fun _ => 1) (fun _ => 1)) 1 := by
  rcases cue_cases hf hq n x with e | ⟨y, j, hy, hj⟩
  · exact Sym.zero.congr e
  exact ((CvJet.fixed (hf.reg j y) (hq.prodMk_nhds hy)).sym.congr hj).cost
    (by rintro (i | i) <;> exact Dom.refl)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio

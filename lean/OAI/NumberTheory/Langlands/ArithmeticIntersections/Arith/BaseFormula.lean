module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LocalSingularAPI
public import OAI.NumberTheory.Langlands.ScoreCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TwistShow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.TwistSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.SatMonoReduce
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Product formula from ceilings

Uncolored core of the static product formula in Paper 1.
If all sampled singular law calls vanish at their strikes,
their combined price bounds the cost of the generic arrow for slope filtrations.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set
open scoped Ac _root_.Topology
open Filter

namespace ArithmeticIntersections.Arith.BaseFormula

variable {R : Arith}

/-! ## Arithmetic rectangles -/

section

def net (s : ℝ) (X : R.C) := R.deg X - s * R.rk X

lemma exact_net {X Y Z : R.C} {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) (s : ℝ) :
    net s Y = net s X + net s Z := by
  rw [net, R.deg_exact h, R.rk_exact h, net, net]
  ring

def High (s : ℝ) (X : R.C) : Prop := ∀ {Y} {p : Mor X Y}, p.Epic → 0 ≤ net s Y

def Low (s : ℝ) (X : R.C) : Prop := ∀ S : Sb X, net s S.obj ≤ 0

lemma sides {X : R.C} {s : ℝ} (U : Sb X) (h : ∀ S : Sb X, net s S.obj ≤ net s U.obj) :
    High s U.obj ∧ Low s U.quot := by
  constructor
  · intro Y p hp
    let f := p.ker.incl ≫ₐ U.incl
    let i := f.range.incl_monic.iso (p.ker.incl_monic.seq U.incl_monic) f.range.range_incl
    have he : net s p.ker.obj ≤ net s U.obj := by
      rw [net, ← R.deg_iso i, ← R.rk_iso i]
      exact h f.range
    linarith [exact_net ⟨p.ker.incl_monic, p.exact_ker, hp⟩ s]
  · intro S
    let p := U.proj ≫ₐ S.proj
    linarith [h p.ker, exact_net U.short s, exact_net S.short s,
      exact_net ⟨p.ker.incl_monic, p.exact_ker, U.proj_epic.seq S.proj_epic⟩ s]

lemma cut [Coherent R] (A : R.Bundle) (s : ℝ) :
    ∃ U : Sb A.obj, A.fiber U = A.hn.ge s ∧ IsBundle U.quot ∧ High s U.obj ∧ Low s U.quot := by
  have hr : A.Rational (A.hn.ge s) := Bundle.d_ne_bot.mp (A.degree.opt_hn_ge s).ne_bot
  let U := A.sat (A.hn.ge s)
  refine ⟨U, hr.fiber_sat, hr.isSat.2, sides _ fun S => ?_⟩
  have form (V : Sb A.obj) :
      A.degree.net s (A.fiber V) = A.d (A.fiber V) - (↑(s * R.rk V.obj) : EReal) := by
    rw [← A.rank_fiber V]
    rfl
  have e : A.degree.net s (A.fiber S) ≤ A.degree.net s (A.fiber U) := by
    rw [hr.fiber_sat]
    exact (A.degree.net_le_profit ..).trans (A.degree.net_hn_ge s).ge
  rw [form, form, hr.fiber_sat, hr.d_eq] at e
  rw [net, net, ← EReal.coe_le_coe_iff, EReal.coe_sub, EReal.coe_sub]
  refine le_trans ?_ e
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add (A.deg_le_d_fiber S) le_rfl

end

/-! ## Calls and degree loss -/

section

variable {X Y Z : R.C} {A B : R.Bundle} (v : R.Place) (e : v.Eval)

/-- Window formula for local calls on integral arrows; works even off bundles. -/
def winPrice (f : Mor X Y) (t) := e.length.rk ((v.tailT (-t)).map f)

variable [LocalSingAPI R] [v.Central]

lemma window (f : Mor A.inB B.inB) (t) :
    v.singCall e (v.atL.map f) t = winPrice v e (R.obj.map f) t := by
  rw [v.singCall_win_eq e _ 0 (v.formalF.map f), zero_sub]
  · rfl
  · erw [tauIso_zero, IsoA.refl_hom, Mor.seq_aid]; rfl

lemma bound [IsBundle X] [IsBundle Y] (f : Mor X Y) (t d) (h : winPrice v e f t = 0) :
    winPrice v e f (-d) ≤ max (d+t) 0 * R.rk Y := by
  let A := Bundle.of X
  let B := Bundle.of Y
  let g : Mor A.inB B.inB := f
  have hm := v.singCall_seq e (v.atL.map g) (v.atL.map (aid B.inB)) t (-d-t)
  rw [← AF.map_seq, Mor.seq_aid, add_sub_cancel, window, window, window,
    show winPrice v e (R.obj.map g) t = 0 from h,
    zero_add, AF.map_aid] at hm
  refine hm.trans ?_
  rw [winPrice, AF.map_aid, Length.rk_aid, v.eval_tailT,
    show -(-d-t) = d+t by ring]
  exact le_rfl

lemma cok [IsBundle X] [IsBundle Y] {f : Mor X Y} {p : Mor Y Z}
    (ex : ExactA f p) (ep : p.Epic)
    (t : ℝ) (h : winPrice v e f t = 0) {d : ℝ} (hd : 0 ≤ d) :
    min (-t) d * R.rk Y ≤ e.length (v.tailT d Z) := by
  obtain ⟨ex',ep'⟩ : ExactA ((v.tailT d).map f) ((v.tailT d).map p) ∧
      ((v.tailT d).map p).Epic := v.reduce_rightExact _ _ ex ep
  have he := e.length.rk_add ex'
  rw [e.length.rk_epic ep', v.eval_tailT e Y, max_eq_left hd] at he
  have hb := bound v e f t d h
  rw [winPrice, neg_neg] at hb
  rw [show min (-t) d = d - max (d+t) 0 by
    rcases le_total (-t) d with ht|ht
    · rw [min_eq_left ht, max_eq_left (by linarith)]; ring
    · rw [min_eq_right ht, max_eq_right (by linarith), sub_zero]]
  linarith

end

public lemma prob_of_mp {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {v : R.Place} {e : Ω → v.Eval} (mp : MeasurePreserving e μ v.law) :
    IsProbabilityMeasure μ where
  measure_univ := by simpa using mp.measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet

lemma capped_limit {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {t : Ω → ℝ} (hi : Integrable t μ) :
    Tendsto (fun d => ∫ ω, min (-t ω) d ∂μ) atTop (𝓝 (-∫ ω, t ω ∂μ)) := by
  rw [← integral_neg]
  apply tendsto_integral_filter_of_dominated_convergence (fun ω => ‖t ω‖)
  · exact .of_forall fun d => (hi.neg.inf (integrable_const _)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with d hd
    apply Eventually.of_forall
    intro ω
    simp only [Real.norm_eq_abs, abs_le]
    exact ⟨le_min (neg_le_neg (le_abs_self _)) (by linarith [abs_nonneg (t ω)]),
      min_le_of_left_le (neg_le_abs _)⟩
  · exact hi.norm
  · exact .of_forall fun ω => tendsto_const_nhds.congr'
      ((eventually_ge_atTop (-t ω)).mono fun _ h => (min_eq_left h).symm)

lemma paid [LocalSingAPI R] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {v : R.Place} [v.Central] {e : Ω → v.Eval} (mp : MeasurePreserving e μ v.law)
    {t : Ω → ℝ} (hi : Integrable t μ)
    {X Y Z : R.C} [IsBundle X] [IsBundle Y] {f : Mor X Y} {p : Mor Y Z}
    (ex : ExactA f p) (ep : p.Epic)
    (h : ∀ᵐ ω ∂μ, winPrice v (e ω) f (t ω) = 0) {d} (hd : 0 ≤ d) :
    (v.weight * ∫ ω, min (-t ω) d ∂μ) * R.rk Y ≤ R.deg (v.reduce (-d) 0 Z) := by
  have := prob_of_mp mp
  rw [mul_assoc, ← le_div_iff₀' v.weight_pos, ← integral_mul_const]
  change _ ≤ v.len _
  rw [← v.integral_len (v.isLocal_reduce _ _ Z)]
  have hl := v.integrable_len (v.reduce (-d) 0 Z)
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable]
  · refine integral_mono_ae ((hi.neg.inf (integrable_const _)).mul_const _)
      ((mp.integrable_comp hl.aestronglyMeasurable).mpr hl) ?_
    exact h.mono fun ω hw => cok v (e ω) ex ep _ hw hd
  · rw [mp.map_eq]
    exact hl.aestronglyMeasurable

variable {ι : Type} [Fintype ι] {v : ι → R.Place}
  {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {e : ∀ i, Ω i → (v i).Eval}
  {t : ∀ i, Ω i → ℝ}

local notation "total" => (∑ i, Place.weight (v i) * ∫ ω, t i ω ∂μ i)

variable {X Y Z : R.C}

variable (v μ e t) in
def Vanish (f : Mor X Y) := ∀ i, ∀ᵐ ω ∂μ i, winPrice (v i) (e i ω) f (t i ω) = 0

omit [Fintype ι] in
lemma Vanish.compose {W : R.C} {f : Mor X Y} (h : Vanish v μ e t f)
    (g : Mor W X) (r : Mor Y Z) : Vanish v μ e t (g ≫ₐ f ≫ₐ r) := by
  intro i
  filter_upwards [h i] with ω hw
  unfold winPrice at *
  rw [AF.map_seq, AF.map_seq]
  exact le_antisymm ((Length.rk_seq_le_right ..).trans ((Length.rk_seq_le_left ..).trans hw.le))
    (Length.rk_nonneg ..)

omit [Fintype ι] in
lemma cancel [IsBundle Y] [IsBundle Z] {f : Mor X Y} {i : Mor Y Z}
    (hi : i.SatMono) (h : Vanish v μ e t (f ≫ₐ i)) :
    Vanish v μ e t f := by
  intro j
  filter_upwards [h j] with ω hw
  have hm : (((v j).tailT (-t j ω)).map i).Monic := hi.reduce_monic _ _ _
  rwa [winPrice, AF.map_seq, Length.rk_seq_monic _ _ hm] at hw

variable [LocalSingAPI R] [∀ i, (v i).Central]
  (cop : Pairwise fun i j => (v i).Coprime (v j))
  (mp : ∀ i, MeasurePreserving (e i) (μ i) (v i).law)
  (ti : ∀ i, Integrable (t i) (μ i))
include cop mp ti

lemma loss [IsBundle X] [IsBundle Y] {f : Mor X Y} {p : Mor Y Z}
    (h : Vanish v μ e t f) (ex : ExactA f p) (ep : p.Epic) [IsTorsion Z] :
    -total * R.rk Y ≤ R.deg Z := by
  have hprob (i : ι) := prob_of_mp (mp i)
  have lim := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_const_nhds (x := (v i).weight) |>.mul (capped_limit (ti i))
  simp only [mul_neg, Finset.sum_neg_distrib] at lim
  refine le_of_tendsto (lim.mul_const (R.rk Y)) ?_
  filter_upwards [eventually_ge_atTop 0] with d hd
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum fun i _ => paid (mp i) (ti i) ex ep (h i) hd).trans
    (Place.sum_deg_reduce_le cop _ (fun _ => -d) (fun _ => 0) Z)

/-- The two slope bounds and the degree loss force zero on a rectangle. -/
lemma rectangle [IsBundle X] [IsBundle Y] {f : Mor X Y} (h : Vanish v μ e t f)
    {a b} (hx : High a X) (hy : Low b Y) (hb : b < a - total) :
    f = 0 := by
  let B := Bundle.of Y
  obtain ⟨S, hS⟩ := Bundle.exists_isSat_iff.mpr (B.rational_fiber f.range)
  have hr : R.rk S.obj = R.rk f.range.obj := by
    rw [← B.rank_fiber, hS.1, B.rank_fiber]
  have le : f.range ≤ S := hS.le_iff.mpr le_rfl
  have hi : S.incl.SatMono := ⟨S.incl_monic, by rw [Sb.range_incl]; exact hS.2⟩
  let j := Sb.ofLE le
  have hv : Vanish v μ e t (f.factor ≫ₐ j) := by
    apply cancel hi
    rwa [Mor.seq_assoc, Sb.ofLE_incl, Mor.factor_incl]
  have hs : ShortExactA j j.range.proj :=
    ⟨Sb.ofLE_monic _, j.exact_range, Sb.proj_epic _⟩
  have : IsTorsion j.range.quot := R.rk_eq_zero.mp (by linarith [R.rk_exact hs])
  have hl := loss cop mp ti hv ((ExactA.epi_seq f.factor_epic).mpr j.exact_range) hs.epic
  have hz : IsZeroA f.range.obj := by
    apply R.rk_eq_zero_bundle.mp
    by_contra hn
    have h1 := hx f.factor_epic
    have h2 := hy S
    unfold net at h1 h2
    rw [hr] at hl h2
    linarith [R.deg_exact hs,
      mul_lt_mul_of_pos_right hb ((R.rk_nonneg _).lt_of_ne (Ne.symm hn))]
  rw [← f.factor_incl, hz.eq_to f.factor, Mor.zero_seq]

variable [Coherent R] {A B : R.Bundle}

lemma integral {f : Mor A.gen B.gen} (hf : A.Integral B f)
    (h : ∀ i, ∀ᵐ ω ∂μ i, (v i).singCall (e i ω) ((v i).showing A B f) (t i ω) = 0) :
    f.ScoreCost A.hn B.hn total := by
  obtain ⟨f,rfl⟩ := hf
  have hv : Vanish v μ e t f := by
    intro i
    filter_upwards [h i] with ω hw
    rw [Place.showing_map] at hw
    exact ((window (v i) (e i ω) (show Mor A.inB B.inB from f) _).symm.trans hw)
  intro a
  rw [B.hn.ge_eq]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨U,hU,-,hx,-⟩ := cut A a
  obtain ⟨V,hV,hq,-,hy⟩ := cut B b
  have hz := rectangle cop mp ti (hv.compose U.incl V.proj) hx hy hb
  have hle : f.push U ≤ V := by
    rw [← Mor.seq_assoc, ← Mor.range_le_ker_iff, Mor.range_seq, Sb.range_incl,
      Sb.ker_proj] at hz
    exact hz
  rw [← hU, ← hV, ← Bundle.fiber_push]
  exact B.monotone_fiber hle

omit [LocalSingAPI R] [Coherent R] [∀ i, (v i).Central] cop mp in
public lemma total_sub [∀ i, IsProbabilityMeasure (μ i)] (a : ι → ℝ) :
    (∑ i, (v i).weight * ∫ ω, (t i ω - a i) ∂μ i) =
      total - ∑ i, (v i).weight * a i := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sub (ti i) (integrable_const _)]
  simp [mul_sub]

/-- Product formula, ceiling version. -/
public theorem product {D : R.Twist} {f : Mor A.gen B.gen}
    (budget : A.Budget B f D)
    {a : ι → ℝ} (split : ∀ i, D.Split (v i) (a i))
    (h : ∀ i, ∀ᵐ ω ∂μ i, (v i).singCall (e i ω) ((v i).showing A B f) (t i ω) = 0) :
    f.ScoreCost A.hn B.hn ((D.deg - ∑ i, (v i).weight * a i) + total) := by
  have hprob (i : ι) := prob_of_mp (mp i)
  have h' (i : ι) : ∀ᵐ ω ∂μ i,
      (v i).singCall (e i ω) ((v i).showing A (B.twist D) f) (t i ω - a i) = 0 := by
    have eq : (v i).showing A (B.twist D) f =
        (v i).showing A B f ≫ₐ ((v i).showingTwist B (split i)).hom := by
      have g := (v i).showing_seq ((v i).visible_of_split budget (split i))
        ((v i).visible_of_split (B.to_twist D) (split i).neg)
      rwa [Mor.seq_aid] at g
    filter_upwards [h i] with ω hw
    rwa [eq, Place.singCall_iso _ _ _ _ ((v i).hasBound_showingTwist_hom B (split i))
      (by rw [neg_neg]; exact (v i).hasBound_showingTwist_inv B _),
      sub_neg_eq_add, sub_add_cancel]
  have hp := integral cop mp (t := fun i ω => t i ω - a i)
    (fun i => (ti i).sub (integrable_const _)) budget h'
  rw [total_sub ti, Bundle.hn_twist] at hp
  intro x
  specialize hp x
  rw [Score.ge_addConst] at hp
  rw [show x-(_+total) = x-(total - ∑ i, (v i).weight * a i)-D.deg by ring]
  exact hp

end ArithmeticIntersections.Arith.BaseFormula
end OAI.NumberTheory.Langlands

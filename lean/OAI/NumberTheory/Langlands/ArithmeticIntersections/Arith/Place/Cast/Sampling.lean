module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Grouping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Sampling grouped places

Evaluation space of a group is the disjoint union of the sector spaces;
the probability of choosing a summand is its relative weight.

Indeed each sector evaluation extends to an extreme state on the group by
using the sector projector. Extremality follows since states pure on one sector
form a face and identify with the state space of that sector.
Thus the disjoint union, with the induced probability measure, carries
a representing system of extreme states. Uniqueness of evaluations gives the result.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Cast

open _root_.MeasureTheory
open scoped Ac

variable {R : Arith} {ι : Type} {u v : R.Place}

section Transfer

variable {f : R.C → ℝ} (s : v.SectorOf u)
include s

open Classical in
def focus (u v : R.Place) (f : R.C → ℝ) : R.C → ℝ :=
  fun X => if u.IsLocal X then f (v.part X).obj else 0

theorem focus_self (hf : v.IsState f) {X} (hx : v.IsLocal X) :
    focus u v f X = f X := by
  rw [focus, ite_eq_left (s.under.isLocal hx), hf.iso (s.part_self hx)]

theorem focus_state (hf : v.IsState f) : u.IsState (focus u v f) where
  nonneg X := by unfold focus; split; exact hf.nonneg _; exact le_rfl
  off hx := ite_eq_right hx
  exact := by
    intro X Y Z i p hy h
    obtain ⟨_, _, e⟩ := s.part_short hy h
    unfold focus
    rw [ite_eq_left hy, ite_eq_left (hy.of_monic h.monic), ite_eq_left (hy.of_epic h.epic)]
    exact hf.exact (s.part_local hy) e
  tensor := by
    intro A X hx
    unfold focus
    rw [ite_eq_left hx, ite_eq_left (hx.tensor_left _), hf.iso (s.part_tensor hx _),
      hf.tensor A (s.part_local hx)]
  window a b := by
    rw [focus, ite_eq_left (u.isLocal_window ..), hf.iso (s.part_window ..), hf.window]

def Pure (u v : R.Place) (f : R.C → ℝ) : Prop :=
  ∀ ⦃X⦄, u.IsLocal X → f X = f (v.part X).obj

theorem focus_pure (hf : v.IsState f) : Pure u v (focus u v f) := by
  intro X hx
  rw [focus_self s hf (s.part_local hx), focus, ite_eq_left hx]

open Classical in
def observe (v : R.Place) (f : R.C → ℝ) (X : R.C) : ℝ :=
  if v.IsLocal X then f X else 0

theorem observe_state (hf : u.IsState f) (p : Pure u v f) :
    v.IsState (observe v f) where
  nonneg X := by unfold observe; split; exact hf.nonneg _; exact le_rfl
  off hx := ite_eq_right hx
  exact := by
    intro X Y Z i q hy h
    unfold observe
    rw [ite_eq_left hy, ite_eq_left (hy.of_monic h.monic), ite_eq_left (hy.of_epic h.epic)]
    exact hf.exact (s.under.isLocal hy) h
  tensor := by
    intro A X hx
    unfold observe
    rw [ite_eq_left hx, ite_eq_left (hx.tensor_left _), hf.tensor A (s.under.isLocal hx)]
  window a b := by
    rw [observe, ite_eq_left (v.isLocal_window ..), ← hf.iso (s.part_window ..),
      ← p (u.isLocal_window ..), hf.window]

omit s in
theorem pure_pair {g} {a b : ℝ}
    (hf : u.IsState f) (hg : u.IsState g) (ha : 0 < a) (hb : 0 < b)
    (p : Pure u v (a • f + b • g)) : Pure u v f ∧ Pure u v g := by
  suffices ∀ X, u.IsLocal X → f X = f (v.part X).obj ∧ g X = g (v.part X).obj from
    ⟨fun X h => (this X h).1, fun X h => (this X h).2⟩
  intro X hx
  let P := v.part X
  have h : a * f X + b * g X = a * f P.obj + b * g P.obj := p hx
  rw [hf.exact hx P.short, hg.exact hx P.short] at h ⊢
  have z : a * f P.quot + b * g P.quot = 0 := by linarith only [h]
  obtain ⟨x,y⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (hf.nonneg _))
    (mul_nonneg hb.le (hg.nonneg _))).mp z
  rw [(mul_eq_zero.mp x).resolve_left ha.ne', (mul_eq_zero.mp y).resolve_left hb.ne',
    add_zero, add_zero]
  exact ⟨rfl,rfl⟩

theorem focus_extreme (h : v.IsExtremeState f) :
    u.IsExtremeState (focus u v f) := by
  have hf : v.IsState f := h.1
  refine ⟨focus_state s hf, ?_⟩
  rintro g (hg : u.IsState g) k (hk : u.IsState k) ⟨a,b,ha,hb,e,t⟩
  obtain ⟨pg,pk⟩ := pure_pair hg hk ha hb (t.symm ▸ focus_pure s hf)
  have eq : observe v g = f := by
    apply h.2 (observe_state s hg pg) (observe_state s hk pk)
    refine ⟨a,b,ha,hb,e,?_⟩
    funext X
    simp only [Pi.add_apply, Pi.smul_apply, observe]
    split
    · next hx => rw [← focus_self s hf hx, ← t]; rfl
    · next hx => simp [hf.off hx]
  funext X
  rw [focus, ← eq]
  split
  · next hx => rw [observe, ite_eq_left (s.part_local hx)]; exact pg hx
  · next hx => exact hg.off hx

theorem focus_zero (hf : v.IsState f) {w : R.Place} (c : v.Coprime w)
    {X} (hx : u.IsLocal X) (hw : w.IsLocal X) :
    focus u v f X = 0 := by
  rw [focus, ite_eq_left hx]
  have z := c.isZero (s.part_local hx) (hw.of_monic (v.part X).incl_monic)
  let i := z.iso (v.window_isZero (le_refl 0))
  rw [hf.iso i, hf.window]
  simp [width]

end Transfer

attribute [local instance] grouping

variable [Fintype ι] {v : ι → R.Place} (g : u.Groups v)

abbrev Space (v : ι → R.Place) := (i : ι) × (v i).Eval

local instance sigmaBorelMS {ι : Type} {α : ι → Type} [∀ i, TopologicalSpace (α i)] :
    MeasurableSpace (Sigma α) := borel _

local instance {ι : Type} {α : ι → Type} [∀ i, TopologicalSpace (α i)] :
    BorelSpace (Sigma α) := ⟨rfl⟩

def weight (u v : R.Place) := ENNReal.ofReal (v.weight / u.weight)

def lawSigma (u : R.Place) (v : ι → R.Place) : Measure (Space v) :=
  ∑ i, weight u (v i) • (v i).law.map (Sigma.mk i)

theorem div_pos (u v : R.Place) : 0 < v.weight / u.weight :=
  _root_.div_pos v.weight_pos u.weight_pos

include g in
theorem probability : IsProbabilityMeasure (lawSigma u v) where
  measure_univ := by
    rw [lawSigma, Measure.finsetSum_apply]
    refine Eq.trans (b := ∑ i, weight u (v i)) (Finset.sum_congr rfl (fun i _ => by
      rw [Measure.smul_apply, Measure.map_apply
        (continuous_sigmaMk (σ := fun i => (v i).Eval) (i := i)).measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ, smul_eq_mul, mul_one])) ?_
    rw [show ∑ i, weight u (v i) = ENNReal.ofReal (∑ i, (v i).weight / u.weight)
        from (ENNReal.ofReal_sum_of_nonneg (fun i _ => (div_pos u _).le)).symm,
      ← Finset.sum_div, g.sum_weight, div_self u.weight_pos.ne', ENNReal.ofReal_one]

include g in
theorem regular : (lawSigma u v).Regular := by
  have := probability g
  have : (lawSigma u v).InnerRegular := by
    refine Finset.sum_induction _ Measure.InnerRegular ?_ ?_ ?_
    · intros; infer_instance
    · infer_instance
    · intro i _
      have : (Measure.map (Sigma.mk i : _ → Space v) (v i).law).InnerRegular :=
        Measure.InnerRegular.map_of_continuous continuous_sigmaMk
      infer_instance
  infer_instance

local instance positive : (lawSigma u v).IsOpenPosMeasure := by
  constructor
  rintro s hs ⟨⟨i,x⟩,hx⟩
  apply ne_of_gt
  rw [lawSigma, Measure.finsetSum_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
  rw [Measure.smul_apply, Measure.map_apply continuous_sigmaMk.measurable hs.measurableSet]
  rw [smul_eq_mul, pos_iff_ne_zero]
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr (div_pos ..)).ne'
    ((hs.preimage continuous_sigmaMk).measure_pos _ ⟨x,hx⟩).ne'

def stateFn (u : R.Place) (v : ι → R.Place) (x : Space v) : R.C → ℝ :=
  focus u (v x.1) x.2.len

omit [Fintype ι] in
theorem continuous (X) : Continuous (fun x => stateFn u v x X) := by
  apply continuous_sigma_iff.mpr
  intro i
  by_cases hx : u.IsLocal X
  · simpa only [stateFn, focus, hx, ite_true] using Eval.continuous_len (v i) ((v i).part X).obj
  · simp [stateFn, focus, hx, continuous_const]

include g

theorem bary (X) (hx : u.IsLocal X) :
    (∫ x, stateFn u v x X ∂lawSigma u v) = u.len X := by
  rw [lawSigma, integral_finsetSum_measure]
  · refine Eq.trans (b := ∑ i, R.deg ((v i).part X).obj / u.weight) ?_ ?_
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      have hi : Continuous (fun x => stateFn u v x X) := continuous X
      rw [integral_smul_measure, integral_map continuous_sigmaMk.measurable.aemeasurable
        hi.aestronglyMeasurable, weight, ENNReal.toReal_ofReal (div_pos ..).le]
      simp only [stateFn, focus, ite_eq_left hx]
      rw [integral_len _ ((g.sector i).part_local hx), smul_eq_mul, len]
      field_simp [(v i).weight_pos.ne']
    · rw [← Finset.sum_div, g.api.sum_deg hx, len]
  · intro i _
    apply Integrable.smul_measure
    · exact (continuous X).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact ENNReal.ofReal_ne_top

structure Realizes (u : R.Place) (v : ι → R.Place) (f : Space v → u.Eval) : Prop where
  groups : u.Groups v
  cts : Continuous f
  law : MeasurePreserving f (lawSigma u v) u.law
  len (x) : (f x).len = stateFn u v x

theorem realize [EvalSimplex] : ∃ f, Realizes u v f := by
  have := probability g
  have := regular g
  have h : ∀ x, u.IsExtremeState (stateFn u v x) :=
    fun x => focus_extreme (g.sector x.1) (EvalExtreme.isExtreme x.2)
  obtain ⟨f,c,m,l⟩ := EvalSimplex.unique u (lawSigma u v) _
    (continuous_pi (fun X => continuous X)) h (bary g)
  exact ⟨_,g,c,m,l⟩

omit g

namespace Realizes

variable {f : Space v → u.Eval} (h : Realizes u v f)
include h

theorem surj : Function.Surjective f := by
  intro e
  by_contra hn
  have ho := (isCompact_range h.cts).isClosed.isOpen_compl
  have := ho.measure_pos u.law ⟨e,hn⟩
  rw [← h.law.map_eq, Measure.map_apply h.cts.measurable ho.measurableSet] at this
  simp at this

variable (i : ι)

theorem over (d : (v i).Eval) : (f ⟨i,d⟩).Over d := by
  intro X hx
  rw [h.len]
  exact focus_self (h.groups.sector i) d.isState hx

theorem zero {x : Space v} (hx : x.1 ≠ i) {Y} (hy : (v i).IsLocal Y) : (f x).len Y = 0 := by
  rw [h.len]
  exact focus_zero (h.groups.sector x.1) x.2.isState (h.groups.coprime hx)
    ((h.groups.under i).isLocal hy) hy

omit h [Fintype ι] in
theorem picks_of_over {e : u.Eval} {d : (v i).Eval} (p : e.Over d) : e.Picks (v i) := by
  rw [Eval.Picks, p _ ((v i).isLocal_window 0 1), Eval.len_window]
  simp [width]

theorem picks (x : Space v) : (f x).Picks (v i) ↔ x.1 = i := by
  refine ⟨fun p => by_contra fun hx => p.ne' (h.zero i hx ((v i).isLocal_window ..)), ?_⟩
  rintro rfl
  exact picks_of_over _ (h.over _ x.2)

theorem unique (e : u.Eval) : ∃! i, e.Picks (v i) := by
  obtain ⟨x,rfl⟩ := h.surj e
  exact ⟨_, (h.picks _ x).mpr rfl, fun _ hi => ((h.picks _ x).mp hi).symm⟩

theorem lift {e : u.Eval} (p : e.Picks (v i)) : ∃ d, e = f ⟨i,d⟩ := by
  obtain ⟨x,rfl⟩ := h.surj e
  cases (h.picks i x).mp p
  exact ⟨_,rfl⟩

theorem part (d : (v i).Eval) : (f ⟨i,d⟩).part (v i) = d :=
  let hd := h.over i d
  let p : (f ⟨i,d⟩).Over ((f ⟨i,d⟩).part (v i)) := Classical.epsilon_spec ⟨_,hd⟩
  Eval.ext (fun _ hx => (p _ hx).symm.trans (hd _ hx))

theorem iff {e : u.Eval} {d : (v i).Eval} : e.Over d ↔ e = f ⟨i,d⟩ := by
  refine ⟨fun p => ?_, by rintro rfl; exact h.over i d⟩
  obtain ⟨a,rfl⟩ := h.lift i (picks_of_over i p)
  have : a = d := Eval.ext (fun _ hx => (h.over i a _ hx).symm.trans (p _ hx))
  rw [this]

theorem expand (d : (v i).Eval) : d.expand u = f ⟨i,d⟩ :=
  (h.iff i).mp (Classical.epsilon_spec (show ∃ e : u.Eval, e.Over d from ⟨_,h.over i d⟩))

theorem injective : Function.Injective (fun d : (v i).Eval => f ⟨i,d⟩) :=
  Function.LeftInverse.injective (g := fun e : u.Eval => e.part (v i)) (h.part i)

theorem ct : Continuous (fun d : (v i).Eval => f ⟨i,d⟩) :=
  h.cts.comp continuous_sigmaMk

theorem clopen : IsClopen {e : u.Eval | e.Picks (v i)} := by
  refine ⟨?_, ?_⟩
  · have e : {e : u.Eval | e.Picks (v i)} = Set.range (fun d => f ⟨i,d⟩) :=
      Set.ext fun x => ⟨fun p => (h.lift i p).imp fun _ e => e.symm,
        by rintro ⟨d,rfl⟩; exact (h.picks i _).mpr rfl⟩
    rw [e]
    exact (isCompact_range (h.ct i)).isClosed
  · exact isOpen_lt continuous_const (Eval.continuous_len ..)

theorem restriction :
    u.law.restrict {e : u.Eval | e.Picks (v i)} =
      weight u (v i) • (v i).law.map (fun d => f ⟨i,d⟩) := by
  ext S hs
  have hm := hs.inter (h.clopen i).2.measurableSet
  rw [Measure.restrict_apply hs, ← h.law.map_eq, Measure.map_apply h.cts.measurable hm,
    lawSigma, Measure.finsetSum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Measure.smul_apply, Measure.smul_apply, Measure.map_apply continuous_sigmaMk.measurable
      (h.cts.measurable hm), Measure.map_apply (h.ct i).measurable hs]
    congr 2
    ext d
    simp [h.picks]
  · intro j _ ne
    have e : Sigma.mk j ⁻¹' f ⁻¹' (S ∩ {e | e.Picks (v i)}) = ∅ := by ext; simp [h.picks, ne]
    rw [Measure.smul_apply, Measure.map_apply continuous_sigmaMk.measurable (h.cts.measurable hm),
      e, measure_empty, smul_zero]

theorem sector : SectorEvalLaw u (v i) where
  clopen := h.clopen i
  prob := by
    rw [Measure.real, ← Measure.restrict_apply_univ, h.restriction i, Measure.smul_apply,
      Measure.map_apply (h.ct i).measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.toReal_ofReal (div_pos ..).le
  over_iff := by intros; rw [h.iff, h.expand]
  over_iff_part := by
    intro e d
    rw [h.iff]
    constructor
    · rintro rfl
      exact ⟨(h.picks i _).mpr rfl, (h.part i d).symm⟩
    · rintro ⟨p,rfl⟩
      obtain ⟨a,rfl⟩ := h.lift i p
      rw [h.part]
  expand_injective := by simp only [h.expand]; exact h.injective i
  picks_expand d := by rw [h.expand]; exact (h.picks i _).mpr rfl
  len_expand d _ hx := by
    rw [h.expand, h.len]
    simp only [stateFn, focus, ite_eq_left hx]
  len_eq_zero := by
    intro e np X hx
    obtain ⟨x,rfl⟩ := h.surj e
    exact h.zero i (np ∘ (h.picks i x).mpr) hx
  continuous_expand := by simp only [h.expand]; exact h.ct i
  continuousOn_part := by
    apply ((h.ct i).isClosedEmbedding (h.injective i)).isEmbedding.continuousOn_iff.mpr
    refine continuousOn_id.congr ?_
    intro x hx
    obtain ⟨d,rfl⟩ := h.lift i hx
    rw [Function.comp_apply, h.part, id_eq]
  restrict_law := by simp only [h.expand]; exact h.restriction i

end Realizes

public theorem groupingEval [EvalSimplex] (R) : GroupingEval R where
  evalSector s := by
    obtain ⟨ι,v,g,i,rfl⟩ := s
    have := g.finite
    let := Fintype.ofFinite ι
    obtain ⟨_,h⟩ := realize g
    exact h.sector i
  unique_pick {ι} _ _ g e := by
    have := g.finite
    let := Fintype.ofFinite ι
    obtain ⟨_,h⟩ := realize g
    exact h.unique e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Cast

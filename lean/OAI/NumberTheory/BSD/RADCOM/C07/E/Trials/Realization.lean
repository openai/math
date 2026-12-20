module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Decode
import Mathlib.MeasureTheory.Measure.Prokhorov
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Realization of trial-cell expression masses

Expression events are clopen in the compact bit space. For any finite set
of requested expressions, we realize masses simultaneously by successive
splitting. More precisely, on a region `A∖B`, `B ⊆ A` both expression events,
and writing `m` for expression mass, we realize requested masses
`m(A∩X) - m(B∩X)`. Splitting on request `X` inserts the event
`B ∪ (A∩X)` between `B` and `A`, so addition telescopes for the remaining requests.

Then we use weak compactness to realize all expressions at once.
-/

open MeasureTheory Set Filter
namespace OAI.NumberTheory.BSD.RADCOM.Trials

public lemma event_top : event .top = univ := rfl
public lemma event_bot : event .bot = ∅ := rfl
public lemma event_inf (e f) : event (.inf e f) = event e ∩ event f := rfl
public lemma event_sup (e f) : event (.sup e f) = event e ∪ event f := rfl

public lemma measurableSet_event (e) : MeasurableSet (event e) := by
  induction e with
  | top => exact .univ
  | bot => exact .empty
  | var i => exact measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  | sup _ _ h k => exact h.union k
  | inf _ _ h k => exact h.inter k

lemma clopen_event (e) : IsClopen (event e) := by
  induction e with
  | top => exact isClopen_univ
  | bot => exact isClopen_empty
  | var i => exact (isClopen_discrete {true}).preimage (continuous_apply i)
  | sup _ _ h k => exact h.union k
  | inf _ _ h k => exact h.inter k

namespace Cell

open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} [C.Length] {c : Cell C}

noncomputable def tally (c : Cell C) (e : Expr) := c.mass (c.kern e)

namespace Good
variable (h : c.Good)
include h

public lemma kern_anti {e f} (k : event e ⊆ event f) :
    c.kern f ≤ c.kern e := by
  classical
  refine h.imp (fun p => ?_)
  let ω i := decide (p i)
  have : (fun i => ω i = true) = p := by simp [ω]
  rw [← this]
  exact @k ω

public lemma kern_le (e) : c.kern e ≤ c.host.full :=
  h.kern_anti (e := .bot) (empty_subset _)

lemma tally_mono {e f} (k : event e ⊆ event f) :
    c.tally e ≤ c.tally f := by
  unfold tally mass
  refine div_le_div_of_nonneg_right (sub_le_sub_left ?_ _) h.ρ_pos.le
  exact len_mono (h.kern_anti k)

lemma tally_eq {e f} (k : event e = event f) : c.tally e = c.tally f :=
  le_antisymm (h.tally_mono k.subset) (h.tally_mono k.symm.subset)

omit h in
lemma tally_mod (e f) : c.tally (.sup e f) + c.tally (.inf e f) = c.tally e + c.tally f := by
  unfold tally mass
  change (_ - len (c.kern e ⊓ c.kern f)) / _ + (_ - len (c.kern e ⊔ c.kern f)) / _ = _
  rw [← add_div, ← add_div, sub_add_sub_comm, len_val, ← sub_add_sub_comm]

section Split

local instance : MeasurableSpace Ω := borel Ω
local instance : BorelSpace Ω := ⟨rfl⟩

lemma split_mass (s : Finset Expr) {a b : Expr} (k : event b ⊆ event a) :
    ∃ μ : Measure Ω, IsFiniteMeasure μ ∧
      (∀ᵐ ω ∂μ, ω ∈ event a \ event b) ∧
      μ.real univ = c.tally a - c.tally b ∧
      ∀ e ∈ s, μ.real (event e) = c.tally (.inf a e) - c.tally (.inf b e) := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    rcases (h.tally_mono k).eq_or_lt with he|he
    · exact ⟨0, inferInstance, by simp, by simp [he], by simp⟩
    obtain ⟨ω, hω⟩ : (event a \ event b).Nonempty :=
      sdiff_nonempty.mpr (fun he' => he.not_ge (h.tally_mono he'))
    let d : NNReal := ⟨_, sub_nonneg.mpr he.le⟩
    refine ⟨d • Measure.dirac ω, inferInstance, Measure.ae_smul_measure ?_ d, ?_, by simp⟩
    · exact (ae_dirac_iff ((clopen_event a).1.measurableSet.diff
        (clopen_event b).1.measurableSet)).mpr hω
    · simp [Measure.real, d]; rfl
  | @insert e s _ ih =>
    let v := PosExpr.sup b (.inf a e)
    have kb : event b ⊆ event v := fun _ => Or.inl
    obtain ⟨μ, _, p, m, f⟩ := ih kb
    obtain ⟨ν, _, q, n, g⟩ := ih (show event v ⊆ event a from union_subset k inter_subset_left)
    replace p : ∀ᵐ ω ∂μ, ω ∈ event e ∧ ω ∈ event a \ event b :=
      p.mono (by rintro _ ⟨h|⟨h,x⟩, y⟩; exact (y h).elim; exact ⟨x,h,y⟩)
    replace q : ∀ᵐ ω ∂ν, ω ∉ event e ∧ ω ∈ event a \ event b :=
      q.mono (by rintro _ ⟨x,y⟩; exact ⟨fun z => y (.inr ⟨x,z⟩), x, fun w => y (kb w)⟩)
    refine ⟨μ + ν, inferInstance, ae_add_measure_iff.mpr ⟨p.mono fun _ => And.right,
      q.mono fun _ => And.right⟩, ?_, ?_⟩
    · rw [measureReal_add_apply, m, n]; ring
    · intro x hx
      rw [measureReal_add_apply]
      rcases Finset.mem_insert.mp hx with he|hx
      · subst x
        rw [measureReal_congr (s := event e) (t := univ) (μ := μ)
          (p.mono fun _ hx => propext (iff_of_true hx.1 trivial)),
          measureReal_congr (s := event e) (t := ∅) (μ := ν)
          (q.mono fun _ hx => propext (iff_of_false hx.1 id)), measureReal_empty, m]
        have t := tally_mod (c := c) b (.inf a e)
        rw [h.tally_eq (e := .inf b (.inf a e)) (f := .inf b e) (by
          rw [event_inf, event_inf, event_inf, ← inter_assoc, inter_eq_self_of_subset_left k])] at t
        dsimp only [v]
        linarith only [t]
      · rw [f _ hx, g _ hx]
        ring

omit h in
lemma continuous_real (e) :
    Continuous (fun μ : FiniteMeasure Ω => (μ : Measure Ω).real (event e)) := by
  have f := FiniteMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact
      ⟨(event e).indicator (fun _ => 1), (clopen_event e).continuous_indicator continuous_const⟩)
  refine f.congr (fun μ => ?_)
  exact integral_indicator_one ((clopen_event e).1.measurableSet)

lemma split_compact :
    ∃ μ : Measure Ω, IsFiniteMeasure μ ∧ ∀ e, μ.real (event e) = c.tally e := by
  have z : c.tally .bot = 0 := by
    change (c.host.rk - len c.host.full) / _ = 0
    simp
  let cap : NNReal := ⟨c.tally .top, z ▸ h.tally_mono (e := .bot) (empty_subset _)⟩
  obtain ⟨μ, _, hμ⟩ := (isCompact_setOfPred_finiteMeasure_eq_of_compactSpace Ω cap).inter_iInter_nonempty
    (fun e => {μ | (μ : Measure Ω).real (event e) = c.tally e})
    (fun e => isClosed_eq (continuous_real e) continuous_const) (by
      intro s
      obtain ⟨ν, fin, _, n, g⟩ := h.split_mass s (a := .top) (b := .bot) (empty_subset _)
      rw [z, sub_zero] at n
      refine ⟨⟨ν, fin⟩, NNReal.eq n, mem_iInter₂.mpr (fun e he => ?_)⟩
      change ν.real _ = _
      rw [g e he, h.tally_eq (f := e) (by simp [event_inf, event_top]),
        h.tally_eq (e := .inf .bot e) (f := .bot) (by simp [event_inf, event_bot]), z, sub_zero])
  exact ⟨μ, inferInstance, mem_iInter.mp hμ⟩

end Split

public lemma exists_realization :
    ∃ μ : Measure Ω, IsFiniteMeasure μ ∧ ∀ e, μ.real (event e) = c.mass (c.kern e) := by
  obtain ⟨μ, _, hμ⟩ := h.split_compact
  have m : Measurable[borel Ω] (id : Ω → Ω) := by
    let : MeasurableSpace Ω := borel Ω
    let : BorelSpace Ω := ⟨rfl⟩
    exact Measurable.of_eval (fun i => (continuous_apply i).measurable)
  refine ⟨@Measure.map _ _ (borel Ω) _ id μ, inferInstance, fun e => ?_⟩
  rw [Measure.real, Measure.map_apply m (measurableSet_event e)]
  exact hμ e

end Good

@[expose] public section
open scoped symmDiff

structure Realization (c : Cell C) (μ : Measure Ω) : Prop extends c.Good where
  finite : IsFiniteMeasure μ
  realize (e) : μ.real (event e) = c.mass (c.kern e)

namespace Realization

variable {μ : Measure Ω} (h : c.Realization μ)
include h

lemma dist_kern (e f) :
    dist (c.kern e) (c.kern f) = c.ρ * μ.real (event e ∆ event f) := by
  have := h.finite
  rw [symmDiff_eq_sup_sdiff_inf]
  change _ = _ * μ.real (event (.sup e f) \ event (.inf e f))
  have hs : event (.inf e f) ⊆ event (.sup e f) := fun _ k => Or.inl k.1
  rw [measureReal_sdiff hs (measurableSet_event _), h.realize,
    h.realize, Cut.dist_eq, d1_eq, gap_eq, gap_eq, inf_comm (c.kern f)]
  change _ = _ * (c.mass (c.kern e ⊓ c.kern f) - c.mass (c.kern e ⊔ c.kern f))
  rw [mass, mass, ← sub_div, mul_div_cancel₀ _ h.ρ_pos.ne']
  linarith only [len_val (c.kern e) (c.kern f)]

lemma ae_eq (e f) (k : c.kern e = c.kern f) : event e =ᵐ[μ] event f := by
  have := h.finite
  rw [← measure_symmDiff_eq_zero_iff, ← measureReal_eq_zero_iff,
    ← mul_eq_zero_iff_left h.ρ_pos.ne', ← h.dist_kern, k, dist_self]

lemma ae_le {e f} (k : c.kern f ≤ c.kern e) : event e ≤ᵐ[μ] event f :=
  (h.ae_eq e (.inf e f) (sup_eq_left.mpr k).symm).mono fun _ hx hy =>
    (hx.mp hy).2

lemma total : μ.real univ = c.box.mass := by
  rw [← event_top, h.realize]
  change (c.host.rk - len (⊥ : C.Cut)) / _ = _
  simp only [Cut.len_bot, sub_zero, h.rank, mul_div_cancel_left₀ _ h.ρ_pos.ne']

lemma clock_measure {A} (k : A ≤ c.box) : μ.real (event (clock A)) = A.mass :=
  (h.realize _).trans (h.clock_mass k)

lemma clock_mono {A B} (k : A ≤ B) (l : B ≤ c.box) :
    event (clock A) ≤ᵐ[μ] event (clock B) :=
  h.ae_le (h.clock_le k l)

lemma clock_excludes {A B} (ka : A ≤ c.box) (kb : B ≤ c.box) (d : A.Disj B.band) :
    event (clock A) ≤ᵐ[μ] (event (clock B))ᶜ :=
  (h.ae_eq (.inf (clock A) (clock B)) .bot (h.clock_disj ka kb d)).mono
    (fun _ hx ha hb => hx.mp ⟨ha, hb⟩)

end Realization
end

end Cell
end OAI.NumberTheory.BSD.RADCOM.Trials

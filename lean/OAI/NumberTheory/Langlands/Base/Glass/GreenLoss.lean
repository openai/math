module

import OAI.NumberTheory.Langlands.Profile.ThinMass
public import OAI.NumberTheory.Langlands.Base.Glass.GreenTools
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalOn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.BraidSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Mechanic
import OAI.NumberTheory.Langlands.TimeGroup.ArchLemmas
import OAI.NumberTheory.Langlands.FinPlace.PrimeLemmas
import OAI.NumberTheory.Langlands.Profile.StrictCover
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas

public section

namespace OAI.NumberTheory.Langlands.Base.Glass

open _root_.MeasureTheory ArithmeticIntersections Arith Tape.Label TimeGroup Set Filter _root_.Topology Profile
open scoped ENNReal Ac

variable {B : Base} {F : GField} [IsCompactLie F.G] {L} {t : Tape B.P L}
  {l : t.Label F.G} (h : Glass l) {i : Option Nat.Primes} (e : (B.compact i).Eval)
  {H A C : Profile F.G} {w : ℝ}
include h

lemma cone (ok : l.BraidOK w H A C) : InCone (B.artin F).intensity (A.interaction C) :=
  ⟨A.interaction_nonneg C, h.braid.interaction ok⟩

lemma finite_depth (ok : l.BraidOK w H A C) :
    (B.artin F).contactDepth e (A.interaction C) < ∞ := by
  rw [h.moment.depth F i e (h.cone ok)]
  exact (h.moment.integrable F i e (h.cone ok).integrable).lintegral_lt_top

variable [TotalOnKit B.R]

lemma upper_loss (ok : l.BraidOK w H A C) :
    e.loss (l.BraidCost w H A C) ≤ ENNReal.ofReal t.mult * (B.artin F).contactDepth e (A.interaction C) := by
  have := h.braid.torsion ok
  have := h.contact.torsion (A.interaction C)
  refine iSup_le fun s => ?_
  have c := (continuous_const.ennreal_mul
    (h.contact.continuous_depth (B.compact i) (A.interaction C))
    (fun _ => .inl (ENNReal.ofReal_pos.mpr h.mech.tape.mult_pos).ne')
    (fun _ => .inr ENNReal.ofReal_ne_top))
  refine max_eq_right_iff.mp (congrFun
    (Measure.eq_of_ae_eq (μ := (B.compact i).law) ?_
      ((ENNReal.continuous_ofReal.comp (Place.Eval.continuous_trace _ (l.BraidCost w H A C) s)).max c)
      c) e)
  filter_upwards [TotalOnKit.loss_eq_of_totalOn_eq _ h.mech.tape.mult_pos.le
    fun u => h.braid.size (TotalOnKit.isBoundedSize_totalOn _ u) ok] with p eq
  exact max_eq_right ((p.trace_le_loss _ _).trans_eq eq)


omit [TotalOnKit B.R] in
lemma of_sep (ok : l.BraidOK w H A C) {b : ℝ≥0∞}
    (cap : ∀ {X Y}, l.BraidOK w H X Y → X ≤ A → Y ≤ C →
      Disjoint (tsupport X) (tsupport Y) → e.loss (l.BraidCost w H X Y) ≤ b) :
    ENNReal.ofReal t.mult * (B.artin F).contactDepth e (A.interaction C) ≤ b := by
  have ck {X Y} (o : l.BraidOK w H X Y) :
      InCone (B.kernelMeasure F i e) (X.interaction Y) :=
    ⟨(h.cone o).nonneg, h.moment.integrable F i e (h.cone o).integrable⟩
  have eq {X Y} (o : l.BraidOK w H X Y) :
      ENNReal.ofReal t.mult * (B.artin F).contactDepth e (X.interaction Y) =
      ENNReal.ofReal (t.mult * ∫ z, X.interaction Y z ∂B.kernelMeasure F i e) := by
    rw [h.moment.depth F i e (h.cone o), ENNReal.ofReal_mul h.mech.tape.mult_pos.le,
      ofReal_integral_eq_lintegral_ofReal (ck o).integrable (.of_forall (ck o).nonneg)]
  rw [eq ok]
  refine ok.closed h.mech.charts _ ck
    (S := {x | ENNReal.ofReal x ≤ b})
    (isClosed_le ENNReal.continuous_ofReal continuous_const) ?_
  intro X Y o hx hy s _ _
  rw [mem_ofPred, ← eq o, ← h.braid.loss e (h.moment.finite F i) o s]
  exact cap o hx hy s

lemma loss (ok : l.BraidOK w H A C) :
    e.loss (l.BraidCost w H A C) = ENNReal.ofReal t.mult * (B.artin F).contactDepth e (A.interaction C) := by
  refine le_antisymm (h.upper_loss e ok) (h.of_sep e ok ?_)
  intro X Y o hx hy _
  obtain ⟨_,p⟩ := h.mech.onto ok o hx hy
  exact iSup_mono fun s => ENNReal.ofReal_le_ofReal (e.trace_le_of_epic p _)

lemma exhausts (ok : l.BraidOK w H A C) :
    let M := l.BraidCost w H A C
    (∑' i, ∫⁻ e, e.loss M ∂(B.compact i).law) = ENNReal.ofReal (B.R.deg M) := by
  intro M
  have : IsTorsion M := h.braid.torsion ok
  have cp := h.moment.coprime
  have z : residual B.compact M = 0 := by
    change residual _ (l.slots.braid w H A C).range.quot = _
    rw [h.braid.size (isBoundedSize_residual cp) ok, h.moment.exhausts F (h.cone ok), mul_zero]
  rw [Arith.residual, sub_eq_zero] at z
  rw [z, ENNReal.ofReal_tsum_of_nonneg (fun _ => (Place.isBoundedSize_total _).nonneg M)
    (summable_total cp M)]
  refine tsum_congr fun i => ?_
  simpa only [Measure.restrict_univ, h.moment.weight, ENNReal.ofReal_one, one_mul, Place.totalOn_univ]
    using (B.compact i).lintegral_loss Set.univ M

lemma upper [SlopeKit B.R] (ok : l.BraidOK w H A C)
    (sep : i = none → Disjoint (tsupport A) (tsupport C)) :
    Integrable (roof (A.upper C)) (B.kernelMeasure F i e) ∧
    e.Done (l.BraidCost w H A C) (∫ z, roof (A.upper C) z ∂B.kernelMeasure F i e) := by
  have r := A.isRoof_upper C
  have int : Integrable (roof (A.upper C)) (B.kernelMeasure F i e) := by
    cases i with
    | none => exact (h.upper_sep e ok (sep rfl)).1
    | some p =>
      change Integrable r.profile (B.sector p e F).primeLambda
      obtain ⟨f,k⟩ := fillsRoofs_continuous r
      refine ((k.good 0).integrable_of_hasCompactSupport (f 0).hasCompactSupport).mono'
        r.profile.measurable.aestronglyMeasurable (.of_forall fun z => ?_)
      rw [norm_apply]
      exact k.le 0 z
  refine ⟨int, (h.upper_loss e ok).trans (h.of_sep e ok ?_)⟩
  intro X Y o hx hy s
  obtain ⟨_,p⟩ := h.mech.onto ok o hx hy
  obtain ⟨ix,k⟩ := h.upper_sep e o s
  refine k.trans (ENNReal.ofReal_le_ofReal ((e.trace_le_of_epic p _).trans
    (e.trace_mono _ (integral_mono ix int ?_))))
  refine ((X.isRoof_upper Y).profile_le r.profile).mpr ?_
  intro z hz
  obtain ⟨x,m,y,n,rfl⟩ := (X.mem_upper Y).mp hz
  exact r.le_roof ((A.mem_upper C).mpr ⟨x, shadow_mono hx m, y, shadow_mono hy n,rfl⟩)

omit h [TotalOnKit B.R] [IsCompactLie F.G] in
lemma sigmaFinite : SigmaFinite (B.kernelMeasure F i e) := by
  cases i with
  | none => exact (finiteOffOne_archLambda _).sigmaFinite
  | some p =>
    change SigmaFinite (B.sector p e F).primeLambda
    infer_instance

omit h [TotalOnKit B.R] [IsCompactLie F.G] in
lemma swap (A C : Profile F.G) :
    (∫⁻ z, ENNReal.ofReal (A.interaction C z) ∂B.kernelMeasure F i e) =
      ∫⁻ a, ENNReal.ofReal (A a * scale a) *
        (∫⁻ z, ENNReal.ofReal (C (a*z)) ∂B.kernelMeasure F i e) ∂kappa F.G := by
  have : SigmaFinite (B.kernelMeasure F i e) := sigmaFinite e
  exact A.interaction_swap C

end OAI.NumberTheory.Langlands.Base.Glass

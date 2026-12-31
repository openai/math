module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.KerPrice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FocusSlopeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalFixedAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeAPI
public import OAI.NumberTheory.Langlands.Prices
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.SlotKernel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.SpendLimit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Trip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SlotMeet
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.MeanOps
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Charging a parade using a flash
-/

@[expose] public section

noncomputable section

/-!
## SlotCharge: Slot kernel cost and slot-focus concentration
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ArithmeticIntersections FundamentalCurve
open scoped Ac
open Filter Topology
variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
  {l : t.Label G} {m : PrimeMotion P G}

open Arith

variable [SetupPricesAPI] (hl : l.RunSetup m)
  {f : Profile G} {w : ℝ}
include hl

lemma slot_charge [R.Coherent] (hf : l.SlotOK w f) (hw : 0 ≤ w) (y : ℝ) :
    (t.T w).kerCost (l.eval w f) (-y) =
      (t.T w).degree.capacity (l.kernel w f) y := by
  let := hl.ambient
  have rat := hf.kernel_rat hl.label hl.tape hw
  have e : ExactA ((t.T w).sat (l.kernel w f)).incl (l.eval w f) := by
    rw [← hl.prices.slots.valid.eval_ker hf hw]
    exact Mor.exact_ker _
  rw [Bundle.kerCost_eq_of_exact _ rat.subbundle _ _ (Sb.incl_monic _) e,
    Bundle.dPlus_eq_profit, rat.capacity_eq, Degree.capacity_top]

lemma slot_dAbs (hf : l.SlotOK w f) (hw : f.mass < w) (y : ℝ) :
    (l.slots.slot w f).dAbs y = (l.source.residue w f).dAbs y := by
  let := hl.ambient
  have h : 0 ≤ w := f.mass_nonneg.trans hw.le
  rw [KernelSource.residue_eq (k := l.source) (hf.kernel_rat hl.label hl.tape h)]
  apply Bundle.dAbs_iso
  apply (hl.prices.slots.valid.eval_epic hf hw).iso ((t.T w).sat (l.kernel w f)).proj_epic
  rw [Sb.ker_proj, hl.prices.slots.valid.eval_ker hf h]

variable [FocusSlopeAPI] [HaveTapeSource]

lemma slot_charge_zero (hf : l.SlotOK w f) (hw : 0 ≤ w)
    (hc : LowerSemicontinuous f) :
    (t.T w).kerCost (l.eval w f) (-f.moment) = 0 := by
  let := hl.ambient
  rw [slot_charge hl hf hw]
  exact (FocusSlopeAPI.focusSlope hl.toPhase.source_good).slope hc hw

lemma slot_concentration {ι : Type} {𝓕 : Filter ι} {F : ι → Profile G}
    (hw : 0 < w)
    (ha : l.source.Aims 𝓕 (fun _ => w) 1 F)
    (hf : ∀ᶠ i in 𝓕, l.SlotOK w (F i)) :
    Tendsto (fun i => (l.slots.slot w (F i)).dAbs w / (F i).mass) 𝓕 (𝓝 0) := by
  let := hl.ambient
  have h := hl.toPhase.source_good.concentration ha hw tendsto_const_nhds
  refine h.congr' ?_
  filter_upwards [hf, ha.mass_lt tendsto_const_nhds hw] with i hi hm
  rw [slot_dAbs hl hi hm, TimeGroup.scale_one, mul_one]

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## Flash: A flash of short slots
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ArithmeticIntersections FundamentalCurve
open scoped Ac
open Filter Topology
variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
  {l : t.Label G} {m : PrimeMotion P G}

variable {ι : Type} {𝓕 : Filter ι} {F : ι → Profile G}

/-- Focusing by profile smallness and Euler-energy smallness. -/
structure Flash (l : t.Label G) (𝓕 : Filter ι) (F : ι → Profile G) : Prop where
  ok : ∀ᶠ i in 𝓕, l.SlotOK 0 (F i)
  lsc : ∀ᶠ i in 𝓕, LowerSemicontinuous (F i)
  pos : ∀ᶠ i in 𝓕, 0 < (F i).mass
  support {U : Set (TimeGroup G)} : U ∈ 𝓝 1 →
    ∀ᶠ i in 𝓕, Function.support (F i) ⊆ U
  le {c : ℝ} : 0 < c → ∀ᶠ i in 𝓕, ∀ z, F i z ≤ c
  mass : Tendsto (fun i => (F i).mass) 𝓕 (𝓝 0)
  cost : Tendsto (fun i => l.slotCost (F i) / (F i).mass) 𝓕 (𝓝 0)

lemma Flash.aims [SetupPricesAPI] (h : Flash l 𝓕 F) (hl : l.RunSetup m)
    {w : ℝ} (hw : 0 < w) : l.source.Aims 𝓕 (fun _ => w) 1 F := by
  intro U hu c hc
  filter_upwards [h.pos, h.lsc, h.support hu, h.le hc, h.ok, h.mass.eventually (gt_mem_nhds hw),
    h.cost.eventually (gt_mem_nhds hc)] with i hp hc' hs he ho hm hk
  refine ⟨hp,hc',hs,he,?_⟩
  have hi := (div_lt_iff₀ hp).mp hk
  rw [KernelSource.height_of_nonneg _ hw.le, show l.source.mult = 1 from hl.mult,
    ENNReal.ofReal_one, div_one]
  change (-(t.T w).d (l.kernel w (F i))).toENNReal ≤ _
  rw [hl.prices.kernel ho.eligible hm]
  apply ENNReal.ofReal_le_ofReal
  rw [EReal.toReal_coe]
  linarith only [hi, mul_nonneg hp.le (F i).moment_nonneg]

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## FlashStep: Flash transfer to a pennant
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ArithmeticIntersections FundamentalCurve
open scoped Ac
open Filter Topology
variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
  {l : t.Label G} {m : PrimeMotion P G}

variable {ι : Type} {𝓕 : Filter ι} {F : ι → Profile G}

lemma regularLSC {f} (hf : l.SlotOK 0 f) (hc : LowerSemicontinuous f) :
    l.RegularLSC f := ⟨hf.regular, hc⟩

lemma Flash.step (h : Flash l 𝓕 F) {X : Pennant P L G} (hx : X.Facts l) :
    Flash X.label 𝓕 F where
  ok := hx.slotOK.symm ▸ h.ok
  lsc := h.lsc
  pos := h.pos
  support := h.support
  le := h.le
  mass := h.mass
  cost := h.cost.congr' <| by
    filter_upwards [h.ok,h.lsc] with i hi hc
    rw [hx.cost (regularLSC hi hc)]

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## TripThin: Passing from a flash of profiles to abstract thin evals
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ArithmeticIntersections FundamentalCurve
open scoped Ac
open Filter Topology
variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
  {l : t.Label G} {m : PrimeMotion P G}

open ED
variable [Division] {d : Type} [Fintype d]
  {s : Scalar R} {w : ℝ} {D : Parade P L G d}

open scoped InnerProductSpace
variable [R.NeutralTensor] {close : Bool} {v : (d → ℂ) →ₗ[ℂ] m.height s close}

lemma trip_gram [ParadeAPI] (h : Trip l m s D w) (hr : D.Realizes l m s v)
    {f} (hf : l.SlotOK 0 f) (hp : 0 < f.mass) (x) :
    (gram (D.slot w f) x x).re = ‖(v x).val‖ ^ 2 * (f.moment / f.mass) := by
  have e : gram (D.slot w f) x x =
      ((‖v x‖ ^ 2 * (f.moment / f.mass) : ℝ) : ℂ) := by
    rw [h.facts.slot_gram_score hr.shift_eq _ hf hp, inner_self_eq_norm_sq_to_K, mul_div_assoc]
    push_cast; rfl
  rw [e]
  rfl

variable {ι : Type} {𝓕 : Filter ι} {F : ι → Profile G}

lemma trip_mean (hr : D.Realizes l m s v) (w : ℝ)
    (hf : Flash l 𝓕 F) (x) :
    Tendsto (fun i => s.vec (D.slot w (F i)) x) 𝓕 (𝓝 (v x).val) := by
  let μ i : m.height s close := (F i).mean (m.heightRep s close) (v x)
  have h : Tendsto (fun i => ((F i).mass : ℂ)⁻¹ • μ i) 𝓕 (𝓝 (v x)) := by
    simp_rw [← Complex.ofReal_inv, Complex.coe_smul]
    exact Profile.tendsto_mean (m.heightRep s close) F hf.pos (fun _ => hf.support) (v x)
  refine (continuous_subtype_val.continuousAt.tendsto.comp h).congr' ?_
  filter_upwards [hf.ok,hf.pos] with i hi hp
  change ((F i).mass : ℂ)⁻¹ • (μ i).val = _
  rw [show (μ i).val = _ from (hr.vec w hi hp x).symm,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne')]

variable [TorsionData] [TorsionLaws]
  [SetupPricesAPI] [ParadeAPI] [PennantAPI] [FocusSlopeAPI] [HaveTapeSource]

lemma Trip.thin (h : Trip l m s D w) (hr : D.Realizes l m s v) (hf : Flash l 𝓕 F)
    (p q : Ticket D w) (r : Vect d) :
    Thin 𝓕 s h.penRay (fun i => D.slot w (F i)) (fun i u => D.eval w (F i) u.val)
      (fun i => (F i).mass) (fun i => (F i).moment) p q r
      p.width q.width (v (cx r)).val := by
  have a := (hf.step (h.pennant q)).aims (h.setup q) q.pos
  have ratio := a.moment_div_mass
  rw [TimeGroup.scale_one] at ratio
  refine ⟨?_, a.moment, ratio, ?_, ?_, ?_, trip_mean hr w hf _⟩
  · filter_upwards [hf.ok,hf.lsc,hf.pos,a.moment_pos,hf.mass.eventually (gt_mem_nhds p.pos)]
      with i hi hc hp hm hy
    exact ⟨h.facts.horizontal w hi hp, h.read hi, slot_epic (h.setup p) (h.ok p hi) hy,
      hp, hm.le, h.facts.rank w hi, slot_charge_zero (h.setup q) (h.ok q hi) q.pos.le hc⟩
  · exact slot_concentration (h.setup q) q.pos a (hf.ok.mono fun _ => h.ok q)
  · have z := hf.cost.add ((tendsto_const_nhds (x := p.width) |>.sub hf.mass).mul ratio)
    rw [sub_zero,mul_one,zero_add] at z
    refine z.congr' (hf.ok.mono fun i hi => ?_)
    dsimp only
    rw [h.facts.degree w hi, add_div, mul_div_assoc]
  · have z := ratio.const_mul (‖(v (cx r)).val‖ ^ 2)
    rw [mul_one] at z
    refine z.congr' ?_
    filter_upwards [hf.ok,hf.pos] with i hi hp
    exact (trip_gram h hr hi hp _).symm

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## TripCharge: Charging a Parade
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ArithmeticIntersections FundamentalCurve
open scoped Ac
open Filter Topology
variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
  {l : t.Label G} {m : PrimeMotion P G}

open ED
variable [Division] {d : Type} [Fintype d]
  {s : Scalar R} {w : ℝ} {D : Parade P L G d}

open scoped InnerProductSpace
variable [R.Compatible] {close : Bool} {v : (d → ℂ) →ₗ[ℂ] m.height s close}

/-- Toll as billed by the first slot. -/
def toll (f : Profile G) (m : PrimeMotion P G) (s : Scalar R) (close : Bool)
    (x y : m.height s close) : ℝ :=
  let M : m.height s close := f.mean (m.heightRep s close) x
  f.moment * ‖x‖ ^ 2 + f.mass * ‖y‖ ^ 2 + 2 * (⟪M,y⟫_ℂ).re

variable [ParadeAPI]

lemma toll_eq (h : Trip l m s D w) (hr : D.Realizes l m s v)
    {f} (hf : l.SlotOK 0 f) (hp : 0 < f.mass) (x y) :
    toll f m s close (v x) (v y) =
      f.mass * ((gram (D.slot w f) x x).re + ‖(v y).val‖ ^ 2 +
          2 * (⟪s.vec (D.slot w f) x, (v y).val⟫_ℂ).re) := by
  let M : m.height s close := f.mean (m.heightRep s close) (v x)
  rw [trip_gram h hr hf hp]
  change f.moment * ‖(v x).val‖ ^ 2 + f.mass * ‖(v y).val‖ ^ 2 +
    2 * (⟪M.val,(v y).val⟫_ℂ).re = _
  rw [show M.val = _ from (hr.vec w hf hp x).symm, inner_smul_left, Complex.conj_ofReal]
  rw [Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re]
  field_simp
  ring

variable [TorsionData] [TorsionLaws] [Division.Laws] [PencilExtension.{0}]
  [SetupPricesAPI] [PennantAPI] [FocusSlopeAPI] [HaveTapeSource] [Arith.DeviationAPI]

lemma Trip.charge (h : Trip l m s D w) (hr : D.Realizes l m s v)
    {c} (hc : Paired h.penRay h.penRay c)
    {p q : Ticket D w × Ticket D w} {r z : Vect d}
    (hw : q.1.val - p.1.val = quad r) (hy : q.2.val - p.2.val = quad z)
    {f} (hf : l.SlotOK 0 f) (hp : 0 < f.mass) (hb : f.mass < p.1.width)
    {ι : Type} {𝓕 : Filter ι} [𝓕.NeBot] {F} (hk : Flash l 𝓕 F)
    {Z} (hz : (arre (q.1.room ⊗ₒ q.2.room)).Clear Z)
    (zero : ∀ᶠ i in 𝓕,
      Z ≤ (R.gen.map (D.eval w f q.1) ⊗ₐ R.gen.map (D.eval w (F i) q.2)).ker)
    {K : Type} [Finite K] {g : K → Torsion.P → K0}
    (hu : ∀ i, g i ∈ Torsion.unary 2) (hs : ∀ i, Pattern.col i ∈ Set.range g) :
    rate ((c.post R.gen).mix r z g g p q) ⊤ Z +
      Nat.card K * (rk Z - (arre q.1.room).degree.capacity
        (q.1.label.kernel q.1.width f) q.2.width) ≤
      f.mass * p.2.width +
        (l.slotCost f + (p.1.width - f.mass) * f.moment) +
        2 * toll f m s close (v (cx r)) (v (cx z)) := by
  have n (i : Ticket D w) : (arre i.room).Neutral :=
    (h.setup i).tape.neutral i.pos.le
  have e := spendLimit (p := p) (q := q) (r := r) (t := z) h.scalar hc
    (by rw [blocks_sub, hw, hy]) ((n _).tensor (n _)) ((n _).tensor (n _)) (n _)
    (h.facts.horizontal w hf hp) (h.read hf) (slot_epic (h.setup p.1) (h.ok p.1 hf) hb)
    (h.thin hr hk p.2 q.2 z) hz zero hu hs
  have k : (arre q.1.room).kerCost (R.obj.map (D.eval w f q.1)) (-q.2.width) =
      (arre q.1.room).degree.capacity (q.1.label.kernel q.1.width f) q.2.width :=
    slot_charge (h.setup q.1) (h.ok q.1 hf) q.1.pos.le _
  rw [toll_eq h hr hf hp, ← mul_assoc 2, ← k]
  rw [h.facts.rank w hf, h.facts.degree w hf] at e
  exact e

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

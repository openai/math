module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck.Ledger
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Air
public import OAI.NumberTheory.Langlands.BlochKato.Surface.FootAPI
public import OAI.NumberTheory.Langlands.BlochKato.Gauge.Reads.GaugeSplice
import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck.Fuse
import Mathlib.Tactic.LinearCombination

/-!
# Ordinary footprints in calibrated units

At a sky point we induce length (`wind`) on models by adding ordinary
gauge heights, with ray weights. If the point reads a compact profile d
correctly (almost surely), this defines a monotone valuation on all
upgrades in [0, d] simultaneously; it reads a cup as exactly generic rank times
footprint of d. Later we will also use meter readings for this wind.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

/-- Convenience bundle. -/
class VentAPI : Prop where
  charge : ChargeAPI
  paint : PaintAPI
  sun : Scope.SunAPI
  room : Scope.RoomAPI

attribute [scoped instance] VentAPI.charge VentAPI.paint VentAPI.sun VentAPI.room

namespace Deck

open _root_.Filter _root_.MeasureTheory

variable (D : Deck F)

def lift (M : F.Model) (g : Gauge F) : ℝ := D.u * g.ht M

variable (w : Matches B) (k : Sky G)

def draft (f : Gauge F → ℝ) : ℝ :=
  B.rayPull k.z w.s (f ∘ D.radar.axis false k.p) (f ∘ D.radar.axis true k.p) (f ∘ D.radar.rel)

def wind (M : F.Model) : ℝ := D.draft w k (D.lift M)

/-- Good gauge readings at a point. -/
structure Open : Prop where
  pos : 0 < w.s
  axis i z : (D.radar.axis i k.p z).Reads
  rel z : (D.radar.rel z).Reads

structure Vent (d : B.D) : Prop extends D.Open w k where
  compact : (B.age d).Compact
  h : (D.radar.axis false k.p k.z.1).val d = B.depth k.p (B.side false d) k.z.1
  v : (D.radar.axis true k.p k.z.2).val d = B.depth k.p (B.side true d) k.z.2
  r (n) : (D.radar.rel (phaseLeg (B.phi k.p) n k.z)).val d =
    B.age d (phaseLeg (B.phi k.p) n k.z)

variable {D w k} {d e : B.D} {M N : F.Model} {x : F.Generic}

lemma Valid.vent [SecondCountableTopology G] (h : D.Valid) (V : w.Good)
    (hd : (B.age d).Compact) : ∀ᶠ k in w.weather, D.Vent w k d := by
  refine w.often fun p j => ?_
  have hp := V.good p j
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h.axis_val false hp d),
    Measure.quasiMeasurePreserving_snd.ae (h.axis_val true hp d),
    ae_all_iff.mpr (fun n => (quasiMeasurePreserving_phaseLeg p (B.phi p) n).ae (h.rel_val d))]
    with z a b c
  exact ⟨⟨V.pos, fun i => (h.axis_laws i hp).reads, h.rel_laws.reads⟩, hd, a, b, c⟩

variable {f g : Gauge F → ℝ}

lemma Open.draft_congr (r : D.Open w k) (h : ∀ i : Gauge F, i.Reads → f i = g i) :
    D.draft w k f = D.draft w k g :=
  B.rayPull_congr _ _ (h _ (r.axis ..)) (h _ (r.axis ..)) (fun _ => h _ (r.rel ..))

lemma draft_mul (D : Deck F) (w : Matches B) (k) (c) (f) :
    D.draft w k (fun i => c * f i) = c * D.draft w k f :=
  B.rayPull_smul ..

def Thin (D : Deck F) (k : Sky G) (f : Gauge F → ℝ) : Prop := B.FiniteLegs k.z (f ∘ D.radar.rel)

lemma draft_add (w : Matches B) (a : D.Thin k f) (b : D.Thin k g) :
    D.draft w k (fun i => f i + g i) = D.draft w k f + D.draft w k g :=
  B.rayPull_add _ _ _ _ _ _ a b

lemma draft_sub (w : Matches B) (a : D.Thin k f) (b : D.Thin k g) :
    D.draft w k (fun i => f i - g i) = D.draft w k f - D.draft w k g :=
  B.rayPull_sub _ _ _ _ _ _ a b

lemma Vent.draft_val (r : D.Vent w k d) :
    D.draft w k (fun i => i.val d) = w.foot d k :=
  B.rayPull_congr _ _ r.h r.v r.r

lemma Vent.thin_val (r : D.Vent w k d) : D.Thin k (fun i => i.val d) :=
  (B.finiteLegs_of_compact _ r.compact).of_vanish fun n z => (r.r n).trans z

/-! ## Gauge-level readings -/

section
variable (D) {g : Gauge F}

lemma lift_free (h : g.Reads) : D.lift F.free g = 0 := by rw [lift, h.origin, mul_zero]

lemma lift_tw (h : g.Reads) (M d) :
    D.lift (D.tw d M) g = D.lift M g + g.val d := by
  rw [lift, tw, h.twist, mul_add, phys_eq, h.smul, mul_inv_cancel_left₀ D.pos.ne']
  rfl

lemma lift_mono (h : g.Reads) (m : M ≤ N) : D.lift M g ≤ D.lift N g :=
  mul_le_mul_of_nonneg_left (h.mono m) D.pos.le

variable [F.Sound] [VentAPI]

lemma lift_J (h : g.Reads) (M) :
    D.lift M g = D.u * g.J ⊤ M := by rw [h.J_top, h.rk_pt]; rfl

lemma lift_line (h : g.Reads) (d) : D.lift (D.line d) g = g.val d := by
  rw [←tw_free, D.lift_tw h, D.lift_free h, zero_add]

lemma lift_cup (h : g.Reads) (hd : 0 ≤ d) (hx : F.Actual x) :
    D.lift (D.cup d x) g = rk x * g.val d := by
  have a := h.J_spec (D.le_line hd) hx
  rw [h.origin, sub_zero, Gauge.J, Gauge.J, line, h.pt_line, h.pt_free,
    h.valid.sf.J_shift, add_sub_cancel_left] at a
  rw [lift, cup, line, ← a, phys_eq, h.smul, ←mul_assoc, mul_inv_cancel_left₀ D.pos.ne']
  exact (congrArg (_ * ·) (Score.mean_ind x)).trans (mul_comm ..)

end

lemma Open.free (r : D.Open w k) : D.wind w k F.free = 0 :=
  (r.draft_congr (fun _ h => D.lift_free h)).trans (B.rayPull_zero ..)

/-! ## Wind readings -/

variable [F.Sound] [VentAPI]

lemma Open.pull (r : D.Open w k) (M) :
    D.wind w k M = D.u * D.radar.pull k.p w.s k.z ⊤ M :=
  (r.draft_congr (fun _ h => D.lift_J h M)).trans (draft_mul ..)

lemma Filled.lift_le (m : D.Filled d M) {i : Gauge F} (h : i.Reads) :
    0 ≤ D.lift M i ∧ D.lift M i ≤ i.val d :=
  ⟨(D.lift_free h).symm.trans_le (D.lift_mono h m.lo), (D.lift_mono h m.hi).trans_eq (D.lift_line h _)⟩

lemma filled_line (D : Deck F) (h : 0 ≤ d) : D.Filled d (D.line d) :=
  ⟨h, D.le_line h, le_rfl⟩

namespace Vent

variable (r : D.Vent w k d)
include r

lemma line : D.wind w k (D.line d) = w.foot d k :=
  (r.draft_congr fun _ h => D.lift_line h d).trans r.draft_val

lemma cup (hd : 0 ≤ d) (hx : F.Actual x) :
    D.wind w k (D.cup d x) = rk x * w.foot d k := by
  rw [←r.draft_val, ←draft_mul]
  exact r.draft_congr fun _ h => D.lift_cup h hd hx

lemma thin (m : D.Filled d M) : D.Thin k (D.lift M) :=
  Surface.FiniteLegs.of_vanish r.thin_val fun _ z =>
    have q := m.lift_le (r.rel _)
    le_antisymm (q.2.trans_eq z) q.1

lemma mono (m : D.Filled d M) (n : D.Filled d N) (le : M ≤ N) :
    D.wind w k M ≤ D.wind w k N :=
  B.rayPull_mono _ r.pos.le (r.thin m) (r.thin n)
    (D.lift_mono (r.axis ..) le) (D.lift_mono (r.axis ..) le)
    (fun _ => D.lift_mono (r.rel _) le)

lemma nonneg (m : D.Filled d M) : 0 ≤ D.wind w k M :=
  r.free.symm.trans_le (r.mono (D.filled_free m.nonneg) m m.lo)

lemma le (m : D.Filled d M) : D.wind w k M ≤ w.foot d k :=
  (r.mono m (D.filled_line m.nonneg) m.hi).trans_eq r.line

lemma tw (q : D.Vent w k e) (m : D.Filled d M) :
    D.wind w k (D.tw e M) = D.wind w k M + w.foot e k := by
  rw [wind, wind, ← q.draft_val, ← draft_add _ (r.thin m) q.thin_val]
  exact r.draft_congr fun _ h => D.lift_tw h M e

lemma modular (m : D.Filled d M) (n : D.Filled d N) :
    D.wind w k (M ⊔ N) + D.wind w k (M ⊓ N) = D.wind w k M + D.wind w k N := by
  unfold wind
  rw [← draft_add _ (r.thin (m.sup n)) (r.thin (m.inf n)), ←draft_add _ (r.thin m) (r.thin n)]
  refine r.draft_congr fun _ h => ?_
  unfold lift
  linear_combination D.u * h.mod_add M N

end Vent
end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump

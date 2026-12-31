module

public import OAI.NumberTheory.Langlands.BlochKato.Gauge.Billing
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Splice
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Tame

/-!
# Vertical projection interface

Besides calibration, the missing ingredient for reading ordinary axes
is vertical projection of a change at a relative slot. `Radar.Vertical`
states it for tame models differing by a relative-bounded amount.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

open Section Fam Model Gauge _root_.MeasureTheory TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
variable {M N : F.Model}

@[expose] def Radar.Vertical (R : Radar F) : Prop :=
  ∀ {M N : F.Model}, M.Tame → N.Tame → ∀ {f}, 0 ≤ f → Near (B.rel f) M N →
    ∫ z, Age.u z * delta R.rel M N z ∂kappa G = N.charges true - M.charges true

variable {R : Radar F} {c : Corners F}

lemma Gauge.Fits.laws {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → Gauge F} {i v} (h : Fits R.symm i μ v g) :
    R.GaugeLaws i μ g :=
  ⟨h.reads, h.dominates, h.invariant, fun M => (h.integrable M).aemeasurable, h.unit⟩

variable [F.Sound] [BasicAPI] [AxisAPI] [OrdinaryAPI] [RRAPI]

omit [BasicAPI] in
lemma Section.Fam.Model.Tame.spec (hm : M.Tame) (hn : N.Tame)
    (h : M ≤ N) {x} (hx : F.Regular x) : (M.spec N x).Tame :=
  ⟨hm.adm.spec hn.adm h hx, hm.box.between hn.box (le_spec ..) (spec_le h)⟩

variable [Scope.RoomAPI] [Scope.SunAPI]

lemma Radar.Vertical.change (v : R.Vertical) (k : R.Calibrated c) (a : F.AdmFacts)
    (hm : M.Tame) (hn : N.Tame)
    {f} (hf : 0 ≤ f) (h : Near (B.rel f) M N) (i) {x} (hx : F.Regular x) :
    N.axis i x = M.axis i x +
      ↑(∫ z, (if i then Age.u z else 1) * ((R.rel z).J x N - (R.rel z).J x M) ∂kappa G) := by
  apply readIntegral (kappa G) (fun z => if i then Age.u z else 1) k.relFit.reads
    inf_le_left inf_le_right i (F.rr.regular_good hx).1
  have n := near_spec (B.rel.nonneg hf) h x
  have t := hm.inf a hn
  cases i with
  | false => simpa using k.relFit.bill n
  | true => exact v (t.spec hm inf_le_left hx) (t.spec hn inf_le_right hx) hf n

end OAI.NumberTheory.Langlands.BlochKato

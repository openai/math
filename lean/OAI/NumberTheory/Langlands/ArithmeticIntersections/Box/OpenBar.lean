module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile
public import Mathlib.Topology.Semicontinuity.Basic

/-! Open-band profiles. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Box

open Set Filter _root_.MeasureTheory TimeGroup

variable {L : ℝ} (B : Box L) {G : Type*} {s : Set G}

lemma interiorBar_mono : Monotone (B.interiorBar (G := G)) := by
  intro s t h
  refine indicator_le_indicator_of_subset ?_ (fun _ => B.pos.le)
  exact fun _ ⟨hx, hy⟩ => ⟨hx, h hy⟩

lemma interiorBar_lsc [TopologicalSpace G] (hs : IsOpen s) :
    LowerSemicontinuous (B.interiorBar s) :=
  have h : IsOpen (Multiplicative.toAdd ⁻¹' B.band.interior) :=
    (isOpen_Ioo : IsOpen (Ioo B.band.lo B.band.hi))
  (h.prod hs).lowerSemicontinuous_indicator B.pos.le

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]

/-- Open band version of a box profile. -/
def openBar (hs : MeasurableSet s) : Profile G :=
  Profile.strip
    ((measurableSet_Ioo (a := B.band.lo) (b := B.band.hi)).preimage preserving_toAdd.measurable |>.prod hs)
    (by
      rw [closure_prod_eq]
      apply IsCompact.prod _ isClosed_closure.isCompact
      change IsCompact (closure (Ioo B.band.lo B.band.hi))
      exact isCompact_Icc.closure_of_subset Ioo_subset_Icc_self)
    ⟨_, B.pos.le⟩

lemma coe_openBar (hs : MeasurableSet s) :
    (B.openBar hs).toFun = B.interiorBar s := rfl

lemma openBar_lsc (hs : MeasurableSet s) (ho : IsOpen s) :
    LowerSemicontinuous (B.openBar hs).toFun :=
  B.interiorBar_lsc ho

variable [Group G] [IsTopologicalGroup G] [BorelSpace G]

lemma openBar_ae_eq (hs : MeasurableSet s) :
    (B.openBar hs).toFun =ᵐ[kappa G] (B.bar hs).toFun := by
  classical
  have mp : MeasurePreserving (fun z => z.1.toAdd) (kappa G) volume :=
    preserving_toAdd.comp measurePreserving_fst
  filter_upwards [mp.quasiMeasurePreserving.ae
    (Ioo_ae_eq_Ioc (a := B.band.lo) (b := B.band.hi))] with z hz
  change (z.1.toAdd ∈ B.band.interior) = (z.1.toAdd ∈ Ioc B.band.lo B.band.hi) at hz
  simp only [bar, Profile.coe_bar, coe_openBar, interiorBar, indicator, max_eq_left B.pos.le]
  exact if_congr (and_congr (iff_of_eq hz) Iff.rfl) rfl rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Box

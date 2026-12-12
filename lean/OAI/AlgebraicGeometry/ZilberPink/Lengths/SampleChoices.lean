module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.ThermalData
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ExtensionSelection
public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.InequalityResults
import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.MaskCost
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ArithmeticSpecialization
import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.InequalityProofs
import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.JointSelectionProofs

/-!
# Buying tickets and assigning seats

Following OAI.NumberTheory.Transcendence Tail.Permit, Frame.

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence
open scoped OAI.Analysis.Harmonic

open PeriodBounds HodgeBounds DiagramBounds FourierGates VolumeComparison PriceSelection Filter Grid Transport
open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open scoped OAI.NumberTheory.Transcendence.Schanuel

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.CentroidCosts.holds

variable {I : Type} {L : Leaf I} (d : PacketField L)

def prices : ExactCosts.Prices d.K :=
  Classical.choice (by
    have := OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Stock.holds
    exact RationalTests.Stock.available _)

abbrev samplingFilter := d.pd (prices d) (Ultrafilter.of atTop) (Ultrafilter.of_le _)
abbrev SamplingCondition := Ticket (samplingFilter d) Spin

structure SampleChoice (k : ℝ) where
  ink : Ink (samplingFilter d) (prices d) Spin
  pick (i : I) : Pick L i
  thermalData (i : I) : ThermalData k
  sel (i) : d.sel (pick i) = (ink.draw i).σ
  correct (i) : Matches (thermalData i).c.pod (ink.draw i)

variable {d} {k : ℝ}

def SampleChoice.passes (h : SampleChoice d k) (t : SamplingCondition d) :=
  h.ink.Good (hue Bool) (1/2) t

lemma SampleChoice.passes.mono {h : SampleChoice d k} {s t : SamplingCondition d}
    (hs : h.passes s) (le : s ≤ t) : h.passes t :=
  Ink.Good.mono hs le

def FrequentlyPasses (t : ℕ → SamplingCondition d) (h : SampleChoice d k) :=
  ∃ᶠ n in atTop, h.passes (t n)

def HasCostBound (cost : ℝ) (S : Set (SampleChoice d k)) :=
  ∃ t, (∀ n, (t n).Printed (hue Bool) cost) ∧ ∀ h, FrequentlyPasses t h → h ∈ S

lemma HasCostBound.univ : HasCostBound 0 (Set.univ : Set (SampleChoice d k)) :=
  ⟨fun _ => ⊤, fun _ => Ticket.Printed.top, fun _ _ => trivial⟩

lemma HasCostBound.inter {r p : ℝ} {S R : Set (SampleChoice d k)} (h : HasCostBound r S) (g : HasCostBound p R) :
    HasCostBound (r+p) (S ∩ R) := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨s,hs,g⟩ := g
  exact ⟨fun n => t n ⊓ s n, fun n => (ht n).inf (hs n),
    fun _ hp => ⟨h _ (hp.mono fun _ hk => hk.mono inf_le_left),
      g _ (hp.mono fun _ hk => hk.mono inf_le_right)⟩⟩

lemma HasCostBound.iInter {X : Type*} [Fintype X] {R : X → Set (SampleChoice d k)} {p : ℝ}
    (h : ∀ x, HasCostBound p (R x)) :
    HasCostBound (Fintype.card X * p) (⋂ x, R x) := by
  choose t ht g using h
  refine ⟨fun n => ⨅ x, t x n, fun n => ?_,
    fun _ hp => Set.mem_iInter.mpr fun x => g x _ (hp.mono fun _ hk => hk.mono (iInf_le _ x))⟩
  simpa using Ticket.Printed.iInf (fun x => ht x n)

private lemma hall (hk : 2 ≤ k) (ink : Ink (samplingFilter d) (prices d) Spin) :
    ∃ h : SampleChoice d k, h.ink = ink := by
  obtain ⟨p,hp⟩ := d.select ink.seat ink.mem
  let w := Wick.simple ((by norm_num : (1:ℝ) ≤ 2).trans hk) ink.book.free
  let s (i : I) : ThermalData k := {
    c := GateScaleOf w hk (ink.book.oil (ink.seat i))
    policy := ThermalInput.rated _
    flagTemplateLaws := ⟨ink.book.fuel_league w (ink.seat i)⟩
    matchedTemperature := ink.book.fuel_melted w (ink.seat i)
    east := fun _ => rfl
  }
  exact ⟨⟨ink, p, s, hp, fun i =>
    ⟨⟨rfl,rfl,w.free, (s i).east, (s i).flagTemplateLaws.out⟩, rfl, fun _ => HEq.rfl⟩⟩, rfl⟩

lemma HasCostBound.nonempty [Finite I] (hk : 2 ≤ k)
    {p : ℝ} {S : Set (SampleChoice d k)} (h : HasCostBound p S) (le : p ≤ printLimit I (1/2)) :
    S.Nonempty := by
  obtain ⟨t,ht,g⟩ := h
  have fit : (samplingFilter d).Fits (prices d) := PD.mint_fits _ _ _ _ _ _ _
  have := OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.JointSelection.holds
  obtain ⟨ink,hi⟩ := JointSelection.pick fit (show (0:ℝ) < 1/2 by norm_num)
    (μ := hue Bool) (R := fun n s => s = t n)
    (Eventually.of_forall (fun n => ⟨_,rfl,(ht n).weaken le⟩)).frequently
  obtain ⟨h,rfl⟩ := hall hk ink
  refine ⟨h,g h (hi.mono ?_)⟩
  rintro n ⟨_,rfl,hn⟩; exact hn

end OAI.AlgebraicGeometry.ZilberPink.Lengths

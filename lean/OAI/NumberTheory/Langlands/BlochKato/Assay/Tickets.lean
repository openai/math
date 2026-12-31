module

public import OAI.NumberTheory.Langlands.BlochKato.Assay.Criterion
import OAI.NumberTheory.Langlands.BlochKato.Assay.BatchPull
import OAI.NumberTheory.Langlands.BlochKato.RayRead

/-! # Flat assay phasewise derivative criterion -/

namespace OAI.NumberTheory.Langlands.BlochKato.Assay

open EN Lab Filter
open scoped RealInnerProductSpace

variable {I V : Type} {G : I → Type}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, CompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  {B : ∀ i, Surface (G i)} {A : I → Lab finiteKit}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (U : UFrame I) (E : ∀ i, Engine (B i)) {L : Bool → Lottery}
  (p : ∀ i, Pad (E i).remote (A i) L)
  (c : ∀ i, Chart (E i).X (A i) V)
  (W : ∀ i, Logbook (G i) L V) (S : Scene) (C : ℝ)

variable {U E p c W S C} [∀ i, SecondCountableTopology (G i)] [FiniteDimensional ℝ V]
  {F : Fan} {T : ∀ i, Tilts (G i) F (joint L) (A i)}
  {D : ∀ i, Raybook (G i) L F V}

private lemma ray (h : Batch U E p c W S C)
    (ht : ∀ᶠ i in U.f, (E i).Allows (p i).plan (T i))
    (hd : RayRates U E c T D)
    {s : ∀ i, Pickup (G i) F (joint L)} (hs : ∀ᶠ i in U.f, (s i).Valid (B i) (T i))
    (hb : ∃ C, ∀ᶠ i in U.f, ∀ k q z j, |((s i).curve k q z).curv j| ≤ C)
    (k : joint L) (q : F.primes) (j : F.mesh.Index) :
    Patch U (fun i => legMeasure (G i) q.val)
      (fun i x z => (E i).discrepancy ((p i).plan.cell k).s (T i k q)
          ((c i).pt x) j z * ((s i).curve k q z).curv j)
      (fun i x z => (⟪D i k q j z,x⟫ - (W i).pull (B i) x k q j z) *
        ((s i).curve k q z).curv j) := by
  obtain ⟨R, hb⟩ := hb

  have hw : U.Tame (fun i => legMeasure (G i) q) (fun i z => ((s i).curve k q z).curv j) :=
    ⟨⟨Set.Icc (-R) R, isCompact_Icc,
      hb.mono fun _ hi => Eventually.of_forall fun z => abs_le.mp (hi k q z j)⟩,
      hs.mono fun _ hi => (hi.meas ..).aestronglyMeasurable⟩
  have pick := Patch.rates
    (f := fun i x z => ((E i).ray q j).J ((c i).pt x) ((T i k q).target j z) z)
    (thick_pair U G q) hw (hd k q j) (fun x => by
      filter_upwards [h.entry, ht, hs] with i hi ht hs
      exact hi.core.sensed_ray ht hs k q j _)
  refine (pick.add (h.pull k q (F.mesh.pos _ j.property) hw).neg).congr
    (fun x => Eventually.of_forall fun i z => ?_) (fun x => Eventually.of_forall fun i z => ?_)
  · rw [Engine.discrepancy]; ring
  · ring

private lemma all (h : Batch U E p c W S C)
    (ht : ∀ᶠ i in U.f, (E i).Allows (p i).plan (T i))
    (hd : RayRates U E c T D) : Tickets U E p c W T D S := by
  intro s hs hb hk x
  refine ⟨hs,hb,?_⟩
  have rays := Ribbon.avg (joint L) fun k => Ribbon.sum Finset.univ fun q =>
    Ribbon.sum Finset.univ fun j => (ray h ht hd hs hb k q j).ribbon
  have spec := h.spectral (f := fun i => (s i).f) (hs.mono fun _ hi => hi.test) hk
  have ribbon : Ribbon U (fun i x => (E i).signal (p i).plan (T i) (s i) ((c i).pt x))
      (fun i x => (W i).signal (B i) (D i) (s i) x) :=
    spec.add rays
  obtain ⟨w,d,l⟩ := ribbon
  exact ⟨w,d,l x⟩

public theorem criterion : Criterion where
  records {I V G _ _ _ _ _ _ _ _ B A _ _ _ U E L p c W S} core valid records := by
    obtain ⟨C,hc⟩ := records.fits
    have h : Batch U E p c W S C :=
      ⟨records, ((core.and valid).and hc).mono fun _ hi => ⟨hi.1.1,hi.1.2,hi.2⟩⟩
    exact ⟨h.logs, fun ht hd => all h ht hd⟩

end OAI.NumberTheory.Langlands.BlochKato.Assay

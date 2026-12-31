module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.EditionRaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.InkAPI.Ink
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync.Initial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.OrdinaryAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.BoundTheater
public import OAI.NumberTheory.Langlands.Base.Good

/-!
# Stock retaining an installation exact at OC finite places
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Measurements Measurements.Directed Suite BX Reel Meters
open scoped PF.PrimeCentral

def InstalledStock [HaveSun] : Prop :=
  ∃ C : GField → ℝ, (∀ F, 0 ≤ C F) ∧
  ∀ (B : Base) [B.Valid] (T : PlaceTower) (u : Basis)
      (s : OC.Scale) (d : OC.Realization s B),
    ∃ (_ : SlopeTensor B.R) (_ : ∀ v : B.ground, v.val.Central)
      (_ : ∀ p n v, (OC.PrimeAct.sector B T p n v).Central)
      (I : ∀ p, OC.PrimeAct d p),
      (∀ p, (I p).Law T ∧ (I p).SectorMatch T) ∧
      ∃ (D : Edition B T C u) (x : Raw B T),
        D.Valid ∧ (∀ o, (D.ordinary o).Plus) ∧
        x.Valid ∧ x.physical = D.physical.system ∧ x.archive = D.archive ∧
        Marking.Joint (x.marking ⊔ editionMark D) ∧
        (D.archive = fun p => install (I p)) ∧
        ∃ Z, Sync.Synced Z (Sync.Lens.floor s) d T D.archive

theorem installedStock_of [HaveSun] [HaveGroupingKit] [Weaver] [HaveBoundTheater]
    [OrdinaryPricesAPI] [OC.HavePrimeSector] [InkAPI] [OC.LocalAPI] :
    InstalledStock := by
  obtain ⟨C,hc,play⟩ := HaveBoundTheater.bound
  refine ⟨C,hc,?_⟩
  intro B _ T u s d
  obtain ⟨st,_,⟨ground⟩⟩ := OrdinaryPricesAPI.equipment B.ordinary ⊥
  let ground' : ∀ v : B.ground, v.val.Central := ground
  let sec : ∀ p n v, (OC.PrimeAct.sector B T p n v).Central := fun p m v =>
    Classical.choice (OrdinaryPricesAPI.equipment B.ordinary (T.K m)).2.2
      ⟨_,.finite v.val,rfl⟩
  choose I hi using (fun p => OC.HavePrimeSector.exists_prime d T p)
  refine ⟨st,ground',sec,I,hi,?_⟩
  obtain ⟨_,h⟩ := Base.Valid.exists_good (B := B)
  obtain ⟨κ,ec⟩ := (Base.good_iff.mp h).2.1
  obtain ⟨valid,w⟩ := play B κ ec T u I (fun p => (hi p).1)
  obtain ⟨P,g,ne,q⟩ := InkAPI.pool ec valid w
  apply Weaver.stock _ P g ne
  intro m hm _
  obtain ⟨D,hD,hplus,hb,hm⟩ := q m hm
  refine ⟨D,hD,hplus,hm.le,hb,?_⟩
  rw [hb]
  refine ⟨fun F v => Classical.choice (OrdinaryPricesAPI.equipment B.ordinary F).2.2
    ⟨_,v,rfl⟩, ?_⟩
  apply Sync.initial_sync
  exact fun p => (hi p).2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

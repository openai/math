module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Scheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Active
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Plenty
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Chord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Production.ProduceImpl


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P3.Vol BSD.P3.Stars

namespace BSD.P6.Gear

open Epoch Motion Route

attribute [local instance] Abelian.hasFiniteBiproducts

universe v u

/-- Supply of mobile seeds. -/
public theorem produce (e : Epoch) {s : Finset ℝ}
    (hs : e.Zone s) (t : ℤ) (ht : 1 ≤ t) (size : (t+9) + 2 ≤ s.card) :
    ∃ (A : CochainComplex (PCat (e.base s Bgt.spark)) ℤ)
      (p : PMor (t+9) A A) (seed : Seed A p),
      (∀ i, ((A.X i).l ()).Thin) ∧
      Nonempty (Plenty e.toContext s (seed.aim t (by omega))) ∧
      ∀ {D : Type u} [Category.{v} D] [Abelian D] [HasLimitsOfSize.{0,0} D]
        [AB5StarOfSize.{0,0} D]
        (U : PCat (e.base s Bgt.spark) ⥤ D) [U.Additive]
        (F : FaceLimit (e.spark hs none (fun _ => 0) ⋙ U))
        (i : ℤ) (hi : i ≤ t+9),
          Nonempty (image ((p.map U).H hi) ≅
            (((faceCochain 0 s).obj F.diagram).homology i)) := by
  exact Production.produce e (Jazz.chord e) hs t ht size

end BSD.P6.Gear

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Chart
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Easel
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.DG.Db.IntegerProjective
import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart

/-!
# Wall height
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG

open Press

section
variable [Db.Law] {K : Ac.{0}} [Tensor K] {S : Store.{0}} (W : Stock K S) [W.Sound]

lemma venue (c : (Db.price W.C).Complete) :
    Fock.Venue (len _) (Db.price W.C) (soak W).enter where
  integral := Db.integral _
  pure x := Db.split (A := W.C) (fun _ _ f => Stock.Sound.split f) x
  complete := c
  full := W.equivalence.full.seq (Db.seed W.C).full
  faithful := W.equivalence.faithful.seq (Db.seed W.C).faithful
  image X := (Db.integral _).pure_iHeart (Db.unit W.C (W.realize X))
  charge X := Db.up_Z W.C (W.realize X)
  onto {Y} y := by
    let Z : (Db.price W.C).heart (-1/2) :=
      ⟨Y,y.1 (by norm_num), (Db.price _).low_mono y.2 (by norm_num)⟩
    obtain ⟨X,⟨e⟩⟩ := W.equivalence.essSurj.seq (Db.unit_equiv W.C).essSurj Z
    exact ⟨X,⟨e.unheart⟩⟩
end


attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}
variable [Probe.PricingAPI]

variable {p} (a : Chart p F d)

lemma Chart.height : Height (soak (rainbow p)) a.onC :=
  ⟨gold p, venue _ a.currency.color, _, Probe.model d ⟨_,a.currency.color⟩,
    fun i => ⟨_,a.positive i,1,one_pos,0,(a.onC i).scale_one.symm⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

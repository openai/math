module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Mark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Colors

/-!
# Recipes for the coefficient venue
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law]

open DG.Brand Press
open scoped Ac

namespace Vat

abbrev load (g : SSP.Gate x.W y.W) : Recipe x.W y.W := ⟨g.j, @g.map⟩

abbrev add : Recipe x.W p.Z := Recipe.fuse p.add

abbrev pin (i : DyeIndex) : Recipe p.Z y.W :=
  ⟨g.j, fun f => p.pin.map ((p.perm i).map f)⟩

omit [Db.Law] in
lemma lawfulLoad (g : SSP.Gate x.W y.W) : (load g).Lawful :=
  ⟨g.fuse.map_aid,g.fuse.map_seq,g.fuse.map_add⟩

omit [Db.Law] in
lemma lawfulPin (i) : (pin p i).Lawful :=
  ⟨fun X => (congrArg p.pin.map ((p.perm i).map_aid _)).trans (p.pin.map_aid X),
   fun _ _ => (congrArg p.pin.map ((p.perm i).map_seq ..)).trans (p.pin.map_seq ..),
   fun _ _ => (congrArg p.pin.map ((p.perm i).map_add ..)).trans (p.pin.map_add ..)⟩

omit [Db.Law] in
lemma chain (i) : (add p).seq (pin p i) = load g := by
  refine congrArg (Recipe.mk _) ?_
  funext _ _ f
  exact (congrArg p.pin.map (p.perm_fix i f)).trans (p.chain f)

@[instance_reducible] def loadFit (g : SSP.Gate x.W y.W) : (load g).Fit (load g).stir :=
  (load g).dye (lawfulLoad g)
@[instance_reducible] def addFit : (add p).Fit (add p).stir :=
  (add p).dye (Recipe.lawful_fuse p.add)
@[instance_reducible] def pinFit (i) : (pin p i).Fit (pin p i).stir :=
  letI := p.sound
  (pin p i).dye (lawfulPin p i)

end Vat

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

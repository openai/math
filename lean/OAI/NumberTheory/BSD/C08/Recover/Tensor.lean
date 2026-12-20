module

public import OAI.NumberTheory.BSD.C08.Recover.Graph
public import OAI.NumberTheory.BSD.C03.TensPi
import OAI.NumberTheory.BSD.C03.Transport.Nary
import OAI.NumberTheory.BSD.Cat.Cyl.CorrLink
import OAI.NumberTheory.BSD.Cat.Cyl.CorrDistributor
import OAI.NumberTheory.BSD.C03.Transport.RecoverTensor

public section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.Transport.Link

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
variable [∀ i, (A i).Tensor] [B.Tensor] {P : Transport u A B}

variable {X Y Z : ∀ i, (A i).Bundle} {x y z : B.Bundle}
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

@[xfer] theorem rel_prodTens :
    ((l.prod m).tens n).relIso ((l.tens n).prod (m.tens n))
      (fun i => (X i).prodTens (Y i) (Z i)) (x.prodTens y z) :=
  ((l.rel_fst m).tens n.rel_id).prod ((l.rel_snd m).tens n.rel_id)

@[xfer] theorem rel_tensProd :
    (l.tens (m.prod n)).relIso ((l.tens m).prod (l.tens n))
      (fun i => (X i).tensProd (Y i) (Z i)) (x.tensProd y z) :=
  (l.rel_id.tens (m.rel_fst n)).prod (l.rel_id.tens (m.rel_snd n))

variable {l m}

theorem Recover.map_relIso {U : ∀ i, (X i).Cut} {a : x.Cut}
    (ha : l.Recover U a) {f : ∀ i, X i ≅ᵦ Y i} {g : x ≅ᵦ y}
    (hg : l.relIso m f g) :
    m.Recover (fun i => (f i).fiber.hom.map (U i)) (g.fiber.hom.map a) :=
  ha.map_of_strict hg.hom g.isStrict g.obj.injective

variable {F : ∀ i, (X i).fiber.Corr (Y i).fiber} {f : x ⟶ᵦ y}

theorem RecGraph.tensRight (h : l.RecGraph m F f) :
    (l.tens n).RecGraph (m.tens n)
      (fun i => (F i).tensRight (Z i).fiber) (f ⊗ₕᵦ z.id) := by
  have g := (Recover.tens h.rec n.recover_top).map_relIso (l.rel_prodTens m n)
  have e : f.fiber.corr.tensRight z.fiber = (f ⊗ₕᵦ z.id).fiber.corr :=
    z.fiber.tensRight.corr_hom f.fiber
  rw [recGraph_iff, ← e]
  exact g.via_eq (fun i => ((F i).cut_tensRight (Z i).fiber).symm)
    (f.fiber.corr.cut_tensRight z.fiber).symm

theorem RecGraph.tensLeft (h : l.RecGraph m F f) :
    (n.tens l).RecGraph (n.tens m)
      (fun i => (F i).tensLeft (Z i).fiber) (z.id ⊗ₕᵦ f) := by
  have g := (Recover.tens n.recover_top h.rec).map_relIso (n.rel_tensProd l m)
  have e : f.fiber.corr.tensLeft z.fiber = (z.id ⊗ₕᵦ f).fiber.corr :=
    z.fiber.tensLeft.corr_hom f.fiber
  rw [recGraph_iff, ← e]
  exact g.via_eq (fun i => ((F i).cut_tensLeft (Z i).fiber).symm)
    (f.fiber.corr.cut_tensLeft z.fiber).symm

end OAI.NumberTheory.BSD.AC.Transport.Link

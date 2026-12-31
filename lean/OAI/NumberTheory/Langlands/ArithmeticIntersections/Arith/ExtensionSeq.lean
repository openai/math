module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
import OAI.NumberTheory.Langlands.AFBasic

/-! # Composite extension -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S T : Arith}

@[instance_reducible]
def AddMap.seq (m : AddMap R S) (n : AddMap S T) : AddMap R T where
  c := m.c.seq n.c
  g := m.g.seq n.g
  fiber := (n.fiber.pre m.c).trans (m.fiber.post n.g)
  exactC := fun _ _ _ _ _ h => n.exactC (m.exactC h)
  exactG := fun _ _ _ _ _ h => n.exactG (m.exactG h)
  isBundle {X} _ := n.isBundle (X := m.c X)

namespace AddMap

variable (m : AddMap R S) (n : AddMap S T)

theorem fiber_natural {X Y} (f : Mor X Y) :
    S.η.map (m.c.map f) ≫ₐ (m.fiber.app Y).hom =
      (m.fiber.app X).hom ≫ₐ m.g.map (R.η.map f) :=
  m.fiber.natural f

@[simp]
theorem seq_c : (m.seq n).c = m.c.seq n.c := rfl

@[simp]
theorem seq_g : (m.seq n).g = m.g.seq n.g := rfl

@[simp]
theorem seq_fiber :
    (m.seq n).fiber = (n.fiber.pre m.c).trans (m.fiber.post n.g) := rfl

theorem seq_bundle_iso (A : R.Bundle) :
    ((m.seq n).bundle A).iso = (n.bundle (m.bundle A)).iso := by
  apply IsoA.ext
  simp [bundle]

theorem seq_bundle (A : R.Bundle) :
    (m.seq n).bundle A = n.bundle (m.bundle A) :=
  congrArg (fun i => {n.bundle (m.bundle A) with iso := i}) (m.seq_bundle_iso n A)

end AddMap

@[instance_reducible]
def TMap.seq (m : TMap R S) (n : TMap S T) : TMap R T where
  toAddMap := m.toAddMap.seq n.toAddMap
  tc := (m.cT.seq n.cT).monoidal
  tg := (m.gT.seq n.gT).monoidal
  fiber_mul X Y := by
    dsimp [AddMap.seq, TFun.monoidal, STFun.semMonoidal, TFun.seq, STFun.seq,
      AF.Monoidal.promote, AF.SemMonoidal.promote, cT, gT]
    simp only [tMap_seq, AF.map_seq, Mor.seq_assoc]
    rw [raₐ% n.fiber_natural, raₐ% n.fiber_mul, raₐ% n.tg.mul_nat]
    simp only [← n.g.map_seq]
    rw [m.fiber_mul]
  fiber_unit := by
    dsimp [AddMap.seq, TFun.monoidal, TFun.seq, AF.Monoidal.promote, cT, gT]
    simp only [AF.map_seq, Mor.seq_assoc]
    rw [raₐ% n.fiber_natural, raₐ% n.fiber_unit]
    simp only [← n.g.map_seq]
    rw [m.fiber_unit]

@[simp]
theorem TMap.seq_toAddMap (m : TMap R S) (n : TMap S T) :
    (m.seq n).toAddMap = m.toAddMap.seq n.toAddMap := rfl

namespace Map

@[instance_reducible]
def seq (m : Map R S) (n : Map S T) : Map R T where
  toTMap := m.toTMap.seq n.toTMap
  rank_eq _ := (n.rank_eq _).trans (m.rank_eq _)
  deg_eq _ := (n.deg_eq _).trans (m.deg_eq _)

@[simp]
theorem seq_toTMap (m : Map R S) (n : Map S T) :
    (m.seq n).toTMap = m.toTMap.seq n.toTMap := rfl

theorem Strong.seq {m : Map R S} {n : Map S T} (hm : m.Strong) (hn : n.Strong) :
    (m.seq n).Strong := by
  intro A J x
  calc
    _ = (n.bundle (m.bundle A)).tiltSup (J.map fun p => (p.1, (m.g.seq n.g).sub p.2)) x :=
      congrArg (fun i => ({n.bundle (m.bundle A) with iso := i} : T.Bundle).tiltSup _ x)
        (m.seq_bundle_iso n.toAddMap A)
    _ = (m.bundle A).tiltSup (J.map fun p => (p.1, m.g.sub p.2)) x := by
      rw [← hn]
      simp only [m.exactG.seq_sub, List.map_map, Function.comp_def]
    _ = _ := hm A J x

end Map

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

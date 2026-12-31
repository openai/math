module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichSlice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.ATBasic

/-!
# Factorization through based
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

namespace Map.Strong
variable {S : Arith} {m : Map R S}

section
variable [R.NeutralTensor] [S.NeutralTensor]

theorem mapBased (h : m.Strong) {X : R.C} (b : Based X) : Based (m.c X) := by
  obtain ⟨Y,hb,b,p,e⟩ := b
  obtain ⟨V,K,i,q,a,t⟩ := b
  exact ⟨m.c Y, inferInstance, ⟨h.neutral V,m.ratAF K,m.ratAF.map i,
      m.ratAF.map q ≫ₐ (m.ratFiber.app Y).inv,
      m.exact_ratAF.map_monic a, (m.exact_ratAF.map_epic t).seq (m.ratFiber.app Y).inv_epic⟩,
    m.c.map p, m.exactC.map_epic e⟩

theorem mapBasedG (h : m.Strong) {X : R.G} (b : R.nGenT.Covered X) :
    S.nGenT.Covered (m.g X) := by
  obtain ⟨V,K,i,q,a,t⟩ := b
  exact ⟨h.neutral V, m.g K, m.g.map i, m.g.map q, m.exactG.map_monic a, m.exactG.map_epic t⟩

end

variable [R.Basy] [R.Trimmed] [S.NeutralTensor] (h : m.Strong)

/-- A strong map from trimmed based arithmetic factors through the
based part. -/
@[instance_reducible]
def toBased (h : m.Strong) : Map R S.based :=
  let c := S.basedC.liftT m.cT fun X => h.mapBased (Basy.based X)
  let g := S.basedG.liftT m.gT fun X => h.mapBasedG (Basy.gen X)
  { c := c.toAF
    g := g.toAF
    fiber := { app := fun X => S.basedG.liftIso (m.fiber.app X)
               natural := fun f => m.fiber.natural f }
    tc := c.monoidal
    tg := g.monoidal
    exactC := AF.Exact.of_seq m.exactC S.unbase_faithful
    exactG := AF.Exact.of_seq m.exactG S.unbase_faithfulG
    isBundle := fun {X} _ => (based_bundle (c X)).mpr m.isBundle
    fiber_mul := m.fiber_mul
    fiber_unit := m.fiber_unit
    rank_eq := m.rank_eq
    deg_eq := m.deg_eq }

private theorem mono {A B : Ac} [Tensor A] [Tensor B] {f : AF A B}
    {g h : f.Monoidal} (mul : ∀ X Y, (g.mul X Y).hom = (h.mul X Y).hom)
    (unit : g.unit.hom = h.unit.hom) : g = h := by
  have e : g.mul = h.mul := by funext X Y; exact IsoA.ext (mul X Y)
  have u := IsoA.ext unit
  rcases g with ⟨⟨⟩,_⟩
  rcases h with ⟨⟨⟩,_⟩
  cases e; cases u
  rfl

private theorem hext {R S : Arith} (m n : Map R S)
    (a : m.c = n.c) (b : m.g = n.g) (f : m.fiber ≍ n.fiber)
    (t : m.tc ≍ n.tc) (u : m.tg ≍ n.tg) : m = n := by
  rcases m with ⟨⟨⟨⟩⟩⟩
  rcases n with ⟨⟨⟨⟩⟩⟩
  cases a; cases b; cases f; cases t; cases u
  rfl

@[simp] theorem toBased_seq : h.toBased.seq S.unbase = m := by
  refine hext _ _ rfl rfl (heq_of_eq (AI.ext fun X => ?_)) (heq_of_eq (mono ?_ ?_))
    (heq_of_eq (mono ?_ ?_))
  · exact Mor.aid_seq (m.fiber.app X).hom
  · exact fun X Y => Mor.aid_seq (m.tc.mul X Y).hom
  · exact Mor.aid_seq m.tc.unit.hom
  · exact fun X Y => Mor.aid_seq (m.tg.mul X Y).hom
  · exact Mor.aid_seq m.tg.unit.hom

private theorem cancel {R S T : Arith} {a : Map R S} {b : Map S T}
    (g : b.Strong) (d : (a.seq b).Strong) : a.Strong := by
  intro A J x
  rw [← g, ← d]
  simp only [Map.seq_toTMap, TMap.seq_toAddMap, AddMap.seq_g, a.exactG.seq_sub,
    List.map_map, Function.comp_def]
  exact congrArg (fun i => ({b.bundle (a.bundle A) with iso := i} : T.Bundle).tiltSup _ x)
    (a.seq_bundle_iso b.toAddMap A).symm

theorem toBased_strong : h.toBased.Strong :=
  cancel S.unbase_strong (by rw [toBased_seq]; exact h)

end Map.Strong

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

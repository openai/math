module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Iso.IsoOps

/-!
# Cached compositions on bundles

Bundles include the choice of an isomorphism. Mapping bundles by a
composite map changes the spelling of this isomorphism vs mapping by
each map separately; this `Focus` trick gives control over the spelling
so image bundles will be *definitionally equal*.

A `Focus` for a tensor map is just a cache (with proof of correctness).
Composition on maps and caches gives a strictly compositional
interpretation on bundles (here) and on rational categories
(`FocusRat`).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap

@[expose] public noncomputable section

open scoped Ac

variable {R S T : Arith} {m n : TMap R S}

/-- Cache the image-bundle isomorphism. -/
structure Focus (m : TMap R S) where
  iso (A : R.Bundle) : IsoA (S.η (m.c A.obj)) (m.g A.gen)
  eq_iso (A : R.Bundle) : iso A = (m.bundle A).iso

/-- Default spelling. -/
def focus (m : TMap R S) : Focus m := ⟨_, fun _ => rfl⟩

namespace Focus

instance : Subsingleton (Focus m) :=
  ⟨fun ⟨_, h⟩ ⟨_, k⟩ => by
    cases (funext (fun A => (h A).trans (k A).symm))
    rfl⟩

variable (f : Focus m)

def bundle (A : R.Bundle) : S.Bundle :=
  { m.bundle A with iso := f.iso A }

theorem bundle_eq (A : R.Bundle) : f.bundle A = m.bundle A := by
  rw [Subsingleton.elim f m.focus]
  rfl

/-- Spelling for composites. -/
def seq {p : TMap S T} (g : Focus p) : Focus (m.seq p) where
  iso A := g.iso (f.bundle A)
  eq_iso A := by
    rw [Subsingleton.elim f m.focus, Subsingleton.elim g p.focus]
    exact (m.seq_bundle_iso p.toAddMap A).symm

/-- Spelling for identity. -/
def id (R : Arith) : Focus (Map.id R).toTMap where
  iso A := A.iso
  eq_iso _ := IsoA.ext (Mor.aid_seq _).symm

@[implicit_reducible]
def bundleT : TFun R.B S.B where
  obj := f.bundle
  map h := m.c.map (R.obj.map h)
  map_aid A := m.c.map_aid (R.obj A)
  map_seq a b := m.c.map_seq (R.obj.map a) (R.obj.map b)
  map_add a b := m.c.map_add (R.obj.map a) (R.obj.map b)
  mul X Y := isoObj (m.tc.mul (R.obj X) (R.obj Y))
  unit := isoObj m.tc.unit
  mul_nat a b := m.tc.mul_nat (R.obj.map a) (R.obj.map b)
  assoc X Y Z := m.tc.assoc (R.obj X) (R.obj Y) (R.obj Z)
  braid X Y := m.tc.braid (R.obj X) (R.obj Y)
  lunit X := m.tc.lunit (R.obj X)
  runit X := m.tc.runit (R.obj X)

theorem seq_bundleT {p : TMap S T} (g : Focus p) :
    (f.seq g).bundleT = f.bundleT.seq g.bundleT := rfl

theorem focus_bundleT (m : TMap R S) :
    m.focus.bundleT = m.bundleT := rfl

theorem id_bundleT :
    (id R).bundleT = TFun.id R.B := rfl

end Focus

/-- Induced comparison; components the given coherent components.
This definitional property also handles whiskering. -/
def Iso.bundleTI (i : m.Iso n) (f : Focus m) (g : Focus n) :
    TI f.bundleT g.bundleT where
  app X := isoObj (i.c.app (R.obj X))
  natural h := i.c.natural (R.obj.map h)
  mul X Y := i.c.mul (R.obj X) (R.obj Y)
  unit := i.c.unit

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap

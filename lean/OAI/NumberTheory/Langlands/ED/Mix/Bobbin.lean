module

public import OAI.NumberTheory.Langlands.ED.Mix.Cylinder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedMover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.AFBasic

/-! # Mover normalizations on wires -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith
open scoped Ac

variable {R S T : Arith} {W : Ac.{0}} [Tensor W]
  {F : TFun W R.B} {G : TFun W S.B} {H : TFun W T.B}
  {m : AddMap R S} {n : AddMap S T} {M : m.Mover F G} {N : n.Mover G H}

structure Bobbin (F : TFun W R.B) where
  obj : W → R.Bundle
  comb (X P : W) : IsoA (obj (X ⊗ₒ P)).obj ((obj X).tensor (F.bundle P)).obj

namespace Bobbin

def wire (F : TFun W R.B) : Bobbin F where
  obj := F.bundle
  comb X P := R.obj.iso (F.mul X P).symm

variable {A : Bobbin F} {B : Bobbin G} {C : Bobbin H}

def tooth (A : Bobbin F) (X P) :=
  (A.obj (X ⊗ₒ P)).mapIso ((A.obj X).tensor (F.bundle P)) (A.comb X P)

structure Link (A : Bobbin F) (B : Bobbin G) (M : m.Mover F G) where
  valid : M.Valid
  app (X) : IsoA (m.c (A.obj X).obj) (B.obj X).obj
  mul (X P) : m.c.map (A.comb X P).hom ≫ₐ M.app _ P ≫ₐ (app X).hom ▷ₐ _ =
    (app _).hom ≫ₐ (B.comb X P).hom

namespace Link

variable (p : A.Link B M) (q : B.Link C N)

def gen (X) :=
  (m.bundle (A.obj X)).mapIso (B.obj X) (p.app X)

def cut {X} (x : (A.obj X).Cut) : (B.obj X).Cut :=
  (p.gen X).hom.push (m.g.sub x)

def seq : A.Link C (M.seq N) where
  valid := p.valid.seq q.valid
  app X := (n.c.iso (p.app X)).trans (q.app X)
  mul X P := by
    change n.c.map (m.c.map _) ≫ₐ (n.c.map _ ≫ₐ _) ≫ₐ
        (n.c.map _ ≫ₐ _) ▷ₐ _ = (n.c.map _ ≫ₐ _) ≫ₐ _
    rw [wr_seq, Mor.seq_assoc (n.c.map (M.app ..)), ← raₐ% q.valid.natural_right,
      ← raₐ% AF.map_seq, ← raₐ% AF.map_seq]
    rw [Mor.seq_assoc, p.mul, n.c.map_seq, Mor.seq_assoc, q.mul]
    rw [Mor.seq_assoc]

private theorem map_seq_bundle (X : R.Bundle) (Y : T.Bundle)
    (f : Mor (n.c (m.c X.obj)) Y.obj) :
    ((m.seq n).bundle X).map Y f = (n.bundle (m.bundle X)).map Y f := by
  unfold Bundle.map
  erw [m.seq_bundle_iso]

theorem gen_seq (X) :
    ((p.seq q).gen X).hom = n.g.map (p.gen X).hom ≫ₐ (q.gen X).hom := by
  unfold gen
  change ((m.seq n).bundle _).map _ (n.c.map _ ≫ₐ _) = _
  rw [map_seq_bundle, Bundle.map_seq _ (n.bundle (B.obj X)), n.bundle_map]
  rfl

theorem cut_seq {X} (x : (A.obj X).Cut) :
    (p.seq q).cut x = q.cut (p.cut x) := by
  unfold cut
  erw [gen_seq, m.exactG.seq_sub, Mor.seq_push, n.exactG.sub_push]

theorem tooth_gen (X P) :
    m.g.map (A.tooth X P).hom ≫ₐ M.gen _ P ≫ₐ (p.gen X).hom ▷ₐ _ =
      (p.gen (X ⊗ₒ P)).hom ≫ₐ (B.tooth X P).hom := by
  let U := m.bundle (A.obj X)
  let V := B.obj X
  let Z := G.bundle P
  have e : (p.gen X).hom ▷ₐ Z.gen =
      (U.tensor Z).map (V.tensor Z) ((p.app X).hom ⊗ₐ aid _) := by
    rw [Bundle.map_tensor, Bundle.map_aid]
    rfl
  rw [e]
  simp only [tooth, gen, Bundle.mapIso, AddMap.Mover.gen]
  rw [← m.bundle_map, ← Bundle.map_seq, ← Bundle.map_seq, ← Bundle.map_seq]
  exact congrArg _ (p.mul ..)

theorem tooth_cut {X P} (a : (A.obj (X ⊗ₒ P)).Cut) :
    ((p.gen X).hom ▷ₐ _).push
        (carry M _ _ ((A.tooth X P).hom.push a)) =
      (B.tooth X P).hom.push (p.cut a) := by
  erw [carry, m.exactG.sub_push, ← Mor.seq_push, ← Mor.seq_push,
    tooth_gen, Mor.seq_push]
  rfl

end Link
end Bobbin
end OAI.NumberTheory.Langlands.ED.Mix

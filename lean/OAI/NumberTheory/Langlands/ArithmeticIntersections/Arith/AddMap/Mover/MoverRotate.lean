module

public import OAI.NumberTheory.Langlands.Mover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.AF

/-!
# Rules for transporting relations with spectators
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Mover

open scoped Ac
open RelA Mor

variable {R S : Arith} {W : Ac} [Tensor W]
variable {F : TFun W R.B} {G : TFun W S.B} {m : AddMap R S}
variable (M : m.Mover F G)

local notation "src " A:arg P:arg => Bundle.tensor A (F.bundle P)
local notation "dst " A:arg P:arg => Bundle.tensor (m.bundle A) (G.bundle P)

variable (A B C : R.Bundle) (P Q T : W)

/-- Transport a span by moving out both spectators. -/
theorem rotate_span (Z : R.Bundle)
    (f : Mor Z.obj (src A P).obj) (g : Mor Z.obj (src B Q).obj) :
    M.rotate A B P Q
      ((Z.map (src A P) f).asRel.flip ≫ᵣ (Z.map (src B Q) g).asRel) =
      ((m.bundle Z).map (dst A P) (m.c.map f ≫ₐ M.app A.obj P)).asRel.flip ≫ᵣ
      ((m.bundle Z).map (dst B Q) (m.c.map g ≫ₐ M.app B.obj Q)).asRel := by
  rw [Bundle.map_seq _ (m.bundle (src A P)), Bundle.map_seq _ (m.bundle (src B Q)),
    bundle_map, bundle_map, seq_asRel, seq_asRel, flip_seq, RelA.seq_assoc, rotate,
    m.exactG.relMap_seq, AF.relMap_flip, AF.relMap_asRel, AF.relMap_asRel, RelA.seq_assoc]
  rfl

theorem rotate_flip (r : RelA (src A P).gen (src B Q).gen) :
    M.rotate B A Q P r.flip = (M.rotate A B P Q r).flip := by
  simp only [rotate, AF.relMap_flip, flip_seq, RelA.flip_flip, RelA.seq_assoc]

variable {M}

namespace Valid

variable (h : M.Valid)
include h

theorem iso_gen : (M.gen A P).IsIso :=
  Bundle.map_isIso _ _ (h.iso _ _)

theorem square_iff (r : RelA (src A P).gen (src B Q).gen)
    (s : RelA (dst A P).gen (dst B Q).gen) :
    M.rotate A B P Q r = s ↔
      m.g.relMap r ≫ᵣ (M.gen B Q).asRel = (M.gen A P).asRel ≫ᵣ s := by
  let e := (h.iso_gen A P).iso
  change e.hom.asRel.flip ≫ᵣ _ = _ ↔ _ = e.hom.asRel ≫ᵣ _
  rw [flip_asRel]
  constructor
  · intro h
    rw [← h, ← RelA.seq_assoc, ← seq_asRel, IsoA.hom_inv, aid_asRel, refl_seq]
  · intro h
    rw [h, ← RelA.seq_assoc, ← seq_asRel, IsoA.inv_hom, aid_asRel, refl_seq]

theorem square (r : RelA (src A P).gen (src B Q).gen) :
    m.g.relMap r ≫ᵣ (M.gen B Q).asRel = (M.gen A P).asRel ≫ᵣ M.rotate A B P Q r :=
  (h.square_iff ..).mp rfl

theorem rotate_seq (r : RelA (src A P).gen (src B Q).gen)
    (s : RelA (src B Q).gen (src C T).gen) :
    M.rotate A C P T (r ≫ᵣ s) = M.rotate A B P Q r ≫ᵣ M.rotate B C Q T s := by
  rw [h.square_iff, m.exactG.relMap_seq, RelA.seq_assoc, h.square, ← RelA.seq_assoc,
    h.square, RelA.seq_assoc]

theorem rotate_asRel
    (f : Mor (src A P).obj (src B Q).obj)
    (g : Mor (dst A P).obj (dst B Q).obj)
    (he : m.c.map f ≫ₐ M.app B.obj Q = M.app A.obj P ≫ₐ g) :
    M.rotate A B P Q ((src A P).map (src B Q) f).asRel = ((dst A P).map (dst B Q) g).asRel := by
  rw [h.square_iff, AF.relMap_asRel, ← seq_asRel, ← seq_asRel, ← bundle_map, gen, gen,
    Bundle.map_seq_map, Bundle.map_seq_map, he]

theorem rotate_tensor
    (f : Mor A.obj B.obj) (g : Mor P Q) :
    M.rotate A B P Q ((src A P).map (src B Q) (f ⊗ₐ R.obj.map (F.map g))).asRel =
      ((dst A P).map (dst B Q) (m.c.map f ⊗ₐ S.obj.map (G.map g))).asRel :=
  h.rotate_asRel _ _ _ _ _ _ (h.natural f g)

end Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Mover

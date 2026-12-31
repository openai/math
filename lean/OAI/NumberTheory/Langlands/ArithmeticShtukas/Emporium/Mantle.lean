module

public import OAI.NumberTheory.Langlands.LatticeModifications.Raw
import OAI.NumberTheory.Langlands.LatticeModifications.Reroute
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.Streams
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Mantle change

Single-year rebracketing for the pivot. Two presentations of a
horizontal map: directly on X→Y, or shifting X over to a contextual
whisker. Entries are the same up to regrading; routings by unit
constraints as in `LatticeModifications.Reroute`. We only ask that matrices are equivalent up
to *arbitrary* isomorphisms, useful when the edict guard accepts
everything.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
open LatticeModifications
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
  {R : Graded N G} {F : AF N C} {A : Active F}
  {p q p' q' p'' q'' : Pkt N G}

@[expose] public def UnitPair (f : Mat R A p q) (g : Mat R A q p) :=
  f.seq g = Mat.id _ _ _ ∧ g.seq f = Mat.id _ _ _

@[expose] public def Clad (f : Mat R A p q) (g : Mat R A p' q') :=
  ∃ a b a' b', UnitPair a a' ∧ UnitPair b b' ∧ Mat.seq a g = f.seq b

lemma UnitPair.seq {a : Mat R A p p'} {b : Mat R A p' p''} {a' b'}
    (u : UnitPair a a') (v : UnitPair b b') : UnitPair (a.seq b) (b'.seq a') := by
  constructor
  · rw [Mat.seq_assoc, ← Mat.seq_assoc b, v.1, Mat.id_seq, u.1]
  · rw [Mat.seq_assoc, ← Mat.seq_assoc a', u.2, Mat.id_seq, v.2]

lemma UnitPair.wl {a : Mat R A p p'} {a'} (u : UnitPair a a') (s) :
    UnitPair (a.wl s) (a'.wl s) := by
  constructor
  · rw [← Mat.wl_seq, u.1, Mat.wl_id]
  · rw [← Mat.wl_seq, u.2, Mat.wl_id]

lemma UnitPair.wr {a : Mat R A p p'} {a'} (u : UnitPair a a') (s) :
    UnitPair (a.wr s) (a'.wr s) := by
  constructor
  · rw [← Mat.wr_seq, u.1, Mat.wr_id]
  · rw [← Mat.wr_seq, u.2, Mat.wr_id]

namespace Clad
variable {f : Mat R A p q} {g : Mat R A p' q'}

lemma symm (h : Clad f g) : Clad g f := by
  obtain ⟨a,b,a',b',u,v,e⟩ := h
  refine ⟨_,_,_,_,⟨u.2,u.1⟩,⟨v.2,v.1⟩,?_⟩
  rw [← Mat.seq_id f, ← v.1, ← Mat.seq_assoc f, ← e, Mat.seq_assoc a,
    ← Mat.seq_assoc a', u.2, Mat.id_seq]

lemma trans {k : Mat R A p'' q''} (h : Clad f g) (w : Clad g k) : Clad f k := by
  obtain ⟨a,b,_,_,u,v,e⟩ := h
  obtain ⟨c,d,_,_,U,V,E⟩ := w
  refine ⟨_,_,_,_,u.seq U, v.seq V,?_⟩
  rw [Mat.seq_assoc, E, ← Mat.seq_assoc, e, Mat.seq_assoc]

lemma wl (h : Clad f g) (s) : Clad (f.wl s) (g.wl s) := by
  obtain ⟨_,_,_,_,u,v,e⟩ := h
  exact ⟨_,_,_,_,u.wl _,v.wl _,by rw [← Mat.wl_seq, ← Mat.wl_seq, e]⟩

lemma wr (h : Clad f g) (s) : Clad (f.wr s) (g.wr s) := by
  obtain ⟨_,_,_,_,u,v,e⟩ := h
  exact ⟨_,_,_,_,u.wr _,v.wr _,by rw [← Mat.wr_seq, ← Mat.wr_seq, e]⟩

lemma of_perm {a : PktPerm p p'} {b : PktPerm q q'}
    (h : (a.hom R A).seq g = f.seq (b.hom R A)) : Clad f g :=
  ⟨_,_,_,_,⟨a.hom_inv .., a.inv_hom ..⟩, ⟨b.hom_inv .., b.inv_hom ..⟩, h⟩

lemma nest (s t) (f : Mat R A p q) :
    Clad (f.wl (Pkt.mul s t)) ((f.wl t).wl s) :=
  of_perm (PktPerm.assoc_right ..)

lemma mid (s) (f : Mat R A p q) (t) :
    Clad ((f.wl s).wr t) ((f.wr t).wl s) :=
  of_perm (PktPerm.assoc_mid ..)

/-- Re-route a launched pulse into the middle slot of a stroke. -/
public lemma nest_right {x} (h : Clad (g.wl x) f) (s t) :
    Clad (g.wl (Pkt.mul s (x.mul t))) ((f.wl s).wr t) :=
  let h₁ : Clad (g.wl t) (g.wr t) := of_perm (PktPerm.braid_right ..)
  let h₂ : Clad (g.wl (x.mul t)) (f.wr t) :=
    (nest x t g).trans ((h₁.wl x).trans ((mid ..).symm.trans (h.wr t)))
  (nest ..).trans ((h₂.wl s).trans (mid ..).symm)

end Clad

local notation "pkt" => fun j : G => Pkt.single (Atom.mk j (tUnit N) : Atom N G)

def pack {x y z : G} (h : x + y = z) :
    PktPerm ((pkt x).mul (pkt y)) (pkt z) where
  reindex := Equiv.punitProd _
  degree _ := h
  iso _ := tLUnit _

/-- Equivalence expanding source and target grades by a left translation
and passive left unit. Naturality calculation as `PktPerm.left_nat`. -/
public lemma Clad.translate {x y t : G} (h : t = y - x)
    (f : Mat R A (pkt x) (pkt y)) (g : Mat R A (pkt 0) (pkt t))
    (a : Car R A t (tUnit _) (tUnit _))
    (hf : f.at () () = a.regrade h)
    (hg : g.at () () = a.regrade (sub_zero _).symm) :
    Clad (g.wl (pkt x)) f := by
  apply Clad.of_perm (a := pack (add_zero x)) (b := pack (by simp [h]))
  apply PktPerm.natural
  rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
  rw [Mat.wl_same]
  have lf : Car.Like (f.at () ()) a := by rw [hf]; exact (Car.Like.refl a).regrade _
  have lg : Car.Like (g.at () ()) a := by rw [hg]; exact (Car.Like.refl a).regrade _
  refine Ent.square (PktPerm.like_forth ..) (PktPerm.like_forth ..) (lg.wl _) lf ?_
  simp only [pack, Car.whiskL, Car.arr_mk]
  streams A [aid _] <;> strings

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium

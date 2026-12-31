module

public import OAI.NumberTheory.Langlands.DG.CellAssoc
public import OAI.NumberTheory.Langlands.DG.BiaAF

/-! Comparison cells give natural isomorphisms on the additive categories. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG

open scoped Ac

abbrev BaseAc (A : DGCat.{0}) [Stable A] := A.triCat.ac

variable {A B C D E F : DGCat.{0}}
    [Stable A] [Stable B] [Stable C] [Stable D] [Stable E] [Stable F]

@[instance_reducible]
def baseObj (x : BaseAc A) : A.Obj := A.triCat.unpack x

@[instance_reducible]
def baseMor {x y : BaseAc A} (f : Mor x y) : Cord A :=
  cord (X := baseObj x) (Y := baseObj y) f.untri

theorem baseMor_aid (x : BaseAc A) : baseMor (aid x) = .id (baseObj x) := rfl

theorem baseMor_seq {x y z : BaseAc A} (f : Mor x y) (g : Mor y z) :
    baseMor (f ≫ₐ g) = baseMor f ≫ₛ baseMor g :=
  (Cord.seq_cord ..).symm

theorem baseMor_inj {x y : BaseAc A} {f g : Mor x y} (h : baseMor f = baseMor g) : f = g :=
  Mor.untri_inj (Cord.eq h)

theorem baseMor_af (p : Enh A B) {x y} (f : Mor x y) :
    baseMor (p.af.map f) = p.route (baseMor f) := rfl

theorem baseMor_biaf (p : Bia A B C) {x x' y y'} (f : Mor x x') (g : Mor y y') :
    baseMor (p.biaf.map f g) = p.twin (baseMor f) (baseMor g) := rfl

def baseIso (x y : BaseAc A) {v : Cord A} (h : v.Links (baseObj x) (baseObj y)) :
    IsoA x y :=
  ⟨A.triCat.packMor h.iso.hom, A.triCat.packMor h.iso.inv,
    h.iso.hom_inv_id, h.iso.inv_hom_id⟩

theorem baseMor_iso (x y : BaseAc A) {v : Cord A} (h : v.Links (baseObj x) (baseObj y)) :
    baseMor (baseIso x y h).hom = v :=
  h.iso_cord

namespace AssCell

variable {m : Bia A B D} {n : Bia D C F} {p : Bia B C E} {q : Bia A E F}
    {a : Cell3 A B C F}

def ac (h : AssCell m n p q a) (x y z) :
    IsoA (n.biaf (m.biaf x y) z) (q.biaf x (p.biaf y z)) :=
  baseIso _ _ (h.link (baseObj x) (baseObj y) (baseObj z))

variable (h : AssCell m n p q a)

theorem baseMor_ac (x y z) :
    baseMor (h.ac x y z).hom = a.point (baseObj x) (baseObj y) (baseObj z) :=
  baseMor_iso ..

theorem natural {x x' y y' z z'} (f : Mor x x') (g : Mor y y') (k : Mor z z') :
    n.biaf.map (m.biaf.map f g) k ≫ₐ (h.ac x' y' z').hom =
    (h.ac x y z).hom ≫ₐ q.biaf.map f (p.biaf.map g k) := by
  apply baseMor_inj
  rw [baseMor_seq, baseMor_seq, baseMor_ac, baseMor_ac,
    baseMor_biaf, baseMor_biaf, baseMor_biaf, baseMor_biaf]
  exact h.nat ..

end AssCell

namespace BrCell

variable {m : Bia A B C} {p : Bia B A C} {b : Cell2 A B C}

def ac (h : BrCell m p b) (x y) :
    IsoA (m.biaf x y) (p.biaf y x) :=
  baseIso _ _ (h.link (baseObj x) (baseObj y))

variable (h : BrCell m p b)

theorem baseMor_ac (x y) :
    baseMor (h.ac x y).hom = b.point (baseObj x) (baseObj y) :=
  baseMor_iso ..

theorem natural {x x' y y'} (f : Mor x x') (g : Mor y y') :
    m.biaf.map f g ≫ₐ (h.ac x' y').hom =
    (h.ac x y).hom ≫ₐ p.biaf.map g f := by
  apply baseMor_inj
  rw [baseMor_seq, baseMor_seq, baseMor_ac, baseMor_ac, baseMor_biaf, baseMor_biaf]
  exact h.nat ..

end BrCell

namespace Projection

variable {π : Enh B D} {ρ : Enh C E} {m : Bia A B C} {p : Bia A D E}
    (e : Projection π ρ m p)

def ac (x y) : IsoA (ρ.af (m.biaf x y)) (p.biaf x (π.af y)) :=
  baseIso _ _ (e.link (baseObj x) (baseObj y))

theorem baseMor_ac (x y) :
    baseMor (e.ac x y).hom = e.atPair (baseObj x) (baseObj y) :=
  baseMor_iso ..

theorem natural {x x' y y'} (f : Mor x x') (g : Mor y y') :
    ρ.af.map (m.biaf.map f g) ≫ₐ (e.ac x' y').hom =
    (e.ac x y).hom ≫ₐ p.biaf.map f (π.af.map g) := by
  apply baseMor_inj
  rw [baseMor_seq, baseMor_seq, baseMor_ac, baseMor_ac, baseMor_af,
    baseMor_biaf, baseMor_biaf, baseMor_af]
  exact e.nat ..

end Projection

end OAI.NumberTheory.Langlands.DG

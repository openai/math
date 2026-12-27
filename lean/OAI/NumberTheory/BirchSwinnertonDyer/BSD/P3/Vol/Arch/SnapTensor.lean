module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch.Snap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Kronecker.KronBiAdd

/-! External product compatibility of gauged realization. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch
open CategoryTheory Log SharedCat

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] {W : C} {I J : Type}
variable {A : Arch W I} {s t : I → Subring (End W)}

abbrev withS (A : Arch W I) (s : I → Subring (End W)) : Arch W I :=
  { A with S := s }

theorem pass_withS (A : Arch W I) (h : ∀ i, s i ≤ A.S i) : (A.withS s).Pass id A :=
  pass_of_prec .rfl h (fun h => ⟨h, fun _ => le_rfl⟩)

/-- Supports admitting external product into A. -/
abbrev Pair (A : Arch W I) (s t : I → Subring (End W)) :=
  ∀ i, Cross (s i) (t i) (A.S i)

variable (h : A.Pair s t)

namespace Pair

include h
omit [CostCat C] in
theorem exact : A.exact.Pair s t := h

theorem left : (A.withS s).Pass id A := pass_withS A fun i => (h i).left
theorem right : (A.withS t).Pass id A := pass_withS A fun i => (h i).right

theorem kron : Kronecker (A.withS s).ctrl (A.withS t).ctrl A.ctrl :=
  kronecker (A.withS s) (A.withS t) A h.left.reindex h.right.reindex fun i => (h i).commute

abbrev v : BiAdd (A.withS s).Virtual (A.withS t).Virtual A.Virtual :=
  VP.tensor h

abbrev p : BiAdd (A.withS s).Cat (A.withS t).Cat A.Cat :=
  h.kron.biAdd

abbrev e : BiAdd (A.withS s).exact.Cat (A.withS t).exact.Cat A.exact.Cat :=
  h.exact.p

end Pair

variable {X X' : (A.withS s).Virtual} {Y Y' : (A.withS t).Virtual}
  {P P' : (A.withS s).exact.Cat} {Q Q' : (A.withS t).exact.Cat}

namespace Pair

lemma toPrec_map (f : P ⟶ P') (g : Q ⟶ Q') :
    A.toPrec.map (h.e.map f g) = h.p.map ((A.withS s).toPrec.map f) ((A.withS t).toPrec.map g) :=
  h.exact.kron.reindex_map h.kron (A.withS s).fromExact (A.withS t).fromExact A.fromExact f g

/-- The comparison into VP: identity on underlying raw objects.
Licenses need not be definitionally equal. -/
def forgetIso (P : (A.withS s).exact.Cat) (Q : (A.withS t).exact.Cat) :
    h.v.obj ((A.withS s).forget.obj P) ((A.withS t).forget.obj Q) ≅ A.forget.obj (h.e.obj P Q) :=
  (A.concrete (VP.IsConcrete.tensor h ((A.withS s).concrete_forget P) ((A.withS t).concrete_forget Q))).iso

lemma forgetIso_hom_raw (P : (A.withS s).exact.Cat) (Q : (A.withS t).exact.Cat) (i : I) :
    (h.forgetIso P Q).hom.raw i = 𝟙 ((A.forget.obj (h.e.obj P Q)).raw i) := rfl

lemma forgetIso_naturality (f : P ⟶ P') (g : Q ⟶ Q') :
    h.v.map ((A.withS s).forget.map f) ((A.withS t).forget.map g) ≫ (h.forgetIso P' Q').hom =
      (h.forgetIso P Q).hom ≫ A.forget.map (h.e.map f g) := by
  apply VP.Hom.ext
  intro i
  rw [VP.Hom.raw_comp, VP.Hom.raw_comp, forgetIso_hom_raw, forgetIso_hom_raw]
  erw [Category.comp_id, Category.id_comp]
  rfl

end Pair

namespace Snap

variable (x : (A.withS s).Snap X P) (y : (A.withS t).Snap Y Q)
  (x' : (A.withS s).Snap X' P') (y' : (A.withS t).Snap Y' Q')

/-- Exterior product of gauges. -/
def tensor : A.Snap (h.v.obj X Y) (h.e.obj P Q) :=
  ⟨h.v.iso x.iso y.iso ≪≫ h.forgetIso P Q⟩

lemma tensor_hom :
    (x.tensor h y).iso.hom =
      h.v.map x.iso.hom y.iso.hom ≫ (h.forgetIso P Q).hom := rfl

lemma tensor_send (f : X ⟶ X') (g : Y ⟶ Y') :
    h.e.map (x.send x' f) (y.send y' g) =
      (x.tensor h y).send (x'.tensor h y') (h.v.map f g) := by
  symm
  rw [send_eq, tensor_hom, tensor_hom, Category.assoc,
    ← h.forgetIso_naturality, h.v.comp_map_assoc,
    sq_send, sq_send, h.v.map_comp, Category.assoc]

lemma tensor_rep (f : X ⟶ X') (g : Y ⟶ Y') :
    h.p.map (x.rep x' f) (y.rep y' g) =
      (x.tensor h y).rep (x'.tensor h y') (h.v.map f g) := by
  unfold rep
  rw [← h.toPrec_map, tensor_send]

end Snap

namespace Pair

def realizeCompare : h.v.Compare h.e (A.withS s).realize (A.withS t).realize A.realize where
  app X Y := (((A.withS s).snap X).tensor h ((A.withS t).snap Y)).cmp (A.snap _)
  naturality f g := by
    rw [← Snap.snap_send, ← Snap.snap_send, ← Snap.snap_send, Snap.tensor_send]
    exact Snap.cmp_naturality ..

theorem realizeCompare_hom :
    (h.realizeCompare.app X Y).hom =
      (((A.withS s).snap X).tensor h ((A.withS t).snap Y)).send (A.snap _) (𝟙 (h.v.obj X Y)) :=
  rfl

def buildCompare : h.v.Compare h.p (A.withS s).build (A.withS t).build A.build where
  app X Y := (((A.withS s).snap X).tensor h ((A.withS t).snap Y)).cmpP (A.snap _)
  naturality f g := by
    rw [← Snap.snap_rep, ← Snap.snap_rep, ← Snap.snap_rep]
    erw [Snap.tensor_rep h]
    exact Snap.cmpP_naturality ..

theorem buildCompare_hom :
    (h.buildCompare.app X Y).hom =
      (((A.withS s).snap X).tensor h ((A.withS t).snap Y)).rep (A.snap _) (𝟙 (h.v.obj X Y)) :=
  rfl

theorem buildCompare_app :
    h.buildCompare.app X Y = A.toPrec.mapIso (h.realizeCompare.app X Y) := rfl

end Pair

variable {B : Arch W J} {u v' : J → Subring (End W)} (k : B.Pair u v')
variable {r : J → I} (a : (A.withS s).Pass r (B.withS u))
  (b : (A.withS t).Pass r (B.withS v')) (c : A.Pass r B)

lemma Snap.pull_tensor (x : (A.withS s).Snap X P) (y : (A.withS t).Snap Y Q) :
    (x.tensor h y).pull c = (x.pull a).tensor k (y.pull b) := rfl

namespace Pair

theorem pull_realizeCompare :
    c.e.map (h.realizeCompare.app X Y).hom ≫
        c.realizeIso.hom.app (h.v.obj X Y) =
      k.e.map (a.realizeIso.hom.app X) (b.realizeIso.hom.app Y) ≫
        (k.realizeCompare.app (a.v.obj X) (b.v.obj Y)).hom := by
  rw [realizeCompare_hom, realizeCompare_hom, c.realizeIso_hom, a.realizeIso_hom, b.realizeIso_hom]
  erw [Snap.pull_send c, Snap.tensor_send k, ← Snap.send_comp, ← Snap.send_comp,
    c.v.map_id, k.v.map_id, Snap.pull_tensor h k a b c]
  rfl

theorem pull_buildCompare :
    c.p.map (h.buildCompare.app X Y).hom ≫
        c.buildIso.hom.app (h.v.obj X Y) =
      k.p.map (a.buildIso.hom.app X) (b.buildIso.hom.app Y) ≫
        (k.buildCompare.app (a.v.obj X) (b.v.obj Y)).hom := by
  rw [buildCompare_hom, buildCompare_hom, c.buildIso_hom, a.buildIso_hom, b.buildIso_hom]
  erw [Snap.pull_rep c, Snap.tensor_rep k, ← Snap.rep_comp, ← Snap.rep_comp,
    c.v.map_id, k.v.map_id, Snap.pull_tensor h k a b c]
  rfl

end Pair
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Place comparisons for identity and composition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S T : Arith}

lemma AddMap.seq_form (m : AddMap R S) (n : AddMap S T) {X : R.G} (L : Form X) :
    (m.seq n).form L = n.form (m.form L) := by
  rw [show m.form L = (m.bundle L.rep).form from rfl, AddMap.form_bundle]
  suffices HEq ((m.seq n).bundle L.rep).form (n.bundle (m.bundle L.rep)).form from
    eq_of_heq this
  rw [AddMap.seq_bundle]

namespace Map

lemma id_form {X : R.G} (L : Form X) : (id R).form L = L := by
  suffices HEq ((id R).bundle L.rep).form L from eq_of_heq this
  rw [id_bundle, L.form_rep]

private lemma place_ext (v w : Place R) (h : ∀ a, v.path a = w.path a)
    (h' : v.weight = w.weight) : v = w := by
  have := funext h
  cases v; cases w
  cases this; cases h'
  rfl

lemma id_place (v : Place R) : (id R).place v = v := by
  refine place_ext _ _ (fun a => ?_) rfl
  rw [path_place, id_form]
  exact Form.reframe_refl _

lemma seq_place (m : Map R S) (n : Map S T) (v : Place R) :
    (m.seq n).place v = n.place (m.place v) := by
  refine place_ext _ _ (fun a => ?_) rfl
  rw [path_place, path_place, path_place, n.form_reframe, ← Form.reframe_trans]
  exact congrArg (Form.reframe · (m.seq n).tg.unit.symm)
    (m.seq_form n.toAddMap (v.path a))

variable (v : Place R)

lemma id_lineHom (a : ℝ) : (id R).lineHom v v a = aid _ := by
  rw [← Bundle.map_inj ((id R).bundle (v.lineBundle a)) (v.lineBundle a),
    map_lineHom _ (id_place v), Bundle.map, id_bundle_iso]
  exact (Bundle.map_aid (v.lineBundle a)).symm

lemma id_windowHom (a b : ℝ) : (id R).windowHom v v a b = aid _ := by
  have h := ((id R).carries_windowProj (id_place v) a b).comm
  rw [lineIso_hom, windowIso_hom, id_lineHom, Mor.aid_seq] at h
  exact (v.windowProj_epic a b).cancel.mp (h.trans (Mor.seq_aid _).symm)

lemma id_shiftHom (a : ℝ) (X : R.C) : (id R).shiftHom v v a X = aid _ := by
  change aid _ ≫ₐ X ◁ₐ (id R).lineHom v v a = _
  rw [id_lineHom, tMap_aid, Mor.seq_aid]
  rfl

lemma id_reduceHom (a b : ℝ) (X : R.C) : (id R).reduceHom v v a b X = aid _ := by
  change aid _ ≫ₐ X ◁ₐ (id R).windowHom v v a b = _
  rw [id_windowHom, tMap_aid, Mor.seq_aid]
  rfl

variable (m : Map R S) (n : Map S T) {v} {w : Place S} {z : Place T}
  (h : m.place v = w) (g : n.place w = z)
include h g

lemma seq_place_eq : (m.seq n).place v = z := by rw [seq_place, h, g]

lemma seq_lineHom (a : ℝ) :
    (m.seq n).lineHom v z a = n.c.map (m.lineHom v w a) ≫ₐ n.lineHom w z a := by
  let A := v.lineBundle a
  let B := w.lineBundle a
  let D := z.lineBundle a
  rw [← Bundle.map_inj ((m.seq n).bundle A) D, map_lineHom _ (seq_place_eq m n h g)]
  have he (f : Mor ((m.seq n).c A.obj) D.obj) :
      ((m.seq n).bundle A).map D f = (n.bundle (m.bundle A)).map D f := by
    unfold Bundle.map
    rw [show ((m.seq n).bundle A).iso = (n.bundle (m.bundle A)).iso from m.seq_bundle_iso ..]
  rw [he, Bundle.map_seq _ (n.bundle B), n.bundle_map, map_lineHom _ h, map_lineHom _ g]
  rfl

omit g in
lemma windowHom_proj (a b : ℝ) :
    m.c.map (v.windowProj a b) ≫ₐ m.windowHom v w a b =
      m.lineHom v w b ≫ₐ w.windowProj a b :=
  (m.carries_windowProj h a b).comm

lemma seq_windowHom (a b : ℝ) :
    (m.seq n).windowHom v z a b =
      n.c.map (m.windowHom v w a b) ≫ₐ n.windowHom w z a b := by
  apply ((m.seq n).exactC.map_epic (v.windowProj_epic a b)).cancel.mp
  rw [windowHom_proj _ (seq_place_eq m n h g), seq_lineHom m n h g, Mor.seq_assoc,
    ← n.windowHom_proj g, ← Mor.seq_assoc, ← n.c.map_seq, ← m.windowHom_proj h,
    n.c.map_seq, Mor.seq_assoc]
  rfl

omit h g in
private lemma seq_aux (X Y : R.C) (Y' : S.C) (Y'' : T.C)
    (f : Mor (m.c Y) Y') (k : Mor (n.c Y') Y'') :
    let X'' := n.c (m.c X)
    ((m.seq n).tc.mul X Y).inv ≫ₐ X'' ◁ₐ (n.c.map f ≫ₐ k) =
    n.c.map ((m.tc.mul X Y).inv ≫ₐ m.c X ◁ₐ f) ≫ₐ (n.tc.mul ..).inv ≫ₐ X'' ◁ₐ k := by
  dsimp only
  rw [n.c.map_seq, Mor.seq_assoc, ← Mor.seq_assoc (n.c.map (m.c X ◁ₐ _))]
  erw [n.cT.mul_inv_nat, n.c.map_aid, Mor.seq_assoc, Mor.seq_assoc,
    tMap_seq_tMap, Mor.seq_aid]
  rfl

lemma seq_shiftHom (a : ℝ) (X : R.C) :
    (m.seq n).shiftHom v z a X =
      n.c.map (m.shiftHom v w a X) ≫ₐ n.shiftHom w z a (m.c X) := by
  change _ ≫ₐ _ ◁ₐ (m.seq n).lineHom v z a = _
  rw [seq_lineHom m n h g]
  exact seq_aux ..

lemma seq_reduceHom (a b : ℝ) (X : R.C) :
    (m.seq n).reduceHom v z a b X =
      n.c.map (m.reduceHom v w a b X) ≫ₐ n.reduceHom w z a b (m.c X) := by
  rw [reduceHom, seq_windowHom m n h g]
  exact seq_aux ..

end Map
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R S T : Arith}

open scoped Ac

theorem Map.id_cmp (A B : R.Bundle) (i : IsoA A.obj B.obj) :
    (id R).cmp A B i = A.mapIso B i := by
  apply IsoA.ext
  rw [AddMap.cmp, Bundle.mapIso_hom, Bundle.map, id_bundle_iso]
  rfl

namespace AddMap

variable (m : AddMap R S) (n : AddMap S T)
variable (A : R.Bundle) (B : S.Bundle) (C : T.Bundle)

theorem seq_cmp' (i : IsoA (n.c (m.c A.obj)) C.obj) :
    (m.seq n).cmp A C i = n.cmp (m.bundle A) C i := by
  apply IsoA.ext
  rw [cmp, Bundle.mapIso_hom, Bundle.map, seq_bundle_iso]
  rfl

theorem seq_cmp (i : IsoA (m.c A.obj) B.obj) (j : IsoA (n.c B.obj) C.obj) :
    (m.seq n).cmp A C ((n.c.iso i).trans j) =
      (n.g.iso (m.cmp A B i)).trans (n.cmp B C j) := by
  rw [seq_cmp']
  apply IsoA.ext
  change (n.bundle (m.bundle A)).map C (n.c.map i.hom ≫ₐ j.hom) =
    n.g.map ((m.bundle A).map B i.hom) ≫ₐ (n.bundle B).map C j.hom
  rw [← n.bundle_map, Bundle.map_seq_map]

end AddMap
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

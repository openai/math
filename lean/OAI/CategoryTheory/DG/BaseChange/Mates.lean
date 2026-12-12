import OAI.CategoryTheory.DG.BalancedTensorComparison

/-!
Tensor product comparison computes the mate of a square and tests the derived Beck–Chevalley
condition.
-/

/-! Strict mate of a square, via tensor-product comparison. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann DGModule

namespace BaseChange

variable {A Z : DG.DGCat}

section
variable {f g : A ⟶ Z}

def transportHom (e : f = g) (a) : GrassmannHom Z (f.obj a) (g.obj a) :=
  rename (ident Z (f.obj a)) rfl (congrArg (fun i => i.obj a) e)

lemma transportHom_rfl (a) : transportHom (rfl : f = f) a = ident Z (f.obj a) :=
  rename_rfl _

lemma send_swap (e : f = g) (N : DGModule Z) (a n) :
    send (restrictCast e N) a n = act N (transportHom e a) n := by
  subst g
  rw [transportHom_rfl, act_ident, restrictCast_rfl, send_id]

lemma transportHom_natural (e : f = g) {a a'} (x : GrassmannHom A a a') :
    via g x ⋄ₛ transportHom e a = transportHom e a' ⋄ₛ via f x := by
  subst g
  rw [transportHom_rfl, transportHom_rfl, ident_mul, mul_ident]

end

variable {X Y : DG.DGCat} {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
  (w : CommSq s t u v)

def squareHom (a : A.Obj) : GrassmannHom Z (u.obj (s.obj a)) (v.obj (t.obj a)) :=
  transportHom w.w a

lemma squareHom_natural {a a'} (x : GrassmannHom A a a') :
    via v (via t x) ⋄ₛ squareHom w a = squareHom w a' ⋄ₛ via u (via s x) := by
  have h := transportHom_natural w.w x
  rw [via_comp, via_comp] at h
  exact h

@[simp] lemma transform_squareHom (r : Symmetry) (a) :
    transform r (squareHom w a) = squareHom w a := by
  unfold squareHom transportHom
  erw [transform_rename, transform_ident]; rfl

def along (y : Y.Obj) :
    (graph t).row y ⟶ restrict (opp.map s) ((graph u).row (v.obj y)) :=
  moduleHom _ _ (fun a k => via v k ⋄ₛ squareHom w a)
    (by point_spine_rw)
    (by point_spine_rw [transform_mul, transform_via, transform_squareHom])
    (by
      intro a a' x
      obtain ⟨x, rfl⟩ := op_bijective.surjective x
      point_spine_rw [graph_row, via_mul, Grassmann.mul_assoc, squareHom_natural,
        act_restrict, via_opp_op])

lemma send_along (y) (a) (k : GrassmannHom Y (t.obj a) y) :
    send (along w y) a k = via v k ⋄ₛ squareHom w a := by
  unfold along
  point_spine_rw [send_moduleHom_raw]

variable (M : DGModule X)

/-- The base change of the unit of push u. -/
def adjunct :
    restrict s M ⟶ restrict t (restrict v ((push u).obj M)) :=
  (pull s).map ((pushPullAdj u).unit.app M) ≫ restrictCast w.w ((push u).obj M)

def mate :
    (push t).obj (restrict s M) ⟶ restrict v ((push u).obj M) :=
  ((pushPullAdj t).homEquiv _ _).symm (adjunct w M)

lemma send_adjunct (a m) :
    send (adjunct w M) a m = pushPair u M (s.obj a) (v.obj (t.obj a)) (squareHom w a) m := by
  unfold adjunct squareHom
  point_spine_rw [send_comp, send_pull_map, push_unit, send_swap, act_pushPair, mul_ident]

lemma send_mate (a y k m) :
    send (mate w M) y (pushPair t (restrict s M) a y k m) =
      pushPair u M (s.obj a) (v.obj y) (via v k ⋄ₛ squareHom w a) m := by
  unfold mate
  point_spine_rw [push_adjunct, act_restrict, send_adjunct, act_pushPair]

lemma mate_formula (y) :
    (ev y).map (mate w M) = balancedTensor.compare (along w y) M := by
  refine balancedTensor.ext (M := (graph t).row y) (N := restrict s M) ?_
  intro a k m
  refine (send_mate w M a y k m).trans ?_
  point_spine_rw_nf [balancedTensor.compare_balancedPair, send_along]
  rfl

/-- Collapse extending a right module along s-op. -/
def graphMate (y) :
    (push (opp.map s)).obj ((graph t).row y) ⟶
      (graph u).row (v.obj y) :=
  ((pushPullAdj (opp.map s)).homEquiv _ _).symm (along w y)

lemma graphMate_pushPair (y a x) (k) (h) :
    send (graphMate w y) x (pushPair (opp.map s) ((graph t).row y) a x k h) =
      via v h ⋄ₛ squareHom w a ⋄ₛ via u (unop k) := by
  obtain ⟨k, rfl⟩ := op_bijective.surjective k
  unfold graphMate
  point_spine_rw [push_adjunct, send_along, graph_row, Grassmann.mul_assoc, unop_op]

lemma iso_components {M N : DGModule A} (f : M ⟶ N)
    (h : ∀ a, IsIso ((ev a).map f)) : IsIso f :=
  (assembleIso M N (fun a => @asIso _ _ _ _ ((ev a).map f) (h a))
    (fun x m => send_act f x m)).isIso_hom

lemma isIso_mate (h : ∀ y x, IsIso ((ev x).map (graphMate w y))) :
    IsIso (mate w M) := by
  apply iso_components
  intro y
  rw [mate_formula]
  exact balancedTensor.isIso_compare M (along w y) (iso_components _ (h y))

def Tests : Prop := ∀ (N : DGModule X), IsIso (mate w N)

lemma tests_baseChange (h : Tests w) :
    IsIso (((pushPullAdj t).homEquiv (restrict s M)
      (restrict v ((push u).obj M))).symm
      ((pull s).map ((pushPullAdj u).unit.app M) ≫
        restrictCast w.w ((push u).obj M))) :=
  h M

end BaseChange

end

end OAI.CategoryTheory.DG

/-! The tensor/evaluation squares have invertible strict mate. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

open Grassmann _root_.OAI.CategoryTheory.DG.DGCat DGModule
namespace BaseChange

variable {A B C X Z : DG.DGCat} {s : A ⟶ X} {t : A ⟶ B} {u : X ⟶ Z} {v : B ⟶ Z}

namespace FreeModuleTest

variable {x : X.Obj} {a : A.Obj} {W : Cochain}
  (s t) (b : B.Obj) (k : W ⟶ X.homComplex x (s.obj a))

abbrev tgt : Cochain :=
  ((push (opp.map s)).obj ((graph t).row b)).C x

def freeComponent : B.homComplex (t.obj a) b ⊗ W ⟶ tgt s t b (x := x) :=
  pairingMap (fun y w =>
    pushPair (opp.map s) ((graph t).row b) a x (op (Grassmann.map k w)) y)
    (by point_spine_rw) (by point_spine_rw)
      (by point_spine_rw [transform_pushPair, transform_op, transform_map])

lemma freeComponent_pair (y w) :
    Grassmann.map (freeComponent s t b k) (pair y w) =
      pushPair (opp.map s) ((graph t).row b) a x (op (Grassmann.map k w)) y := by
  erw [freeComponent, map_pairingMap]

lemma freeComponent_pushPair {a'} (z : GrassmannHom A a a') (y : GrassmannHom B (t.obj a') b) (w) :
    pushPair (opp.map s) ((graph t).row b) a' x (op (via s z ⋄ₛ Grassmann.map k w)) y =
      Grassmann.map (freeComponent s t b k) (pair (y ⋄ₛ via t z) w) := by
  point_spine_rw_nf [op_mul, ← via_opp_op]
  point_spine_rw [freeComponent_pair, pushPair_balance, graph_row]

lemma epi_freeComponent
    (gen : ∀ a', Determining (fun p : GrassmannHom A a a' ×
          Grassmann W => via s p.1 ⋄ₛ Grassmann.map k p.2)) :
    Epi (freeComponent s t b k) where
  left_cancellation := by
    intro Y f g e
    apply faithful
    unfold tgt at *
    refine pushPair_ext (opp.map s) (evenLinear_map _) (evenLinear_map _) ?_
    intro a' r y
    obtain ⟨r, rfl⟩ := op_bijective.surjective r
    revert r
    refine gen a' (by point_spine_rw) (by point_spine_rw) ?_
    rintro ⟨z, w⟩
    point_spine_rw [freeComponent_pushPair, ← Grassmann.map_comp, e]

private lemma iso_after_epi {D : Type*} [Category* D] {p q r : D}
    (f : p ⟶ q) (hf : Epi f) (g : q ⟶ r) (i : p ≅ r)
    (h : f ≫ g = i.hom) : IsIso g := by
  refine ⟨i.inv ≫ f, (cancel_epi f).mp ?_, ?_⟩
  · rw [← Category.assoc, h, Iso.hom_inv_id_assoc, Category.comp_id]
  · rw [Category.assoc, h, i.inv_hom_id]

variable {s t}

lemma isIso_component (w : CommSq s t u v)
    (gen : ∀ a', Determining (fun p : GrassmannHom A a a' ×
          Grassmann W => via s p.1 ⋄ₛ Grassmann.map k p.2))
    (iso : B.homComplex (t.obj a) b ⊗ W ≅ Z.homComplex (u.obj x) (v.obj b))
    (form : ∀ (y : GrassmannHom B (t.obj a) b) z,
      via v y ⋄ₛ squareHom w a ⋄ₛ via u (Grassmann.map k z) = Grassmann.map iso.hom (pair y z)) :
    IsIso ((ev (A := opp.obj X) x).map (graphMate w b)) := by
  refine iso_after_epi (freeComponent s t b k) (epi_freeComponent s t b k gen)
    ((ev (A := opp.obj X) x).map (graphMate w b)) iso ?_
  apply hom_pair_ext
  point_spine_rw [map_comp, map_send, freeComponent_pair, graphMate_pushPair, unop_op, form]

end FreeModuleTest

variable (t) (c : C.Obj)

lemma alongA_square :
    CommSq (alongA A c) t (t ▷ C) (alongA B c) := by
  constructor
  apply GrassmannArrow.hom_ext
  rintro ⟨a, b, x⟩
  exact congrArg (@GrassmannArrow.mk (B ⊗ C) (t.obj a, c) (t.obj b, c))
    (show via (alongA A c ≫ (t ▷ C)) x = via (t ≫ alongA B c) x by
      point_spine_rw [via_comp, via_alongA, via_whiskerRight])

lemma alongB_square :
    CommSq (alongB c A) t (C ◁ t) (alongB c B) := by
  constructor
  apply GrassmannArrow.hom_ext
  rintro ⟨a, b, x⟩
  exact congrArg (@GrassmannArrow.mk (C ⊗ B) (c, t.obj a) (c, t.obj b))
    (show via (alongB c A ≫ (C ◁ t)) x = via (t ≫ alongB c B) x by
      point_spine_rw [via_comp, via_alongB, via_whiskerLeft])

lemma squareHom_alongA (a) :
    squareHom (alongA_square t c) a = ident (B ⊗ C) (t.obj a, c) :=
  rename_rfl _

lemma squareHom_alongB (a) :
    squareHom (alongB_square t c) a = ident (C ⊗ B) (c, t.obj a) :=
  rename_rfl _

lemma alongA_tests : Tests (alongA_square t c) := by
  intro M
  apply isIso_mate
  rintro b ⟨a, d⟩
  refine FreeModuleTest.isIso_component (a := a) (s := alongA A c) (t := t)
    (u := t ▷ C) (v := alongA B c) (x := (a, d)) b
    (viaHom (alongB a C) d c) (alongA_square t c)
    ?_ (Iso.refl _) ?_
  · intro a'
    change Determining (fun p : GrassmannHom A a a' × GrassmannHom C d c =>
      via (alongA A c) p.1 ⋄ₛ via (alongB a C) p.2)
    intro W f g hf hg h
    refine tensorHom_ext (p := (a, d)) (q := (a', c)) hf hg (fun x y => ?_)
    have e : tensorHom x y = via (alongA A c) x ⋄ₛ via (alongB a C) y := by
      point_spine_rw [via_alongA, via_alongB, mul_tensorHom, ident_mul, mul_ident]
    rw [e]
    exact h (x, y)
  · intro y z
    change via (alongA B c) y ⋄ₛ _ ⋄ₛ via (t ▷ C) (via (alongB a C) z) =
      Grassmann.map (𝟙 _) (tensorHom y z)
    point_spine_rw [via_alongA, via_alongB, via_whiskerRight, squareHom_alongA, ident_mul,
      mul_tensorHom, via_ident, mul_ident, map_id]

lemma alongB_tests : Tests (alongB_square t c) := by
  intro M
  apply isIso_mate
  rintro b ⟨d, a⟩
  refine FreeModuleTest.isIso_component (a := a) (s := alongB c A) (t := t)
    (u := C ◁ t) (v := alongB c B) (x := (d, a)) b
    (viaHom (alongA C a) d c) (alongB_square t c)
    ?_ (β_ (B.homComplex (t.obj a) b) (C.homComplex d c)) ?_
  · intro a'
    change Determining (fun p : GrassmannHom A a a' × GrassmannHom C d c =>
      via (alongB c A) p.1 ⋄ₛ via (alongA C a) p.2)
    intro W f g hf hg h
    refine tensorHom_ext (p := (d, a)) (q := (c, a')) hf hg (fun y x => ?_)
    have e : tensorHom y x = via (alongB c A) x ⋄ₛ via (alongA C a) y := by
      point_spine_rw [via_alongB, via_alongA, mul_tensorHom, ident_mul, mul_ident]
    rw [e]
    exact h (x, y)
  · intro y z
    change via (alongB c B) y ⋄ₛ _ ⋄ₛ via (C ◁ t) (via (alongA C a) z) =
      Grassmann.map (β_ _ _).hom (pair y z)
    point_spine_rw [via_alongB, via_alongA, via_whiskerLeft, squareHom_alongB, ident_mul,
      mul_tensorHom, via_ident, mul_ident, map_braiding]

end BaseChange

end

end OAI.CategoryTheory.DG

/-! A formula for derived Beck-Chevalley. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann DGModule _root_.CategoryTheory.Limits

variable {A X Y Z : DG.DGCat} {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}

namespace BaseChange

variable (w : CommSq s t u v)

def collapse (x : X.Obj) (y : Y.Obj) :
    balancedTensor ((graph t).row y) (restrict s (DGModule.corep x)) ⟶ Z.homComplex (u.obj x)
      (v.obj y) :=
  balancedTensor.leg (along w y) x

lemma collapse_balancedPair (x y a h k) :
    Grassmann.map (collapse w x y) (balancedPair ((graph t).row y) (restrict s (DGModule.corep x)) a
        h k) =
      via v h ⋄ₛ squareHom w a ⋄ₛ via u k := by
  unfold collapse; point_spine_rw [balancedTensor.leg_balancedPair, send_along, graph_row, Grassmann.mul_assoc]

/-- Conjugate the unit at a representable. -/
def representableMap (x : X.Obj) :
    restrict s (corep x) ⟶ restrict t (restrict v (corep (u.obj x))) :=
  (pull s).map (corepMapOver u x) ≫ restrictCast w.w (corep (u.obj x))

lemma send_yArrow (f : A ⟶ X) (a b k) :
    send (corepMapOver f a) b k = via f k := rfl

lemma send_representableMap (x a k) :
    send (representableMap w x) a k = squareHom w a ⋄ₛ via u k := by
  unfold representableMap squareHom
  point_spine_rw [send_comp, send_pull_map, send_yArrow, send_swap, act_y]

lemma collapse_eq (x y) :
    collapse w x y = adjunctLeg (representableMap w x) y :=
  balancedTensor.ext
    (by point_spine_rw [collapse_balancedPair, adjunctLeg_balancedPair, act_restrict, send_representableMap, act_y])

lemma representableMap_universalArrow (x : X.Obj) :
    UniversalArrow (derivedRestrict t) (square w (ho (corepMapOver u x))) ↔
      ∀ y, balancedTensor.IsDerivedTensor (collapse w x y) := by
  erw [square_ho]
  simp_rw [collapse_eq]
  exact universalArrow_iff_isDerivedTensor (representableMap w x)

lemma along_universalArrow (y : Y.Obj) :
    UniversalArrow (derivedRestrict (opp.map s)) (ho (along w y)) ↔
      ∀ x, balancedTensor.IsDerivedTensor (collapse w x y) :=
  balancedTensor.universalArrow_iff_leg (along w y)

end BaseChange

open BaseChange
namespace BeckChevalley

lemma isDerivedTensor (bc : BeckChevalley s t u v) (x y) :
    balancedTensor.IsDerivedTensor (collapse bc.sq x y) :=
  (representableMap_universalArrow bc.sq x).mp (bc.exact (universalArrow_corep u x)) y

variable (w : CommSq s t u v)

lemma iff_along :
    BeckChevalley s t u v ↔ ∀ y, UniversalArrow (derivedRestrict (opp.map s)) (ho (along w y)) := by
  constructor
  · exact fun bc y => (along_universalArrow w y).mpr (fun x => bc.isDerivedTensor x y)
  · intro h
    apply of_projCof w
    intro M m
    rw [square_ho]
    apply (universalArrow_iff_isDerivedTensor (adjunct w M)).mpr
    intro y
    have e : adjunctLeg (adjunct w M) y = balancedTensor.compare (along w y) M :=
      mate_formula w M y
    rw [e]
    exact balancedTensor.isDerivedTensor_compare _ (h y) m

lemma iff_isDerivedTensor :
    BeckChevalley s t u v ↔ ∀ x y, balancedTensor.IsDerivedTensor (collapse w x y) := by
  simp_rw [iff_along w, along_universalArrow]; exact forall_comm

lemma of_y (h : ∀ x, UniversalArrow (derivedRestrict t) (square w (ho (corepMapOver u x)))) :
    BeckChevalley s t u v :=
  (iff_isDerivedTensor w).mpr fun x => (representableMap_universalArrow w x).mp (h x)

end BeckChevalley

namespace DGModule

lemma universalArrow_post_weakEq {F : A ⟶ X}
    {M : DGModule A} {N P : DGModule X} {q : N ⟶ P} (wq : WeakEq q)
    (f : M ⟶ restrict F N) :
    UniversalArrow (derivedRestrict F) (ho (f ≫ (pull F).map q)) ↔ UniversalArrow
      (derivedRestrict F) (ho f) := by
  have := wq.isIso
  rw [ho_comp, ← derivedRestrict_ho]
  constructor
  · intro h
    have k := h.post (inv (ho q))
    rw [Category.assoc, ← HoAction.comp, IsIso.hom_inv_id, HoAction.id, Category.comp_id] at k
    exact k
  · exact fun h => h.post _

end DGModule

namespace BaseChange

abbrev represent (t : A ⟶ Y) (y : Y.Obj) : DGModule (opp.obj A) :=
  restrict (opp.map t) (DGModule.corep (A := opp.obj Y) y)

def repIso (t : A ⟶ Y) (y : Y.Obj) :
    (graph t).row y ≅ represent t y :=
  assembleIso _ _ (fun _ => Iso.refl _) (by
    intro a b x k
    obtain ⟨x, rfl⟩ := op_bijective.surjective x
    simp only [Iso.refl_hom, Grassmann.map_id]
    change op (act ((graph t).row y) (op x) k) =
      act (restrict (opp.map t) (DGModule.corep (A := opp.obj Y) y)) (op x) (op k)
    point_spine_rw [act_restrict, act_y, graph_row, op_mul, via_opp_op])

lemma send_repIso (t : A ⟶ Y) (y a k) :
    send (repIso t y).hom a k = op k :=
  Grassmann.map_id k

lemma transportHom_opp {f g : A ⟶ Z} (e : f = g) (a) :
    op (transportHom e a) = transportHom (congrArg (fun h => opp.map h) e.symm) a := by
  subst g
  rw [transportHom_rfl, transportHom_rfl, op_ident]
  rfl

variable (w : CommSq s t u v)

lemma squareHom_opp (a) :
    op (squareHom w a) = squareHom (w.map opp).flip a :=
  transportHom_opp w.w a

lemma along_representableMap (y : Y.Obj) :
    along w y ≫ (pull (opp.map s)).map (repIso u (v.obj y)).hom =
      (repIso t y).hom ≫ representableMap (w.map opp).flip y :=
  send_ext (by point_spine_rw [send_comp,send_pull_map,send_repIso,send_along,send_representableMap,
    op_mul, via_opp_op, squareHom_opp])

lemma along_opp (y : Y.Obj) :
    UniversalArrow (derivedRestrict (opp.map s)) (ho (along w y)) ↔
      UniversalArrow (derivedRestrict (opp.map s))
       (square (w.map opp).flip (ho (corepMapOver (opp.map v) y))) := by
  rw [← universalArrow_post_weakEq (WeakEq.iso (repIso u (v.obj y)).hom), along_representableMap,
      square_ho]
  exact universalArrow_pre_weakEq (WeakEq.iso (repIso t y).hom)
    (representableMap (w.map opp).flip y)

end BaseChange

namespace BeckChevalley

lemma toOpp (bc : BeckChevalley s t u v) :
    BeckChevalley (opp.map t) (opp.map s) (opp.map v) (opp.map u) :=
  of_y (bc.sq.map opp).flip fun y =>
    (along_opp bc.sq y).mp ((iff_along bc.sq).mp bc y)

lemma ofOpp (bc : BeckChevalley (opp.map t) (opp.map s) (opp.map v) (opp.map u)) :
    BeckChevalley s t u v := by
  have w : CommSq s t u v :=
    ⟨opp.map_injective (by rw [opp.map_comp, opp.map_comp, bc.sq.w])⟩
  exact (iff_along w).mpr fun y =>
    (along_opp w y).mpr (bc.exact (universalArrow_corep (opp.map v) y))

end BeckChevalley

end

end OAI.CategoryTheory.DG

/-! Postcompose a `BeckChevalley` square. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann DGModule _root_.CategoryTheory.Limits

namespace balancedTensor

lemma IsDerivedTensor.post_weakEq_iff {A : DG.DGCat} {M : DGModule (opp.obj A)} {N : DGModule A}
    {Z W : Cochain} {f : balancedTensor M N ⟶ Z} (hf : IsDerivedTensor f) (g : Z ⟶ W) :
    IsDerivedTensor (f ≫ g) ↔ WeakEq g := by
  rw [IsDerivedTensor, ← Category.assoc]
  exact WeakEq.right hf

end balancedTensor

variable {A X Y Z W : DG.DGCat} {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}

namespace BaseChange

lemma append (w : CommSq s t u v) (k : Z ⟶ W) :
    CommSq s t (u ≫ k) (v ≫ k) :=
  ⟨by rw [← Category.assoc, w.w, Category.assoc]⟩

lemma via_transportHom {f g : A ⟶ Z} (e : f = g) (k : Z ⟶ W) (a) :
    via k (transportHom e a) = transportHom (congrArg (· ≫ k) e) a := by
  subst g
  rw [transportHom_rfl, transportHom_rfl, via_ident]; rfl

lemma via_squareHom (w : CommSq s t u v) (k : Z ⟶ W) (a) :
    via k (squareHom w a) = squareHom (append w k) a :=
  via_transportHom w.w k a

private lemma point_via (k : Z ⟶ W) (x y z) :
    Grassmann.map (viaHom k x y) z = via k z := rfl

lemma collapse_append (w : CommSq s t u v) (k : Z ⟶ W) (x y) :
    collapse (append w k) x y = collapse w x y ≫ viaHom k _ _ :=
  balancedTensor.ext
    (by point_spine_rw [Grassmann.map_comp, collapse_balancedPair, point_via, via_mul, via_comp, via_squareHom])

end BaseChange

open BaseChange
namespace BeckChevalley

/-- The upper square has `BeckChevalley`. -/
lemma post_iff_pairs (bc : BeckChevalley s t u v) (k : Z ⟶ W) :
    BeckChevalley s t (u ≫ k) (v ≫ k) ↔
      ∀ x y, (k.map (u.obj x) (v.obj y)).QuasiIso := by
  rw [iff_isDerivedTensor (append bc.sq k)]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [collapse_append]
  exact (bc.isDerivedTensor x y).post_weakEq_iff (viaHom k _ _)

lemma back_post (w : CommSq s t u v) (k : Z ⟶ W)
    (ff : ∀ x y, (k.map (u.obj x) (v.obj y)).QuasiIso)
    (bc : BeckChevalley s t (u ≫ k) (v ≫ k)) :
    BeckChevalley s t u v := by
  rw [iff_isDerivedTensor w]
  intro x y
  rw [← balancedTensor.isDerivedTensor_post _ (show WeakEq (viaHom k (u.obj x) (v.obj y)) from ff x
        y),
      ← collapse_append]
  exact bc.isDerivedTensor x y

end BeckChevalley

end

end OAI.CategoryTheory.DG

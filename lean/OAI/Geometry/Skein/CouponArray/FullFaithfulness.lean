import OAI.Geometry.Skein.CouponArray.BarAlgebra
import OAI.Geometry.Skein.CouponArray.DecorationAction
import OAI.Geometry.Skein.CouponArray.MarkedContexts
import OAI.Geometry.Skein.SpatialAlgebra.ArrayDiagram

/-!
Passing from a bar algebra to its marked array diagram is fully faithful. Maps are determined by
their values at single cells.
-/

/-! A `BarAlgebra` determines a strong `MarkedDiagram` on any `MarkedArrays`. -/

namespace OAI.Geometry.Skein.CouponArray.Comparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory

universe w
variable {v : ArrayAction} {H : Decoration} {P Q : Topology.Prism}
variable {x y z : MarkedArrays v H} {F : LaxLabels.{w} MarkedDG}

variable (A : BarAlgebra v)

abbrev factors (x : MarkedArrays v H) (i : x.Cells) : MarkedDG :=
  A.cat (x.layoutFamily.edgeColor i)

abbrev tensor (x : MarkedArrays v H) : IndexedTensor (factors A x) :=
  IndexedTensor.choose _

abbrev erase (x : MarkedArrays v H) (i : x.Cells) :
    ObjectFamily (x.color i) ≃ ObjectFamily (x.layoutFamily.edgeColor i) :=
  H.forgetDecoration.objectFamily

private def markedTensor (x : MarkedArrays v H) :
    PointedDiagram ((MarkedArrays.cellIndex v H).mark x) MarkedDG :=
  (tensor A x).pointedDiagram (fun i hi => (factors A x i).point (erase x i (x.mark i hi)))

private lemma markedTensor_strong (x : MarkedArrays v H) : (markedTensor A x).Strong :=
  IndexedTensor.strong_pointedDiagram ..

def inputMap (f : x ⟶ y) (j : y.arrayFamily.idx) (k : Cell (x.arrayFamily.dim (f.arrayMap.src j))) :
    SupportedMap (tensor A x).diagram (A.cat ((x.layoutFamily.edgeColor ⟨f.arrayMap.src j, k⟩).pull
          f.base)) :=
  ((tensor A x).var ⟨_, k⟩).post (A.pull _ f.base)

lemma disjointUses (f : x ⟶ y) (j) : SupportedMap.DisjointSupports (inputMap A f j) := by
  intro k k' ne
  exact Set.disjoint_singleton.mpr (fun e => ne (by cases e; rfl))

def cellMap (f : x ⟶ y) (j : y.Cells) : SupportedMap (tensor A x).diagram (factors A y j) :=
  (cellTensor A.toEnhancedFamily (x.layoutFamily.pull f.base (f.arrayMap.src j.1))).substitute _
    (disjointUses A f j.1) (A.barAction (f.actsOn.atBar j.1) j.2)

lemma cellMap_scope (f : x ⟶ y) (j) :
    (cellMap A f j).support = (MarkedArrays.cellIndex v H).preimage f {j} := by
  ext i
  rw [MarkedSlots.preimage_single, cellMap, IndexedTensor.substitute_support, BarAlgebra.scope]
  simp only [Set.mem_iUnion, Set.mem_ofPred]
  exact ⟨fun ⟨k, p, e⟩ => ⟨k, p, e⟩, fun ⟨k, p, e⟩ => ⟨k, p, e⟩⟩

lemma cellMap_toArrow (f : x ⟶ y) (j) (a : ∀ i, F.obj (factors A x i)) :
    (cellMap A f j).evalLabels F a =
      (A.barAction (f.actsOn.atBar j.1) j.2).evalLabels F (fun k =>
        F.map (A.pull (x.layoutFamily.edgeColor ⟨f.arrayMap.src j.1,k⟩) f.base) (a ⟨_,k⟩)) := by
  rw [cellMap, SupportedMap.sub_evalLabels]
  simp only [inputMap, SupportedMap.post_evalLabels, SupportedMap.var_evalLabels]

lemma cellMap_actOnLabels (f : x ⟶ y) (j) (a : x.Cast) :
    (cellMap A f j).evalLabels MarkedDG.objectLabels (fun i => erase x i (a i)) =
      erase y j (f.actOnLabels a j) := by
  rw [cellMap_toArrow, A.obj]
  let slot (k) : x.Cells := ⟨f.arrayMap.src j.1, k⟩
  change v.mapNames (f.actsOn.atBar j.1)
    (fun k => (A.pull _ _).obj (erase x (slot k) (a (slot k)))) j.2 = _
  simp only [A.pull_obj]
  rfl

private lemma preserves_markedCell (f : x ⟶ y) (j) (hj : j ∈ y.M) :
    (markedTensor A x).fillMarked.substitute (cellMap A f j) =
      SupportedMap.ofPoint _ ((markedTensor A y).point j hj) := by
  apply SupportedMap.ext_eval
  intro F a
  rw [SupportMap.substitute_eval, SupportedMap.ofPoint_eval]
  have e : (cellMap A f j).evalLabels F (fun i => F.labelOfObj (erase x i (x.fill i))) =
      F.labelOfObj (X := factors A y j) (erase y j (y.mark j hj)) := by
    rw [SupportedMap.evalLabels_constObj, cellMap_actOnLabels, f.fits_actOnLabels x.fits j hj]
  apply Eq.trans _ e
  apply (tensor A x).eval_congr
  rw [cellMap_scope]
  intro i hi
  have mi := f.locked (((MarkedArrays.cellIndex v H).preimage_single f i j).mp hi) hj
  rw [IndexedTensor.input_var, x.fits i mi, ← SupportMap.substitute_eval]
  change ((markedTensor A x).fillMarked.substitute ((markedTensor A x).var i)).eval a = _
  rw [PointedDiagram.fillMarked_var _ _ mi, SupportedMap.ofPoint_eval]
  rfl

lemma cellMap_inert (f : x ⟶ y) {i j} (p : f.arrayMap.hit i j)
    (s : (f.arrayMap.bar j.1).Inert)
    (e : (x.layoutFamily.edgeColor i).pull f.base = y.layoutFamily.edgeColor j) :
    cellMap A f j = ((tensor A x).var i).post
      (A.pull _ f.base ≫ eqToHom (congrArg A.cat e)) := by
  rcases p with ⟨k, p, rfl⟩
  apply SupportedMap.ext_evalLabels
  intro F a
  rw [cellMap_toArrow, A.inert (f.actsOn.atBar j.1) _ _ s p e,
    SupportedMap.post_evalLabels, SupportedMap.var_evalLabels, SupportedMap.post_evalLabels, SupportedMap.var_evalLabels, F.map_comp]

lemma cellMap_step (x : MarkedArrays v H) (r : P ⟶ x.prism) (i) :
    cellMap A (x.step r) i = ((tensor A x).var i).post (A.pull _ r) := by
  rw [cellMap_inert A (x.step r) ((ArrayMap.id_hit i i).mpr rfl) .id rfl]
  erw [eqToHom_refl, comp_id]
  rfl

lemma cellMap_id (x : MarkedArrays v H) (i) :
    cellMap A (𝟙 x) i = (tensor A x).var i := by
  change cellMap A (x.step (𝟙 _)) i = _
  rw [cellMap_step, A.pull_id]
  apply SupportedMap.ext_eval; intros; simp

lemma cellMap_comp (f : x ⟶ y) (g : y ⟶ z) (j) (d) :
    cellMap A (f ≫ g) j = (tensor A y).substitute (cellMap A f) d (cellMap A g j) := by
  apply SupportedMap.ext_evalLabels
  intro F a
  rw [cellMap_toArrow, SupportedMap.sub_evalLabels, cellMap_toArrow]
  let p := f.actsOn.atBar (g.arrayMap.src j.1)
  have pf := p.pull g.base
  erw [A.seq pf (g.actsOn.atBar j.1) (A.disjointUses pf) j.2, SupportedMap.sub_evalLabels]
  congr 1
  funext i
  erw [cellMap_toArrow, (A.pull_barAction p g.base i).evalLabels]
  simp only [MarkedArrays.base_comp, A.pull_comp, F.map_comp]
  rfl

private lemma coherent (H : Decoration) :
    MarkedDiagram.Coherent (s := MarkedArrays.cellIndex v H) (markedTensor A)
      (markedTensor_strong A)
      (fun f j => cellMap A f j) where
  scope := cellMap_scope A
  point := preserves_markedCell A
  id := cellMap_id A
  comp := cellMap_comp A

def barDiagram (H : Decoration) : MarkedDiagram (MarkedArrays.cellIndex v H) MarkedDG :=
  .buildStrong _ _ _ (coherent A H)

lemma strong (H : Decoration) : (barDiagram A H).Strong :=
  markedTensor_strong A

lemma barDiagram_op (f : x ⟶ y) (j) : ((barDiagram A H).map f).op j = cellMap A f j :=
  MarkedDiagram.buildStrong_op ..

end

end OAI.Geometry.Skein.CouponArray.Comparison

/-! ## Maps of `MarkedArrays` readings -/

namespace OAI.Geometry.Skein.CouponArray.Comparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory

universe w
variable {v : ArrayAction} {H : Decoration} {P Q : Topology.Prism}

section
universe v' u
variable {C : Type u} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
variable {I : Type} [Finite I] {X X' : I → C} {Y Y' : C}

lemma sq_iff (q : SupportedMap (IndexedTensor.choose X).diagram Y)
    (r : SupportedMap (IndexedTensor.choose X').diagram Y')
    (f : ∀ i, X i ⟶ X' i) (g : Y ⟶ Y') :
    q.CommSquare r f g ↔ q.post g = (IndexedTensor.choose X').substitute
      (fun i => ((IndexedTensor.choose X).var i).post (f i))
      (fun _ _ n => Set.disjoint_singleton.mpr n) r := by
  unfold SupportedMap.CommSquare
  apply Iff.of_eq
  refine congrArg (fun s => q.post g = s) ?_
  apply SupportedMap.ext_evalLabels
  intro F a
  rw [SupportedMap.pre_evalLabels, SupportedMap.sub_evalLabels]
  simp only [SupportedMap.post_evalLabels, SupportedMap.var_evalLabels]

lemma unary {f : ∀ i, X i ⟶ X' i} {g : Y ⟶ Y'} {i}
    {u : X i ⟶ Y} {u' : X' i ⟶ Y'}
    (h : (((IndexedTensor.choose X).var i).post u).CommSquare
        (((IndexedTensor.choose X').var i).post u') f g) :
    u ≫ g = f i ≫ u' := by
  let v := (IndexedTensor.choose X).var i
  have e : v.post (u ≫ g) = v.post (f i ≫ u') := by
    apply SupportedMap.ext_evalLabels
    intro F a
    simpa only [v, SupportedMap.post_evalLabels, SupportedMap.var_evalLabels,
        F.map_comp] using h.evalLabels F a
  apply (cancel_epi ((IndexedTensor.choose X).singletonIso i).hom).mp
  exact eq_of_heq (SupportedMap.mk.inj e).2

end

variable {x y : MarkedArrays v H} {A B : BarAlgebra v}

lemma letter_sq (k : barDiagram A H ⟶ barDiagram B H) (f : x ⟶ y) (j) :
    (cellMap A f j).CommSquare (cellMap B f j) (fun i => k.singleton x i) (k.singleton y j) := by
  rw [sq_iff]
  have e := (k.compatible (strong B H)).op f j
  rw [barDiagram_op, barDiagram_op] at e
  exact e

lemma letter_obj_mark (k : barDiagram A H ⟶ barDiagram B H) (x : MarkedArrays v H) (i)
    (hi : i ∈ x.M) :
    (k.singleton x i).obj (erase x i (x.mark i hi)) = erase x i (x.mark i hi) :=
  congrArg (fun m => m.obj ()) ((k.compatible (strong B H)).point x i hi)

private lemma cellMap_sq (k : A ⟶ B) (f : x ⟶ y) (j) :
    (cellMap A f j).CommSquare (cellMap B f j)
      (fun i => k.app (x.layoutFamily.edgeColor i)) (k.app (y.layoutFamily.edgeColor j)) := by
  apply SupportedMap.CommSquare.of_evalLabels
  intro F a
  erw [cellMap_toArrow, cellMap_toArrow, (k.barAction_sq (f.actsOn.atBar j.1) j.2).evalLabels]
  congr 1
  funext i
  erw [← F.map_comp, ← F.map_comp, k.natural]

private lemma compatible (k : A ⟶ B) (H : Decoration) :
    MarkedDiagram.Compatible (A := barDiagram A H) (strong B H)
      (fun x i => k.app (x.layoutFamily.edgeColor i)) where
  point x i hi := MarkedDG.point_ext (k.obj _ _)
  op f j := by
    rw [barDiagram_op, barDiagram_op]
    exact (sq_iff ..).mp (cellMap_sq k f j)

private def map (k : A ⟶ B) (H : Decoration) : barDiagram A H ⟶ barDiagram B H :=
  MarkedDiagram.lift _ _ (compatible k H)

private lemma map_letter (k : A ⟶ B) (x : MarkedArrays v H) (i) :
    (map k H).singleton x i = k.app (x.layoutFamily.edgeColor i) :=
  MarkedDiagram.lift_singleton ..

def diagramFunctor (v : ArrayAction) (H : Decoration) :
    BarAlgebra v ⥤ MarkedDiagram (MarkedArrays.cellIndex v H) MarkedDG where
  obj A := barDiagram A H
  map k := map k H
  map_id A := by
    apply MarkedDiagram.Hom.singleton_ext (strong A H)
    intro x i
    rw [map_letter, MarkedDiagram.singleton_id]
    rfl
  map_comp {A B C} f g := by
    apply MarkedDiagram.Hom.singleton_ext (strong C H)
    intro x i
    rw [map_letter, MarkedDiagram.singleton_comp, map_letter, map_letter]
    rfl

lemma diagramFunctor_letter (k : A ⟶ B) (x : MarkedArrays v H) (i) :
    ((diagramFunctor v H).map k).singleton x i = k.app (x.layoutFamily.edgeColor i) :=
  map_letter k x i

end

end OAI.Geometry.Skein.CouponArray.Comparison

/-! ## Full faithfulness of the `MarkedArrays` reading -/

namespace OAI.Geometry.Skein.CouponArray.Comparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory

universe w
variable {v : ArrayAction} {H : Decoration} {P Q : Topology.Prism}
variable {a b : ArrayIdx} {A B : BarAlgebra v}

def singleArray (v : ArrayAction) (H : Decoration) (l : Layout P a) : MarkedArrays v H :=
  .bare v H P (.singleton a) (fun _ => l)

def inSingleArray (v : ArrayAction) (H : Decoration) (l : Layout P a) (i : Cell a) :
    (singleArray v H l).Cells :=
  ⟨ArrayFamily.only, i⟩

def singleMap {l : Layout P a} {l' : Layout P b}
    (f : DecoratedBar H P a b) (e : v.Acts f.bar l l') :
    singleArray v H l ⟶ singleArray v H l' :=
  MarkedArrays.toBare (singleArray v H l) (𝟙 _) (A := .singleton b)
    ⟨fun _ => ⟨ArrayFamily.only, f⟩⟩
    (ArrayMap.linear_of_injective (fun i j _ =>
      (ArrayFamily.singleton_idx_eq_only i).trans (ArrayFamily.singleton_idx_eq_only j).symm))
    (funext fun _ => e)

lemma cellMap_singleMap {l : Layout P a} {l' : Layout P b}
    (A : BarAlgebra v) (f : DecoratedBar H P a b) (e : v.Acts f.bar l l') (j)
    (F : LaxLabels.{w} MarkedDG) (n : ∀ i, F.obj (factors A (singleArray v H l) i)) :
    (cellMap A (singleMap f e) (inSingleArray v H l' j)).evalLabels F n =
      (A.barAction e j).evalLabels F (fun i => n (inSingleArray v H l i)) := by
  rw [cellMap_toArrow]
  congr 1
  funext i
  change F.map (A.pull (l.edgeColor i) (𝟙 P)) (n (inSingleArray v H l i)) = _
  rw [A.pull_id, F.map_id]

private lemma actsOn (x : MarkedArrays v H) (i : x.Cells)
    (l : Layout x.prism (1, 1)) (e : x.layoutFamily.edgeColor i =
        l.edgeColor ArrayFamily.unitCell) :
    v.ActsOn (.cell H x.prism i) x.layoutFamily (fun _ => l) := by
  let s := ArrayMap.cell H x.prism i
  have he := (v.line_select (x := x.layoutFamily) (f := s) rfl (ArrayMap.select_cell i)
    ((ArrayMap.cell_hit i i ArrayFamily.star).mpr rfl)).choose
  funext j
  obtain rfl := ArrayFamily.singleton_idx_eq_only j
  exact (v.single x.prism).injective (he.symm.trans e)

variable (k : barDiagram A H ⟶ barDiagram B H)

private lemma square (x : MarkedArrays v H) (i)
    (l : Layout x.prism (1, 1)) (e : x.layoutFamily.edgeColor i =
        l.edgeColor ArrayFamily.unitCell) :
    eqToHom (congrArg A.cat e) ≫ k.singleton (singleArray v H l) ArrayFamily.star =
      k.singleton x i ≫ eqToHom (congrArg B.cat e) := by
  let f : x ⟶ singleArray v H l := x.toBare (𝟙 _) _ (ArrayMap.linear_cell i) (actsOn x i l e)
  have p : f.arrayMap.hit i ArrayFamily.star := (ArrayMap.cell_hit i i _).mpr rfl
  have s : f.arrayMap.Select := ArrayMap.select_cell i
  have h := letter_sq k f ArrayFamily.star
  rw [cellMap_inert A f p (s _).1 e, cellMap_inert B f p (s _).1 e] at h
  erw [A.pull_id, B.pull_id, id_comp, id_comp] at h
  exact unary h

private def app (c : EdgeColor P) : A.cat c ⟶ B.cat c :=
  let l := ((v.single P).surjective c).choose
  have e : c = l.edgeColor ArrayFamily.unitCell := ((v.single P).surjective c).choose_spec.symm
  eqToHom (congrArg A.cat e) ≫ k.singleton (singleArray v H l) ArrayFamily.star ≫
    eqToHom (congrArg B.cat e.symm)

private lemma letter (x : MarkedArrays v H) (i) :
    k.singleton x i = app k (x.layoutFamily.edgeColor i) := by
  dsimp only [app]
  rw [← assoc, square, assoc, eqToHom_trans, eqToHom_refl, comp_id]
  exact ((v.single x.prism).surjective (x.layoutFamily.edgeColor i)).choose_spec.symm

private lemma obj (c : EdgeColor P) (n : ObjectFamily c) : (app k c).obj n = n := by
  obtain ⟨l, rfl⟩ := (v.single P).surjective c
  let y := singleArray v H l
  let x : MarkedArrays v H := { y with
    M := {ArrayFamily.star}
    mark := fun i (e : i = ArrayFamily.star) => e.symm ▸ ((erase y ArrayFamily.star).symm n) }
  have h := letter_obj_mark k x ArrayFamily.star rfl
  rw [letter] at h
  exact h

private lemma natural (c : EdgeColor P) (r : Q ⟶ P) :
    A.pull c r ≫ app k (c.pull r) = app k c ≫ B.pull c r := by
  obtain ⟨l, rfl⟩ := (v.single P).surjective c
  have h := letter_sq k ((singleArray v H l).step r) ArrayFamily.star
  rw [cellMap_step, cellMap_step] at h
  have e := unary h
  rw [letter, letter] at e
  exact e

private lemma respect {l : Layout P a} {l' : Layout P b} {f : BarFamily P a b}
    (e : v.Acts f l l') (j) :
    (A.barAction e j).CommSquare (B.barAction e j) (fun i => app k (l.edgeColor i))
      (app k (l'.edgeColor j)) := by
  apply SupportedMap.CommSquare.of_evalLabels
  intro F n
  have h := (letter_sq k (singleMap (.plain H f) e) (inSingleArray v H l' j)).evalLabels F
    (fun i => n i.2)
  simp only [letter, cellMap_singleMap] at h
  exact h

private def ofDiagram : A ⟶ B where
  app := app k
  obj := obj k
  natural := natural k
  barAction_sq := respect k

instance : (diagramFunctor v H).Full where
  map_surjective {A B} k := by
    refine ⟨ofDiagram k, MarkedDiagram.Hom.singleton_ext (strong B H) ?_⟩
    intro x i
    exact (diagramFunctor_letter _ _ _).trans (letter k x i).symm

instance : (diagramFunctor v H).Faithful where
  map_injective {A B f g} h := by
    apply BarAlgebra.Hom.ext
    intro P c
    obtain ⟨l, rfl⟩ := (v.single P).surjective c
    have e := congrArg (fun m => m.singleton (singleArray v H l) ArrayFamily.star) h
    rw [diagramFunctor_letter, diagramFunctor_letter] at e
    exact e

end

end OAI.Geometry.Skein.CouponArray.Comparison

namespace OAI.Geometry.Skein.CouponArray.Comparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory

universe w
variable {v : ArrayAction} {H : Decoration} {P Q : Topology.Prism}

section
variable {I : Type} [Finite I] {X : I → MarkedDG}
variable (b : IndexedTensor X)

omit [Finite I] in
private lemma get_inj (x y : MarkedDG.objectLabels.Input b.diagram) (s)
    (e : x.get s = y.get s) (i) (hi : i ∈ s) :
    (b.var i).eval x = (b.var i).eval y := by
  have a := congrArg (MarkedDG.objectLabels.map (b.diagram.decompose (.singleton hi))) e
  rw [x.decompose, y.decompose] at a
  exact congrArg (MarkedDG.objectLabels.map (b.singletonIso i).hom) (congrArg Prod.fst a)

private lemma get_surj (n : ∀ i, (X i).Obj) (s : Set I) :
    Function.Surjective (fun a => (b.input (F := MarkedDG.objectLabels) a).get s) := by
  classical
  induction s using (wellFounded_lt (α := Set I)).induction with
  | h s ih =>
    intro z
    rcases Set.eq_empty_or_nonempty s with rfl|⟨i,hi⟩
    · exact ⟨n, MarkedDG.objectLabels.map_injective b.diagram.unit.hom rfl⟩

    have p := DisjointUnion.singleton hi
    have := b.strong p
    let uv := MarkedDG.objectLabels.map (b.diagram.decompose p) z
    obtain ⟨a, e⟩ := ih _ (Set.sdiff_singleton_ssubset.mpr hi) uv.2
    refine ⟨Function.update a i (MarkedDG.objectLabels.map (b.singletonIso i).hom uv.1),
      MarkedDG.objectLabels.map_injective (b.diagram.decompose p) ?_⟩
    rw [LaxLabels.Input.decompose]
    refine Prod.ext ?_ (Eq.trans ?_ e)
    · rw [b.get_singleton, b.input_var, Function.update_self, LaxLabels.map_hom_inv]
      rfl
    · change (b.input (F := MarkedDG.objectLabels) (Function.update a i
            (MarkedDG.objectLabels.map (b.singletonIso i).hom uv.1))).get (s \ {i}) =
        (b.input (F := MarkedDG.objectLabels) a).get (s \ {i})
      exact b.get_congr _ (by
        intro j hj
        rw [b.input_var, b.input_var, Function.update_of_ne (show j ≠ i from hj.2)])

end

variable (A : BarAlgebra v) {d e : MarkedContext v H}

private def labelsTuple (x : MarkedArrays v H) (n : x.Cast) :
    MarkedDG.objectLabels.Input (tensor A x).diagram :=
  (tensor A x).input (fun i => erase x i (n i))

private lemma labelsTuple_var (x : MarkedArrays v H) (n : x.Cast) (i) :
    ((tensor A x).var i).eval (labelsTuple A x n) = erase x i (n i) :=
  IndexedTensor.input_var ..

def labelAt (d : MarkedContext v H) (t : d.Tags) : ((barDiagram A H).splitDiagram.obj d).Obj :=
  (labelsTuple A d.base (d.assign t)).get d.subset

private lemma labelAt_names (d : MarkedContext v H) (n : d.base.Cast) :
    labelAt A d (d.selectedLabels n) = (labelsTuple A d.base n).get d.subset := by
  refine (tensor A d.base).get_congr _ ?_
  intro i hi
  rw [labelsTuple_var, labelsTuple_var]
  obtain ⟨k, rfl⟩ := d.selectedCell_exists hi
  exact congrArg _ (congrFun (d.names_assign (d.selectedLabels n)) k)

lemma bijective_labelAt (d : MarkedContext v H) : Function.Bijective (labelAt A d) := by
  constructor
  · intro a b e
    rw [← d.names_assign a, ← d.names_assign b]
    funext k
    have h := get_inj (tensor A d.base) _ _ d.subset e (d.selectedCell k) (d.in_selectedCell k)
    rw [labelsTuple_var, labelsTuple_var] at h
    exact (erase _ _).injective h
  · intro z
    obtain ⟨n, e⟩ := get_surj (tensor A d.base)
      (fun i => erase d.base i (d.base.fill i)) d.subset z
    exact ⟨d.selectedLabels (fun i => (erase d.base i).symm (n i)), (labelAt_names ..).trans e⟩

private lemma labelsTuple_restrict (d : MarkedContext v H) (t : d.Tags) (m : Set d.base.Cells)
    (marked : m ⊆ d.base.M) (outside : ∀ i ∈ m, i ∉ d.subset) :
    (((barDiagram A H).pointedDiagram d.base).fill m marked).act (labelsTuple A _ (d.assign t)) =
      labelsTuple A _ (d.assign t) := by
  apply (tensor A d.base).input_ext
  intro i
  rw [← SupportMap.substitute_eval]
  change ((PointedDiagram.fill _ _ _).substitute (((barDiagram A H).pointedDiagram d.base).var
        i)).eval _ = _
  by_cases h : i ∈ m
  · rw [PointedDiagram.fill_var_mem (hi := h), SupportedMap.ofPoint_eval,
      labelsTuple_var, d.assign_mark t (outside i h) (marked h)]
    rfl
  · rw [PointedDiagram.fill_var_notMem (hi := h)]
    rfl

private lemma labelsTuple_map {x y : MarkedArrays v H} (f : x ⟶ y) (n : x.Cast) :
    ((barDiagram A H).map f).supportMap.act (labelsTuple A x n) = labelsTuple A y
      (f.actOnLabels n) := by
  apply (tensor A y).input_ext
  intro i
  rw [labelsTuple_var, ← SupportMap.substitute_eval]
  change (((barDiagram A H).map f).op i).eval _ = _
  rw [barDiagram_op]
  exact cellMap_actOnLabels A f i n

lemma labelAt_map {f : d ⟶ e} (h : Active f) (t : d.Tags) :
    ((barDiagram A H).splitDiagram.map h).obj (labelAt A d t) =
      labelAt A e (actOnObjects ((MarkedArrays.profileFunctor v H).map f) t) := by
  let g : (⟨d⟩ : ActiveCat (MarkedContext v H)) ⟶ ⟨e⟩ := ⟨f, h⟩
  have outside : ∀ i ∈ (MarkedArrow.canonical g).omitted, i ∉ d.subset := fun _ i => i.2
  rw [MarkedContext.act_active f t h, labelAt_names]
  change MarkedDG.objectLabels.map ((barDiagram A H).activeCatMap g)
    ((labelsTuple A d.base (d.assign t)).get d.subset) = _
  erw [MarkedDiagram.activeCatMap, SupportMap.map_eval, MarkedDiagram.send, SupportMap.comp_act,
    labelsTuple_restrict A d t _ (MarkedArrow.canonical g).marked outside, labelsTuple_map]

  rfl

private lemma act_proj (d : MarkedContext v H) (t : d.Tags) (u) (h : u ⊆ d.subset) :
    actOnObjects ((MarkedArrays.profileFunctor v H).map (d.proj u h)) t =
      MarkedContext.selectedLabels ⟨d.base, u⟩ (d.assign t) := by
  funext l
  refine (MarkedContext.act_actOnLabels (d.proj u h) t (d.assign t) l (by intros; rw [d.names_assign])
    (fun i n p => False.elim (n ?_))).trans ?_
  · cases (ArrayMap.id_hit ..).mp p
    exact MarkedContext.in_selectedCell _ l
  · erw [MarkedArrays.Hom.actOnLabels_id]

lemma labelAt_split {w : MarkedContext v H} {p : d ⟶ e} {q : d ⟶ w} (c : Cuts p q) (t : d.Tags) :
    ((barDiagram A H).splitDiagram.split c).obj (labelAt A d t) =
      (labelAt A e (actOnObjects ((MarkedArrays.profileFunctor v H).map p) t),
        labelAt A w (actOnObjects ((MarkedArrays.profileFunctor v H).map q) t)) := by
  obtain ⟨u, h⟩ := c.fst
  obtain ⟨v', k⟩ := c.snd
  rw [act_proj, act_proj, labelAt_names, labelAt_names]
  exact (labelsTuple A d.base (d.assign t)).decompose ((MarkedArrays.cellIndex v H).disjointUnion c)

end

end OAI.Geometry.Skein.CouponArray.Comparison

namespace OAI.Geometry.Skein.CouponArray.Comparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory

universe w
variable {v : ArrayAction} {H : Decoration} {P Q : Topology.Prism}

open ArrayFamily Decoration
variable (v) (g : H.Plot P) (l : Layout P (1, 1))
variable {A : BarAlgebra v} {B : SpatialAlgebra.Algebra (Rectangles H)} {x y : MarkedArrays v H}

private def decorationMap : singleArray v H l ⟶ singleArray v H l :=
  singleMap ⟨.id .., fun _ => g⟩ (v.act_id l)

private lemma cellOp_decorationMap :
    (decorationMap v g l).cellOp star =
      decorateAt (singleArray v H l).color (fun _ => g) star := by
  apply Decoration.ext
  · erw [forgetDecoration_decorateAt (u := (singleArray v H l).color) (fun _ => g) star]
    change H.forgetDecoration.operation (MarkedArrays.Hom.cellOp (𝟙 (singleArray v H l)) star) = _
    erw [MarkedArrays.Hom.cellOp_id, DecorationMap.var]
    rfl
  · intro i hi _
    obtain rfl := unique_star i
    have p := ((decorationMap v g l).used star star).mp hi
    erw [v.decorationAt_cellOp (decorationMap v g l).actsOn p, decorationAt_decorateAt]
    rfl

private lemma componentAction_decorationMap (B : SpatialAlgebra.Algebra (Rectangles H)) :
    B.componentAction (decorationMap v g l) star =
      ((B.tensorInputs (singleArray v H l).color).var star).post (decorationAction B g _) := by
  apply SupportedMap.ext_evalLabels
  intro F a
  erw [Algebra.componentAction_toArrow, cellOp_decorationMap, decorateAt_toArrow,
    B.pull_id, F.map_id, SupportedMap.post_evalLabels, SupportedMap.var_evalLabels]
  rfl

private lemma cellMap_decorationMap (A : BarAlgebra v) :
    cellMap A (decorationMap v g l) star =
      ((tensor A (singleArray v H l)).var star).post (𝟙 _) := by
  change cellMap A (𝟙 (singleArray v H l)) star = _
  rw [cellMap_id]
  apply SupportedMap.ext_eval; intros; simp

variable {v}

private lemma singleton_commSquare (k : barDiagram A H ⟶ B.contextAction v) (f : x ⟶ y) (j) :
    (cellMap A f j).CommSquare (B.componentAction f j) (fun i => k.singleton x i)
      (k.singleton y j) := by
  rw [sq_iff]
  have e := (k.compatible (B.strong_contextAction v)).op f j
  rw [barDiagram_op, Algebra.contextAction_op] at e
  exact e

lemma decorationInvariant (k : barDiagram A H ⟶ B.contextAction v) [IsIso k] :
    DecorationInvariant B := by
  intro P g c
  obtain ⟨a, rfl⟩ := H.trivialDecoration.color.surjective c
  obtain ⟨l, rfl⟩ := (v.single P).surjective a
  have e := singleton_commSquare k (decorationMap v g l) star
  rw [cellMap_decorationMap, componentAction_decorationMap] at e
  have := (MarkedDiagram.isIso_iff (strong A H) (B.strong_contextAction v) k).mp inferInstance
  erw [← cancel_epi (k.singleton (singleArray v H l) star), ← unary e, id_comp, comp_id]

end

end OAI.Geometry.Skein.CouponArray.Comparison

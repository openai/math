import OAI.CategoryTheory.DG.DiagonalComparison
import OAI.CategoryTheory.DG.GrassmannH.Basic

/-!
Module actions on cohomology classes are compatible with changes of diagrams and cocone lifts.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Function

universe v v' u u'

section

namespace DerivedHom

variable {A : DG.DGCat} {P Q R : DGModule A} {a : A.Obj}

private theorem ev (a : A.Obj) : Homotopical (DGModule.ev a) :=
  fun _ _ _ h => h a

def mapModuleH (f : DerivedHom P Q) (x : GrassmannH (P.C a)) : GrassmannH (Q.C a) :=
  GrassmannH.map (homology ((ev a).map f)) x

theorem mapModuleH_comp (f : DerivedHom P Q) (g : DerivedHom Q R) (x : GrassmannH (P.C a)) :
    mapModuleH (f ≫ g) x = mapModuleH g (mapModuleH f x) := by
  rw [mapModuleH, Homotopical.map_comp]
  exact Grassmann.ext fun _ => homology_comp ..

theorem mapModuleH_id (x : GrassmannH (P.C a)) : mapModuleH (𝟙 _) x = x := by
  rw [mapModuleH, Homotopical.map_id]
  exact Grassmann.ext fun s => homology_id (X := P.C a) (Grassmann.coeff s x)

theorem mapModuleH_ho (f : P ⟶ Q) (x : GrassmannH (P.C a)) :
    mapModuleH (ho f) x = GrassmannH.arrow (f.app a) x := by
  rw [mapModuleH, Homotopical.map_ho, homology_ho]
  rfl

theorem mapModuleH_pull {B : DG.DGCat} (f : B ⟶ A) (g : DerivedHom P Q)
    {b : B.Obj} (x : GrassmannH (P.C (f.obj b))) :
    mapModuleH ((DGModule.homotopical_pull f).map g) (a := b) x = mapModuleH g x := by
  have : (ev b).map ((DGModule.homotopical_pull f).map g) = (ev _).map g :=
    ((DGModule.homotopical_pull f).hoAction.trans (ev b).hoAction).same (ev _).hoAction
      (fun h => by simp only [HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.map_ho]; rfl) g
  unfold mapModuleH
  rw [this]

end DerivedHom

variable {V W U : Type}
  {j : V → W} {k : W → U}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {D : AlgebraDiagram U DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
  {K K' K'' : AlgebraRep A} {L L' : AlgebraRep B} {T : AlgebraRep D}

  {x : VertexString V} {i : (A.obj x).Obj}

abbrev AlgebraRep.HElement (K : AlgebraRep A) (x : VertexString V) (i : (A.obj x).Obj) :=
  GrassmannH ((K.obj x).C i)

namespace AlgebraRep.Map

abbrev mapH (c : Map a K L) (s : K.HElement x i) :
    L.HElement (x.relabel j) ((a.app x).obj i) :=
  GrassmannH.arrow ((c.app x).app i) s

theorem mapH_comp (c : Map a K L) (d : Map b L T) (s : K.HElement x i) :
    (c.comp d).mapH s = d.mapH (c.mapH s) :=
  GrassmannH.arrow_comp ..

theorem mapH_refl (s : K.HElement x i) : K.refl.mapH s = s :=
  GrassmannH.arrow_id s

theorem Quasi.mapH_bijective {c : Map a K L} (h : c.Quasi) :
    Bijective (c.mapH (x := x) (i := i)) :=
  (GrassmannH.arrow_bij _).mpr (h x i)

theorem mapH_resMap (a : AlgebraDiagram.Map j A B) (s : (L.res a).HElement x i) :
    (L.resMap a).mapH s = s :=
  GrassmannH.arrow_id s

theorem Same.mapH_heq {j' : V → W} {a' : AlgebraDiagram.Map j' A B}
    {c : Map a K L} {c' : Map a' K L} (e : c.Same c') (s : K.HElement x i) :
    HEq (c.mapH s) (c'.mapH s) := by
  cases e
  rfl

end AlgebraRep.Map

namespace WeakZigzag

def transportH (p : WeakZigzag K K') (s : K.HElement x i) : K'.HElement x i :=
  DerivedHom.mapModuleH (AlgebraRep.evaluationIso p x).hom s

private theorem transportH_def (p : WeakZigzag K K') (s : K.HElement x i) :
    p.transportH s = DerivedHom.mapModuleH ((AlgebraRep.ev_homotopical A x).map p.iso.hom) s :=
  rfl

theorem transportH_refl (s : K.HElement x i) : WeakZigzag.refl.transportH s = s := by
  change DerivedHom.mapModuleH ((AlgebraRep.ev_homotopical A x).map (𝟙 _)) s = s
  rw [Homotopical.map_id, DerivedHom.mapModuleH_id]

theorem transportH_append (p : WeakZigzag K K') (q : WeakZigzag K' K'') (s : K.HElement x i) :
    (p.append q).transportH s = q.transportH (p.transportH s) := by
  rw [transportH_def, iso_append, Iso.trans_hom, Homotopical.map_comp, DerivedHom.mapModuleH_comp]
  rfl

theorem symm_transportH (p : WeakZigzag K K') (s : K'.HElement x i) :
    p.transportH (p.symm.transportH s) = s := by
  rw [transportH_def, transportH_def, ←DerivedHom.mapModuleH_comp, ←Homotopical.map_comp, iso_symm,
    Iso.symm_hom, Iso.inv_hom_id, Homotopical.map_id, DerivedHom.mapModuleH_id]

theorem transportH_forward {f : K ⟶ K'} (h : WeakEq f) (s : K.HElement x i) :
    (WeakZigzag.forward h).transportH s = f.mapH s := by
  rw [transportH_def, iso_forward, WeakEq.isoHo_hom, Homotopical.map_ho, DerivedHom.mapModuleH_ho]
  rfl

end WeakZigzag

namespace AlgebraRep

def CommutesOnH (c : Map a K L) (c' : Map a K' L') (p : WeakZigzag K K') (q : WeakZigzag L L') :=
  ∀ ⦃x i⦄ (s : K.HElement x i), c'.mapH (p.transportH s) = q.transportH (c.mapH s)

theorem ZigzagSquare.commutesOnH {c : Map a K L} {c' : Map a K' L'}
    {p : WeakZigzag K K'} {q : WeakZigzag L L'}
    (h : ZigzagSquare c c' p q) : CommutesOnH c c' p q := by
  intro x i s
  have e := congrArg (fun f => DerivedHom.mapModuleH f s) (h.read x)
  dsimp only at e
  rw [DerivedHom.mapModuleH_comp, DerivedHom.mapModuleH_comp, DerivedHom.mapModuleH_pull,
      DerivedHom.mapModuleH_ho, DerivedHom.mapModuleH_ho] at e
  exact e

end AlgebraRep

end

variable {D : ColorQuiver} {E : ColorQuiver} {F : ColorQuiver}
  {r : D.Map E} {s : E.Map F}
  {A : AlgebraFamily D} {B : AlgebraFamily E} {C : AlgebraFamily F}
  {K K' K'' : AlgebraRepFamily A} {L L' : AlgebraRepFamily B} {T : AlgebraRepFamily C}

namespace AlgebraRepFamily.Map

variable {A₀ : AlgebraFamily D} {B₀ : AlgebraFamily E}
  {g : A₀.Hom A} {h : B₀.Hom B}
  {a : A.Map r B} {a₀ : A₀.Map r B₀}

theorem restrictSquare_mapH (c : Map a K L) (w : g.comp a = a₀.comp h)
    {i : D.Index} {x} {z} (s : ((K.res g).obj i).HElement x z) :
    HEq (((c.restrictSquare w).app i).mapH s)
      ((c.app i).mapH (x := x) (i := ((g.app i).app x).obj z) s) := by
  have e := (c.restrictSquare_agree w i).same.mapH_heq s
  change HEq
    ((((c.restrictSquare w).app i).comp ((L.obj _).resMap (h.app _))).mapH s)
    (((((K.obj i).resMap (g.app i)).comp (c.app i))).mapH s) at e
  rw [AlgebraRep.Map.mapH_comp, AlgebraRep.Map.mapH_comp, AlgebraRep.Map.mapH_resMap,
      AlgebraRep.Map.mapH_resMap] at e
  exact e

end AlgebraRepFamily.Map

end

end OAI.CategoryTheory.DG

/-! ## Action on cohomological elements -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

open GrassmannH

namespace GrassmannH

open BigradedDG

variable {A B : Cochain} {f : A ⟶ B}

abbrev back (h : WeakEq f) : GrassmannH B → GrassmannH A :=
  map ((Morita.CohomologyMap.ofMap f).inv ((map_bij _).mp ((arrow_bij f).mpr h)))

lemma arrow_back (h : WeakEq f) (b : GrassmannH B) :
    arrow f (back h b) = b := by
  apply Grassmann.ext; intro t
  simp only [arrow, back, coeff_map, Morita.CohomologyMap.apply_inv]

end GrassmannH

namespace DerivedHom

variable {A B : DG.DGCat} {f : A ⟶ B} {P : DGModule A} {Q : DGModule B} {a : A.Obj}

abbrev mapModuleHOver (g : DerivedHom P (DGModule.restrict f Q)) (x : GrassmannH (P.C a)) :
    GrassmannH (Q.C (f.obj a)) :=
  let w := mapModuleH g (a := a) x
  w

variable {P' : DGModule A}

lemma mapModuleH_hom_inv_eq (i : Ho.of P ≅ Ho.of P') (x : GrassmannH (P.C a)) :
    mapModuleH i.inv (mapModuleH i.hom x) = x := by
  rw [← mapModuleH_comp, i.hom_inv_id, mapModuleH_id]

lemma mapModuleH_inv_hom_eq (i : Ho.of P ≅ Ho.of P') (x : GrassmannH (P'.C a)) :
    mapModuleH i.hom (mapModuleH i.inv x) = x := by
  rw [← mapModuleH_comp, i.inv_hom_id, mapModuleH_id]

lemma mapModuleH_bij_of_iso (g : DerivedHom P P') [IsIso g] :
    Function.Bijective (mapModuleH g (a := a)) :=
  ⟨Function.LeftInverse.injective (mapModuleH_hom_inv_eq (asIso g)),
    Function.RightInverse.surjective (mapModuleH_inv_hom_eq (asIso g))⟩

end DerivedHom

variable {V W : Type} {j : V → W}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat}
  {a : AlgebraDiagram.Map j A B}
  {K : AlgebraRep A} {L : AlgebraRep B}
  {X : ModuleDiagram A} {Y : ModuleDiagram B}
  {c : AlgebraRep.Map a K L} {f : ModuleDiagram.Map a X Y}
  {M : ModuleRep K X} {N : ModuleRep L Y}

variable {x : VertexString V} {i : (A.obj x).Obj}
  {u : (X.atVertex x.finalColor).Obj} {v : (X.atVertex x.initial).Obj}

/-! ## Action -/

namespace ModuleRep

abbrev HElement (M : ModuleRep K X) (p : V) (m : (X.atVertex p).Obj) :=
  GrassmannH ((M.atVertex p).C m)

/-- The raw action relation. -/
def Carries (M : ModuleRep K X) (s : X.ActionInput x i u v)
    (a : K.HElement x i) (b : M.HElement _ u) (d : M.HElement _ v) : Prop :=
  ∃ w, arrow (M.splitAt s) w = pair a b ∧ arrow (M.actEdgeAt s) w = d

lemma Carries.unique (h : M.Segal) {s : X.ActionInput x i u v} {a b d d'}
    (hd : M.Carries s a b d) (hd' : M.Carries s a b d') : d = d' := by
  obtain ⟨w, hw, rfl⟩ := hd
  obtain ⟨w', hw', rfl⟩ := hd'

  have ww := ((arrow_bij _).mpr (h.splitAt_weakEq s)).injective (hw.trans hw'.symm)
  rw [ww]

end ModuleRep

namespace SegalRep

abbrev HElement (P : SegalRep K X) (p : V) (m : (X.atVertex p).Obj) :=
  P.raw.HElement p m

variable (P : SegalRep K X)

def actOnH (s : X.ActionInput x i u v) (a : K.HElement x i) (b : P.HElement _ u) : P.HElement _ v :=
  arrow (P.raw.actEdgeAt s) (back (P.segal.splitAt_weakEq s) (pair a b))

lemma carries_actOnH (s : X.ActionInput x i u v) (a b) :
    P.raw.Carries s a b (P.actOnH s a b) :=
  ⟨_, arrow_back (P.segal.splitAt_weakEq s) _, rfl⟩

lemma actOnH_eq {s : X.ActionInput x i u v} {a : K.HElement x i} {b : P.HElement _ u}
    {d : P.HElement _ v} (h : P.raw.Carries s a b d) :
    P.actOnH s a b = d :=
  (P.carries_actOnH s a b).unique P.segal h

end SegalRep

/-! ## Naturality -/

namespace ModuleRep

abbrev Map.mapH (g : Map c f M N) {p : V} {m : (X.atVertex p).Obj}
    (b : M.HElement p m) : N.HElement (j p) ((f.atVertex p).obj m) :=
  arrow ((g.atVertex p).app m) b

variable {s : X.ActionInput x i u v} {r : K.HElement x i}

lemma Carries.map (g : Map c f M N) {b d}
    (h : M.Carries s r b d) :
    N.Carries (s.map f) (c.mapH r) (g.mapH b) (g.mapH d) := by
  obtain ⟨w, hp, hs⟩ := h
  refine ⟨arrow ((g.app x).app s.entry) w, ?_, ?_⟩
  · rw [← arrow_comp, g.splitAt_square, arrow_comp, hp, arrow_tensorHom]
    rfl
  · rw [← arrow_comp, g.actEdgeAt_square, arrow_comp, hs]

lemma Carries.of_map {g : Map c f M N} (hc : c.Quasi) (hg : g.Quasi)
    {b : M.HElement _ u} {d : M.HElement _ v}
    (h : N.Carries (s.map f) (c.mapH r) (g.mapH b) (g.mapH d)) :
    M.Carries s r b d := by
  obtain ⟨w', hp, hs⟩ := h

  obtain ⟨w, rfl⟩ := ((arrow_bij _).mpr (hg x s.entry)).surjective w'
  refine ⟨w, ?_, ?_⟩
  · have ht :
        WeakEq (C := BigradedDG.Cochain) ((c.app x).app i ⊗ₘ (g.atVertex x.finalColor).app u) := by
      exact WeakEq.tensor (hc x i) (hg (one x.finalColor) u)
    apply ((arrow_bij _).mpr ht).injective
    rw [arrow_tensorHom, ← arrow_comp, ← g.splitAt_square, arrow_comp]
    exact hp
  · have ht : WeakEq (C := BigradedDG.Cochain) ((g.atVertex x.initial).app v) := by
      exact hg (one x.initial) v
    apply ((arrow_bij _).mpr ht).injective
    rw [← arrow_comp, ← g.actEdgeAt_square, arrow_comp]
    exact hs

/-! Thus `Carries` is preserved also by derived morphisms. -/

section

variable {M' M'' : ModuleRep K X} {p : V} {m : (X.atVertex p).Obj}

abbrev mapH (g : DerivedHom M M') (b : M.HElement p m) : M'.HElement p m :=
  DerivedHom.mapModuleH (derivedEval K X (one p) g) b

lemma mapH_ho (g : M ⟶ M') (b : M.HElement p m) :
    mapH (ho g) b = g.mapH b := by
  rw [mapH, derivedEval_ho, DerivedHom.mapModuleH_ho]

lemma mapH_comp (g : DerivedHom M M') (g' : DerivedHom M' M'') (b : M.HElement p m) :
    mapH (g ≫ g') b = mapH g' (mapH g b) := by
  rw [mapH, HoAction.comp, DerivedHom.mapModuleH_comp]

lemma mapH_id (b : M.HElement p m) :
    mapH (𝟙 _) b = b := by
  rw [mapH, HoAction.id, DerivedHom.mapModuleH_id]

lemma mapH_mapH_inv {g : M' ⟶ M} (h : WeakEq g) (b : M.HElement p m) :
    g.mapH (mapH h.isoHo.inv b) = b := by
  rw [← mapH_ho, ← mapH_comp, ← h.isoHo_hom, Iso.inv_hom_id, mapH_id]

lemma Carries.derived (g : DerivedHom M M') {b d} (h : M.Carries s r b d) :
    M'.Carries s r (mapH g b) (mapH g d) := by
  induction g using DerivedHom.induct with
  | arr f =>
    have ht := h.map f
    rw [AlgebraRep.Map.mapH_refl] at ht
    rw [mapH_ho, mapH_ho]
    exact ht
  | rev wf =>
    apply Carries.of_map (by exact WeakEq.id K) wf
    rw [AlgebraRep.Map.mapH_refl, mapH_mapH_inv, mapH_mapH_inv]
    exact h
  | comp f g ih jh =>
    rw [mapH_comp, mapH_comp]
    exact jh (ih h)

end

section

variable {p : V} {m : (X.atVertex p).Obj}

lemma Map.mapH_changeCoeffMap {K' : AlgebraRep A} (w : K ⟶ K') (b : M.HElement p m) :
    (M.changeCoeffMap w).mapH b = b :=
  arrow_id b

lemma Map.mapH_resMap (hc : c.Cartesian) (f : ModuleDiagram.Map a X Y)
    (b : (N.res hc f).HElement p m) :
    (N.resMap hc f).mapH b = b :=
  arrow_id b

abbrev DerivedMap.mapH (t : DerivedMap c f M N) (b : M.HElement p m) :
    N.HElement (j p) ((f.atVertex p).obj m) :=
  DerivedHom.mapModuleHOver (t.atVertex p) b

end

/-- Cells preserve the action relation. -/
lemma Carries.derivedMap (t : DerivedMap c f M N) {b d}
    (h : M.Carries s r b d) :
    N.Carries (s.map f) (c.mapH r) (t.mapH b) (t.mapH d) := by
  have ht := h.map (M.changeCoeffMap c.verticalMap)
  rw [Map.mapH_changeCoeffMap, Map.mapH_changeCoeffMap] at ht
  have hs := (ht.derived t.hom).map (N.resMap (L.resCartesian a) f)
  rw [Map.mapH_resMap, Map.mapH_resMap, AlgebraRep.Map.mapH_resMap] at hs
  exact hs

end ModuleRep

namespace SegalRep

variable {P P' : SegalRep K X} {Q : SegalRep L Y}

abbrev mapH (f : P ⟶ P') {p : V} {m : (X.atVertex p).Obj} (b : P.HElement p m) :
    P'.HElement p m :=
  DerivedHom.mapModuleH ((atVertex K X p).map f) b

/-- Morphisms preserve the action. -/
lemma mapH_actOnH (f : P ⟶ P') (s : X.ActionInput x i u v) (r : K.HElement x i)
    (b : P.HElement _ u) :
    mapH f (P.actOnH s r b) = P'.actOnH s r (mapH f b) :=
  (P'.actOnH_eq ((P.carries_actOnH s r b).derived f.hom)).symm

/-- Cells preserve the action. -/
lemma DerivedMap.mapH_actOnH (t : DerivedMap c f P Q) (s : X.ActionInput x i u v)
    (r : K.HElement x i)
    (b : P.HElement _ u) :
    t.mapH (P.actOnH s r b) = Q.actOnH (s.map f) (c.mapH r) (t.mapH b) :=
  (Q.actOnH_eq ((P.carries_actOnH s r b).derivedMap t)).symm

end SegalRep

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

open GrassmannH

variable {V W : Type} {j : V → W}
  {B : AlgebraDiagram V DG.DGCat} {B' : AlgebraDiagram W DG.DGCat}
  {K : AlgebraRep B} {K' : AlgebraRep B'}
  {F : ModuleDiagram B} {F' : ModuleDiagram B'} {Z Z' : DG.DGCat}
  {b : AlgebraDiagram.Map j B B'}
  {c : AlgebraRep.Map b K K'} {f : ModuleDiagram.Map b F F'} {z : Z ⟶ Z'}
  {x : VertexString V} {i : (B.obj x).Obj} {u : (F.atVertex x.finalColor).Obj}
    {v : (F.atVertex x.initial).Obj}

namespace ModuleCocone
variable {p : V}

/-- A point over an entry. -/
abbrev FiberH (C : ModuleCocone K F Z) (E : DGModule Z) (m : (F.atVertex p).Obj) :=
  GrassmannH (E.C ((C.leg p).obj m))

abbrev chainIso (C : ModuleCocone K F Z) (E : DGModule Z) (m : (F.atVertex p).Obj) :
    ((C.raw.obj E).atVertex p).C m ≅ E.C ((C.leg p).obj m) :=
  (DGModule.ev m).mapIso (C.evalIsoApp p E)

@[elab_without_expected_type]
def ofFiberH (C : ModuleCocone K F Z) (E : DGModule Z) (m : (F.atVertex p).Obj) (b : C.FiberH E m) :
    (C.raw.obj E).HElement p m :=
  arrow (chainIso C E m).inv b

@[elab_without_expected_type]
def toFiberH (C : ModuleCocone K F Z) (E : DGModule Z) (m : (F.atVertex p).Obj)
    (b : (C.raw.obj E).HElement p m) : C.FiberH E m :=
  arrow (chainIso C E m).hom b

lemma ofFiberH_toFiberH (C : ModuleCocone K F Z) (E : DGModule Z) (m : (F.atVertex p).Obj)
    (b : (C.raw.obj E).HElement p m) :
    C.ofFiberH E m (C.toFiberH E m b) = b :=
  arrow_hom_inv _ _

lemma toFiberH_ofFiberH (C : ModuleCocone K F Z) (E : DGModule Z) (m : (F.atVertex p).Obj)
    (b : C.FiberH E m) :
    C.toFiberH E m (C.ofFiberH E m b) = b :=
  arrow_inv_hom _ _

def RealizesAction (C : ModuleCocone K F Z) (E : DGModule Z) (s : F.ActionInput x i u v)
    (a : K.HElement x i) (b : C.FiberH E u) (d : C.FiberH E v) : Prop :=
  (C.raw.obj E).Carries s a (C.ofFiberH E u b) (C.ofFiberH E v d)

variable {C : ModuleCocone K F Z}

lemma RealizesAction.unique (h : C.LiftsToSegalRep) {E : DGModule Z} {s : F.ActionInput x i u v}
    {a b d d'}
    (g : C.RealizesAction E s a b d) (g' : C.RealizesAction E s a b d') : d = d' :=
  Function.LeftInverse.injective (C.toFiberH_ofFiberH E v)
    (ModuleRep.Carries.unique (h.segal E) g g')

lemma LiftsToSegalRep.realizesAction_toFiberH (h : C.LiftsToSegalRep) (E : DGModule Z)
    (s : F.ActionInput x i u v)
    (a : K.HElement x i) (b : (C.raw.obj E).HElement _ u) :
    C.RealizesAction E s a (C.toFiberH E u b)
      (C.toFiberH E v ((h.lift.obj (.of E)).actOnH s a b)) := by
  rw [RealizesAction, ofFiberH_toFiberH, ofFiberH_toFiberH]
  exact (h.lift.obj (.of E)).carries_actOnH s a b

lemma LiftsToSegalRep.realizesAction_existsUnique (h : C.LiftsToSegalRep) (E : DGModule Z)
    (s : F.ActionInput x i u v)
    (a : K.HElement x i) (b : C.FiberH E u) :
    ∃! d, C.RealizesAction E s a b d := by
  have hz := h.realizesAction_toFiberH E s a (C.ofFiberH E u b)
  rw [toFiberH_ofFiberH] at hz
  exact ⟨_, hz, fun _ hd => RealizesAction.unique h hd hz⟩

end ModuleCocone

end

end OAI.CategoryTheory.DG

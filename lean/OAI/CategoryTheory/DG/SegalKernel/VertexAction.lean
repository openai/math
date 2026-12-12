import OAI.CategoryTheory.DG.ActionOnCohomology
import OAI.CategoryTheory.DG.GrassmannH.HomogeneousMaps
import OAI.CategoryTheory.DG.VertexRegrading

/-!
A pair of module actions induces an action on kernel classes at a vertex, compatible with twists.
-/

/-! ## Action on linear kernels -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory
open GrassmannH

variable {V W : Type} {j : V → W}
  {A : AlgebraDiagram V DG.DGCat} {A' : AlgebraDiagram W DG.DGCat}
  {a : AlgebraDiagram.Map j A A'}
  {X Y : ModuleDiagram A} {X' Y' : ModuleDiagram A'}
  {f : ModuleDiagram.Map a X X'} {g : ModuleDiagram.Map a Y Y'}
  {x : VertexString V} {i k : (A.obj x).Obj}
  {u : (X.atVertex x.finalColor).Obj} {v : (X.atVertex x.initial).Obj}
  {w : (Y.atVertex x.finalColor).Obj} {z : (Y.atVertex x.initial).Obj}

namespace SegalKernel

/-- A bare cohomological element in a kernel. -/
abbrev VertexClass (P : SegalKernel X Y) (p : V) (u : (X.atVertex p).Obj)
    (w : (Y.atVertex p).Obj) :=
  SegalRep.HElement P p (u, w)

@[elab_without_expected_type]
abbrev actOnClass (P : SegalKernel X Y) (s : X.ActionInput x i u v) (t : Y.ActionInput x k w z)
    (r : GrassmannHomH (A.obj x) k i) (b : VertexClass P _ u w) :
    VertexClass P _ v z :=
  SegalRep.actOnH P (s.tensor t.op) r b

variable {P Q : SegalKernel X Y} {P' : SegalKernel X' Y'}

abbrev mapVertexClass (g : P ⟶ Q) {p : V} {u : (X.atVertex p).Obj} {w : (Y.atVertex p).Obj}
    (b : VertexClass P p u w) : VertexClass Q p u w :=
  SegalRep.mapH g (p := p) (m := (u, w)) b

@[elab_without_expected_type]
abbrev MapOver.mapVertexClass (h : MapOver f g P P') {p : V}
    {u : (X.atVertex p).Obj} {w : (Y.atVertex p).Obj} (b : VertexClass P p u w) :
    VertexClass P' (j p) ((f.atVertex p).obj u) ((g.atVertex p).obj w) :=
  let d := ModuleRep.DerivedMap.mapH h b
  d

lemma mapVertexClass_actOnClass (g : P ⟶ Q) (s : X.ActionInput x i u v) (t : Y.ActionInput x k w z)
    (r : GrassmannHomH (A.obj x) k i) (b : VertexClass P _ u w) :
    mapVertexClass g (P.actOnClass s t r b) = Q.actOnClass s t r (mapVertexClass g b) := by
  have e := SegalRep.mapH_actOnH g (s.tensor t.op) r b
  exact e

end SegalKernel

/-! ## Diagonal computation -/

namespace ModuleDiagram.ActionInput

@[elab_as_elim]
def casesChosen {motive : ∀ {i u v}, X.ActionInput x i u v → Sort*}
    (h : ∀ p, motive (chosen X x p)) (s : X.ActionInput x i u v) :
    motive s := by
  obtain ⟨p, hp, rfl⟩ := s
  have hi : ((X.split (.finish x)).obj p).1 = i := congrArg Prod.fst hp
  have hu : ((X.split (.finish x)).obj p).2 = u := congrArg Prod.snd hp
  subst i u
  exact h p

end ModuleDiagram.ActionInput

namespace SegalKernel

variable (h : X.diagonal.Segal)
  {w : (X.atVertex x.finalColor).Obj} {z : (X.atVertex x.initial).Obj}

/-- Action on homs, via the diagonal. -/
@[elab_without_expected_type]
abbrev act (s : X.ActionInput x i u v) (t : X.ActionInput x k w z)
    (r : GrassmannHomH (A.obj x) k i) (b : GrassmannHomH (X.atVertex x.finalColor) w u) :
    GrassmannHomH (X.atVertex x.initial) z v :=
  (diagonal h).actOnClass s t r b

lemma act_iff (s : X.ActionInput x i u v) (t : X.ActionInput x k w z)
    (r : GrassmannHomH (A.obj x) k i) (b : GrassmannHomH (X.atVertex x.finalColor) w u)
    (d : GrassmannHomH (X.atVertex x.initial) z v) :
    act h s t r b = d ↔
      ∃ g : GrassmannHomH (X.obj x) t.entry s.entry,
        HEq (via (X.split (.finish x)) g) (pair r b) ∧
        HEq (via (X.map (.toInitial x)) g) d := by
  cases s using ModuleDiagram.ActionInput.casesChosen with
  | h p =>
  cases t using ModuleDiagram.ActionInput.casesChosen with
  | h q =>
  let shot :=
    (ModuleDiagram.ActionInput.chosen X x p).tensor (ModuleDiagram.ActionInput.chosen X x q).op
  constructor
  · rintro rfl
    obtain ⟨g, hg, hg'⟩ := SegalRep.carries_actOnH (diagonal h) shot r b
    exact ⟨g, heq_of_eq hg, heq_of_eq hg'⟩
  · rintro ⟨g, hg, hg'⟩
    apply SegalRep.actOnH_eq (diagonal h)
    exact ⟨g, eq_of_heq hg, eq_of_heq hg'⟩

lemma mapVertexClass_diagonalCell (h' : X'.diagonal.Segal) (f : ModuleDiagram.Map a X X')
    {p : V} {m n : (X.atVertex p).Obj} (b : GrassmannHomH (X.atVertex p) n m) :
    MapOver.mapVertexClass (diagonalCell h h' f) (p := p) (u := m) (w := n) b =
      via (f.atVertex p) b := by
  dsimp only [MapOver.mapVertexClass, ModuleRep.DerivedMap.mapH, DerivedHom.mapModuleHOver,
      diagonalCell, ModuleRep.DerivedMap.atVertex]
  rw [ModuleRep.Map.derivedMap_app, DerivedHom.mapModuleH_ho]
  rfl

end SegalKernel

end

end OAI.CategoryTheory.DG

/-!
## Twisting the action formula

The tilt of an action result is the twisted action of the tilts.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

section

open BigradedDG

local notation "τ" => Morita.quantumShift

variable {X Y : Cochain} {i j k : ℤ}

namespace Grassmann

lemma map_shiftQTensor_inv_shift (h : i + j = k) (x : Grassmann X) (y : Grassmann Y) :
    map (QDegree.shiftQTensor h X Y).inv (shift k (pair x y)) =
      pair (shift i x) (shift j y) := by
  induction x using induction with
  | add => simp [(evenLinear_shift _).add, *]
  | gen s x hx =>
    induction y using induction with
    | add => simp [(evenLinear_shift _).add, *]
    | gen t y hy =>
      have hx' : (τ i X).parity x = paritySign s • (show τ i X from x) :=
        (shiftQ_parity i x).trans hx
      have hy' : (τ j Y).parity y = paritySign t • (show τ j Y from y) :=
        (shiftQ_parity j y).trans hy
      erw [pair_monomial hx hy, (evenLinear_shift _).smul, Grassmann.map_smul, shift_monomial k,
          map_monomial,
        shift_monomial, shift_monomial, pair_monomial hx' hy']
      exact congrArg (fun z => wedgeSign s t • monomial (symmDiff s t) z)
         (QDegree.shiftQTensor_inv_prod h x y)

end Grassmann

namespace GrassmannH

lemma arrow_shiftQTensor_inv_shift (h : i + j = k) (x : GrassmannH X) (y : GrassmannH Y) :
    arrow (QDegree.shiftQTensor h X Y).inv (shift k (pair x y)) =
      pair (shift i x) (shift j y) := by
  apply ((((represents_rep x).pair (represents_rep y)).shift k).map _).unique
  rw [Grassmann.map_shiftQTensor_inv_shift]
  exact ((represents_rep x).shift i).pair ((represents_rep y).shift j)

lemma arrow_shiftQMap_shift (h : i = j) (f : X ⟶ Y) (x : GrassmannH X) :
    arrow (QDegree.shiftQMap h f) (shift i x) = shift j (arrow f x) :=
  Grassmann.ext fun _ => rfl

lemma arrow_shiftQFuse {L : Cochain} (h : k = i + j) (f : L ⟶ X ⊗ Y)
    {w : GrassmannH L} {x : GrassmannH X} {y : GrassmannH Y} (hw : arrow f w = pair x y) :
    arrow (QDegree.shiftQMap h f ≫ (QDegree.shiftQTensor (rfl (a := i + j)) X Y).inv)
      (shift k w) = pair (shift i x) (shift j y) := by
  rw [arrow_comp, arrow_shiftQMap_shift, hw, arrow_shiftQTensor_inv_shift]

end GrassmannH
end

namespace DGModule

variable {P Q R : DG.DGCat} {M : DGModule P} {N : DGModule Q} {L : DGModule R}
  {a : P.Obj} {b : Q.Obj} {c : R.Obj}
  {i j k : ℤ}

lemma componentAt_shiftQOver {p : P ⟶ Q} (h : i = j)
    (f : M ⟶ restrict p N) (e : p.obj a = b) :
    componentAt (shiftQOver h f) e = QDegree.shiftQMap h (componentAt f e) := by
  subst b
  rfl

lemma tensorComponentAt_shiftQSplit {p : P ⟶ Q ⊗ R} (h : k = i + j)
    (f : M ⟶ restrict p (N.externalTensor L)) (e : p.obj a = (b, c)) :
    tensorComponentAt (shiftQSplit h f) e =
      QDegree.shiftQMap h (tensorComponentAt f e) ≫
        (QDegree.shiftQTensor (rfl (a := i + j)) (N.C b) (L.C c)).inv := by
  have eb : (p.obj a).1 = b := congrArg Prod.fst e
  have ec : (p.obj a).2 = c := congrArg Prod.snd e
  subst b c
  rfl

end DGModule

open GrassmannH

variable {V W : Type} {j : V → W}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat}
  {a : AlgebraDiagram.Map j A B}
  {K : AlgebraRep A} {L : AlgebraRep B}
  {X : ModuleDiagram A} {Y : ModuleDiagram B}
  {c : AlgebraRep.Map a K L} {f : ModuleDiagram.Map a X Y}
  {M : ModuleRep K X} {N : ModuleRep L Y}

variable {x : VertexString V} {i : (A.obj x).Obj}
  {u : (X.atVertex x.finalColor).Obj} {v : (X.atVertex x.initial).Obj}
variable (e : V → ℤ)

@[elab_without_expected_type]
abbrev AlgebraRep.shiftH (a : K.HElement x i) : (K.twist e).HElement x i :=
  let z := shift (x.endpointShift e) a
  z

namespace ModuleRep

@[elab_without_expected_type]
abbrev shiftH {p : V} {m : (X.atVertex p).Obj} (b : M.HElement p m) :
    (M.twist e).HElement p m :=
  let z := shift (e p) b
  z

lemma twist_actEdgeAt (M : ModuleRep K X) (s : X.ActionInput x i u v) :
    (M.twist e).actEdgeAt s =
      QDegree.shiftQMap (rfl (a := e x.initial)) (M.actEdgeAt s) := by
  have h :=
    DGModule.componentAt_shiftQOver (rfl (a := e x.initial)) (M.map (.toInitial x)) s.actEdge
  exact h

lemma twist_splitAt (M : ModuleRep K X) (s : X.ActionInput x i u v) :
    (M.twist e).splitAt s =
      QDegree.shiftQMap (CutAt.take_endpointShift e (.finish x)) (M.splitAt s) ≫
        (QDegree.shiftQTensor (rfl (a := x.endpointShift e + e x.finalColor))
          ((K.obj x).C i) ((M.atVertex x.finalColor).C u)).inv := by
  have h := DGModule.tensorComponentAt_shiftQSplit (CutAt.take_endpointShift e (.finish x))
    (M.split (.finish x)) s.split
  exact h

lemma Carries.twist {s : X.ActionInput x i u v} {a b d} (h : M.Carries s a b d) :
    (M.twist e).Carries s (AlgebraRep.shiftH e a) (shiftH e b) (shiftH e d) := by
  obtain ⟨w, hp, hs⟩ := h
  let w' := shift (e x.initial) w
  refine ⟨w', ?_, ?_⟩
  · have hh := arrow_shiftQFuse (CutAt.take_endpointShift e (.finish x)) (M.splitAt s) hp
    rw [twist_splitAt]
    exact hh
  · have hh := arrow_shiftQMap_shift (rfl (a := e x.initial)) (M.actEdgeAt s) w
    rw [hs] at hh
    rw [twist_actEdgeAt]
    exact hh

end ModuleRep

namespace SegalRep

@[elab_without_expected_type]
abbrev shiftH {P : SegalRep K X} {p : V} {m : (X.atVertex p).Obj} (b : P.HElement p m) :
    ((twist K X e).obj P).HElement p m :=
  ModuleRep.shiftH e b

end SegalRep

end

end OAI.CategoryTheory.DG

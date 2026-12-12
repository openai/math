import OAI.CategoryTheory.DG.DerivedModuleMaps
import OAI.CategoryTheory.DG.DiagonalDiagram
import OAI.CategoryTheory.DG.ParameterizedKan

/-!
Graph and cograph kernels describe changes of diagrams. Restriction represents the corresponding
derived maps.
-/

/-! ## Linear kernels -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

variable {V W U : Type} {j : V → W} {k : W → U}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {D : AlgebraDiagram U DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
  {loose : Bool}
  {X Y : ModuleDiagram A loose}
  {X' Y' : ModuleDiagram B loose}
  {X'' Y'' : ModuleDiagram D loose}

abbrev SegalKernel (X Y : ModuleDiagram A loose) :=
  SegalRep A.diagonal (X.tensor Y.op)

namespace SegalKernel

abbrev MapOver (u : ModuleDiagram.Map a X X') (v : ModuleDiagram.Map a Y Y')
    (P : SegalKernel X Y) (P' : SegalKernel X' Y') :=
  SegalRep.DerivedMap a.diagonal (u.tensor v.op) P P'

abbrev NaturalMapOver (u : ModuleDiagram.Map a X X') (v : ModuleDiagram.Map a Y Y')
    {C : Type*} [Category* C] (F : C ⥤ SegalKernel X Y) (G : C ⥤ SegalKernel X' Y') :=
  SegalRep.NaturalMap a.diagonal (u.tensor v.op) F G

abbrev bare (X Y : ModuleDiagram A loose) (p : V) :
    SegalKernel X Y ⥤ Ho (DGModule (X.atVertex p ⊗ DGCat.opp.obj (Y.atVertex p))) :=
  SegalRep.atVertex _ _ p

end SegalKernel

/-! ## Identities and composition over changes -/

section

variable {A₂ : AlgebraDiagram V DG.DGCat} {B₂ : AlgebraDiagram W DG.DGCat}
  {D₂ : AlgebraDiagram U DG.DGCat}
  {a₂ : AlgebraDiagram.Map j A₂ B₂} {b₂ : AlgebraDiagram.Map k B₂ D₂}
  {Y : ModuleDiagram A₂ loose} {Y' : ModuleDiagram B₂ loose} {Y'' : ModuleDiagram D₂ loose}

theorem AlgebraDiagram.Map.tensor_comp (a : Map j A B) (b : Map k B D)
    (a₂ : Map j A₂ B₂) (b₂ : Map k B₂ D₂) :
    (a.tensor a₂).comp (b.tensor b₂) =
      (a.comp b).tensor (a₂.comp b₂) :=
  AlgebraDiagram.Map.ext (funext fun x =>
    tensorHom_comp_tensorHom (a.app x) (a₂.app x) (b.app _) (b₂.app _))

theorem ModuleDiagram.Map.tensor_comp (u : Map a X X') (u' : Map b X' X'')
    (v : Map a₂ Y Y') (v' : Map b₂ Y' Y'') :
    ((u.tensor v).comp (u'.tensor v')).Agree
      ((u.comp u').tensor (v.comp v')) :=
  fun x => tensorHom_comp_tensorHom (u.app x) (v.app x) (u'.app _) (v'.app _)

end

theorem AlgebraDiagram.diagonal_refl (A : AlgebraDiagram V DG.DGCat) :
    A.refl.diagonal.Agree A.diagonal.refl :=
  fun x => TotalRep.diagonal.map_id (A.obj x)

theorem AlgebraDiagram.Map.diagonal_comp (a : Map j A B) (b : Map k B D) :
    (a.diagonal.comp b.diagonal).Agree ((a.comp b).diagonal) :=
  fun x => (TotalRep.diagonal.map_comp (a.app x) (b.app _)).symm

section
variable {X' Y' : ModuleDiagram A loose}

def ModuleDiagram.Map.both (u : ModuleDiagram.Hom X X') (v : ModuleDiagram.Hom Y Y') :
    ModuleDiagram.Hom (X.tensor Y.op) (X'.tensor Y'.op) :=
  (u.tensor v.op).adapt (fun _ => id_tensorHom_id _ _)

namespace SegalKernel

def restrict (u : ModuleDiagram.Hom X X') (v : ModuleDiagram.Hom Y Y') :
    SegalKernel X' Y' ⥤ SegalKernel X Y :=
  SegalRep.pull A.diagonal.cartesian_refl (u.both v)

variable (u : ModuleDiagram.Hom X X') (v : ModuleDiagram.Hom Y Y')

def restrictNaturalMapOver : NaturalMapOver u v (restrict u v) (𝟭 _) :=
  (SegalRep.pullNaturalMap A.diagonal.cartesian_refl (u.both v)).move
    A.diagonal_refl.symm (fun _ => rfl)

/-- Canonical restriction is pointwise identity. -/
theorem restrictNaturalMapOver_app (P : SegalKernel X' Y') (x : VertexString V) :
    ((restrictNaturalMapOver u v).cell P).app x = 𝟙 _ := by
  refine (eq_of_heq (ModuleRep.DerivedMap.castMap_app
    ((SegalRep.pullNaturalMap A.diagonal.cartesian_refl (u.both v)).cell P)
    A.diagonal_refl.symm (u' := u.tensor v.op) (fun _ => rfl) x)).trans ?_
  exact ((P.raw.resMap _ _).derivedMap_app x).trans (ho_id _)

end SegalKernel
end

/-! ## Diagonal as a linear kernel -/

private def QuasiFullyFaithful {A B : DG.DGCat} (f : A ⟶ B) :=
  ∀ a b, WeakEq (Grassmann.viaHom f a b)

private theorem diagTensorMap_quasi {A B D : DG.DGCat} (f : A ⟶ B ⊗ D)
    (h : QuasiFullyFaithful f) : WeakEq (TotalKernel.diagSplitHom f) :=
  fun ab => h ab.2 ab.1

private theorem diagMap_quasi {A B : DG.DGCat} (f : A ⟶ B)
    (h : QuasiFullyFaithful f) : WeakEq (TotalKernel.diagHom f) :=
  fun ab => h ab.2 ab.1

theorem ModuleDiagram.diagonal_segal
    (h : ∀ ⦃x l r⦄ (p : CutAt x l r) a b, WeakEq (Grassmann.viaHom (X.split p) a b)) :
    X.diagonal.Segal :=
  fun _ _ _ p => diagTensorMap_quasi (X.split p) (h p)

theorem AlgebraDiagram.Map.diagonal_quasi
    (h : ∀ x a₁ a₂, WeakEq (Grassmann.viaHom (a.app x) a₁ a₂)) :
    a.diagonal.Quasi :=
  fun x => diagMap_quasi (a.app x) (h x)

namespace SegalKernel

def diagonal (h : X.diagonal.Segal) : SegalKernel X X := h.segalRep

def diagonalCell (h : X.diagonal.Segal) (h' : X'.diagonal.Segal) (u : ModuleDiagram.Map a X X') :
    MapOver u u (diagonal h) (diagonal h') :=
  u.diagonal.toDerived

def graph (v : ModuleDiagram.Hom X Y) (h : Y.diagonal.Segal) : SegalKernel X Y :=
  (restrict v Y.refl).obj (diagonal h)

def cograph (v : ModuleDiagram.Hom X Y) (h : Y.diagonal.Segal) : SegalKernel Y X :=
  (restrict Y.refl v).obj (diagonal h)

end SegalKernel

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

/-! ## Component maps onto a named entry -/

namespace DGModule

variable {A B : DG.DGCat} {f : A ⟶ B} {M : DGModule A} {N : DGModule B}
  {a : A.Obj} {b : B.Obj}

def componentAt (g : M ⟶ restrict f N) (h : f.obj a = b) :
    M.C a ⟶ N.C b :=
  h ▸ (show M.C a ⟶ N.C (f.obj a) from g.app a)

lemma componentAt_weakEq {g : M ⟶ restrict f N} (hg : WeakEq g) (h : f.obj a = b) :
    WeakEq (componentAt g h) := by
  subst b
  exact hg a

def tensorComponentAt {C : DG.DGCat} {P : DGModule C} {c : C.Obj}
    {f : A ⟶ B ⊗ C} (g : M ⟶ restrict f (N.externalTensor P)) (h : f.obj a = (b, c)) :
    M.C a ⟶ N.C b ⊗ P.C c :=
  let k := componentAt g h
  k

end DGModule

namespace TotalRep

variable {X Y Z W : TotalRep}
  {x : X.base.Obj} {y : Y.base.Obj} {z : Z.base.Obj} {w : W.base.Obj}

abbrev mapFiber (f : X ⟶ Y) (h : f.base.obj x = y) :
    X.rep.C x ⟶ Y.rep.C y :=
  DGModule.componentAt f.hom h

lemma mapFiber_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : f.base.obj x = y) (k : g.base.obj y = z) :
    mapFiber (f ≫ g) (x := x) ((congrArg g.base.obj h).trans k) =
      mapFiber f h ≫ mapFiber g k := by
  subst y z
  rfl

lemma mapFiber_eq {f g : X ⟶ Y} (e : f = g)
    (h : f.base.obj x = y) (k : g.base.obj x = y) :
    mapFiber f h = mapFiber g k := by subst e; rfl

lemma mapFiber_square {f : X ⟶ Y} {g : Y ⟶ W} {f' : X ⟶ Z} {g' : Z ⟶ W}
    (e : f ≫ g = f' ≫ g')
    (h : f.base.obj x = y) (k : g.base.obj y = w)
    (h' : f'.base.obj x = z) (k' : g'.base.obj z = w) :
    mapFiber f h ≫ mapFiber g k = mapFiber f' h' ≫ mapFiber g' k' := by
  rw [← mapFiber_comp, ← mapFiber_comp]
  exact mapFiber_eq e _ _

end TotalRep

variable {V W : Type} {j : V → W}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat}
  {a : AlgebraDiagram.Map j A B}
  {K : AlgebraRep A} {L : AlgebraRep B}
  {X : ModuleDiagram A} {Y : ModuleDiagram B}
  {c : AlgebraRep.Map a K L} {f : ModuleDiagram.Map a X Y}
  {M : ModuleRep K X} {N : ModuleRep L Y}

variable {x : VertexString V} {i : (A.obj x).Obj}
  {u : (X.atVertex x.finalColor).Obj} {v : (X.atVertex x.initial).Obj}

namespace ModuleDiagram

/-- An exact instance of an action. -/
@[ext] structure ActionInput (X : ModuleDiagram A) (x : VertexString V) (i : (A.obj x).Obj)
    (u : (X.atVertex x.finalColor).Obj) (v : (X.atVertex x.initial).Obj) where
  entry : (X.obj x).Obj
  split : (X.split (.finish x)).obj entry = (i, u)
  actEdge : (X.map (.toInitial x)).obj entry = v

namespace ActionInput

def chosen (X : ModuleDiagram A) (x : VertexString V) (m : (X.obj x).Obj) :
    X.ActionInput x ((X.split (.finish x)).obj m).1 ((X.split (.finish x)).obj m).2
      ((X.map (.toInitial x)).obj m) :=
  ⟨m, rfl, rfl⟩

def map (s : X.ActionInput x i u v) (f : Map a X Y) :
    Y.ActionInput (x.relabel j) ((a.app x).obj i)
      ((f.atVertex _).obj u) ((f.atVertex _).obj v) where
  entry := (f.app x).obj s.entry
  split := by
    calc
      _ = (a.app x ⊗ₘ f.atVertex x.finalColor).obj ((X.split (.finish x)).obj s.entry) :=
        congrArg (fun g => g.obj s.entry) (f.maps.split (.finish x))
      _ = _ := congrArg _ s.split
  actEdge :=
    (congrArg (fun g => g.obj s.entry) (f.maps.nat (.toInitial x)).symm).trans
      (congrArg (f.atVertex x.initial).obj s.actEdge)

def op (s : X.ActionInput x i u v) : X.op.ActionInput x i u v where
  entry := s.entry
  split := s.split
  actEdge := s.actEdge

def unopp (s : X.op.ActionInput x i u v) : X.ActionInput x i u v where
  entry := s.entry
  split := s.split
  actEdge := s.actEdge

variable {B : AlgebraDiagram V DG.DGCat} {Y : ModuleDiagram B} {i' : (B.obj x).Obj}
  {u' : (Y.atVertex x.finalColor).Obj} {v' : (Y.atVertex x.initial).Obj}

def tensor (s : X.ActionInput x i u v) (t : Y.ActionInput x i' u' v') :
    (X.tensor Y).ActionInput x (i, i') (u, u') (v, v') where
  entry := (s.entry, t.entry)
  split := congrArg₂ (fun a b => ((Prod.fst a, Prod.fst b), (Prod.snd a, Prod.snd b)))
    s.split t.split
  actEdge := congrArg₂ Prod.mk s.actEdge t.actEdge

variable {m : ((A.tensor B).obj x).Obj}
  {p : ((X.tensor Y).atVertex x.finalColor).Obj} {q : ((X.tensor Y).atVertex x.initial).Obj}

def fst (s : (X.tensor Y).ActionInput x m p q) :
    X.ActionInput x m.1 p.1 q.1 where
  entry := s.entry.1
  split := congrArg (fun a => (a.1.1, a.2.1)) s.split
  actEdge := congrArg Prod.fst s.actEdge

def snd (s : (X.tensor Y).ActionInput x m p q) :
    Y.ActionInput x m.2 p.2 q.2 where
  entry := s.entry.2
  split := congrArg (fun a => (a.1.2, a.2.2)) s.split
  actEdge := congrArg Prod.snd s.actEdge

end ActionInput
end ModuleDiagram

namespace ModuleRep

def splitAt (M : ModuleRep K X) (s : X.ActionInput x i u v) :
    (M.obj x).C s.entry ⟶ (K.obj x).C i ⊗ (M.atVertex x.finalColor).C u :=
  DGModule.tensorComponentAt (M.split (.finish x)) s.split

def actEdgeAt (M : ModuleRep K X) (s : X.ActionInput x i u v) :
    (M.obj x).C s.entry ⟶ (M.atVertex x.initial).C v :=
  DGModule.componentAt (M.map (.toInitial x)) s.actEdge

lemma Segal.splitAt_weakEq (h : M.Segal) (s : X.ActionInput x i u v) :
    WeakEq (M.splitAt s) :=
  DGModule.componentAt_weakEq (h (.finish x)) s.split

namespace Map

lemma splitAt_square (g : Map c f M N) (s : X.ActionInput x i u v) :
    (g.app x).app s.entry ≫ N.splitAt (s.map f) =
      M.splitAt s ≫ ((c.app x).app i ⊗ₘ (g.atVertex x.finalColor).app u) := by
  have h :=
    TotalRep.mapFiber_square (g.maps.split (.finish x))
      (x := s.entry) (z := (i, u))
      (y := (s.map f).entry) (w := ((a.app x).obj i, (f.atVertex x.finalColor).obj u))
      (by rfl) (by exact (s.map f).split) (by exact s.split) (by rfl)
  exact h

lemma actEdgeAt_square (g : Map c f M N) (s : X.ActionInput x i u v) :
    (g.app x).app s.entry ≫ N.actEdgeAt (s.map f) =
      M.actEdgeAt s ≫ (g.atVertex x.initial).app v := by
  have h :=
    TotalRep.mapFiber_square (g.maps.nat (.toInitial x)).symm
      (x := s.entry) (z := v)
      (y := (s.map f).entry) (w := (f.atVertex x.initial).obj v)
      (by rfl) (by exact (s.map f).actEdge) (by exact s.actEdge) (by rfl)
  exact h

end Map
end ModuleRep

end

end OAI.CategoryTheory.DG

/-! ## Cartesian cells -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

variable {V W U : Type} {loose : Bool}
  {j : V → W} {k : W → U}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {D : AlgebraDiagram U DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
  {K : AlgebraRep A} {L : AlgebraRep B} {T : AlgebraRep D}
  {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose} {Z : ModuleDiagram D loose}
  {c : AlgebraRep.Map a K L} {d : AlgebraRep.Map b L T}
  {u : ModuleDiagram.Map a X Y} {w : ModuleDiagram.Map b Y Z}
  {M : ModuleRep K X} {N : ModuleRep L Y} {P : ModuleRep T Z}

namespace ModuleRep

section

variable {K' : AlgebraRep A} {w : K ⟶ K'}

private def unit (h : w.Cartesian) (M : ModuleRep K X) :
    M ⟶ (M.changeCoeff w).res h X.refl :=
  (M.changeCoeffMap w).verticalMap h

private def counit (h : w.Cartesian) (N : ModuleRep K' X) :
    (N.res h X.refl).changeCoeff w ⟶ N :=
  changeCoeffFactor w K'.refl (N.resMap h X.refl)

private theorem iso_unit (h : w.Cartesian) (M : ModuleRep K X) : IsIso (unit h M) :=
  (isIso_iff _).mpr fun _ => IsIso.id _

private theorem iso_counit (h : w.Cartesian) (N : ModuleRep K' X) : IsIso (counit h N) :=
  (isIso_iff _).mpr fun _ => IsIso.id _

private def changeEquivalence (X : ModuleDiagram A loose) (h : w.Cartesian) :
    ModuleRep K X ≌ ModuleRep K' X where
  functor := pushCoeff X w
  inverse := pull h X.refl
  unitIso := NatIso.ofComponents (fun M => @asIso _ _ _ _ _ (iso_unit h M)) (by intros; rfl)
  counitIso := NatIso.ofComponents (fun N => @asIso _ _ _ _ _ (iso_counit h N)) (by intros; rfl)
  functor_unitIso_comp M := by rfl

theorem bijective_changeCoeffD (h : w.Cartesian) (M M' : ModuleRep K X) :
    Function.Bijective (fun f : DerivedHom M M' => changeCoeffD X w f) := by
  have he : (pushCoeff_homotopical X w).lift.IsEquivalence :=
    Homotopical.equivalence (changeEquivalence X h) (pushCoeff_homotopical X w)
      (pull_homotopical h X.refl)
  exact ⟨(pushCoeff_homotopical X w).lift.map_injective,
      (pushCoeff_homotopical X w).lift.map_surjective⟩

theorem bijective_resD (h : w.Cartesian) (N N' : ModuleRep K' X) :
    Function.Bijective (fun f : DerivedHom N N' => resD h X.refl f) := by
  have he : (pull_homotopical h X.refl).lift.IsEquivalence :=
    Homotopical.equivalence (changeEquivalence X h).symm (pull_homotopical h X.refl)
      (pushCoeff_homotopical X w)
  exact ⟨(pull_homotopical h X.refl).lift.map_injective,
      (pull_homotopical h X.refl).lift.map_surjective⟩

end

theorem verticalMap_cartesian (h : c.Cartesian) : c.verticalMap.Cartesian :=
  (AlgebraRep.Map.cartesian_iff _).mpr ((AlgebraRep.Map.cartesian_iff c).mp h)

namespace DerivedMap

theorem bijective_mk :
    Function.Bijective (DerivedMap.mk : _ → DerivedMap c u M N) :=
  ⟨fun _ _ e => congrArg hom e, fun t => ⟨t.hom, rfl⟩⟩

private theorem post_bij {C : Type*} [Category* C] {A B : C} (f : A ⟶ B) [IsIso f] (X : C) :
    Function.Bijective (fun g : X ⟶ A => g ≫ f) :=
  ⟨fun _ _ e => (cancel_mono f).mp e, fun g => ⟨g ≫ inv f, by simp⟩⟩

/-- Across a pointwise-fibered change, a cell with isomorphism in normal form has the universal
property. -/
theorem cartesian_of_iso (hc : c.Cartesian) (t : DerivedMap c u M N) (ht : IsIso t.hom)
    (M' : ModuleRep K X) :
    Function.Bijective (fun f : DerivedHom M' M => t.before f) :=
  bijective_mk.comp ((post_bij t.hom _).comp
    (bijective_changeCoeffD (verticalMap_cartesian hc) M' M))

end DerivedMap

theorem Map.isIso_derivedMap {f : Map c u M N} (hf : f.Quasi) :
    IsIso f.toDerived.hom :=
  (show WeakEq (mapEquiv c u M N f) from hf).isIso

end ModuleRep

namespace SegalRep

variable {S : SegalRep K X} {R : SegalRep L Y}

theorem hom_bijective (S S' : SegalRep K X) :
    Function.Bijective (fun f : S ⟶ S' => (show DerivedHom S.raw S'.raw from f.hom)) :=
  ⟨fun _ _ h => by ext; exact h, fun g => ⟨⟨g⟩, rfl⟩⟩

namespace DerivedMap

/-- Represent cells across the given change. -/
def Represents (t : SegalRep.DerivedMap c u S R) :=
  ∀ (S' : SegalRep K X), Function.Bijective (fun f : S' ⟶ S => t.before f.hom)

theorem represents_of_iso (hc : c.Cartesian) (t : SegalRep.DerivedMap c u S R) (ht : IsIso t.hom) :
    Represents t :=
  fun S' => (t.cartesian_of_iso hc ht _).comp (hom_bijective S' S)

theorem Represents.move {t : SegalRep.DerivedMap c u S R} (h : Represents t)
    {a' : AlgebraDiagram.Map j A B} {c' : AlgebraRep.Map a' K L} {u' : ModuleDiagram.Map a' X Y}
    (hc : c.Agree c') (hu : u.Agree u') :
    Represents (S := S) (R := R) (t.castMap hc hu) := by
  induction hc, hu using AlgebraRep.Map.Agree.ind
  exact h

end DerivedMap

theorem pullNaturalMap_represents (hc : c.Cartesian) (u : ModuleDiagram.Map a X Y)
    (R : SegalRep L Y) :
    DerivedMap.Represents ((pullNaturalMap hc u).cell R) :=
  DerivedMap.represents_of_iso hc _
    (ModuleRep.Map.isIso_derivedMap (R.raw.resCartesian hc u).quasi)

end SegalRep

namespace SegalKernel

theorem restrictNaturalMapOver_represents {S X' S' : ModuleDiagram A loose}
    (u : ModuleDiagram.Hom X X') (v : ModuleDiagram.Hom S S') (P : SegalKernel X' S') :
    SegalRep.DerivedMap.Represents ((restrictNaturalMapOver u v).cell P) :=
  (SegalRep.pullNaturalMap_represents A.diagonal.cartesian_refl (u.both v) P).move
    A.diagonal_refl.symm (fun _ => rfl)

end SegalKernel

end

end OAI.CategoryTheory.DG

/-!
## Clear cells

A cell is clear if its bare-entry maps are isomorphisms.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

variable {V W U : Type} {loose : Bool}
  {j : V → W} {k : W → U}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {D : AlgebraDiagram U DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
  {K : AlgebraRep A} {L : AlgebraRep B} {T : AlgebraRep D}
  {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose} {Z : ModuleDiagram D loose}
  {c : AlgebraRep.Map a K L} {d : AlgebraRep.Map b L T}
  {u : ModuleDiagram.Map a X Y} {w : ModuleDiagram.Map b Y Z}
  {M : ModuleRep K X} {N : ModuleRep L Y} {P : ModuleRep T Z}

section
variable {C : Type*} [Category* C] {X Y Z : C}

private theorem isIso_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso f] [IsIso g] :
    IsIso (f ≫ g) := by infer_instance

theorem bij_post_iso (g : Y ⟶ Z) (h : IsIso g) (X : C) :
    Function.Bijective (fun f : X ⟶ Y => f ≫ g) :=
  (Iso.homToEquiv (asIso g)).bijective

theorem bij_pre_iso (f : X ⟶ Y) (h : IsIso f) (Z : C) :
    Function.Bijective (fun g : Y ⟶ Z => f ≫ g) :=
  (Iso.homFromEquiv (asIso f).symm).bijective

end

namespace ModuleRep.DerivedMap

/-- Isomorphism at each bare entry. -/
def VertexIso (t : DerivedMap c u M N) :=
  ∀ v, IsIso (t.atVertex v)

namespace VertexIso

variable {t : DerivedMap c u M N}

theorem of_hom (ht : IsIso t.hom) : t.VertexIso :=
  fun v => (ModuleRep.derivedEval _ _ (one v)).functor.map_isIso t.hom

theorem before {M' : ModuleRep K X} (ht : t.VertexIso) (f : DerivedHom M' M) [IsIso f] :
    (t.before f).VertexIso := by
  intro v
  rw [DerivedMap.atVertex, before_app]
  have := ht v
  exact isIso_comp ((ModuleRep.derivedEval K X (one v)).functor.map f) (t.atVertex v)

end VertexIso
end ModuleRep.DerivedMap

theorem ModuleRep.Map.Quasi.vertexIso {f : Map c u M N} (hf : f.Quasi) :
    f.toDerived.VertexIso :=
  ModuleRep.DerivedMap.VertexIso.of_hom (ModuleRep.Map.isIso_derivedMap hf)

theorem ModuleRep.changeCoeffMap_quasi {K' : AlgebraRep A} (w : K ⟶ K') (M : ModuleRep K X) :
    (M.changeCoeffMap w).Quasi :=
  fun _ => WeakEq.id _

namespace SegalRep

theorem vertexIso_pushCoeff (X : ModuleDiagram A loose) {K' : AlgebraRep A} {w : K ⟶ K'}
    (hw : WeakEq w)
    (M : SegalRep K X) : ((pushCoeffNaturalMap X hw).cell M).VertexIso :=
  (M.raw.changeCoeffMap_quasi w).vertexIso

theorem isIso_hom {M M' : SegalRep K X} (f : M ⟶ M') [IsIso f] :
    IsIso f.hom :=
  (inclusion K X).map_isIso f

end SegalRep

end

end OAI.CategoryTheory.DG

/-!
## Precomposition via normal form

Given a change with the property that all relevant restrictions are fully faithful,
precomposition by a cell (iso in normal form) is bijective.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory
open Function (Bijective)

variable {V W U : Type} {loose : Bool}
  {j : V → W} {k : W → U}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {D : AlgebraDiagram U DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
  {K : AlgebraRep A} {L : AlgebraRep B} {T : AlgebraRep D}
  {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose} {Z : ModuleDiagram D loose}
  {c : AlgebraRep.Map a K L} {d : AlgebraRep.Map b L T}
  {u : ModuleDiagram.Map a X Y} {w : ModuleDiagram.Map b Y Z}
  {M : ModuleRep K X} {N : ModuleRep L Y} {P : ModuleRep T Z}

def ModuleDiagram.Map.DenseRestriction (u : ModuleDiagram.Map a X Y) : Prop :=
  ∀ ⦃K : AlgebraRep A⦄ ⦃L : AlgebraRep B⦄ ⦃c : AlgebraRep.Map a K L⦄
    (hc : c.Cartesian) (N N' : ModuleRep L Y),
    Bijective (fun f : DerivedHom N N' => ModuleRep.resD hc u f)

namespace ModuleRep.DerivedMap

theorem bijective_hom :
    Bijective (DerivedMap.hom : DerivedMap c u M N → _) :=
  ⟨fun _ _ => DerivedMap.ext, fun _ => ⟨⟨_⟩, rfl⟩⟩

theorem bijective_after (hu : u.DenseRestriction)
    (p : DerivedMap c u M N) (hp : IsIso p.hom) (N' : ModuleRep L Y) :
    Bijective (fun f : DerivedHom N N' => p.after f) :=
  bijective_mk.comp ((bij_pre_iso _ hp _).comp (hu (L.resCartesian a) N N'))

open _root_.OAI.CategoryTheory.DG.ModuleRep.DerivedMap.Composition

theorem bijective_compOver_pre (hu : u.DenseRestriction)
    (p : DerivedMap c u M N) (hp : IsIso p.hom)
    (d : AlgebraRep.Map b L T) (w : ModuleDiagram.Map b Y Z) (P : ModuleRep T Z) :
    Bijective (fun q : DerivedMap d w N P => p.compOver q) := by
  have f : IsIso (ho (front c d M)) :=
    (show WeakEq (front c d M) from fun _ => WeakEq.id _).isIso
  have l : IsIso (changeCoeffD X (left a d) p.hom) :=
    (changeCoeffD X (left a d)).functor.map_isIso _
  have m : IsIso (ho (middle u d N)) :=
    (show WeakEq (middle u d N) from fun _ => WeakEq.id _).isIso
  have r : IsIso (ho (rear u w P)) :=
    (show WeakEq (rear u w P) from fun _ => WeakEq.id _).isIso
  exact bijective_mk.comp ((bij_pre_iso _ f _).comp ((bij_pre_iso _ l _).comp
    ((bij_pre_iso _ m _).comp ((bij_post_iso _ r _).comp
      ((hu (cartesian a b T) _ _).comp bijective_hom)))))

end ModuleRep.DerivedMap

theorem ModuleDiagram.denseRestriction_refl (X : ModuleDiagram A loose) :
    X.refl.DenseRestriction := fun _ _ _ h => ModuleRep.bijective_resD h

end

end OAI.CategoryTheory.DG

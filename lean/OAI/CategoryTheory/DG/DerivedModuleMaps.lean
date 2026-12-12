import OAI.CategoryTheory.DG.RestrictionOfScalars

/-!
Derived maps of modules over varying diagrams compose across successive changes of base.
-/

/-! ## Cells across changes -/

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

/-- Derived evaluation. -/
def derivedEval (K : AlgebraRep A) (X : ModuleDiagram A loose) (x : VertexString V) :
    HoAction (fun M : ModuleRep K X => M.obj x) :=
  (ev_homotopical K X x).hoAction

theorem derivedEval_ho (x : VertexString V) {M' : ModuleRep K X} (f : M ⟶ M') :
    derivedEval K X x (ho f) = ho (f.component x) :=
  (ev_homotopical K X x).map_ho f

/-- Action of pull on derived morphisms. -/
def resD (hc : c.Cartesian) (u : ModuleDiagram.Map a X Y) : HoAction (ModuleRep.res hc u) :=
  (pull_homotopical hc u).hoAction

theorem resD_ho (hc : c.Cartesian) (u : ModuleDiagram.Map a X Y) {N' : ModuleRep L Y}
    (f : N ⟶ N') :
    resD hc u (ho f) = ho ((pull hc u).map f) :=
  (pull_homotopical hc u).map_ho f

theorem derivedEval_resD (hc : c.Cartesian) (u : ModuleDiagram.Map a X Y) {N' : ModuleRep L Y}
    (g : DerivedHom N N') (x : VertexString V) :
    derivedEval K X x (resD hc u g) =
      (DGModule.homotopical_pull (u.app x)).map (derivedEval L Y (x.relabel j) g) := by
  refine ((resD hc u).trans (derivedEval K X x)).same
    ((derivedEval L Y (x.relabel j)).trans (DGModule.homotopical_pull (u.app x)).hoAction) ?_ g
  intro _ _ f
  simp only [HoAction.trans_apply, resD_ho, derivedEval_ho, Homotopical.hoAction_apply,
      Homotopical.map_ho]
  rfl

variable {K' : AlgebraRep A}

def changeCoeffD (X : ModuleDiagram A loose) (w : K ⟶ K') : HoAction (changeCoeff (X := X) w) :=
  (pushCoeff_homotopical X w).hoAction

theorem changeCoeffD_ho (w : K ⟶ K') {M' : ModuleRep K X} (f : M ⟶ M') :
    changeCoeffD X w (ho f) = ho ((pushCoeff X w).map f) :=
  (pushCoeff_homotopical X w).map_ho f

theorem derivedEval_changeCoeffD (w : K ⟶ K') {M' : ModuleRep K X} (g : DerivedHom M M')
    (x : VertexString V) :
    derivedEval K' X x (changeCoeffD X w g) = derivedEval K X x g := by
  refine ((changeCoeffD X w).trans (derivedEval K' X x)).same (derivedEval K X x) ?_ g
  intro _ _ f
  simp only [HoAction.trans_apply, changeCoeffD_ho, derivedEval_ho]
  rfl

/-- Cell across specified change of base. -/
@[ext] structure DerivedMap (c : AlgebraRep.Map a K L) (u : ModuleDiagram.Map a X Y)
    (M : ModuleRep K X) (N : ModuleRep L Y) where
  hom : DerivedHom (M.changeCoeff c.verticalMap) (N.res (L.resCartesian a) u)

/-- A strict morphism as a cell. -/
def Map.toDerived (f : Map c u M N) : DerivedMap c u M N :=
  ⟨ho (mapEquiv c u M N f)⟩

namespace DerivedMap

variable {M' M'' : ModuleRep K X} {N' N'' : ModuleRep L Y}

variable (t : DerivedMap c u M N)

def before (f : DerivedHom M' M) : DerivedMap c u M' N :=
  ⟨changeCoeffD X c.verticalMap f ≫ t.hom⟩

def after (g : DerivedHom N N') : DerivedMap c u M N' :=
  ⟨t.hom ≫ resD (L.resCartesian a) u g⟩

theorem before_id : t.before (𝟙 _) = t :=
  DerivedMap.ext (by dsimp only [before]; rw [HoAction.id, id_comp])

theorem before_comp (f : DerivedHom M'' M') (g : DerivedHom M' M) :
    t.before (f ≫ g) = (t.before g).before f :=
  DerivedMap.ext (by dsimp only [before]; rw [HoAction.comp, assoc])

theorem after_id : t.after (𝟙 _) = t :=
  DerivedMap.ext (by dsimp only [DerivedMap.after]; rw [HoAction.id, comp_id])

theorem after_comp (f : DerivedHom N N') (g : DerivedHom N' N'') :
    t.after (f ≫ g) = (t.after f).after g :=
  DerivedMap.ext (by dsimp only [DerivedMap.after]; rw [HoAction.comp, assoc])

theorem exchange (f : DerivedHom M' M) (g : DerivedHom N N') :
    (t.before f).after g = (t.after g).before f :=
  DerivedMap.ext (assoc ..)

def app (x : VertexString V) :
    DerivedHom (M.obj x) (DGModule.restrict (u.app x) (N.obj (x.relabel j))) :=
  derivedEval (L.res a) X x t.hom

abbrev atVertex (v : V) :
    DerivedHom (M.atVertex v) (DGModule.restrict (u.atVertex v) (N.atVertex (j v))) :=
  t.app (one v)

theorem before_app (f : DerivedHom M' M) (x : VertexString V) :
    (t.before f).app x = derivedEval K X x f ≫ t.app x := by
  unfold app before
  dsimp only
  rw [HoAction.comp, derivedEval_changeCoeffD]

theorem after_app (f : DerivedHom N N') (x : VertexString V) :
    (t.after f).app x = t.app x ≫
      (DGModule.homotopical_pull (u.app x)).map (derivedEval L Y (x.relabel j) f) := by
  unfold app DerivedMap.after
  dsimp only
  rw [HoAction.comp, derivedEval_resD]

end DerivedMap

theorem Map.derivedMap_app (f : Map c u M N) (x : VertexString V) :
    f.toDerived.app x = ho (f.app x) :=
  derivedEval_ho x (mapEquiv c u M N f)

theorem Map.derivedMap_before {M' : ModuleRep K X} (f : Map c u M N) (g : M' ⟶ M) :
    f.toDerived.before (ho g) = (g.comp f).toDerived := by
  apply DerivedMap.ext
  dsimp only [DerivedMap.before, toDerived]
  rw [changeCoeffD_ho, ← ho_comp]
  rfl

theorem Map.derivedMap_after {N' : ModuleRep L Y} (f : Map c u M N) (g : N ⟶ N') :
    f.toDerived.after (ho g) = (f.comp g).toDerived := by
  apply DerivedMap.ext
  dsimp only [DerivedMap.after, toDerived]
  rw [resD_ho, ← ho_comp]
  rfl

/-- Check naturality of cells on strict morphisms. -/
theorem DerivedMap.natural {C : Type*} [Category* C] [Relative C]
    {F : C → ModuleRep K X} {G : C → ModuleRep L Y}
    (l : HoAction F) (r : HoAction G)
    (s : ∀ x, DerivedMap c u (F x) (G x))
    (h : ∀ {x y} (f : x ⟶ y),
      (s x).after (r (ho f)) = (s y).before (l (ho f)))
    {x y : C} (f : DerivedHom x y) :
    (s x).after (r f) = (s y).before (l f) := by
  apply DerivedMap.ext
  exact ((l.trans (changeCoeffD X c.verticalMap)).natural (r.trans (resD (L.resCartesian a) u))
    (fun x => (s x).hom) (fun f => congrArg DerivedMap.hom (h f).symm) f).symm

end ModuleRep

/-- A cell between linear modules. -/
abbrev SegalRep.DerivedMap (c : AlgebraRep.Map a K L) (u : ModuleDiagram.Map a X Y)
    (M : SegalRep K X) (N : SegalRep L Y) :=
  ModuleRep.DerivedMap c u M.raw N.raw

/-! ## Family cells -/

namespace SegalRep

variable {C : Type*} [Category* C]

/-- A cell between functors into linear modules, across a pair of maps. -/
structure NaturalMap (c : AlgebraRep.Map a K L) (u : ModuleDiagram.Map a X Y)
    (F : C ⥤ SegalRep K X) (G : C ⥤ SegalRep L Y) where
  cell (x) : SegalRep.DerivedMap c u (F.obj x) (G.obj x)
  natural {x y} (f : x ⟶ y) :
    (cell x).after (G.map f).hom = (cell y).before (F.map f).hom

variable {F : C ⥤ SegalRep K X} {G : C ⥤ SegalRep L Y}

def NaturalMap.app (p : NaturalMap c u F G) (x : VertexString V) :
    F ⋙ ev K X x ⟶ G ⋙ ev L Y (x.relabel j) ⋙
      (DGModule.homotopical_pull (u.app x)).lift where
  app i := (p.cell i).app x
  naturality _ _ f := by
    have h := congrArg (fun t => ModuleRep.DerivedMap.app t x) (p.natural f).symm
    rw [ModuleRep.DerivedMap.before_app, ModuleRep.DerivedMap.after_app] at h
    exact h

abbrev NaturalMap.atVertex (p : NaturalMap c u F G) (v : V) :
    F ⋙ SegalRep.atVertex K X v ⟶ G ⋙ SegalRep.atVertex L Y (j v) ⋙
      (DGModule.homotopical_pull (u.atVertex v)).lift :=
  p.app (one v)

end SegalRep

end

end OAI.CategoryTheory.DG

/-! ## Cells across successive changes -/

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
namespace DerivedMap.Composition

def left (a : AlgebraDiagram.Map j A B) (d : AlgebraRep.Map b L T) :
    L.res a ⟶ T.res (a.comp b) :=
  AlgebraRep.Map.verticalMap ((L.resMap a).comp d)

def right (a : AlgebraDiagram.Map j A B) (b : AlgebraDiagram.Map k B D) (T : AlgebraRep D) :
    AlgebraRep.Map a (T.res (a.comp b)) (T.res b) :=
  AlgebraRep.factor a b (T.resMap (a.comp b))

variable (a b T) in
theorem cartesian : (right a b T).Cartesian :=
  (AlgebraRep.Map.cartesian_iff _).mpr fun _ => by change IsIso (𝟙 _); infer_instance

def front (c : AlgebraRep.Map a K L) (d : AlgebraRep.Map b L T) (M : ModuleRep K X) :
    M.changeCoeff (c.comp d).verticalMap ⟶ (M.changeCoeff c.verticalMap).changeCoeff (left a d) :=
  changeCoeffFactor (c.comp d).verticalMap (T.res (a.comp b)).refl
    ((M.changeCoeffMap c.verticalMap).comp (changeCoeffMap (left a d) _))

def middle (u : ModuleDiagram.Map a X Y) (d : AlgebraRep.Map b L T) (N : ModuleRep L Y) :
    (N.res (L.resCartesian a) u).changeCoeff (left a d) ⟶
      (N.changeCoeff d.verticalMap).res (cartesian a b T) u :=
  (changeCoeffFactor (left a d) (right a b T)
    ((N.resMap (L.resCartesian a) u).comp (N.changeCoeffMap d.verticalMap))).verticalMap (cartesian a b T)

def rear (u : ModuleDiagram.Map a X Y) (w : ModuleDiagram.Map b Y Z) (P : ModuleRep T Z) :
    (P.res (T.resCartesian b) w).res (cartesian a b T) u ⟶
      P.res (T.resCartesian (a.comp b)) (u.comp w) :=
  Map.verticalMap ((resMap (cartesian a b T) u _).comp (P.resMap (T.resCartesian b) w))
    (T.resCartesian (a.comp b))

theorem front_component (c : AlgebraRep.Map a K L) (d : AlgebraRep.Map b L T)
    (M : ModuleRep K X) (x : VertexString V) :
    (front c d M).component x = 𝟙 (M.obj x) := rfl

theorem middle_component (u : ModuleDiagram.Map a X Y) (d : AlgebraRep.Map b L T)
    (N : ModuleRep L Y) (x : VertexString V) :
    (middle u d N).component x = 𝟙 _ := rfl

theorem rear_component (u : ModuleDiagram.Map a X Y) (w : ModuleDiagram.Map b Y Z)
    (P : ModuleRep T Z) (x : VertexString V) :
    (rear u w P).component x = 𝟙 _ := rfl

@[reassoc]
theorem front_natural (c : AlgebraRep.Map a K L) (d : AlgebraRep.Map b L T)
    {M' : ModuleRep K X} (f : DerivedHom M M') :
    changeCoeffD X (c.comp d).verticalMap f ≫ ho (front c d M') =
      ho (front c d M) ≫ changeCoeffD X (left a d) (changeCoeffD X c.verticalMap f) := by
  refine (changeCoeffD X (c.comp d).verticalMap).natural
    ((changeCoeffD X c.verticalMap).trans (changeCoeffD X (left a d)))
    (fun M => ho (front c d M)) ?_ f
  intro _ _ h
  rw [HoAction.trans_apply, changeCoeffD_ho, changeCoeffD_ho, changeCoeffD_ho, ← ho_comp, ← ho_comp]
  rfl

@[reassoc]
theorem middle_natural (u : ModuleDiagram.Map a X Y) (d : AlgebraRep.Map b L T)
    {N' : ModuleRep L Y} (f : DerivedHom N N') :
    changeCoeffD X (left a d) (resD (L.resCartesian a) u f) ≫ ho (middle u d N') =
      ho (middle u d N) ≫ resD (cartesian a b T) u (changeCoeffD Y d.verticalMap f) := by
  refine ((resD (L.resCartesian a) u).trans (changeCoeffD X (left a d))).natural
    ((changeCoeffD Y d.verticalMap).trans (resD (cartesian a b T) u))
    (fun N => ho (middle u d N)) ?_ f
  intro _ _ h
  rw [HoAction.trans_apply, HoAction.trans_apply, resD_ho, changeCoeffD_ho, changeCoeffD_ho,
      resD_ho,
    ← ho_comp, ← ho_comp]
  rfl

theorem rear_natural (u : ModuleDiagram.Map a X Y) (w : ModuleDiagram.Map b Y Z)
    {P' : ModuleRep T Z} (f : DerivedHom P P') :
    resD (cartesian a b T) u (resD (T.resCartesian b) w f) ≫ ho (rear u w P') =
      ho (rear u w P) ≫ resD (T.resCartesian (a.comp b)) (u.comp w) f := by
  refine ((resD (T.resCartesian b) w).trans (resD (cartesian a b T) u)).natural
    (resD (T.resCartesian (a.comp b)) (u.comp w))
    (fun P => ho (rear u w P)) ?_ f
  intro _ _ h
  rw [HoAction.trans_apply, resD_ho, resD_ho, resD_ho, ← ho_comp, ← ho_comp]
  rfl

end DerivedMap.Composition

namespace DerivedMap
open _root_.OAI.CategoryTheory.DG.ModuleRep.DerivedMap.Composition

/-- Combine cells across successive changes. -/
def compOver (p : DerivedMap c u M N) (q : DerivedMap d w N P) :
    DerivedMap (c.comp d) (u.comp w) M P :=
  ⟨ho (front c d M) ≫
    changeCoeffD X (left a d) p.hom ≫
    ho (middle u d N) ≫
    resD (cartesian a b T) u q.hom ≫
    ho (rear u w P)⟩

theorem compOver_app (p : DerivedMap c u M N) (q : DerivedMap d w N P) (x : VertexString V) :
    (p.compOver q).app x = p.app x ≫
      (DGModule.homotopical_pull (u.app x)).map (q.app (x.relabel j)) := by
  unfold app
  dsimp only [compOver]
  rw [HoAction.comp, HoAction.comp, HoAction.comp, HoAction.comp,
    derivedEval_changeCoeffD, derivedEval_resD, derivedEval_ho, derivedEval_ho, derivedEval_ho,
    front_component, middle_component, rear_component]
  erw [ho_id, ho_id, ho_id, id_comp, id_comp, comp_id]

theorem compOver_before (p : DerivedMap c u M N) (q : DerivedMap d w N P)
    {M' : ModuleRep K X} (f : DerivedHom M' M) :
    (p.compOver q).before f = (p.before f).compOver q := by
  apply DerivedMap.ext
  dsimp only [before, compOver]
  rw [front_natural_assoc, HoAction.comp, assoc]

theorem compOver_after (p : DerivedMap c u M N) (q : DerivedMap d w N P)
    {P' : ModuleRep T Z} (f : DerivedHom P P') :
    (p.compOver q).after f = p.compOver (q.after f) := by
  apply DerivedMap.ext
  dsimp only [DerivedMap.after, compOver]
  simp only [HoAction.comp, assoc, rear_natural]

theorem compOver_exchange (p : DerivedMap c u M N)
    {N' : ModuleRep L Y} (f : DerivedHom N N') (q : DerivedMap d w N' P) :
    (p.after f).compOver q = p.compOver (q.before f) := by
  apply DerivedMap.ext
  dsimp only [before, DerivedMap.after, compOver]
  simp only [HoAction.comp, assoc, middle_natural_assoc]

end DerivedMap

end ModuleRep

end

end OAI.CategoryTheory.DG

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

variable {a' : AlgebraDiagram.Map j A B}
  {c' : AlgebraRep.Map a' K L}
  {u' : ModuleDiagram.Map a' X Y}

namespace ModuleDiagram.Map

def Agree (u : ModuleDiagram.Map a X Y) (u' : ModuleDiagram.Map a' X Y) :=
  ∀ x, u.app x = u'.app x

namespace Agree

theorem refl (u : ModuleDiagram.Map a X Y) : u.Agree u := fun _ => rfl

theorem eq {v : ModuleDiagram.Map a X Y} (h : u.Agree v) : u = v :=
  ModuleDiagram.Map.ext (funext h)

end Agree
end ModuleDiagram.Map

namespace AlgebraRep.Map

def Agree (c : AlgebraRep.Map a K L) (c' : AlgebraRep.Map a' K L) :=
  ∀ x, c.total.app x = c'.total.app x

namespace Agree

theorem refl (c : AlgebraRep.Map a K L) : c.Agree c := fun _ => rfl

theorem symm (h : c.Agree c') : c'.Agree c := fun x => (h x).symm

theorem base (h : c.Agree c') : a = a' :=
  AlgebraDiagram.Map.ext (funext fun x => congrArg TotalRepOver.Hom.base (h x))

private theorem over_injective {X Y : TotalRep} {f : X.base ⟶ Y.base}
    {g g' : X.rep ⟶ DGModule.restrict f Y.rep}
    (h : (⟨f, g⟩ : X ⟶ Y) = ⟨f, g'⟩) : g = g' := by
  injection h

theorem eq {k : AlgebraRep.Map a K L} (h : c.Agree k) : c = k :=
  AlgebraRep.Map.ext (funext fun x => over_injective
    (X := K.total.obj x) (Y := L.total.obj _) (h x))

/-- Induction principle for comparing changes of system. -/
@[elab_as_elim]
def ind
    (motive : ∀ {a' : AlgebraDiagram.Map j A B} {c' : AlgebraRep.Map a' K L}
      {u' : ModuleDiagram.Map a' X Y}, c.Agree c' → u.Agree u' → Sort*)
    (self : motive (Agree.refl c) (.refl u))
    (hc : c.Agree c') (hu : u.Agree u') :
    motive hc hu := by
  obtain rfl := hc.base
  obtain rfl := hc.eq
  obtain rfl := hu.eq
  exact self

end Agree
end AlgebraRep.Map

namespace ModuleRep.DerivedMap

def congrEquiv (hc : c.Agree c') (hu : u.Agree u') :
    DerivedMap c u M N ≃ DerivedMap c' u' M N :=
  AlgebraRep.Map.Agree.ind (motive := fun {_ c' u'} _ _ =>
    DerivedMap c u M N ≃ DerivedMap c' u' M N) (.refl _) hc hu

def castMap (t : DerivedMap c u M N) (hc : c.Agree c') (hu : u.Agree u') :
    DerivedMap c' u' M N :=
  congrEquiv hc hu t

variable (t : DerivedMap c u M N) (hc : c.Agree c') (hu : u.Agree u')

theorem castMap_app (x) : HEq ((t.castMap hc hu).app x) (t.app x) := by
  induction hc, hu using AlgebraRep.Map.Agree.ind
  exact HEq.rfl

theorem castMap_before {M' : ModuleRep K X} (f : DerivedHom M' M) :
    (t.castMap hc hu).before f = (t.before f).castMap hc hu := by
  induction hc, hu using AlgebraRep.Map.Agree.ind
  rfl

theorem castMap_after {N' : ModuleRep L Y} (f : DerivedHom N N') :
    (t.castMap hc hu).after f = (t.after f).castMap hc hu := by
  induction hc, hu using AlgebraRep.Map.Agree.ind
  rfl

end ModuleRep.DerivedMap

def SegalRep.NaturalMap.move {C : Type*} [Category* C] {F : C ⥤ SegalRep K X} {G : C ⥤ SegalRep L Y}
    (p : NaturalMap c u F G) (hc : c.Agree c') (hu : u.Agree u') :
    NaturalMap c' u' F G where
  cell x := (p.cell x).castMap hc hu
  natural f := by rw [ModuleRep.DerivedMap.castMap_after, ModuleRep.DerivedMap.castMap_before, p.natural]

namespace SegalRep
open ModuleRep

private theorem pull_natural (hc : c.Cartesian) (u : ModuleDiagram.Map a X Y) {N' : ModuleRep L Y}
    (f : DerivedHom N N') :
    (N.resMap hc u).toDerived.after f =
      (N'.resMap hc u).toDerived.before (resD hc u f) := by
  refine ModuleRep.DerivedMap.natural (resD hc u) .refl (fun N => (N.resMap hc u).toDerived)
    ?_ f
  intro m n g
  change (resMap hc u m).toDerived.after (ho g) = _
  rw [resD_ho, Map.derivedMap_after, Map.derivedMap_before]
  rfl

def pullNaturalMap (hc : c.Cartesian) (u : ModuleDiagram.Map a X Y) :
    NaturalMap c u (SegalRep.pull hc u) (𝟭 _) where
  cell N := (N.raw.resMap hc u).toDerived
  natural f := pull_natural hc u f.hom

variable {K' : AlgebraRep A}

private theorem changeCoeff_natural (w : K ⟶ K') {M' : ModuleRep K X}
    (f : DerivedHom M M') :
    (M.changeCoeffMap w).toDerived.after (changeCoeffD X w f) =
      (M'.changeCoeffMap w).toDerived.before f := by
  refine ModuleRep.DerivedMap.natural .refl (changeCoeffD X w)
    (fun M => (M.changeCoeffMap w).toDerived)
    ?_ f
  intro m n g
  change _ = (changeCoeffMap w n).toDerived.before (ho g)
  rw [changeCoeffD_ho, Map.derivedMap_after, Map.derivedMap_before]
  rfl

def pushCoeffNaturalMap (X : ModuleDiagram A loose) {w : K ⟶ K'} (hw : WeakEq w) :
    NaturalMap w X.refl (𝟭 _) (SegalRep.pushCoeff X hw) where
  cell M := (M.raw.changeCoeffMap w).toDerived
  natural f := changeCoeff_natural w f.hom

theorem refl_natural {M' : ModuleRep K X} (f : DerivedHom M M') :
    M.refl.toDerived.after f = M'.refl.toDerived.before f := by
  refine ModuleRep.DerivedMap.natural .refl .refl (fun M => M.refl.toDerived) ?_ f
  intro m n g
  change m.refl.toDerived.after (ho g) = n.refl.toDerived.before (ho g)
  rw [Map.derivedMap_after, Map.derivedMap_before]
  rfl

def selfNaturalMap : NaturalMap K.refl X.refl (𝟭 _) (𝟭 _) where
  cell M := M.raw.refl.toDerived
  natural f := refl_natural f.hom

end SegalRep

end

end OAI.CategoryTheory.DG

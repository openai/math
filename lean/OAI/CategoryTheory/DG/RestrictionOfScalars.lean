import OAI.CategoryTheory.DG.OperationSquares

/-!
A module pulls back by pointwise cartesian restriction. Cocartesian lifts give the corresponding
change of coefficients.
-/

/-! ## Restricting broad modules -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory
open RepLift TotalRepOver DGModule

variable {V W U : Type} {loose : Bool}
  {j : V → W} {k : W → U}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {D : AlgebraDiagram U DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
  {K : AlgebraRep A} {L : AlgebraRep B} {T : AlgebraRep D}
  {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose} {Z : ModuleDiagram D loose}
  {c : AlgebraRep.Map a K L} {d : AlgebraRep.Map b L T}
  {u : ModuleDiagram.Map a X Y} {w : ModuleDiagram.Map b Y Z}
  {M : ModuleRep K X} {N : ModuleRep L Y} {P : ModuleRep T Z}

namespace AlgebraRep
variable (a L)

namespace ViaBase

def value (x) : DGModule (A.obj x) :=
  restrict (a.app x) (L.obj (x.relabel j))

def obj (x : VertexString V) : TotalRep := ⟨_, value a L x⟩

def slot (x) : obj a L x ⟶ L.total.obj (x.relabel j) :=
  ⟨a.app x, 𝟙 _⟩

theorem cartesian (x) : Cartesian forgetRep (slot a L x) :=
  cartesian_pullArrow (Q := 𝟭 DG.DGCat) _ _

theorem findMap {x y} (f : VertexString.ActiveMap false x y) :
    TotalRep.HasLift (A.map f) (fun r => MapSquare (slot a L x) (slot a L y) r
      (L.total.map (f.relabel j))) :=
  TotalRep.hasLift_cartesian _ _ _ (a.onMap f) (cartesian a L y)

theorem findSplit {x l r} (p : CutAt x l r) :
    TotalRep.HasLift (A.split p) (fun t => MapSquare (slot a L x) (slot a L l ⊗ₘ slot a L r) t
      (L.total.split (p.relabel j))) :=
  TotalRep.hasLift_cartesian _ _ _ (a.onSplit p) (cartesian_tensor (cartesian ..) (cartesian ..))

theorem findUnit (v) :
    TotalRep.HasLift (A.unit v) (fun t => MapSquare (slot a L (VertexString.one v)) (𝟙 _) t
      (L.total.unit (j v))) :=
  TotalRep.hasLift_cartesian _ _ _ (a.onUnit v) (Cartesian.ofIso _)

end ViaBase

open ViaBase

def res : AlgebraRep A where
  obj := value a L
  map f := (findMap a L f).out
  split p := (findSplit a L p).split
  unit v := (findUnit a L v).unit
  law := {
    map_id x :=
      (findMap a L (.id x)).spec.cartesian (.id _) (cartesian ..)
        (L.total.law.map_id _) (A.law.map_id _)
    map_comp f g :=
      (findMap a L (f.comp g)).spec.cartesian
        ((findMap a L f).spec.comp (findMap a L g).spec) (cartesian ..)
        (L.total.law.map_comp (f.relabel j) (g.relabel j)) (A.law.map_comp f g)
    nat {_ _ _ _ _ _ p q f g h} e :=
      ((findMap a L f).spec.comp (findSplit a L q).split_spec).cartesian
        ((findSplit a L p).split_spec.comp
          ((findMap a L g).spec.tensor (findMap a L h).spec))
        (cartesian_tensor (cartesian ..) (cartesian ..)) (L.total.law.nat (e.relabel j)) (A.law.nat e)
    coassoc p q r s :=
      ((findSplit a L p).split_spec.comp
        (((findSplit a L q).split_spec.right _).comp (.associator ..))).cartesian
        ((findSplit a L r).split_spec.comp ((findSplit a L s).split_spec.left _))
        (cartesian_tensor (cartesian ..) (cartesian_tensor (cartesian ..) (cartesian ..)))
        (L.total.law.coassoc (p.relabel j) (q.relabel j) (r.relabel j) (s.relabel j))
        (A.law.coassoc p q r s)

    start x :=
      ((findSplit a L (.start x)).split_spec.comp
        ((findUnit a L _).unit_spec.right _)).cartesian
        (.unitLeft _) (cartesian_tensor (Cartesian.ofIso _) (cartesian ..))
        (L.total.law.start (x.relabel j)) (A.law.start x)
    finish x :=
      ((findSplit a L (.finish x)).split_spec.comp
        ((findUnit a L _).unit_spec.left _)).cartesian
        (.unitRight _) (cartesian_tensor (cartesian ..) (Cartesian.ofIso _))
        (L.total.law.finish (x.relabel j)) (A.law.finish x)
    normal v := by
      refine Cartesian.isIso (π := forgetRep) ?_ (A.law.normal v)
      apply (Cartesian.ofIso (𝟙 _)).cancel
      rw [(findUnit a L v).unit_spec.square]
      exact (cartesian ..).comp (Cartesian.ofIso _)
  }

/-- Canonical comparison. -/
def resMap : Map a (AlgebraRep.res a L) L where
  app _ := 𝟙 _
  maps := {
    nat f := (findMap a L f).spec.square
    split p := (findSplit a L p).split_spec.square.symm
    unit v := (findUnit a L v).unit_spec.square.symm.trans (comp_id _)
  }

theorem resCartesian : (resMap a L).Cartesian :=
  cartesian a L

end AlgebraRep

namespace ModuleRep

namespace ViaBase

variable (u N)

def value (x) : DGModule (X.obj x) :=
  restrict (u.app x) (N.obj (x.relabel j))

def obj (x : VertexString V) : TotalRep := ⟨_, value u N x⟩

def slot (x) : obj u N x ⟶ N.total.obj (x.relabel j) :=
  ⟨u.app x, 𝟙 _⟩

theorem cartesian (x) : Cartesian forgetRep (slot u N x) :=
  cartesian_pullArrow (Q := 𝟭 DG.DGCat) _ _

theorem findMap {x y} (f : VertexString.ActiveMap loose x y) :
    TotalRep.HasLift (X.map f) (fun r => MapSquare (slot u N x) (slot u N y) r
      (N.total.map (f.relabel j))) :=
  TotalRep.hasLift_cartesian _ _ _ (u.onMap f) (cartesian u N y)

theorem findSplit (hc : c.Cartesian) {x l r} (p : CutAt x l r) :
    TotalRep.HasLift (X.split p) (fun t => MapSquare (slot u N x)
      (c.total.app l ⊗ₘ slot u N r) t (N.total.split (p.relabel j))) :=
  TotalRep.hasLift_cartesian _ _ _ (u.onSplit p) (cartesian_tensor (hc l) (cartesian ..))

end ViaBase

open ViaBase

/-- Restriction of broad modules. -/
def res (hc : c.Cartesian) (u : ModuleDiagram.Map a X Y) (N : ModuleRep L Y) : ModuleRep K X where
  obj := value u N
  map f := (findMap u N f).out
  split p := (findSplit u N hc p).split
  law := {
    map_id x :=
      (findMap u N (.id x)).spec.cartesian (.id _) (cartesian ..)
        (N.total.law.map_id _) (X.law.map_id _)
    map_comp f g :=
      (findMap u N (f.comp g)).spec.cartesian
        ((findMap u N f).spec.comp (findMap u N g).spec) (cartesian ..)
        (N.total.law.map_comp (f.relabel j) (g.relabel j)) (X.law.map_comp f g)
    nat {_ _ _ _ _ _ p q f g h} e :=
      ((findMap u N f).spec.comp (findSplit u N hc q).split_spec).cartesian
        ((findSplit u N hc p).split_spec.comp
          ((c.total.onMap g).tensor (findMap u N h).spec))
        (cartesian_tensor (hc _) (cartesian ..)) (N.total.law.nat (e.relabel j)) (X.law.nat e)
    coassoc p q r s :=
      ((findSplit u N hc p).split_spec.comp
        (((c.total.onSplit q).right _).comp (.associator ..))).cartesian
        ((findSplit u N hc r).split_spec.comp ((findSplit u N hc s).split_spec.left _))
        (cartesian_tensor (hc _) (cartesian_tensor (hc _) (cartesian ..)))
        (N.total.law.coassoc (p.relabel j) (q.relabel j) (r.relabel j) (s.relabel j))
        (X.law.coassoc p q r s)
    start x :=
      ((findSplit u N hc (.start x)).split_spec.comp
        ((c.total.onUnit _).right _)).cartesian
        (.unitLeft _) (cartesian_tensor (Cartesian.ofIso _) (cartesian ..))
        (N.total.law.start (x.relabel j)) (X.law.start x)
  }

/-- Canonical comparison. -/
def resMap (hc : c.Cartesian) (u : ModuleDiagram.Map a X Y) (N : ModuleRep L Y) :
    Map c u (ModuleRep.res hc u N) N where
  app _ := 𝟙 _
  maps := {
    nat f := (findMap u N f).spec.square
    split p := (findSplit u N hc p).split_spec.square.symm
  }

theorem resCartesian (hc : c.Cartesian) (u : ModuleDiagram.Map a X Y) (N : ModuleRep L Y) :
    (resMap hc u N).Cartesian :=
  cartesian u N

theorem Segal.res (hc : c.Cartesian) (u : ModuleDiagram.Map a X Y) (h : N.Segal) :
    (N.res hc u).Segal :=
  h.of_quasi (resCartesian hc u N).quasi hc.quasi

end ModuleRep

end

end OAI.CategoryTheory.DG

/-!
## Cartesian property of restriction

A morphism into a module factors through a restriction to a module on a smaller base, if its
underlying base morphism factors.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory
open RepLift TotalRepOver DGModule

theorem MapSquare.of_cartesian_right
    {X X' X'' Y Y' Y'' : TotalRep} {a : X ⟶ X'} {b : Y ⟶ Y'} {a' : X' ⟶ X''}
    {b' : Y' ⟶ Y''} {a'' : X ⟶ X''} {b'' : Y ⟶ Y''}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {h : X'' ⟶ Y''}
    (p : MapSquare a'' b'' f h) (q : MapSquare a' b' g h)
    (ha : a ≫ a' = a'') (hb : b ≫ b' = b'')
    (t : Cartesian forgetRep b')
    (r : MapSquare a.base b.base f.base g.base) :
    MapSquare a b f g := by
  refine ⟨t.ext r.square ?_⟩
  rw [Category.assoc, hb, p.square, Category.assoc, q.square, ← ha, Category.assoc]

theorem tensor_comp_eq {C : Type*} [Category C] [MonoidalCategory C]
    {A A' B B' D D' : C}
    {f : A ⟶ B} {g : B ⟶ D} {h : A ⟶ D}
    {f' : A' ⟶ B'} {g' : B' ⟶ D'} {h' : A' ⟶ D'}
    (e : f ≫ g = h) (e' : f' ≫ g' = h') :
    (f ⊗ₘ f') ≫ (g ⊗ₘ g') = (h ⊗ₘ h') := by
  rw [tensorHom_comp_tensorHom, e, e']

variable {V W U : Type} {loose : Bool}
  {j : V → W} {k : W → U}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {D : AlgebraDiagram U DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
  {K : AlgebraRep A} {L : AlgebraRep B} {T : AlgebraRep D}
  {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose} {Z : ModuleDiagram D loose}
  {c : AlgebraRep.Map a K L} {d : AlgebraRep.Map b L T}
  {u : ModuleDiagram.Map a X Y} {w : ModuleDiagram.Map b Y Z}
  {M : ModuleRep K X} {N : ModuleRep L Y} {P : ModuleRep T Z}

variable {a' : AlgebraDiagram.Map (k ∘ j) A D}
  {c' : AlgebraRep.Map a' K T}
  {u' : ModuleDiagram.Map a' X Z}

/-- Make a morphism given components, if composing them with a given pointwise cartesian
morphism yields a morphism. -/
def AlgebraRep.Map.Cartesian.test (h : d.Cartesian) (a : AlgebraDiagram.Map j A B)
    (g : Map a' K T)
    (t : ∀ x, K.obj x ⟶ restrict (a.app x) (L.obj (x.relabel j)))
    (s : ∀ x, (show K.total.obj x ⟶ L.total.obj (x.relabel j) from
        ⟨a.app x, t x⟩) ≫ d.total.app (x.relabel j) = g.total.app x) :
    Map a K L where
  app := t
  maps := {
    nat f := ((g.total.onMap f).of_cartesian_right (d.total.onMap (f.relabel j))
      (s _) (s _) (h _) (a.onMap f)).square
    split p := ((g.total.onSplit p).of_cartesian_right (d.total.onSplit (p.relabel j))
      (s _) (tensor_comp_eq (s _) (s _)) (cartesian_tensor (h _) (h _))
      (a.onSplit p)).square.symm
    unit v := ((g.total.onUnit v).of_cartesian_right (d.total.onUnit (j v))
      (s _) (id_comp _) (Cartesian.ofIso _) (a.onUnit v)).square.symm.trans (comp_id _)
  }

def ModuleRep.Map.Cartesian.test {f : Map d w N P} (h : f.Cartesian) (hd : d.Cartesian)
    (c : AlgebraRep.Map a K L) (u : ModuleDiagram.Map a X Y)
    (g : Map c' u' M P)
    (e : ∀ x, c.total.app x ≫ d.total.app (x.relabel j) = c'.total.app x)
    (t : ∀ x, M.obj x ⟶ restrict (u.app x) (N.obj (x.relabel j)))
    (s : ∀ x, (show M.total.obj x ⟶ N.total.obj (x.relabel j) from
        ⟨u.app x, t x⟩) ≫ f.total.app (x.relabel j) = g.total.app x) :
    Map c u M N where
  app := t
  maps := {
    nat r := ((g.total.onMap r).of_cartesian_right (f.total.onMap (r.relabel j))
      (s _) (s _) (h _) (u.onMap r)).square
    split p := ((g.total.onSplit p).of_cartesian_right (f.total.onSplit (p.relabel j))
      (s _) (tensor_comp_eq (e _) (s _)) (cartesian_tensor (hd _) (h _))
      (u.onSplit p)).square.symm
  }

/-- Factor a morphism through a restriction. -/
def AlgebraRep.factor (a : AlgebraDiagram.Map j A B) (b : AlgebraDiagram.Map k B D)
    (f : Map (a.comp b) K T) :
    Map a K (T.res b) :=
  (T.resCartesian b).test a f f.app (fun _ => rfl)

def ModuleRep.factor (c : AlgebraRep.Map a K L) (u : ModuleDiagram.Map a X Y)
    (hd : d.Cartesian) (w : ModuleDiagram.Map b Y Z)
    (f : Map (c.comp d) (u.comp w) M P) :
    Map c u M (P.res hd w) :=
  (P.resCartesian hd w).test hd c u f (fun _ => rfl) f.app (fun _ => rfl)

def AlgebraRep.Map.verticalMap (c : Map a K L) : K ⟶ L.res a :=
  factor A.refl a c

/-- Restriction functor. -/
def AlgebraRep.pull (a : AlgebraDiagram.Map j A B) : AlgebraRep B ⥤ AlgebraRep A where
  obj := AlgebraRep.res a
  map f := AlgebraRep.Map.verticalMap ((resMap a _).comp f)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem AlgebraRep.pull_homotopical (a : AlgebraDiagram.Map j A B) :
    Homotopical (AlgebraRep.pull a) :=
  fun _ _ _ h x i => h (x.relabel j) ((a.app x).obj i)

def ModuleRep.Map.verticalMap (f : Map c u M N) (hc : c.Cartesian) : M ⟶ N.res hc u :=
  factor K.refl X.refl hc u f

def ModuleRep.pull (hc : c.Cartesian) (u : ModuleDiagram.Map a X Y) :
    ModuleRep L Y ⥤ ModuleRep K X where
  obj := ModuleRep.res hc u
  map f := ModuleRep.Map.verticalMap ((resMap hc u _).comp f) hc
  map_id _ := rfl
  map_comp _ _ := rfl

theorem ModuleRep.pull_homotopical (hc : c.Cartesian) (u : ModuleDiagram.Map a X Y) :
    Homotopical (ModuleRep.pull hc u) :=
  fun _ _ _ h x i => h (x.relabel j) ((u.app x).obj i)

def SegalRep.pull (hc : c.Cartesian) (u : ModuleDiagram.Map a X Y) : SegalRep L Y ⥤ SegalRep K X :=
  SegalRep.lift _ (ModuleRep.pull_homotopical hc u) (fun _ => ModuleRep.Segal.res hc u)

/-! ## Isomorphisms -/

theorem ModuleRep.isIso_iff {N : ModuleRep K X} (f : M ⟶ N) :
    IsIso f ↔ ∀ x, IsIso (f.component x) := by
  constructor
  · intro hf x
    exact (ModuleRep.ev K X x).map_isIso f
  · intro h
    have hf := (ModuleRep.Map.cartesian_iff f).mpr h
    have p x : (show N.total.obj x ⟶ M.total.obj x from
        ⟨𝟙 _, inv (f.component x)⟩) ≫ f.total.app x = 𝟙 _ :=
      congrArg (TotalRep.fiber _ |>.map) (IsIso.inv_hom_id (f.component x))
    exact ⟨hf.test K.cartesian_refl K.refl X.refl N.refl (fun _ => rfl)
        (fun x => inv (f.component x)) p,
      ModuleRep.Map.ext (funext fun x => IsIso.hom_inv_id (f.component x)),
      ModuleRep.Map.ext (funext fun x => IsIso.inv_hom_id (f.component x))⟩

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory
open DGModule RepLift TotalRepOver

theorem MapSquare.past
    {X X' X'' Y Y' Y'' : TotalRep} {a : X ⟶ X'} {b : Y ⟶ Y'} {a' : X' ⟶ X''}
    {b' : Y' ⟶ Y''} {a'' : X ⟶ X''} {b'' : Y ⟶ Y''}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {h : X'' ⟶ Y''}
    (p : MapSquare a'' b'' f h) (q : MapSquare a b f g)
    (ha : a ≫ a' = a'') (hb : b ≫ b' = b'')
    (t : Cocartesian forgetRep a)
    (r : MapSquare a'.base b'.base g.base h.base) :
    MapSquare a' b' g h := by
  refine ⟨t.ext r.square ?_⟩
  rw [← Category.assoc, ← q.square, Category.assoc, hb, p.square,
    ← ha, Category.assoc]

namespace ModuleRep

variable {V W : Type} {loose : Bool} {j : V → W}
  {A B : AlgebraDiagram V DG.DGCat} {D : AlgebraDiagram W DG.DGCat}
  {a : AlgebraDiagram.Map id A B} {b : AlgebraDiagram.Map j B D}
  {K : AlgebraRep A} {L : AlgebraRep B} {T : AlgebraRep D}
  {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose} {Z : ModuleDiagram D loose}
  {c : AlgebraRep.Map a K L} {u : ModuleDiagram.Map a X Y}
  {M : ModuleRep K X} {N : ModuleRep L Y} {P : ModuleRep T Z}

def Map.Cocartesian (f : Map c u M N) : Prop :=
  ∀ x, RepLift.Cocartesian forgetRep (f.total.app x)

structure PushforwardData (u : ModuleDiagram.Map a X Y) (M : ModuleRep K X) where
  value (x) : DGModule (Y.obj x)
  app (x) : M.obj x ⟶ restrict (u.app x) (value x)
  cocartesian_app (x) : Cocartesian forgetRep (x := M.total.obj x) (y := ⟨_, value x⟩) ⟨u.app x, app x⟩

namespace PushforwardData

variable (S : PushforwardData u M)

def obj (x : VertexString V) : TotalRep :=
  ⟨_, S.value x⟩

def slot (x) : M.total.obj x ⟶ S.obj x :=
  ⟨u.app x, S.app x⟩

theorem cocartesian (x) : Cocartesian forgetRep (S.slot x) := S.cocartesian_app x

theorem findMap {x y} (f : VertexString.ActiveMap loose x y) :
    TotalRep.HasLift (Y.map f) (fun t => MapSquare (S.slot x) (S.slot y) (M.total.map f) t) :=
  TotalRep.hasLift_cocartesian _ _ _ (u.onMap f) (S.cocartesian x)

theorem findSplit (c : AlgebraRep.Map a K L) {x l r} (p : CutAt x l r) :
    TotalRep.HasLift (Y.split p) (fun t => MapSquare (S.slot x)
      (c.total.app l ⊗ₘ S.slot r) (M.total.split p) t) :=
  TotalRep.hasLift_cocartesian _ _ _ (u.onSplit p) (S.cocartesian x)

def extend (c : AlgebraRep.Map a K L) : ModuleRep L Y where
  obj := S.value
  map f := (S.findMap f).out
  split p := (S.findSplit c p).split
  law := {
    map_id x :=
      (S.findMap (.id x)).spec.cocartesian (.id _) (S.cocartesian _)
        (M.total.law.map_id _) (Y.law.map_id _)
    map_comp f g :=
      (S.findMap (f.comp g)).spec.cocartesian
        ((S.findMap f).spec.comp (S.findMap g).spec) (S.cocartesian _)
        (M.total.law.map_comp f g) (Y.law.map_comp f g)
    nat {_ _ _ _ _ _ p q f g h} e :=
      ((S.findMap f).spec.comp (S.findSplit c q).split_spec).cocartesian
        ((S.findSplit c p).split_spec.comp
          ((c.total.onMap g).tensor (S.findMap h).spec))
        (S.cocartesian _) (M.total.law.nat e) (Y.law.nat e)
    coassoc p q r s :=
      ((S.findSplit c p).split_spec.comp
        (((c.total.onSplit q).right _).comp (.associator ..))).cocartesian
        ((S.findSplit c r).split_spec.comp ((S.findSplit c s).split_spec.left _))
        (S.cocartesian _)
        (M.total.law.coassoc p q r s)
        (Y.law.coassoc p q r s)
    start x :=
      ((S.findSplit c (.start x)).split_spec.comp
        ((c.total.onUnit _).right _)).cocartesian
        (.unitLeft _) (S.cocartesian _)
        (M.total.law.start x) (Y.law.start x)
  }

/-- Canonical comparison. -/
def arrow (c : AlgebraRep.Map a K L) : Map c u M (S.extend c) where
  app := S.app
  maps := {
    nat f := (S.findMap f).spec.square
    split p := (S.findSplit c p).split_spec.square.symm
  }

theorem arrow_cocartesian (c : AlgebraRep.Map a K L) : (S.arrow c).Cocartesian :=
  S.cocartesian

end PushforwardData

variable {a' : AlgebraDiagram.Map j A D}
  {c' : AlgebraRep.Map a' K T} {u' : ModuleDiagram.Map a' X Z}

def Map.Cocartesian.test {f : Map c u M N} (h : f.Cocartesian)
    (d : AlgebraRep.Map b L T) (w : ModuleDiagram.Map b Y Z)
    (g : Map c' u' M P)
    (e : ∀ x, c.total.app x ≫ d.total.app x = c'.total.app x)
    (t : ∀ x, N.obj x ⟶ restrict (w.app x) (P.obj (x.relabel j)))
    (s : ∀ x, f.total.app x ≫ (show N.total.obj x ⟶ P.total.obj (x.relabel j) from
        ⟨w.app x, t x⟩) = g.total.app x) :
    Map d w N P where
  app := t
  maps := {
    nat r := ((g.total.onMap r).past (f.total.onMap r)
      (s _) (s _) (h _) (w.onMap r)).square
    split p := ((g.total.onSplit p).past (f.total.onSplit p)
      (s _) (tensor_comp_eq (e _) (s _)) (h _) (w.onSplit p)).square.symm
  }

end ModuleRep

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
variable {K' : AlgebraRep A}

def plain (M : ModuleRep K X) : PushforwardData X.refl M where
  value := M.obj
  app _ := 𝟙 _
  cocartesian_app _ := Cocartesian.ofIso (𝟙 _)

def changeCoeff (w : K ⟶ K') (M : ModuleRep K X) : ModuleRep K' X :=
  M.plain.extend w

def changeCoeffMap (w : K ⟶ K') (M : ModuleRep K X) :
    Map w X.refl M (M.changeCoeff w) :=
  M.plain.arrow w

theorem changeCoeffCocartesian (w : K ⟶ K') (M : ModuleRep K X) :
    (M.changeCoeffMap w).Cocartesian :=
  M.plain.arrow_cocartesian w

def changeCoeffFactor (w : K ⟶ K') (d : AlgebraRep.Map a K' L)
    (f : Map (w.comp d) u M N) :
    Map d u (M.changeCoeff w) N :=
  (M.changeCoeffCocartesian w).test d u f (fun _ => rfl) f.app (fun _ => rfl)

def pushCoeff (X : ModuleDiagram A loose) (w : K ⟶ K') :
    ModuleRep K X ⥤ ModuleRep K' X where
  obj := changeCoeff w
  map f := changeCoeffFactor w K'.refl (f.comp (changeCoeffMap w _))
  map_id _ := rfl
  map_comp _ _ := rfl

theorem pushCoeff_homotopical (X : ModuleDiagram A loose) (w : K ⟶ K') :
    Homotopical (pushCoeff X w) :=
  fun _ _ _ h => h

theorem Segal.changeCoeff (h : M.Segal) {w : K ⟶ K'} (hw : WeakEq w) :
    (M.changeCoeff w).Segal := by
  let t := (M.changeCoeffMap w).total
  have r (x) : t.app x = 𝟙 (M.total.obj x) := rfl
  rw [segal_iff] at h ⊢
  intro x l r' p
  have b : FiberQuasi (t.app x ≫ (M.changeCoeff w).total.split p) := by
    rw [t.maps.split p]
    exact (h p).comp (FiberQuasi.tensor (show FiberQuasi (w.total.app l) from hw l)
      (FiberQuasi.ofIso (𝟙 _)))
  rw [r, id_comp] at b
  exact b

end ModuleRep

def SegalRep.pushCoeff (X : ModuleDiagram A loose) {K' : AlgebraRep A} {w : K ⟶ K'}
    (hw : WeakEq w) :
    SegalRep K X ⥤ SegalRep K' X :=
  SegalRep.lift _ (ModuleRep.pushCoeff_homotopical X w) (fun _ h => h.changeCoeff hw)

namespace ModuleRep

variable {K' : AlgebraRep A}

def mapEquivComp (h : K ⟶ K') {d : AlgebraRep.Map a K' L} (hd : d.Cartesian)
    (u : ModuleDiagram.Map a X Y) (M : ModuleRep K X) (N : ModuleRep L Y) :
    Map (h.comp d) u M N ≃ (M.changeCoeff h ⟶ N.res hd u) where
  toFun f := (changeCoeffFactor h d f).verticalMap hd
  invFun g := (M.changeCoeffMap h).comp (g.comp (N.resMap hd u))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical normal form. All data on components unchanged. -/
def mapEquiv (c : AlgebraRep.Map a K L) (u : ModuleDiagram.Map a X Y)
    (M : ModuleRep K X) (N : ModuleRep L Y) :
    Map c u M N ≃ (M.changeCoeff c.verticalMap ⟶ N.res (L.resCartesian a) u) :=
  mapEquivComp c.verticalMap (L.resCartesian a) u M N

end ModuleRep

end

end OAI.CategoryTheory.DG

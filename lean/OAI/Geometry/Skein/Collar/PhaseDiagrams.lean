import OAI.CategoryTheory.DG.InvarianceUnderRestriction
import OAI.CategoryTheory.DG.MonoidalInvolution
import OAI.Geometry.Skein.EnhancedSewing.PhasedPoints

/-!
A phase diagram couples two reflected diagrams by a phase-forgetting map. Pullback and extension
respect the comparison.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing EnhancedSewing.PhaseMode _root_.CategoryTheory Functor Category

universe v u v' u' v'' u''

variable {A : PhaseMode → Type u} [∀ h, Category.{v} (A h)]
    {B : PhaseMode → Type u'} [∀ h, Category.{v'} (B h)]
    {C : PhaseMode → Type u''} [∀ h, Category.{v''} (C h)]
    {U : A bare ⥤ A lifted} {V : B bare ⥤ B lifted} {W : C bare ⥤ C lifted}

/-- Lax section. -/
structure PhaseObject (U : A bare ⥤ A lifted) where
  node (h) : A h
  send : node lifted ⟶ U.obj (node bare)

/-- Strict morphism of arrows. -/
@[ext] structure PhaseFunctor (U : A bare ⥤ A lifted) (V : B bare ⥤ B lifted) where
  functor (h) : A h ⥤ B h
  cross : U ⋙ functor lifted = functor bare ⋙ V

namespace PhaseObject

@[ext] structure Hom (X Y : PhaseObject U) where
  map (h) : X.node h ⟶ Y.node h
  w : map lifted ≫ Y.send = X.send ≫ U.map (map bare)

attribute [reassoc] Hom.w

instance : Category (PhaseObject U) where
  Hom := Hom
  id X := ⟨fun _ => 𝟙 _, by simp⟩
  comp f g := ⟨fun h => f.map h ≫ g.map h, by
    rw [assoc, g.w, f.w_assoc, U.map_comp]⟩
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc ..)

variable {X Y : PhaseObject U}

lemma iso (f : X ⟶ Y) (e : ∀ h, IsIso (f.map h)) : IsIso f := by
  let := e
  exact ⟨⟨fun h => inv (f.map h), by
          rw [← cancel_epi (f.map lifted), IsIso.hom_inv_id_assoc, f.w_assoc,
             ← U.map_comp, IsIso.hom_inv_id, U.map_id, comp_id]⟩,
         Hom.ext (funext fun _ => IsIso.hom_inv_id _),
         Hom.ext (funext fun _ => IsIso.inv_hom_id _)⟩

def eval (U : A bare ⥤ A lifted) (h) : PhaseObject U ⥤ A h where
  obj X := X.node h
  map f := f.map h
  map_id _ := rfl
  map_comp _ _ := rfl

instance (f : X ⟶ Y) [IsIso f] (h) : IsIso (f.map h) :=
  inferInstanceAs (IsIso ((eval U h).map f))

end PhaseObject

namespace PhaseFunctor
variable (p : PhaseFunctor U V)

def cast (x : A bare) :
    (p.functor lifted).obj (U.obj x) ⟶ V.obj ((p.functor bare).obj x) :=
  (eqToHom p.cross).app x

lemma cast_eq (x) : p.cast x =
    eqToHom (congrArg (fun g => Functor.obj g x) p.cross) :=
  eqToHom_app _ _

instance (x) : IsIso (p.cast x) := by rw [cast_eq]; infer_instance

lemma cast_nat {x y} (f : x ⟶ y) :
    (p.functor lifted).map (U.map f) ≫ p.cast y =
      p.cast x ≫ V.map ((p.functor bare).map f) :=
  (eqToHom p.cross).naturality f

def move : PhaseObject U ⥤ PhaseObject V where
  obj X :=
    { node h := (p.functor h).obj (X.node h)
      send := (p.functor lifted).map X.send ≫ p.cast _ }
  map f :=
    { map h := (p.functor h).map (f.map h)
      w := by
        dsimp only
        rw [← assoc, ← map_comp, f.w, map_comp, assoc, cast_nat, assoc] }
  map_id _ := PhaseObject.Hom.ext (funext fun h => (p.functor h).map_id _)
  map_comp _ _ := PhaseObject.Hom.ext (funext fun h => (p.functor h).map_comp ..)

lemma equivalence (e : ∀ h, (p.functor h).IsEquivalence) : p.move.IsEquivalence := by
  let := e
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro X Y f g w
    exact PhaseObject.Hom.ext (funext fun h => (p.functor h).map_injective
      (congrArg (fun f => PhaseObject.Hom.map f h) w))
  · intro X Y f
    refine ⟨⟨fun h => (p.functor h).preimage (f.map h), ?_⟩,
      PhaseObject.Hom.ext (funext fun h => (p.functor h).map_preimage _)⟩
    apply (p.functor lifted).map_injective
    erw [← cancel_mono (p.cast _), map_comp, map_comp, map_preimage, assoc,
      assoc, p.cast_nat, map_preimage, ← assoc _ (p.cast _)]
    exact f.w
  · intro Y
    let x h := (p.functor h).objPreimage (Y.node h)
    let i h := (p.functor h).objObjPreimageIso (Y.node h)
    let X : PhaseObject U :=
      ⟨x, (p.functor lifted).preimage
        ((i lifted).hom ≫ Y.send ≫ V.map (i bare).inv ≫ inv (p.cast _))⟩
    let f : p.move.obj X ⟶ Y :=
      ⟨fun h => (i h).hom, by
        change _ = ((p.functor lifted).map X.send ≫ _) ≫ _
        dsimp only [X]
        erw [map_preimage, assoc, assoc, assoc, assoc,
             IsIso.inv_hom_id_assoc, ← V.map_comp, Iso.inv_hom_id, V.map_id, comp_id]⟩
    have := PhaseObject.iso f fun h => (i h).isIso_hom
    exact ⟨X, ⟨asIso f⟩⟩

def thenFiberLabels (q : PhaseFunctor V W) : PhaseFunctor U W where
  functor h := p.functor h ⋙ q.functor h
  cross := by rw [← Functor.assoc, p.cross, Functor.assoc, q.cross, Functor.assoc]

lemma face (q : PhaseFunctor V W) (X : PhaseObject U) :
    (p.thenFiberLabels q).move.obj X = q.move.obj (p.move.obj X) := by
  refine congrArg (PhaseObject.mk (fun h => (q.functor h).obj ((p.functor h).obj (X.node h)))) ?_
  change (q.functor lifted).map _ ≫ (p.thenFiberLabels q).cast _ =
    (q.functor lifted).map (_ ≫ p.cast _) ≫ q.cast _
  rw [map_comp, assoc, cast_eq, cast_eq, cast_eq, eqToHom_map, eqToHom_trans]

end PhaseFunctor

namespace PhaseFunctor
variable (p : PhaseFunctor U V)
    {L : ∀ h, B h ⥤ A h} (a : ∀ h, L h ⊣ p.functor h)

def left (X : PhaseObject V) : PhaseObject U where
  node h := (L h).obj (X.node h)
  send := ((a lifted).homEquiv ..).symm
    (X.send ≫ V.map ((a bare).unit.app _) ≫ inv (p.cast _))

def assignInputs (X : PhaseObject V) : X ⟶ p.move.obj (p.left a X) where
  map h := (a h).unit.app _
  w := by
    change _ ≫ (p.functor lifted).map (p.left a X).send ≫ _ = _
    rw [← assoc, ← (a lifted).homEquiv_unit]
    dsimp only [left]
    rw [Equiv.apply_symm_apply, assoc, assoc, IsIso.inv_hom_id, comp_id]

end PhaseFunctor

namespace PhaseObject
variable {L : A lifted ⥤ A bare} (a : L ⊣ U)
    (P : ∀ h, A h → Prop)
    (M : ∀ h, MorphismProperty (A h))

def hues {α : PhaseMode → Sort*} (x : α lifted) (y : α bare) : ∀ h, α h
| .lifted => x
| .bare => y

include a in
lemma resolve (X : PhaseObject U)
    (i : ∃ (Y : _) (f : Y ⟶ X.node lifted), P lifted Y ∧ M lifted f)
    (b : ∀ {Z} (_ : P lifted Z) (g : L.obj Z ⟶ X.node bare),
      ∃ (Y : _) (u : L.obj Z ⟶ Y) (f : Y ⟶ X.node bare), u ≫ f = g ∧ P bare Y ∧ M bare f) :
    ∃ (Y : _) (f : Y ⟶ X), ∀ h, P h (Y.node h) ∧ M h (f.map h) := by
  obtain ⟨Z, j, pz, mj⟩ := i
  obtain ⟨Y, u, f, w, py, mf⟩ := b pz ((a.homEquiv ..).symm (j ≫ X.send))
  refine ⟨⟨hues Z Y, a.homEquiv _ _ u⟩, ⟨hues j f, ?_⟩,
      hues ⟨pz, mj⟩ ⟨py, mf⟩⟩
  change j ≫ X.send = a.homEquiv Z Y u ≫ U.map f
  rw [← a.homEquiv_naturality_right, w, Equiv.apply_symm_apply]

open Limits

include a in
lemma extend (X : PhaseObject U)
    (i : ∃ (Z : _) (f : X.node lifted ⟶ Z), P lifted Z ∧ M lifted f)
    (b : ∀ {Z} (f : X.node lifted ⟶ Z) (_ : M lifted f)
      (g : L.obj (X.node lifted) ⟶ X.node bare),
      ∃ (Y : _) (k : X.node bare ⟶ Y) (u : L.obj Z ⟶ Y),
        L.map f ≫ u = g ≫ k ∧ P bare Y ∧ M bare k) :
    ∃ (Y : _) (f : X ⟶ Y), ∀ h, P h (Y.node h) ∧ M h (f.map h) := by
  obtain ⟨Z, f, pz, mf⟩ := i
  obtain ⟨Y, k, u, w, py, mk⟩ := b f mf ((a.homEquiv ..).symm X.send)
  refine ⟨⟨hues Z Y, a.homEquiv _ _ u⟩, ⟨hues f k, ?_⟩,
      hues ⟨pz, mf⟩ ⟨py, mk⟩⟩
  change f ≫ a.homEquiv Z Y u = X.send ≫ U.map k
  rw [← a.homEquiv_naturality_left, w, a.homEquiv_naturality_right,
      Equiv.apply_symm_apply]

end PhaseObject

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing EnhancedSewing.PhaseMode _root_.CategoryTheory Functor Category

universe v u v' u' v'' u''

open OAI.CategoryTheory.DG

structure ReflectionIndex where
  J : Type u
  [cat : Category.{v} J]
  [hasProjections : HasProjections J]
  reflection : CutInvolution J

attribute [instance] ReflectionIndex.cat ReflectionIndex.hasProjections

@[ext]
structure ReflectionFunctor (X : ReflectionIndex.{v, u}) (Y : ReflectionIndex.{v', u'}) where
  functor : X.J ⥤ Y.J
  tight : PreservesSlots functor
  tilt : functor ⋙ Y.reflection.swap = X.reflection.swap ⋙ functor

variable {X : ReflectionIndex.{v, u}} {Y : ReflectionIndex.{v', u'}}
  {Z : ReflectionIndex.{v'', u''}}

namespace ReflectionFunctor

def id (X : ReflectionIndex) : ReflectionFunctor X X :=
  ⟨𝟭 _, PreservesSlots.id _, rfl⟩

def comp (f : ReflectionFunctor X Y) (g : ReflectionFunctor Y Z) : ReflectionFunctor X Z :=
  ⟨f.functor ⋙ g.functor, f.tight.comp g.tight,
    by rw [Functor.assoc, g.tilt, ← Functor.assoc, f.tilt, Functor.assoc]⟩

end ReflectionFunctor

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    (t : MonoidalInvolution C)

abbrev ReflectionIndex.ReflectedDiagrams (X : ReflectionIndex) :=
  (t.diagramInvolution X.reflection).EquivariantObj

namespace ReflectionFunctor
variable (f : ReflectionFunctor X Y)

abbrev between := t.pullBetween _ _ f.tight.toPreservesCuts f.tilt

abbrev pull : Y.ReflectedDiagrams t ⥤ X.ReflectedDiagrams t := (f.between t).equivariantFunctor

lemma equiv [f.functor.IsEquivalence] : (f.pull t).IsEquivalence := by
  have := f.tight.isEquivalence_pull (C := C)
  let e := (f.tight.pull C).asEquivalence.symm
  let a := (f.between t).equivariantFunctorAdjunction e.toAdjunction
  have (x : _) : IsIso (a.unit.app x) := by
    refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (t.diagramInvolution X.reflection).forget ?_ _
    exact (e.unitIso.app x.obj).isIso_hom
  have (y : _) : IsIso (a.counit.app y) := by
    refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (t.diagramInvolution Y.reflection).forget ?_ _
    exact (e.counitIso.app y.obj).isIso_hom
  exact inferInstanceAs a.toEquivalence.inverse.IsEquivalence

private lemma etch {D : Type*} [Category* D]
    {G H : D ⥤ X.ReflectedDiagrams t}
    (h : ∀ d, G.obj d = H.obj d)
    (q : G ⋙ (t.diagramInvolution X.reflection).forget =
        H ⋙ (t.diagramInvolution X.reflection).forget) :
    G = H := by
  refine CategoryTheory.Functor.ext h fun x y f => (t.diagramInvolution
      X.reflection).forget.map_injective ?_
  rw [map_comp, eqToHom_map, map_comp, eqToHom_map]
  suffices ∀ (F G : D ⥤ SplitDiagram X.J C) (e : F = G),
      F.map f = eqToHom (congrArg (fun g => g.obj x) e) ≫
        G.map f ≫ eqToHom (congrArg (fun g => g.obj y) e.symm) from this _ _ q
  rintro _ _ rfl; simp

lemma ray (x : Y.ReflectedDiagrams t) (i) :
    ((f.pull t).obj x).fixed.component i =
      x.fixed.component (f.functor.obj i) ≫ eqToHom
        (congrArg (fun g => t.R.obj (x.obj.obj (g.obj i))) f.tilt) :=
  x.fixed.component_pull _ _ _

lemma pull_comp (g : ReflectionFunctor Y Z) :
    (f.comp g).pull t = g.pull t ⋙ f.pull t := by
  refine etch t (fun x => ?_) rfl
  refine congrArg (InvolutionData.EquivariantObj.mk ((f.comp g).tight.pullObj x.obj)) ?_
  ext
  refine SplitDiagram.Hom.ext (funext fun _ => ?_)
  change ((f.comp g).pull t |>.obj x).fixed.component _ =
    ((f.pull t).obj ((g.pull t).obj x)).fixed.component _
  rw [ray, ray, ray, assoc, eqToHom_trans]
  rfl

lemma pull_id : (id X).pull t = 𝟭 (X.ReflectedDiagrams t) := by
  refine etch t (fun x => ?_) rfl
  refine congrArg (InvolutionData.EquivariantObj.mk x.obj) ?_
  ext
  refine SplitDiagram.Hom.ext (funext fun _ => ?_)
  change ((id X).pull t |>.obj x).fixed.component _ = x.fixed.component _
  rw [ray]
  exact comp_id _

end ReflectionFunctor

structure PhaseSystem where
  atPhase : PhaseMode → ReflectionIndex.{v, u}
  forgetPhase : ReflectionFunctor (atPhase lifted) (atPhase bare)

@[ext]
structure PhaseMorphism (A : PhaseSystem.{v, u}) (B : PhaseSystem.{v', u'}) where
  axis (h : PhaseMode) : ReflectionFunctor (A.atPhase h) (B.atPhase h)
  cross : (axis lifted).comp B.forgetPhase = A.forgetPhase.comp (axis bare)

variable {A : PhaseSystem.{v, u}} {B : PhaseSystem.{v', u'}} {D : PhaseSystem.{v'', u''}}

abbrev PhaseSystem.reflectedDiagrams (A : PhaseSystem) (h : PhaseMode) :=
  (A.atPhase h).ReflectedDiagrams t

abbrev PhaseSystem.PhaseDiagrams (A : PhaseSystem) :=
  PhaseObject (A := A.reflectedDiagrams t) (A.forgetPhase.pull t)

namespace PhaseMorphism
variable (u : PhaseMorphism A B)

def phaseFunctor :
    PhaseFunctor (A := B.reflectedDiagrams t) (B := A.reflectedDiagrams t) (B.forgetPhase.pull t)
      (A.forgetPhase.pull t) where
  functor h := (u.axis h).pull t
  cross := by rw [← ReflectionFunctor.pull_comp, ← ReflectionFunctor.pull_comp, u.cross]

abbrev move := (u.phaseFunctor t).move

lemma equiv (e : ∀ h, (u.axis h).functor.IsEquivalence) :
    (u.move t).IsEquivalence := by
  let := e
  exact (u.phaseFunctor t).equivalence (fun h => (u.axis h).equiv t)

variable (w : PhaseMorphism B D)

def comp : PhaseMorphism A D where
  axis h := (u.axis h).comp (w.axis h)
  cross := show (u.axis lifted).comp _ = _ from
    (congrArg _ w.cross).trans (congrArg (fun k => k.comp (w.axis bare)) u.cross)

lemma phaseFunctor_comp :
    (u.comp w).phaseFunctor t = (w.phaseFunctor t).thenFiberLabels (u.phaseFunctor t) :=
  PhaseFunctor.ext (funext fun _ => ReflectionFunctor.pull_comp ..)

lemma move_comp_obj (z : D.PhaseDiagrams t) :
    ((u.comp w).move t).obj z = (u.move t).obj ((w.move t).obj z) := by
  rw [move, phaseFunctor_comp]
  exact (w.phaseFunctor t).face (u.phaseFunctor t) z

lemma send_app (x : B.PhaseDiagrams t) (i) :
    ((u.move t).obj x).send.hom.app i =
      x.send.hom.app ((u.axis lifted).functor.obj i) ≫ eqToHom (congrArg
        (fun k : ReflectionFunctor (A.atPhase lifted) (B.atPhase bare) => (x.node bare).obj.obj (k.functor.obj i)) u.cross) := by
  have r : ((u.phaseFunctor t).cast (x.node bare)).hom.app i = eqToHom (congrArg
        (fun k : ReflectionFunctor (A.atPhase lifted) (B.atPhase bare) => (x.node bare).obj.obj (k.functor.obj i)) u.cross) := by
    rw [PhaseFunctor.cast_eq]
    suffices ∀ (y z : A.reflectedDiagrams t lifted) (e : y = z), (eqToHom e).hom.app i =
        eqToHom (congrArg (fun y => y.obj.obj i) e) from this _ _ _
    rintro _ _ rfl; rfl
  exact congrArg (x.send.hom.app _ ≫ ·) r

end PhaseMorphism

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing EnhancedSewing.PhaseMode _root_.CategoryTheory Functor Category

universe v u v' u' v'' u''

open OAI.CategoryTheory.DG Limits OAI.CategoryTheory.DG.SplitDiagram

variable {X Y : ReflectionIndex.{0, 0}} {A B : PhaseSystem.{0, 0}}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [HasColimitsOfSize.{0, 0} C] (t : MonoidalInvolution C)

abbrev ReflectionFunctor.lift (f : ReflectionFunctor X Y) :
    X.ReflectedDiagrams t ⥤ Y.ReflectedDiagrams t :=
  ((f.between t).mate (f.tight.splitExtensionAdj C)).equivariantFunctor

abbrev ReflectionFunctor.adj (f : ReflectionFunctor X Y) : f.lift t ⊣ f.pull t :=
  (f.between t).equivariantFunctorAdjunction _

namespace PhaseMorphism
variable (u : PhaseMorphism A B)

abbrev left (x : A.PhaseDiagrams t) : B.PhaseDiagrams t :=
  (u.phaseFunctor t).left (fun h => (u.axis h).adj t) x

def assignInputs (x : A.PhaseDiagrams t) : x ⟶ (u.move t).obj (u.left t x) :=
  (u.phaseFunctor t).assignInputs _ x

end PhaseMorphism

variable [HasCofFactorization C] [HasLimitsOfSize.{0, 0} C] [MatchingAcyclicity C]
    (s : t.toInvolutionData.Preserves (trivialFib C))

include s

private lemma fracture {x y : X.ReflectedDiagrams t} (h : x.obj.UnderlyingCofibrant) (f : x ⟶ y) :
    ∃ (z : X.ReflectedDiagrams t) (i : x ⟶ z) (p : z ⟶ y),
      i ≫ p = f ∧ z.obj.UnderlyingCofibrant ∧ objectwiseTrivialFib _ C p.hom := by
  obtain ⟨Z, a, i, p, hi, hp, ki, kp, w⟩ :=
    (t.factorization_fine X.reflection s).split f.equivariant
  exact ⟨⟨Z, a⟩, ⟨i, ki⟩, ⟨p, kp⟩, InvolutionData.EquivariantObj.Hom.ext w, h.target hi, hp⟩

lemma PhaseSystem.resolve (x : A.PhaseDiagrams t) :
    ∃ (y : A.PhaseDiagrams t) (f : y ⟶ x), ∀ h,
      (y.node h).obj.UnderlyingCofibrant ∧ objectwiseTrivialFib _ C (f.map h).hom := by
  refine PhaseObject.resolve (A := A.reflectedDiagrams t) (A.forgetPhase.adj t)
    (fun _ z => z.obj.UnderlyingCofibrant)
    (fun _ _ _ f => objectwiseTrivialFib _ C f.hom) x ?_ ?_
  · have hz :=
      initialIsInitial.isInitialObj (t.diagramInvolution (A.atPhase lifted).reflection).forget _
    obtain ⟨Z, _, p, _, n, hp⟩ :=
      fracture t s (underlyingCofibrant_initial hz) (initial.to (x.node lifted))
    exact ⟨Z, p, n, hp⟩
  · intro z hz g
    exact fracture t s (hz.splitExtension A.forgetPhase.tight) g

variable [Relative C] [CofCategory C] [RelativeTensor C]

omit [HasLimitsOfSize.{0, 0} C] s [MatchingAcyclicity C] in
lemma PhaseSystem.exists_levelwiseReplacement
    (P : ∀ h, A.reflectedDiagrams t h → Prop)
    (step : ∀ h z, z.obj.Segal → ∃ (y : A.reflectedDiagrams t h) (f : z ⟶ y),
       P h y ∧ underlyingCof _ C f.hom ∧ WeakEq f.hom)
    (x : A.PhaseDiagrams t) (hx : ∀ h, (x.node h).obj.Segal) :
    ∃ (y : A.PhaseDiagrams t) (f : x ⟶ y), ∀ h,
      P h (y.node h) ∧ underlyingCof _ C (f.map h).hom ∧ WeakEq (f.map h).hom := by
  refine PhaseObject.extend (A := A.reflectedDiagrams t) (A.forgetPhase.adj t) P
    (fun _ _ _ f => underlyingCof _ C f.hom ∧ WeakEq f.hom) x (step _ _ (hx lifted)) ?_
  intro z f hf g
  let f' := (A.forgetPhase.lift t).map f
  have := trivial_underlyingCof_push (J := (A.atPhase bare).J) (C := C)
  have both : (underlyingCof _ C ⊓ equivs _) (pushout.inr f' g).hom :=
    MorphismProperty.of_isPushout
      ((IsPushout.of_hasPushout f' g).flip.map (t.diagramInvolution _).forget)
      ⟨A.forgetPhase.tight.underlyingCof_splitExtension hf.1, A.forgetPhase.tight.trivial_splitExtension hf.1 hf.2⟩
  obtain ⟨y, k, p, r, w⟩ := step _ (pushout f' g)
    (((segalBelow_iff_weakEq both.2 _).mp ((hx bare).below _)).segal)
  exact ⟨y, pushout.inr _ _ ≫ k, pushout.inl _ _ ≫ k,
    pushout.condition_assoc _, p, (underlyingCof _ C).comp_mem _ _ both.1 r,
    WeakEq.comp both.2 w⟩

variable [PreservesFiniteLimits (colim (J := ℕ) (C := C))]
  [PreservesColimitsOfShape ℕ (MonoidalCategory.tensor C)]

lemma PhaseSystem.finish
    {F : C ⥤ C} (η : 𝟭 C ⟶ F) (d : Homotopical t.R) (w : WeakEq η)
    (P : C → Prop) (good : ∀ c, P (F.obj c))
    (back : ∀ ⦃a b : C⦄ ⦃f : a ⟶ b⦄, trivialFib C f → P b → P a)
    (forward : ∀ ⦃a b : C⦄ ⦃f : a ⟶ b⦄, WeakEq f → P a → P b)
    (x : A.PhaseDiagrams t) (hx : ∀ h, (x.node h).obj.Segal) :
    ∃ (y : A.PhaseDiagrams t) (f : x ⟶ y), ∀ h,
      ((y.node h).obj.AcyclicMatching ∧
         ∀ i, arity i = 1 → P ((y.node h).obj.obj i)) ∧
      underlyingCof _ C (f.map h).hom ∧ WeakEq (f.map h).hom := by
  refine exists_levelwiseReplacement t (fun _ z => z.obj.AcyclicMatching ∧ ∀ i, arity i = 1 →
      P (z.obj.obj i)) ?_ x hx
  intro h z ez
  exact ⟨_, (t.equivariantReplacement _ η).point.app z,
     ⟨t.acyclicMatching_equivariantReplacement _ η z,
      fun _ => t.single_equivariantReplacement _ η s d w ez P good back forward⟩,
     t.underlyingCof_equivariantReplacement _ η s z, t.weakEq_equivariantReplacement _ η s d w ez⟩

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing EnhancedSewing.PhaseMode _root_.CategoryTheory Functor Category

universe v u v' u' v'' u''

open OAI.CategoryTheory.DG Limits OAI.CategoryTheory.DG.SplitDiagram

variable {A : PhaseSystem.{v, u}} {B : PhaseSystem.{v', u'}}
variable {C : Type u''} [Category.{v''} C] [MonoidalCategory C] [SymmetricCategory C]
    {t : MonoidalInvolution C}

namespace PhaseSystem
variable (A t)

abbrev showAt (h) : A.PhaseDiagrams t ⥤ SplitDiagram (A.atPhase h).J C :=
  PhaseObject.eval _ h ⋙ (t.diagramInvolution _).forget

variable {A t}

section
variable [Relative C]

def levelwiseWE {x y : A.PhaseDiagrams t} (f : x ⟶ y) := ∀ h, WeakEq (f.map h).hom

variable {x y z : A.PhaseDiagrams t} {f : x ⟶ y} {g : y ⟶ z}

lemma levelwiseWE.iso [IsIso f] : levelwiseWE f :=
  fun h => WeakEq.iso ((A.showAt t h).map f)

lemma levelwiseWE.comp (hf : levelwiseWE f) (hg : levelwiseWE g) : levelwiseWE (f ≫ g) :=
  fun h => WeakEq.comp (hf h) (hg h)

def levelwiseSegal (x : A.PhaseDiagrams t) := ∀ h, (x.node h).obj.Segal

lemma levelwiseWE.shape [RelativeTensor C] (hf : levelwiseWE f) :
    levelwiseSegal x ↔ levelwiseSegal y :=
  ⟨fun hx h => ((segalBelow_iff_weakEq (hf h) _).mp ((hx h).below _)).segal,
   fun hy h => ((segalBelow_iff_weakEq (hf h) _).mpr ((hy h).below _)).segal⟩

end

variable [HasCofFactorization C]

def levelwiseCofibrant (x : A.PhaseDiagrams t) := ∀ h, (x.node h).obj.LargeUnderlyingCofibrant

lemma levelwiseCofibrant.pass {x y : A.PhaseDiagrams t} (hx : levelwiseCofibrant x) (i : x ≅ y) :
    levelwiseCofibrant y :=
  fun h => (hx h).of_iso ((A.showAt t h).mapIso i)

def levelwiseAcyclicMatching [HasLimitsOfSize.{0, 0} C] (x : A.PhaseDiagrams t) :=
  ∀ h, (x.node h).obj.AcyclicMatching

lemma levelwiseAcyclicMatching.pass [HasLimitsOfSize.{0, 0} C] {x y : A.PhaseDiagrams t}
    (hx : levelwiseAcyclicMatching x) (i : x ≅ y) : levelwiseAcyclicMatching y :=
  fun h => (hx h).of_iso ((A.showAt t h).mapIso i)

end PhaseSystem
open PhaseSystem

namespace PhaseMorphism
variable (k : PhaseMorphism A B)

abbrev IsEquivalence := ∀ h, (k.axis h).functor.IsEquivalence

abbrev EssSurj := ∀ h, (k.axis h).functor.EssSurj

variable {k} {x y : B.PhaseDiagrams t} {f : x ⟶ y}

lemma IsEquivalence.cover (e : k.IsEquivalence) : k.EssSurj := by
  have := e
  intro; infer_instance

lemma preserves_levelwiseWE [Relative C] (k : PhaseMorphism A B) (h : levelwiseWE f) :
    levelwiseWE ((k.move t).map f) :=
  fun p i => h p ((k.axis p).functor.obj i)

lemma EssSurj.reflects_levelwiseWE [Relative C] (e : k.EssSurj)
    (h : PhaseSystem.levelwiseWE ((k.move t).map f)) : PhaseSystem.levelwiseWE f := by
  let := e
  exact fun p => ((k.axis p).tight.weakEq_pull_iff _).mp (h p)

lemma EssSurj.shape [Relative C] (e : k.EssSurj) (x : B.PhaseDiagrams t) :
    levelwiseSegal ((k.move t).obj x) ↔ levelwiseSegal x := by
  let := e
  exact forall_congr' fun p => (k.axis p).tight.segal_pull_iff _

lemma IsEquivalence.clean [HasCofFactorization C] (e : k.IsEquivalence) (x : B.PhaseDiagrams t) :
    levelwiseCofibrant ((k.move t).obj x) ↔ levelwiseCofibrant x := by
  let := e
  exact forall_congr' fun p => (k.axis p).tight.largeUnderlyingCofibrant_pull_iff _

lemma EssSurj.sharp [HasCofFactorization C] [HasLimitsOfSize.{0, 0} C] (e : k.EssSurj)
    (x : B.PhaseDiagrams t) :
    levelwiseAcyclicMatching ((k.move t).obj x) ↔ levelwiseAcyclicMatching x := by
  let := e
  exact forall_congr' fun p => (k.axis p).tight.acyclicMatching_pull_iff _

lemma IsEquivalence.lift_clean [HasCofFactorization C] (e : k.IsEquivalence)
    {z : A.PhaseDiagrams t} (h : PhaseSystem.levelwiseCofibrant z) :
    ∃ y : B.PhaseDiagrams t, Nonempty (z ≅ (k.move t).obj y) ∧
      PhaseSystem.levelwiseCofibrant y := by
  have := k.equiv t e
  exact ⟨_, ⟨((k.move t).objObjPreimageIso z).symm⟩,
    (e.clean _).mp (h.pass ((k.move t).objObjPreimageIso z).symm)⟩

lemma IsEquivalence.lifts_levelwiseWE [Relative C] (e : k.IsEquivalence)
    {g : (k.move t).obj x ⟶ (k.move t).obj y} (h : levelwiseWE g) :
    ∃ f : x ⟶ y, levelwiseWE f := by
  have := k.equiv t e
  exact ⟨(k.move t).preimage g, e.cover.reflects_levelwiseWE (by rw [map_preimage]; exact h)⟩

variable [Relative C] [HasCofFactorization C] [HasLimitsOfSize.{0, 0} C]
  [HasColimitsOfSize.{0, 0} C]
    [MatchingAcyclicity C] [CofCategory C]
    {S : PhaseSystem.{0, 0}} {l : PhaseMorphism S A}
    (e : l.IsEquivalence) (s : t.toInvolutionData.Preserves (trivialFib C))

include e s

lemma IsEquivalence.resolve (x : A.PhaseDiagrams t) :
    ∃ (y : A.PhaseDiagrams t) (f : y ⟶ x), PhaseSystem.levelwiseCofibrant y ∧ levelwiseWE f := by
  obtain ⟨z, g, h⟩ := S.resolve t s ((l.move t).obj x)
  have c : PhaseSystem.levelwiseCofibrant z :=
    fun p => (largeUnderlyingCofibrant_small _).mpr (h p).1
  obtain ⟨y, ⟨i⟩, b⟩ := e.lift_clean c
  have w : levelwiseWE g := fun p => objectwiseTrivialFib_weakEq (h p).2
  obtain ⟨f, wf⟩ := e.lifts_levelwiseWE (levelwiseWE.iso (f := i.inv) |>.comp w)
  exact ⟨y, f, b, wf⟩

variable [RelativeTensor C]
  [PreservesFiniteLimits (colim (J := ℕ) (C := C))]
  [PreservesColimitsOfShape ℕ (MonoidalCategory.tensor C)]

lemma IsEquivalence.finish
    {F : C ⥤ C} (η : 𝟭 C ⟶ F) (d : Homotopical t.R) (w : WeakEq η)
    (P : C → Prop) (good : ∀ c, P (F.obj c))
    (back : ∀ ⦃a b : C⦄ ⦃f : a ⟶ b⦄, trivialFib C f → P b → P a)
    (forward : ∀ ⦃a b : C⦄ ⦃f : a ⟶ b⦄, WeakEq f → P a → P b)
    (x : A.PhaseDiagrams t) (hx : PhaseSystem.levelwiseCofibrant x) (px : levelwiseSegal x) :
    ∃ (y : A.PhaseDiagrams t) (f : x ⟶ y),
      PhaseSystem.levelwiseCofibrant y ∧ levelwiseAcyclicMatching y ∧ levelwiseWE f ∧
        ∀ h i, arity i = 1 → P ((y.node h).obj.obj i) := by
  obtain ⟨z, g, h⟩ := S.finish t s η d w P good back forward _
    ((e.cover.shape _).mpr px)
  have c : PhaseSystem.levelwiseCofibrant z := fun p => (largeUnderlyingCofibrant_small _).mpr
    (((largeUnderlyingCofibrant_small _).mp ((e.clean x).mpr hx p)).target (h p).2.1)
  obtain ⟨y, ⟨j⟩, b⟩ := e.lift_clean c
  have wg : levelwiseWE g := fun p => (h p).2.2
  obtain ⟨f, wf⟩ := e.lifts_levelwiseWE (wg.comp (g := j.hom) levelwiseWE.iso)
  have ps : levelwiseAcyclicMatching z := fun p => (h p).1.1
  refine ⟨y, f, b, (e.cover.sharp y).mp (ps.pass j), wf, ?_⟩
  intro p i hi
  have := e p
  let d := (l.axis p).functor.objObjPreimageIso i
  let Y := (y.node p).obj
  have := Y.map_iso (.fromIso d.hom)
  exact forward (WeakEq.iso (Y.map (.fromIso d.hom)))
    (forward (levelwiseWE.iso (f := j.hom) p _) ((h p).1.2 _
      (((l.axis p).tight.arity_obj _).symm.trans ((arity_iso d).trans hi))))

end PhaseMorphism

variable [Relative C] [HasCofFactorization C] [HasColimitsOfSize.{0, 0} C]

lemma PhaseMorphism.exportPage (k : PhaseMorphism A B) {S T : PhaseSystem.{0, 0}}
    {l : PhaseMorphism S A} {j : PhaseMorphism T B}
    (e : l.IsEquivalence) (q : j.IsEquivalence)
    (m : PhaseMorphism S T) (r : l.comp k = m.comp j)
    (x : A.PhaseDiagrams t) (hx : levelwiseCofibrant x)
    (w : levelwiseWE (m.assignInputs t ((l.move t).obj x))) :
    ∃ (y : B.PhaseDiagrams t) (f : x ⟶ (k.move t).obj y), levelwiseCofibrant y ∧ levelwiseWE f := by
  have c : levelwiseCofibrant (m.left t ((l.move t).obj x)) := fun p =>
    (largeUnderlyingCofibrant_small _).mpr
      (UnderlyingCofibrant.splitExtension (m.axis p).tight ((largeUnderlyingCofibrant_small _).mp ((e.clean x).mpr hx p)))
  obtain ⟨y, ⟨i⟩, b⟩ := q.lift_clean c
  have sq : (m.move t).obj ((j.move t).obj y) = (l.move t).obj ((k.move t).obj y) := by
    rw [← m.move_comp_obj, ← r, l.move_comp_obj]
  obtain ⟨f, wf⟩ := e.lifts_levelwiseWE ((w.comp (levelwiseWE.iso (f := (m.move t).map i.hom))).comp
    (levelwiseWE.iso (f := eqToHom sq)))
  exact ⟨y, f, b, wf⟩

end

end OAI.Geometry.Skein.Collar

import OAI.CategoryTheory.GroupoidCoefficients.DifferentialAlgebras
import OAI.CategoryTheory.GroupoidCoefficients.PresentationDiagrams

/-!
Compatible scalings and pullback of functions on parameter spaces give maps of coefficient systems.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG
open scoped TensorProduct

variable {P P' P'' : Type} [Group P] [Group P'] [Group P'']
variable {S : DilationGroup P} {S' : DilationGroup P'} {S'' : DilationGroup P''}

open _root_.CategoryTheory DG

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J] {T : DilationCharacter J}

structure AllowedScaling (free : Prop) (z : ℂ) : Prop where
  ne : z ≠ 0
  free_or_one : free ∨ z = 1

namespace AllowedScaling
variable {free : Prop} {z z' : ℂ}

theorem one : AllowedScaling free 1 := ⟨one_ne_zero, .inr rfl⟩

theorem all (h : z ≠ 0) : AllowedScaling True z := ⟨h, .inl trivial⟩

theorem eq_one (h : AllowedScaling False z) : z = 1 := h.free_or_one.resolve_left id

theorem mul (h : AllowedScaling free z) (k : AllowedScaling free z') : AllowedScaling free (z*z') :=
  ⟨mul_ne_zero h.ne k.ne,
    or_iff_not_imp_left.mpr (fun hn => by
      rw [h.free_or_one.resolve_left hn, k.free_or_one.resolve_left hn, one_mul])⟩

theorem inv (h : AllowedScaling free z) : AllowedScaling free z⁻¹ :=
  ⟨inv_ne_zero h.ne, h.free_or_one.imp_right fun e => by rw [e, inv_one]⟩

end AllowedScaling

variable {X Y Z : PresentedGroupoid} {I K : Type}

abbrev scaledPull (S : DilationGroup P) (g : I → K) (z : ℂ) : (K → P) →* (I → P) :=
  pullGroups g (S.dilate z)

structure GroupoidSystem (S : DilationGroup P) where
  allowsScaling : Prop
  algebra (X : PresentedGroupoid) : GradedEquivariantDGA (productGroup S X.V)
  mapScaled {X Y : PresentedGroupoid} (F : X.V ⥤ Y.V) {z : ℂ} (w : AllowedScaling allowsScaling z) :
    (algebra X).Map (algebra Y) (scaledPull S F.obj z)
  mapScaled_id (X : PresentedGroupoid) (a) : (mapScaled (𝟭 X.V) .one).h a = a
  mapScaled_comp {X Y Z : PresentedGroupoid} (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V)
    {z z' : ℂ} (w : AllowedScaling allowsScaling z) (w' : AllowedScaling allowsScaling z') (a) :
    (mapScaled (F ⋙ G) (w.mul w')).h a = (mapScaled G w').h ((mapScaled F w).h a)

namespace GroupoidSystem

variable (D : GroupoidSystem S)

def induced (F : X.V ⥤ Y.V) : (D.algebra X).Map (D.algebra Y) (pullCoordinates F.obj) :=
  (D.mapScaled F .one).retag _ (fun _ => funext fun _ => S.dilate_one _)

theorem induced_id (X : PresentedGroupoid) (a) : (D.induced (𝟭 X.V)).h a = a := D.mapScaled_id ..

variable {z z' : ℂ}

theorem mapScaled_congr {F F' : X.V ⥤ Y.V} (e : F = F') (k : z = z')
    {w : AllowedScaling D.allowsScaling z} {w' : AllowedScaling D.allowsScaling z'} (a) :
    (D.mapScaled F w).h a = (D.mapScaled F' w').h a := by subst F' z'; rfl

theorem induced_comp (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V) (a) :
    (D.induced (F ⋙ G)).h a = (D.induced G).h ((D.induced F).h a) :=
  (D.mapScaled_congr rfl (one_mul _).symm _).trans (D.mapScaled_comp F G .one .one a)

theorem mapScaled_induced (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V) (w : AllowedScaling D.allowsScaling z)
    (a) :
    (D.mapScaled G w).h ((D.induced F).h a) = (D.mapScaled (F ⋙ G) w).h a :=
  (D.mapScaled_comp F G .one w a).symm.trans (D.mapScaled_congr rfl (one_mul _) _)

theorem induced_mapScaled (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V) (w : AllowedScaling D.allowsScaling z)
    (a) :
    (D.induced G).h ((D.mapScaled F w).h a) = (D.mapScaled (F ⋙ G) w).h a :=
  (D.mapScaled_comp F G w .one a).symm.trans (D.mapScaled_congr rfl (mul_one _) _)

theorem mapScaled_bijective (F : X.V ⥤ Y.V) (r : Reversible F)
    (w : AllowedScaling D.allowsScaling z) :
    Bijective (D.mapScaled F w).h := by
  obtain ⟨G, l, h⟩ := r
  have left (a) : (D.mapScaled G w.inv).h ((D.mapScaled F w).h a) = a := by
    rw [← D.mapScaled_comp]
    exact (D.mapScaled_congr l (mul_inv_cancel₀ w.ne) _).trans (D.mapScaled_id ..)
  have right (a) : (D.mapScaled F w).h ((D.mapScaled G w.inv).h a) = a := by
    rw [← D.mapScaled_comp]
    exact (D.mapScaled_congr h (inv_mul_cancel₀ w.ne) _).trans (D.mapScaled_id ..)
  exact ⟨LeftInverse.injective left, RightInverse.surjective right⟩

theorem induced_bijective (F : X.V ⥤ Y.V) (r : Reversible F) : Bijective (D.induced F).h :=
  D.mapScaled_bijective F r .one

abbrev pair (F : X.V ⥤ Z.V) (G : Y.V ⥤ Z.V) :
    ((D.algebra X).A ⊗[ℂ] (D.algebra Y).A) →ₗ[ℂ] (D.algebra Z).A :=
  TensorProduct.lift (pairProduct (D.induced F).h (D.induced G).h)

theorem pair_tmul (F : X.V ⥤ Z.V) (G : Y.V ⥤ Z.V) (a b) :
    D.pair F G (a ⊗ₜ[ℂ] b) = (D.induced F).h a * (D.induced G).h b := rfl

structure Monoidal : Prop where
  empty (I : Type) [IsEmpty I] : Bijective (algebraMap ℂ ((D.algebra (discretePresentation I)).A))
  disjointUnion (X Y : PresentedGroupoid) : Bijective (D.pair (X.west Y) (X.east Y))

variable {D}

theorem Monoidal.scalar_bijective_empty (k : D.Monoidal) (X : PresentedGroupoid) [IsEmpty X.V] :
    Bijective (algebraMap ℂ (D.algebra X).A) := by
  have h := D.induced_bijective X.empty X.reversible_empty
  have e : ⇑(algebraMap ℂ (D.algebra X).A) = (D.induced X.empty).h ∘
      algebraMap ℂ (D.algebra (discretePresentation X.V)).A :=
    funext fun _ => ((D.induced X.empty).h.commutes _).symm
  rw [e]
  exact h.comp (k.empty X.V)

theorem Monoidal.cuts (k : D.Monoidal) (F : X.V ⥤ Z.V) (G : Y.V ⥤ Z.V)
    (h : Reversible (DisjointUnion.descend F G)) : Bijective (D.pair F G) := by
  let H : (X.disjointUnion Y).V ⥤ Z.V := DisjointUnion.descend F G
  have e : ⇑(D.pair F G) =
      (D.induced H).h ∘ (D.pair (X.west Y) (X.east Y)) := by
    funext t
    rw [comp_apply]
    induction t with
    | add => rw [map_add,map_add,map_add]; congr 1
    | tmul =>
      rw [GroupoidSystem.pair_tmul, GroupoidSystem.pair_tmul, map_mul, ← D.induced_comp,
          ← D.induced_comp]
      rfl
  rw [e]
  exact (D.induced_bijective H h).comp (k.disjointUnion X Y)

variable (D)

def AllowsScaling (T : DilationCharacter J) : Prop :=
  ∀ {x y : J} (f : x ⟶ y), AllowedScaling D.allowsScaling (T.val f)

theorem allowsIdentity (J : Type u) [Category.{v} J] [HasProjections J] :
    D.AllowsScaling (DilationCharacter.none J) :=
  fun _ => AllowedScaling.one

end GroupoidSystem

namespace PresentationDiagram
variable (E : PresentationDiagram J) {x y : J}

abbrev forwardMap {f : x ⟶ y} (hf : Active f) :
    (E.presentedGroupoid x).V ⥤ (E.presentedGroupoid y).V := E.along hf

abbrev backwardMap {p : x ⟶ y} (hp : Projects p) :
    (E.presentedGroupoid y).V ⥤ (E.presentedGroupoid x).V := E.project hp

abbrev Hom.away {E F : PresentationDiagram J} (m : E.Hom F) (x : J) :
    (E.presentedGroupoid x).V ⥤ (F.presentedGroupoid x).V := m.app x

end PresentationDiagram

namespace GroupoidSystem

variable (D : GroupoidSystem S) (E : PresentationDiagram J) (k : D.Monoidal) (w : D.AllowsScaling T)

def algebraDiagram (D : GroupoidSystem S) (E : PresentationDiagram J) (k : D.Monoidal)
    (w : D.AllowsScaling T) :
    CommutativeCoefficients J where
  A x := (D.algebra (E.presentedGroupoid x)).A
  dg x := (D.algebra (E.presentedGroupoid x)).dg
  super _ := GradedEquivariantDGA.super _
  scalar_of_empty {x} h := by
    have : IsEmpty (E.presentedGroupoid x).V := E.empty_of_empty h
    exact k.scalar_bijective_empty _
  map {_ _ f} hf := (D.mapScaled (E.forwardMap hf) (w f)).h
  dmap {_ _ f} hf := (D.mapScaled (E.forwardMap hf) (w f)).dmap
  map_id {x} a :=
    (D.mapScaled_congr (F := E.forwardMap _) (E.along_id x) (T.id x) a).trans (D.mapScaled_id ..)
  map_comp hf hg a :=
    (D.mapScaled_congr (F := E.forwardMap _) (E.along_comp hf hg) (T.mul ..) a).trans
      (D.mapScaled_comp (E.forwardMap hf) (E.forwardMap hg) _ _ _)
  inj hp := (D.induced (E.backwardMap hp)).h
  dinj hp := (D.induced (E.backwardMap hp)).dmap
  inj_id {x} a :=
    (D.mapScaled_congr (w := .one) (F := E.backwardMap _) (E.project_id x) rfl a).trans (D.mapScaled_id ..)
  inj_comp hp hq a :=
    (D.mapScaled_congr (w := .one) (w' := .one) (F := E.backwardMap _) (E.project_comp hp hq) rfl a).trans
      (D.induced_comp (E.backwardMap hq) (E.backwardMap hp) a)
  square hf hg hp hq e a := by
    rw [D.mapScaled_induced, D.induced_mapScaled]
    refine D.mapScaled_congr (E.rectangle hf hg hp hq e) ?_ a
    simpa [T.mul, T.proj hp, T.proj hq] using congrArg T.val e
  cuts c := k.cuts _ _ (E.disjointUnion_cut c)

def gauge : (D.algebraDiagram E k w).SplitAction E.toSlotSystem T S where
  act x := (D.algebra (E.presentedGroupoid x)).ρ
  equivariantAlgebra x := (D.algebra (E.presentedGroupoid x)).compatibleAction
  act_map {_ _ f} hf g a := by
    refine ((D.mapScaled (E.forwardMap hf) (w f)).intertwine g a).symm.trans ?_
    have h : scaledPull S (E.forwardMap hf).obj (T.val f) g =
        S.dilate (T.val f) ∘ E.toSlotSystem.pull hf g :=
      funext fun v => congrArg (fun y => S.dilate (T.val f) (g y)) (E.along_obj hf v)
    rw [h]; rfl
  act_inj hp g a := by
    refine ((D.induced (E.backwardMap hp)).intertwine g a).symm.trans ?_
    have h : pullCoordinates (E.backwardMap hp).obj g = E.part hp g :=
      funext fun v => congrArg g (E.project_obj hp v)
    rw [h]; rfl

variable {E} {F : PresentationDiagram J}

def mapDiagrams (m : E.Hom F) : (D.algebraDiagram E k w).Hom (D.algebraDiagram F k w) where
  app x := (D.induced (m.away x)).h
  dmap x := (D.induced (m.away x)).dmap
  natural {x y f} hf a :=
    (D.induced_mapScaled (E.forwardMap hf) (m.away y) (w f) a).trans
      ((D.mapScaled_congr (m.along hf).symm rfl a).trans
        (D.mapScaled_induced (m.away x) (F.forwardMap hf) (w f) a).symm)
  inj {x y _} hp a :=
    (D.induced_comp (E.backwardMap hp) (m.away x) a).symm.trans
      ((D.mapScaled_congr (w := .one) (w' := .one) (m.project hp).symm rfl a).trans
        (D.induced_comp (m.away y) (F.backwardMap hp) a))

theorem gaugeCompatible_map (m : E.Hom F) :
    (D.mapDiagrams k w m).SplitEquivariant (fun x g => g ∘ (m.app x).obj)
      (D.gauge E k w) (D.gauge F k w) :=
  fun x g a => ((D.induced (m.away x)).intertwine g a).symm

/-- A comparison of coefficients, possibly changing gauge group. -/
structure Map (D : GroupoidSystem S) (D' : GroupoidSystem S') (p : P' →* P) where
  step (X : PresentedGroupoid) : (D.algebra X).Map (D'.algebra X) (pullGroups id p)
  commute {X Y : PresentedGroupoid} (F : X.V ⥤ Y.V) {z}
    (w : AllowedScaling D.allowsScaling z) (w' : AllowedScaling D'.allowsScaling z) (a) :
      (step Y).h ((D.mapScaled F w).h a) = (D'.mapScaled F w').h ((step X).h a)

abbrev Hom (D D' : GroupoidSystem S) := D.Map D' (.id _)

variable {D} {D' : GroupoidSystem S'} {p : P' →* P}

def Map.algebraDiagram (m : D.Map D' p) (E : PresentationDiagram J)
    (k : D.Monoidal) (k' : D'.Monoidal) (w : D.AllowsScaling T) (w' : D'.AllowsScaling T) :
    (D.algebraDiagram E k w).Hom (D'.algebraDiagram E k' w') where
  app x := (m.step (E.presentedGroupoid x)).h
  dmap x := (m.step (E.presentedGroupoid x)).dmap
  natural {_ _ f} hf := m.commute (E.forwardMap hf) (w f) (w' f)
  inj hp := m.commute (E.backwardMap hp) .one .one

theorem Map.gaugeCompatible (m : D.Map D' p) (E : PresentationDiagram J)
    (k : D.Monoidal) (k' : D'.Monoidal) (w : D.AllowsScaling T) (w' : D'.AllowsScaling T) :
    (m.algebraDiagram E k k' w w').SplitEquivariant (fun _ g => p ∘ g)
      (D.gauge E k w) (D'.gauge E k' w') :=
  fun x g a => ((m.step (E.presentedGroupoid x)).intertwine g a).symm

end GroupoidSystem

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG
open scoped TensorProduct
open _root_.CategoryTheory DG

variable {P Q R : Type} [Group P] [Group Q] [Group R]
variable {S : DilationGroup P} {T : DilationGroup Q} {U : DilationGroup R}
variable {z z' : ℂ}

namespace ParameterSpace
variable {X : ParameterSpace S} {Y : ParameterSpace T} {Z : ParameterSpace U}

variable (X)

/-- Linear retraction for polynomial functions. -/
def includeFunctions : (X.X → ℂ) →ₗ[ℂ] X.CoordinateRing :=
  (TensorProduct.rid ℂ X.CoordinateRing).toLinearMap.comp X.writeVector

theorem eval_rid (x) (t) :
    X.eval x (TensorProduct.rid ℂ X.CoordinateRing t) = X.evalTensor x t := by
  induction t with
  | add => simp [*]
  | tmul => simp [ParameterSpace.evalTensor_tmul,mul_comm]

theorem eval_write {f : X.X → ℂ} (h : IsPolynomial X.O f) (x) :
    X.eval x (X.includeFunctions f) = f x :=
  (X.eval_rid x _).trans (X.evalTensor_writeVector h x)

theorem eval_bijective (x) [Subsingleton X.X] :
    Bijective (X.eval x) := by
  constructor
  · intro a b h
    exact X.eval_ext fun y => Subsingleton.elim x y ▸ h
  · intro c
    exact ⟨algebraMap ℂ X.CoordinateRing c, (X.eval x).commutes c⟩

theorem eval_scalar (x c) : X.eval x (algebraMap ℂ X.CoordinateRing c) = c :=
  (X.eval x).commutes c

theorem scalar_bijective (x : X.X) [Subsingleton X.X] :
    Bijective (algebraMap ℂ X.CoordinateRing) := by
  have h : LeftInverse (X.eval x) (algebraMap ℂ X.CoordinateRing) := X.eval_scalar x
  exact ⟨h.injective, fun a => ⟨X.eval x a, (X.eval_bijective x).injective (h _)⟩⟩

variable {X}

theorem two_sided (f : Z.X → X.X) (g : Z.X → Y.X)
    (h : X.X × Y.X → Z.X) (r : IsRegular (X.O.prod Y.O) Z.O h)
    (u : ∀ x y, f (h (x, y)) = x) (v : ∀ x y, g (h (x, y)) = y)
    (w : ∀ z, h (f z, g z) = z)
    (l : X.CoordinateRing ⊗[ℂ] Y.CoordinateRing →ₗ[ℂ] Z.CoordinateRing)
    (k : ∀ a b z, Z.eval z (l (a ⊗ₜ[ℂ] b)) = X.eval (f z) a * Y.eval (g z) b) :
    Bijective l := by
  have e (z t) : Z.eval z (l t) = Y.eval (g z) (X.evalTensor (f z) t) := by
    induction t with
    | add => simp [*]
    | tmul => simp [k,ParameterSpace.evalTensor_tmul]
  constructor
  · intro a b hab
    exact X.evalTensor_ext fun x => Y.eval_ext fun y => by
      simpa only [e, u, v] using congrArg (Z.eval (h (x, y))) hab
  · intro c
    have d := (Z.poly_eval c).comp r
    have dy (x) := d.comp ((IsRegular.const x).pair (IsRegular.id (O := Y.O)))
    have dx := d.curry.map Y.includeFunctions
    refine ⟨X.writeVector (fun x => Y.includeFunctions fun y => Z.eval (h (x, y)) c),
        Z.eval_ext fun z => ?_⟩
    rw [e, X.evalTensor_writeVector dx, Y.eval_write (dy _), w]

end ParameterSpace

theorem scalingArrow (S : DilationGroup P) (z : ℂ) : S.DilationMap S (S.dilate z) where
  reg := S.dilate_reg z
  dilate c x := by rw [← S.dilate_mul,← S.dilate_mul,mul_comm]

variable {X Y Z : PresentedGroupoid}

open PresentedGroupoid

namespace PresentedGroupoid

abbrev scaledPullback (S : DilationGroup P) (F : X.V ⥤ Y.V) (z : ℂ) :
    (Y.holonomySpace S).Map (X.holonomySpace S) (scaledPull S F.obj z) :=
  pullbackWithGroupMap F (scalingArrow S z)

theorem pathProduct_scaledPullback (S : DilationGroup P) (F : X.V ⥤ Y.V) (z : ℂ) (y)
    {u v : X.V} (f : u ⟶ v) :
    X.pathProduct (scaledPullback S F z y) f = S.dilate z (Y.pathProduct y (F.map f)) :=
  pathProduct_pullbackWithGroupMap F (scalingArrow S z) y f

theorem scaledPullback_one (S : DilationGroup P) (F : X.V ⥤ Y.V) (y) :
    scaledPullback S F 1 y = pullback S F y :=
  funext fun _ => S.dilate_one _

theorem scaledPullback_comp (S : DilationGroup P) (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V) (z z' : ℂ) (x) :
    scaledPullback S (F ⋙ G) (z*z') x = scaledPullback S F z (scaledPullback S G z' x) := by
  funext e
  change S.dilate _ _ = S.dilate _ (Y.pathProduct _ (F.map _))
  rw [pathProduct_scaledPullback, S.dilate_mul]
  rfl

end PresentedGroupoid

def functionSystem (S : DilationGroup P) : GroupoidSystem S where
  allowsScaling := True
  algebra X := (X.holonomySpace S).gradedEquivariantDGA
  mapScaled {_ _} F {z} _ := (scaledPullback S F z).gradedEquivariantDGA
  mapScaled_id X a := by
    refine (X.holonomySpace S).eval_ext fun x => ?_
    change (X.holonomySpace S).eval (scaledPullback S (𝟭 X.V) 1 x) a = _
    rw [scaledPullback_one, pullback_unit]
  mapScaled_comp {X Y Z} F G {z z'} _ _ a := by
    refine (Z.holonomySpace S).eval_ext fun x => ?_
    change (X.holonomySpace S).eval (scaledPullback S (F ⋙ G) (z*z') x) a =
      (X.holonomySpace S).eval (scaledPullback S F z (scaledPullback S G z' x)) a
    rw [scaledPullback_comp]

theorem functionSystem_row (S : DilationGroup P) (F : X.V ⥤ Y.V) (a) :
    ((functionSystem S).induced F).h a = (pullback S F).take a := by
  refine (Y.holonomySpace S).eval_ext fun y => ?_
  change (X.holonomySpace S).eval (scaledPullback S F 1 y) a = _
  rw [scaledPullback_one]; rfl

theorem PresentedGroupoid.west_pullback (S : DilationGroup P) (X Y : PresentedGroupoid) (z) :
    pullback S (X.west Y) z = (fun e => z (.inl e)) :=
  funext fun e => (X.disjointUnion Y).pathProduct_edge z (.inl e)

theorem PresentedGroupoid.east_pullback (S : DilationGroup P) (X Y : PresentedGroupoid) (z) :
    pullback S (X.east Y) z = (fun e => z (.inr e)) :=
  funext fun e => (X.disjointUnion Y).pathProduct_edge z (.inr e)

instance discreteSpace_unique (S : DilationGroup P) (I : Type) :
    Unique ((discretePresentation I).holonomySpace S).X where
  default := Empty.elim
  uniq _ := funext fun e => Empty.elim e

theorem functionSystem_monoidal (S : DilationGroup P) : (functionSystem S).Monoidal where
  empty I _ := ((discretePresentation I).holonomySpace S).scalar_bijective default
  disjointUnion X Y := by
    refine ParameterSpace.two_sided (X := X.holonomySpace S) (Y := Y.holonomySpace S)
      (Z := (X.disjointUnion Y).holonomySpace S)
      (pullback S (X.west Y)) (pullback S (X.east Y)) (fun z => Sum.elim z.1 z.2)
      ?_ ?_ ?_ ?_ _ ?_
    · apply IsRegular.pi
      rintro (i | i)
      · exact (IsRegular.eval (fun _ => S.O) i).comp IsRegular.fst
      · exact (IsRegular.eval (fun _ => S.O) i).comp IsRegular.snd
    · intro x y; erw [west_pullback]; rfl
    · intro x y; erw [east_pullback]; rfl
    · intro z; rw [west_pullback, east_pullback]; funext e; cases e <;> rfl
    · intro a b z
      change (((X.disjointUnion Y).holonomySpace S).eval z)
        ((scaledPullback S (X.west Y) 1).take a * (scaledPullback S (X.east Y) 1).take b) = _
      rw [map_mul, ParameterSpace.Map.eval_take, ParameterSpace.Map.eval_take, scaledPullback_one,
          scaledPullback_one]

variable {p : Q →* P}

def PresentedGroupoid.changeGroup (X : PresentedGroupoid) (hp : T.DilationMap S p) :
    (X.holonomySpace T).Map (X.holonomySpace S) (pullGroups id p) where
  toFun x e := p (x e)
  reg := IsRegular.pi fun i => hp.reg.comp (IsRegular.eval _ i)
  dilate z x := funext fun _ => hp.dilate _ _
  act g x := funext fun e => by
    change p (_ * _ * _⁻¹) = _
    rw [map_mul, map_mul, map_inv]
    rfl

theorem PresentedGroupoid.scaledPullback_changeGroup (F : X.V ⥤ Y.V) (hp : T.DilationMap S p)
    (z y) :
    scaledPullback S F z (Y.changeGroup hp y) = X.changeGroup hp (scaledPullback T F z y) := by
  funext e
  change S.dilate z (Y.pathProduct (fun i => p (y i)) _) = p (T.dilate z _)
  erw [hp.dilate, pathProduct_map]

def functionSystemMap (hp : T.DilationMap S p) : (functionSystem S).Map (functionSystem T) p where
  step X := (X.changeGroup hp).gradedEquivariantDGA
  commute {X Y} F {z} _ _ a := by
    refine (Y.holonomySpace T).eval_ext fun y => ?_
    change (X.holonomySpace S).eval (scaledPullback S F z (Y.changeGroup hp y)) a =
      (X.holonomySpace S).eval (X.changeGroup hp (scaledPullback T F z y)) a
    rw [scaledPullback_changeGroup]

end

end OAI.CategoryTheory.GroupoidCoefficients

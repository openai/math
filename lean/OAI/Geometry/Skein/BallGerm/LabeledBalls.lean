import OAI.Geometry.Manifold.OrientedEmbeddings
import OAI.Geometry.Skein.PhasedTangle.GaugePullback
import OAI.Topology.AlexanderSpanier.EulerCharacteristic

/-!
Charts embedded near a closed ball define labeled germs. Composition and change of coordinates
preserve the compatibility and degree conditions on labeled balls.
-/

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {h : PhaseMode} {K : BallOperations} {U V W : Manifold.Collars.OrientedManifold 4}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}

abbrev standard : Orientation.Field (TangleCategory.Euclidean 4) :=
  Manifold.TangentOrientation.AtlasOrientation.VectorSpace.constant
    (TangleCategory.Euclidean 4).atlas.dim (standardOrientation 4)

def germSetoid (X : Type) : Setoid (AmbientSpace → X) where
  r := fun f g => f =ᶠ[𝓝 0] g
  iseqv := ⟨fun _ => .rfl, fun h => h.symm, fun h k => h.trans k⟩

def ChartGerm (X : Type) := Quotient (germSetoid X)

namespace ChartGerm
variable {X Y Z : Type}

def mk (c : AmbientSpace → X) : ChartGerm X := Quotient.mk (germSetoid X) c

lemma mk_eq {c d : AmbientSpace → X} : mk c = mk d ↔ c =ᶠ[𝓝 0] d := Quotient.eq

lemma surj : Surjective (mk (X := X)) := Quotient.mk_surjective

def center : ChartGerm X → X :=
  Quotient.lift (fun c => c 0) (fun _ _ h => EventuallyEq.eq_of_nhds h)

def map (f : X → Y) : ChartGerm X → ChartGerm Y := Quotient.map (fun c => f ∘ c)
  (fun _ _ h => EventuallyEq.fun_comp h f)

lemma center_map (f : X → Y) (b : ChartGerm X) : center (map f b) = f b.center := by
  obtain ⟨_, rfl⟩ := surj b; rfl

lemma map_comp (f : X → Y) (g : Y → Z) (b : ChartGerm X) :
    map (g ∘ f) b = map g (map f b) := by
  obtain ⟨_, rfl⟩ := surj b; rfl

lemma map_id (b : ChartGerm X) : map id b = b := by obtain ⟨_, rfl⟩ := surj b; rfl

end ChartGerm

structure LabeledGerm (K : BallOperations) (W : Manifold.Collars.OrientedManifold 4) where
  chartGerm : ChartGerm W.X
  label : Label K

namespace LabeledGerm

def map (V : Manifold.Collars.OrientedManifold 4) (f : U.X → V.X) (i : LabeledGerm K U) :
    LabeledGerm K V :=
  ⟨i.chartGerm.map f, i.label⟩

abbrev center (i : LabeledGerm K U) : U.X := i.chartGerm.center

lemma ext {i j : LabeledGerm K U} (hb : i.chartGerm = j.chartGerm) (hl : i.label = j.label) :
    i = j := by
  cases i; cases j; congr

lemma center_map (f : U.X → V.X) (i : LabeledGerm K U) : center (map V f i) = f i.center :=
  ChartGerm.center_map ..

lemma map_comp (f : U.X → V.X) (g : V.X → W.X) :
    map W (K := K) (U := U) (g ∘ f) = map W g ∘ map V f := funext fun _ => ext
      (ChartGerm.map_comp ..) rfl

lemma map_id : map U (K := K) (U := U) id = id := funext fun _ => ext (ChartGerm.map_id _) rfl

def Fits (i : LabeledGerm K W) (w : Frame W.toOpenManifold) : Prop :=
  ∃ c : AmbientSpace → W.X, .mk c = i.chartGerm ∧ Manifold.Orientation.PreservesOrientationAt
    standard W.orientation c 0 ∧
    pullFrame (TangleCategory.Euclidean 4) c w =ᶠ[𝓝 0] i.label.boundaryLink.cone.frame

end LabeledGerm

structure GermDiagram (K : BallOperations) (W : Manifold.Collars.OrientedManifold 4) where
  field : Field W.toOpenManifold
  labeledGerms : List (LabeledGerm K W)

def centers (l : List (LabeledGerm K W)) : Set W.X := {x | ∃ i ∈ l, x = i.center}

abbrev GermDiagram.w (a : GermDiagram K W) := a.field.frame

abbrev GermDiagram.u (a : GermDiagram K W) := a.field.phase

abbrev GermDiagram.centers (a : GermDiagram K W) := BallGerm.centers a.labeledGerms

lemma GermDiagram.ext {a b : GermDiagram K W} (hp : a.field = b.field)
    (hi : a.labeledGerms = b.labeledGerms) :
    a = b := by
  cases a; cases b; congr

/-- Interior condition. Closedness off dots included via `CompatibleAt`. -/
structure Admissible (h : PhaseMode) (L : W.X → LocalPhases) (a : GermDiagram K W) : Prop where
  fits : ∀ i ∈ a.labeledGerms, i.Fits a.w
  distinctCenters : (a.labeledGerms.map LabeledGerm.center).Nodup
  bare : h = .bare → a.u = 1
  phaseCompatible : ∀ x ∉ a.centers, CompatibleAt h W.toOpenManifold L a.field univ x

structure BoundaryCondition (h : PhaseMode) (W : Manifold.Collars.OrientedManifold 4) where
  L : W.X → LocalPhases
  base : RegularBackground h L univ
  ends : Field W.toOpenManifold → Prop
  change {a b} : ends a → a =ᶠ[cocompact W.X] b → ends b
  agreeAtInfinity {a b} : ends a → ends b → a =ᶠ[cocompact W.X] b

abbrev Generator (K : BallOperations) (D : BoundaryCondition h W) :=
  {a : GermDiagram K W // Admissible h D.L a ∧ D.ends a.field}

structure ChartFamily (K : BallOperations) (P : OpenManifold k)
    (W : Manifold.Collars.OrientedManifold 4) where
  c : P.X → AmbientSpace → W.X
  label : Label K

abbrev ChartFamily.labeledGerm (p : P.X) (i : ChartFamily K P W) : LabeledGerm K W :=
  ⟨.mk (i.c p), i.label⟩

abbrev ChartFamily.center (p : P.X) (i : ChartFamily K P W) := i.c p 0

/-- Through condition on the germs. -/
structure ConeFamily (s : Set P.X) (i : ChartFamily K P W) (w : P.X → Frame W.toOpenManifold) :
    Prop where
  smooth : ∀ p ∈ s, SmoothGermWithin (P.prod (TangleCategory.Euclidean 4)) W.toOpenManifold (uncurry i.c) (Prod.fst ⁻¹' s) (p, 0)
  cone : ∀ p ∈ s, ∀ᶠ z : P.X × AmbientSpace in 𝓝[Prod.fst ⁻¹' s] (p, 0),
    pullFrame (TangleCategory.Euclidean 4) (i.c z.1) (w z.1) z.2 = i.label.boundaryLink.cone.frame z.2

structure ChartsRepresent (s : Set P.X) (a : P.X → GermDiagram K W) (l : List (ChartFamily K P W)) :
    Prop where
  labeledGerms : ∀ p ∈ s, (a p).labeledGerms = l.map (ChartFamily.labeledGerm p)
  coneFamily : ∀ i ∈ l, ConeFamily s i (fun p => (a p).w)

structure DiagramFamily (h : PhaseMode) (P : OpenManifold k) (s : Set P.X)
    (L : P.X → W.X → LocalPhases) (a : P.X → GermDiagram K W) : Prop where
  admissible : ∀ p ∈ s, Admissible h (L p) (a p)
  phaseCompatible : ∀ p ∈ s, ∀ x ∉ (a p).centers,
    FamilyCompatibleAt h P W.toOpenManifold s L (fun p => (a p).field) (Prod.fst ⁻¹' s) (p, x)
  chartsRepresent : ∃ l, ChartsRepresent s a l

/-- Compactly supported motion. -/
def Motion (h : PhaseMode) (L : W.X → LocalPhases) (a b : GermDiagram K W) : Prop :=
  ∃ c : ℝ → GermDiagram K W, c 0 = a ∧ c 1 = b ∧
    DiagramFamily h R (Icc 0 1 : Set ℝ) (fun _ => L) c ∧
    ∀ᶠ x in cocompact W.X, ∀ p ∈ Icc (0 : ℝ) 1, (c p).field x = a.field x

def GermDiagram.degree (a : GermDiagram K W) : Bidegree :=
  (a.labeledGerms.map fun i => i.label.g).sum +
  (0, -Topology.AlexanderSpanier.χ (TangleCategory.support a.w))

abbrev LabeledBall (K : BallOperations) (W : Manifold.Collars.OrientedManifold 4) :=
  LabelledBall K (fillingAmbient W)

def toGerm (i : LabeledBall K W) : LabeledGerm K W := ⟨.mk i.c, i.lbl⟩

def Cone (i : LabeledBall K W) (w : Frame W.toOpenManifold) : Prop :=
  ∀ x ∈ closedDisk 4, pullFrame (TangleCategory.Euclidean 4) i.c w =ᶠ[𝓝 x]
    i.lbl.boundaryLink.cone.frame

def inputGerms (i : LabeledBall K W) {L : FramedLink} (D : BallOperation K L) :
    List (LabeledGerm K W) :=
  (List.finRange D.n).map fun j =>
    ⟨.mk (i.c ∘ (D.d.ball j).chart), ⟨D.l j, D.g j, D.input j⟩⟩

inductive BallEdit (i : LabeledBall K W) (w : Frame W.toOpenManifold) :
    List (LabeledGerm K W) → Prop
  | plug (L : FramedLink) (D : BallOperation K L) :
      i.lbl = ⟨L, D.degree, D.value⟩ →
      EqOn (pullFrame (TangleCategory.Euclidean 4) i.c w) D.d.surface.frame (disk 4) →
      BallEdit i w (inputGerms i D)
  | reparam (j : LabeledBall K W) : i.Reparametrizes j → Cone j w → BallEdit i w [toGerm j]

structure IsolatedBall (a : GermDiagram K W) (l : List (LabeledGerm K W)) (i : LabeledBall K W)
    (r : List (LabeledGerm K W)) : Prop where
  labeledGerms : a.labeledGerms = l ++ toGerm i :: r
  disjointCenters : Disjoint i.body (centers (l ++ r))
  cone : Cone i a.w

def LocalReplacement (a : GermDiagram K W) (l : List (LabeledGerm K W)) (i : LabeledBall K W)
    (r : List (LabeledGerm K W)) (b : GermDiagram K W) : Prop :=
  EqOn a.field b.field i.openingᶜ ∧ ∃ m, b.labeledGerms = l ++ m ++ r ∧ BallEdit i b.w m

abbrev labeledBall (kt : InputBall (fillingAmbient W)) {L : FramedLink} {g : Bidegree} (x : K.Label L g) :
    LabeledBall K W :=
  ⟨kt, ⟨L, g, x⟩⟩

def Edit (a : GermDiagram K W) (kt : InputBall (fillingAmbient W)) (α β : ℂ) (b c : GermDiagram K W) : Prop :=
  ∃ (l r : List (LabeledGerm K W)) (L : FramedLink) (g : Bidegree) (x y : K.Label L g),
    IsolatedBall a l (labeledBall kt (α • x + β • y)) r ∧
    LocalReplacement a l (labeledBall kt x) r b ∧ LocalReplacement a l (labeledBall kt y) r c

def Swap (a : GermDiagram K W) (sign : ℂ) (b : GermDiagram K W) : Prop :=
  a.field = b.field ∧
    ∃ l r i j, a.labeledGerms = l ++ i :: j :: r ∧ b.labeledGerms = l ++ j :: i :: r ∧
      sign = (-1 : ℂ)^(i.label.g.1 * j.label.g.1)

variable {D : BoundaryCondition h W}

variable {Z : Type*} [AddCommGroup Z] [Module ℂ Z]

structure IsotopyAndSwapInvariant (f : BallGerm.Generator K D → Z) : Prop where
  motion {a b} : Motion h D.L a.val b.val → f a = f b
  swap {a b sign} : Swap a.val sign b.val → f a = sign • f b

def RespectsEditsAt (f : BallGerm.Generator K D → Z) (a : BallGerm.Generator K D) (t : W.X) :
    Prop :=
  ∀ ⦃b c : BallGerm.Generator K D⦄ ⦃kt : InputBall (fillingAmbient W)⦄ ⦃α β⦄, kt.c 0 = t →
    Edit a.val kt α β b.val c.val →
    f a = α • f b + β • f c

def RespectsEdits (f : BallGerm.Generator K D → Z) (a : BallGerm.Generator K D) :=
  ∀ t, RespectsEditsAt f a t

structure RespectsRelations (f : BallGerm.Generator K D → Z) :
    Prop extends IsotopyAndSwapInvariant f where
  edit {a b c kt α β} : Edit a.val kt α β b.val c.val → f a = α • f b + β • f c

abbrev gen (a : BallGerm.Generator K D) := Finsupp.single a (1 : ℂ)

inductive Rel (K : BallOperations) (D : BoundaryCondition h W) :
    (BallGerm.Generator K D →₀ ℂ) → Prop where
  | motion (a b) : Motion h D.L a.val b.val → Rel K D (gen a - gen b)
  | swap (a b sign) : Swap a.val sign b.val → Rel K D (gen a - sign • gen b)
  | edit (a b c kt α β) : Edit a.val kt α β b.val c.val →
      Rel K D (gen a - (α • gen b + β • gen c))

def relations (K : BallOperations) (D : BoundaryCondition h W) :
    Submodule ℂ (BallGerm.Generator K D →₀ ℂ) :=
  Submodule.span ℂ {x | Rel K D x}

abbrev SkeinModule (K : BallOperations) (D : BoundaryCondition h W) :=
  (BallGerm.Generator K D →₀ ℂ) ⧸ BallGerm.relations K D

def classOf (a : BallGerm.Generator K D) : BallGerm.SkeinModule K D :=
  (BallGerm.relations K D).mkQ (gen a)

def layer (K : BallOperations) (D : BoundaryCondition h W) (g : Bidegree) :
    Submodule ℂ (BallGerm.SkeinModule K D) :=
  Submodule.span ℂ (classOf '' {a | a.val.degree = g})

lemma vanish_on_relation {r} (h : Rel K D r) : (BallGerm.relations K D).mkQ r = 0 :=
  Submodule.Quotient.mk_eq_zero _ |>.mpr (Submodule.subset_span h)

lemma classOf_respectsRelations : RespectsRelations (classOf (K := K) (D := D)) where
  motion {a b} h := by
    simpa only [map_sub, sub_eq_zero, classOf] using vanish_on_relation (.motion a b h)
  swap {a b sign} h := by
    simpa only [map_sub, map_smul, sub_eq_zero, classOf] using vanish_on_relation (.swap a b sign h)
  edit {a b c kt α β} h := by
    simpa only [map_sub, map_add, map_smul, sub_eq_zero, classOf] using
      vanish_on_relation (.edit a b c kt α β h)

def RespectsRelations.lift {f : BallGerm.Generator K D → Z} (hf : RespectsRelations f) :
    BallGerm.SkeinModule K D →ₗ[ℂ] Z :=
  (BallGerm.relations K D).liftQ (Finsupp.linearCombination ℂ f)
    (Submodule.span_le.mpr (by
      intro r hr
      change Finsupp.linearCombination ℂ f r = 0
      change Rel _ _ r at hr
      cases hr with
      | motion _ _ hm => simp [gen, hf.motion hm]
      | swap _ _ _ hs => simp [gen, hf.swap hs]
      | edit _ _ _ _ _ _ he => simp [gen, hf.edit he]))

lemma RespectsRelations.lift_classOf {f : BallGerm.Generator K D → Z} (hf : RespectsRelations f)
    (a) :
    hf.lift (classOf a) = f a := by
  change Finsupp.linearCombination ℂ f (gen a) = _
  simp [gen]

lemma skeinModule_induction {mot : BallGerm.SkeinModule K D → Prop} (x : BallGerm.SkeinModule K D)
    (onGenerator : ∀ a, mot (classOf a)) (zero : mot 0)
    (add : ∀ x y, mot x → mot y → mot (x+y))
    (smul : ∀ (r : ℂ) x, mot x → mot (r • x)) : mot x := by
  obtain ⟨x, rfl⟩ := (BallGerm.relations K D).mkQ_surjective x
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | single a b =>
    rw [show Finsupp.single a b = b • gen a from by simp [gen], map_smul]
    exact smul _ _ (onGenerator a)

lemma skeinModule_ext {f g : BallGerm.SkeinModule K D →ₗ[ℂ] Z}
    (H : ∀ a, f (classOf a) = g (classOf a)) : f = g :=
  LinearMap.ext fun x => skeinModule_induction (mot := fun x => f x = g x) x H
    (by simp) (by intros; simp [*]) (by intros; simp [*])

lemma IsotopyAndSwapInvariant.respectsRelations {f : BallGerm.Generator K D → Z}
    (hf : IsotopyAndSwapInvariant f) (h : ∀ a, RespectsEdits f a) :
    RespectsRelations f :=
  ⟨hf, fun {_ _ _ _ _ _} => h _ _ rfl⟩

lemma RespectsRelations.respectsEdits {f : BallGerm.Generator K D → Z} (hf : RespectsRelations f)
    (a) :
    RespectsEdits f a :=
  fun _ _ _ _ _ _ _ he => hf.edit he

/-- Ambient compact isotopy. -/
structure AmbientIsotopy (W : Manifold.Collars.OrientedManifold 4) where
  e : ℝ → Manifold.Collars.OrientedEmbedding W W
  onto : ∀ p, Surjective (e p).f
  start : (e 0).f = id
  smooth : ∀ z, SmoothAt (R.prod W.toOpenManifold) W.toOpenManifold (fun z => (e z.1).f z.2) z
  small : ∀ᶠ x in cocompact W.X, ∀ p, (e p).f x = x

/-- Through an ambient isotopy. -/
structure FollowsIsotopy (h : PhaseMode) (L : W.X → LocalPhases) (c : ℝ → GermDiagram K W)
    (f : AmbientIsotopy W) :
    Prop where
  diagramFamily : DiagramFamily h R univ (fun _ => L) c
  small : ∀ᶠ x in cocompact W.X, ∀ p, (c p).field x = (c 0).field x
  labeledGerms : ∀ p, (c p).labeledGerms = (c 0).labeledGerms.map (LabeledGerm.map W (f.e p).f)
  frame : ∀ p, pullFrame W.toOpenManifold (f.e p).f (c p).w = (c 0).w

def AmbientMotion (h : PhaseMode) (L : W.X → LocalPhases) (a b : GermDiagram K W) :=
  ∃ f c, FollowsIsotopy h L c f ∧ c 0 = a ∧ c 1 = b

def IsotopyExtension : Prop :=
  ∀ (K : BallOperations) (W : Manifold.Collars.OrientedManifold 4) (h : PhaseMode) (L)
    (a b : GermDiagram K W),
    Motion h L a b → Relation.ReflTransGen (AmbientMotion h L) a b

def IsolatedBallCompression : Prop :=
  ∀ (K : BallOperations) (W : Manifold.Collars.OrientedManifold 4) (a : GermDiagram K W)
    (h L l i r), Admissible h L a → IsolatedBall a l i r →
    ∀ s ∈ 𝓝 (i.c 0), ∃ f : AmbientIsotopy W,
      MapsTo (f.e 1).f i.body s ∧
      (∀ p, a.labeledGerms = a.labeledGerms.map (LabeledGerm.map W (f.e p).f)) ∧
      ∀ p, pullFrame W.toOpenManifold (f.e p).f a.w = a.w

structure Placed (e : U.X → W.X) (g : U.X → Circle)
    (l r : List (LabeledGerm K W)) (a : GermDiagram K U) (b : GermDiagram K W) : Prop where
  field : gaugePull U.toOpenManifold e g b.field = a.field
  labeledGerms : b.labeledGerms = l ++ a.labeledGerms.map (LabeledGerm.map W e) ++ r

variable {A : BoundaryCondition h U}

structure InducedByPlacement (e : Manifold.Collars.OrientedEmbedding U W)
    (F : BallGerm.Generator K A → BallGerm.Generator K D) :
    Prop where
  spec : ∃ g l r, GaugeOn h A.L (D.L ∘ e.f) g univ ∧
    Disjoint (range e.f) (centers (l ++ r)) ∧
    ∀ a, Placed e.f g l r a.val (F a).val
  out : ∀ a b, EqOn (F a).val.field (F b).val.field (range e.f)ᶜ

structure Realizes (a : GermDiagram K W) (b : TangleCategory.Filling K (fillingAmbient W)) : Prop where
  frame : b.w = a.w
  labeledGerms : b.list.map toGerm = a.labeledGerms

class IsotopyAndCompression : Prop where
  isotopy : IsotopyExtension
  compression : IsolatedBallCompression

def ReparamRefl (K : BallOperations) : Prop :=
  ∀ (W : Manifold.Collars.OrientedManifold 4) (i : LabeledBall K W), i.Reparametrizes i

end

end OAI.Geometry.Skein.BallGerm

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open TangleCategory FramedFamily Skein

variable {K : BallOperations} {U V : Manifold.Collars.OrientedManifold 4}

lemma hole_positive (i : InputBall (fillingAmbient U)) {x} (hx : x ∈ i.c.source) :
    Manifold.Orientation.PreservesOrientationAt standard U.orientation i.c x :=
  let ⟨h₁, h₂⟩ := i.pos x hx
  ⟨h₁, h₂⟩

structure EmbeddedNearBall (i : InputBall (fillingAmbient U)) (V : Manifold.Collars.OrientedManifold 4)
    (f : U.X → V.X) where
  s : Set U.X
  open_s : IsOpen s
  cover : i.body ⊆ s
  pos : ∀ x ∈ s, Manifold.Orientation.PreservesOrientationAt U.orientation V.orientation f x
  inj : InjOn f s

section Local

variable {i : InputBall (fillingAmbient U)} {f : U.X → V.X}

namespace EmbeddedNearBall
variable (h : EmbeddedNearBall i V f)

def neighborhood := i.c.source ∩ i.c ⁻¹' h.s

lemma open_neighborhood : IsOpen h.neighborhood :=
  i.c.toOpenPartialHomeomorph.isOpen_inter_preimage h.open_s

lemma covers : closedDisk 4 ⊆ h.neighborhood :=
  fun _ hx => ⟨i.covers hx, h.cover ⟨_, hx, rfl⟩⟩

lemma positive (x) (hx : x ∈ h.neighborhood) :
    Manifold.Orientation.PreservesOrientationAt standard V.orientation (f ∘ i.c) x :=
  (hole_positive _ hx.1).comp (h.pos _ hx.2)

lemma injects : InjOn (f ∘ i.c) h.neighborhood :=
  h.inj.comp (i.c.injOn.mono inter_subset_left) (fun _ hx => hx.2)

end EmbeddedNearBall

local instance : Nonempty (TangleCategory.Euclidean 4).X := ⟨0⟩

def postHoleOn (h : EmbeddedNearBall i V f) : InputBall (fillingAmbient V) where
  c := openPartialDiffeo h.open_neighborhood (fun x hx => (h.positive x hx).regular) h.injects
  covers := h.covers
  pos x hx := ⟨(h.positive x hx).regular, (h.positive x hx).preserves⟩

end Local

def EmbeddedNearBall.full (e : Manifold.Collars.OrientedEmbedding U V) (i : InputBall (fillingAmbient U)) :
    EmbeddedNearBall i V e.f :=
  ⟨univ, isOpen_univ, subset_univ _, fun x _ => e.preservesOrientation.pointwise x, e.inj.injOn⟩

def postHole (e : Manifold.Collars.OrientedEmbedding U V) (i : InputBall (fillingAmbient U)) :
    InputBall (fillingAmbient V) :=
  postHoleOn (.full e i)

def postLabeledBall (e : Manifold.Collars.OrientedEmbedding U V) (i : LabeledBall K U) :
    LabeledBall K V :=
  ⟨postHole e i.toInputBall, i.lbl⟩

theorem by_postLabeledBall (e : Manifold.Collars.OrientedEmbedding U V) (i : LabeledBall K U) :
    i.Reparametrization e.f (postLabeledBall e i) :=
  ⟨rfl, fun _ _ => .rfl⟩

theorem lift_hole (e : Manifold.Collars.OrientedEmbedding U V) (i : InputBall (fillingAmbient V))
    (hi : i.body ⊆ range e.f) :
    ∃ j : InputBall (fillingAmbient U), ∀ x ∈ closedDisk 4, e.f ∘ j.c =ᶠ[𝓝 x] i.c := by
  have : Nonempty U.X := ⟨(hi i.body_nonempty.choose_spec).choose⟩
  let g := invFun e.f
  have hg : g ∘ e.f = id := funext (leftInverse_invFun e.inj)
  have hg' : ∀ y ∈ range e.f, e.f (g y) = y := fun _ hy => invFun_eq hy
  let h : EmbeddedNearBall i U g := {
    s := range e.f
    open_s := e.embedding.isOpen_range
    cover := hi
    pos := by
      rintro _ ⟨x, rfl⟩
      exact (e.preservesOrientation.pointwise x).of_comp_right
        (hg.symm ▸ (Manifold.Orientation.PreservesOrientation.identity U.orientation).pointwise x)
    inj := fun _ hx _ hy he => (hg' _ hx).symm.trans ((congrArg e.f he).trans (hg' _ hy)) }
  refine ⟨postHoleOn h, fun x hx => ?_⟩
  filter_upwards [h.open_neighborhood.mem_nhds (h.covers hx)] with y hy
  exact hg' _ hy.2

theorem lift_labeledBall (e : Manifold.Collars.OrientedEmbedding U V) (i : LabeledBall K V)
    (hi : i.body ⊆ range e.f) :
    ∃ j : InputBall (fillingAmbient U), (⟨j, i.lbl⟩ : LabeledBall K U).Reparametrization e.f i :=
  let ⟨j, hj⟩ := lift_hole e i.toInputBall hi
  ⟨j, rfl, hj⟩

theorem labeledBall_smooth (i : LabeledBall K U) {x} (hx : x ∈ closedDisk 4) :
    SmoothAt (TangleCategory.Euclidean 4) U.toOpenManifold i.c x :=
  (localDiffeoAt_partialDiffeo i.c (i.covers hx)).smoothAt

variable {i : LabeledBall K U} {j : LabeledBall K V} {f : U.X → V.X}

lemma labeledBall_back (h : i.Reparametrization f j)
    (hf : ∀ x ∈ i.body, SmoothAt U.toOpenManifold V.toOpenManifold f x)
    (w : Frame V.toOpenManifold) {x} (hx : x ∈ closedDisk 4) :
    pullFrame (TangleCategory.Euclidean 4) i.c (pullFrame U.toOpenManifold f w) =ᶠ[𝓝 x] pullFrame
      (TangleCategory.Euclidean 4) j.c w :=
  ((labeledBall_smooth i hx).pullFrame_near (hf _ ⟨_, hx, rfl⟩) w).trans
    (pullFrame_congr w (h.2 _ hx))

theorem cone_iff (h : i.Reparametrization f j)
    (hf : ∀ x ∈ i.body, SmoothAt U.toOpenManifold V.toOpenManifold f x)
    {w : Frame V.toOpenManifold} :
    Cone i (pullFrame U.toOpenManifold f w) ↔ Cone j w := by
  unfold Cone
  rw [h.1]
  exact ⟨fun hc _ hx => (labeledBall_back h hf w hx).symm.trans (hc _ hx),
    fun hc _ hx => (labeledBall_back h hf w hx).trans (hc _ hx)⟩

theorem cone_postLabeledBall_iff (e : Manifold.Collars.OrientedEmbedding U V)
    {w : Frame V.toOpenManifold} :
    Cone i (pullFrame U.toOpenManifold e.f w) ↔ Cone (postLabeledBall e i) w :=
  cone_iff (by_postLabeledBall ..) fun x _ => LocalDiffeoAt.smoothAt
    (e.preservesOrientation.regular x)

theorem Cone.germ {w w' : Frame U.toOpenManifold} (hc : Cone i w)
    (hw : ∀ x ∈ i.body, w =ᶠ[𝓝 x] w') : Cone i w' := by
  intro x hx
  refine EventuallyEq.trans ?_ (hc x hx)
  exact ((labeledBall_smooth i hx).continuous.eventually (hw _ ⟨_, hx, rfl⟩).symm).mono
    fun _ => pullFrame_mono

private theorem sphere_closedDisk (x : ThreeSphere) : (x : AmbientSpace) ∈ closedDisk 4 :=
  Metric.sphere_subset_closedBall x.2

theorem reparam_iff {i' : LabeledBall K U} {j' : LabeledBall K V}
    (hf : Injective f) (h : i.Reparametrization f j) (h' : i'.Reparametrization f j') :
    i.Reparametrizes i' ↔ j.Reparametrizes j' := by
  unfold LabelledBall.Reparametrizes
  rw [← h.body, ← h'.body, ← h.opening, ← h'.opening,
    image_injective.mpr hf |>.eq_iff, image_injective.mpr hf |>.eq_iff,
    h.1, h'.1]
  have he (x y : ThreeSphere) :
      i.c x = i'.c y ↔ j.c x = j'.c y := by
    rw [← h.chart (sphere_closedDisk x), ← h'.chart (sphere_closedDisk y)]
    exact hf.eq_iff.symm
  simp_rw [he]

lemma sends_postLabeledBall (e : Manifold.Collars.OrientedEmbedding U V)
    (l : List (LabeledBall K U)) :
    List.Forall₂ (LabelledBall.Reparametrization e.f) l (l.map (postLabeledBall e)) := by
  induction l with
  | nil => exact .nil
  | cons i l ih => exact .cons (by_postLabeledBall e i) ih

lemma pair_iff {i' : LabeledBall K U} {j' : LabeledBall K V}
    (hf : Injective f) (h : i.Reparametrization f j) (h' : i'.Reparametrization f j') :
    i.Disjoint i' ↔ j.Disjoint j' := by
  unfold LabelledBall.Disjoint
  rw [← h.body, ← h'.body, disjoint_image_iff hf]

lemma pairwise_postLabeledBall (e : Manifold.Collars.OrientedEmbedding U V)
    {l : List (LabeledBall K U)}
    (h : l.Pairwise LabelledBall.Disjoint) : (l.map (postLabeledBall e)).Pairwise
      LabelledBall.Disjoint :=
  List.pairwise_map.mpr (h.imp fun _ =>
    (pair_iff e.inj (by_postLabeledBall ..) (by_postLabeledBall ..)).mp ‹_›)

end

end OAI.Geometry.Skein.BallGerm

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false

open FramedFamily TangleCategory PhasedTangle Skein EnhancedSewing

variable {W : Manifold.Collars.OrientedManifold 4} {K : BallOperations} {h : PhaseMode}
  {L : W.X → LocalPhases}
variable {a b : GermDiagram K W}

lemma AmbientMotion.degree (hab : AmbientMotion h L a b) : a.degree = b.degree := by
  obtain ⟨f, c, hc, rfl, rfl⟩ := hab
  let g := f.e 1
  let e := (Equiv.ofBijective g.f ⟨g.inj, f.onto 1⟩).toHomeomorphOfContinuousOpen
    g.embedding.continuous g.embedding.isOpenMap
  let v : TangleCategory.support (c 0).w ≃ₜ TangleCategory.support (c 1).w := e.subtype fun x => by
    rw [← hc.frame 1]
    exact LocalDiffeoAt.supp_iff (g.preservesOrientation.regular x)
  rw [GermDiagram.degree, GermDiagram.degree,
      Topology.AlexanderSpanier.Euler.invariant_of_homotopyEquiv v.toHomotopyEquiv,
      hc.labeledGerms 1, List.map_map]
  rfl

lemma Motion.degree [IsotopyAndCompression] (hab : Motion h L a b) : a.degree = b.degree := by
  have m := IsotopyAndCompression.isotopy _ _ _ _ _ _ hab
  clear hab
  induction m with
  | refl => rfl
  | tail _ h ih => exact ih.trans h.degree

end

end OAI.Geometry.Skein.BallGerm

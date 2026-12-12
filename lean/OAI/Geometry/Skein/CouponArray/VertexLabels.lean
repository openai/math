import OAI.Geometry.Skein.Cylinder.DisjointUnion
import OAI.Geometry.Skein.SpatialAlgebra.Unary

/-!
Pairs of vertex labels determine box colors naturally in the prism. An auxiliary group supplies
decorations for rectangular placements.
-/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

open _root_.CategoryTheory SpatialAlgebra PhasedTangle TangleCategory EnhancedSewing Manifold.Gluing

abbrev surface := Manifold.Collars.planeDisk.toOpenManifold

structure VertexLabel (P : Topology.Prism) where
  conf : P → Configuration Manifold.Collars.planeDisk
  pp : BoundaryPlot (fun p => unphasedBoundary (conf p))

variable {P Q : Topology.Prism}

def VertexLabel.pull (x : VertexLabel P) (r : Q ⟶ P) : VertexLabel Q :=
  ⟨fun q => x.conf (r q), x.pp.reindex (Topology.Prism.piecewiseLinear r)⟩

def VertexLabel.stationary (P : Topology.Prism) (p : Configuration Manifold.Collars.planeDisk) :
    VertexLabel P :=
  ⟨fun _ => p, BoundaryPlot.const _⟩

lemma VertexLabel.ext {x y : VertexLabel P} (e : ∀ p, x.conf p = y.conf p) : x = y := by
  cases x; cases y; cases funext e; rfl

/-- An edge label. -/
abbrev LabelPair (P : Topology.Prism) := VertexLabel P × VertexLabel P

namespace LabelPair

def pull (x : LabelPair P) (r : Q ⟶ P) : LabelPair Q :=
  (x.1.pull r, x.2.pull r)

abbrev boxSite (x : LabelPair P) (p : P) :=
  spanSite Manifold.Collars.planeDisk (x.1.conf p) (x.2.conf p)

abbrev background (x : LabelPair P) (p : P) : Background .bare diskCylinder :=
  unphasedBackground diskCylinder (x.boxSite p).p

def Feasible (x : LabelPair P) : Prop :=
  ∀ p, Nonempty (DecoratedTangle (x.background p))

lemma Feasible.pull {x : LabelPair P} (a : Feasible x) (r : Q ⟶ P) : Feasible (x.pull r) :=
  fun q => a (r q)

end LabelPair

abbrev Labels (P : Topology.Prism) (a : ArrayIdx) := Fin a.1 → Vertex a.2 → VertexLabel P

variable {a : ArrayIdx}

def Labels.edge (x : Labels P a) (i : Cell a) : LabelPair P :=
  (x i.1 i.2.castSucc, x i.1 i.2.succ)

def Labels.pull (x : Labels P a) (r : Q ⟶ P) : Labels Q a :=
  fun i j => (x i j).pull r

end

end OAI.Geometry.Skein.CouponArray

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra PhasedTangle TangleCategory EnhancedSewing Manifold.Gluing

variable {P Q : Topology.Prism} {h : PhaseMode}

def VertexLabel.ofBoundary (d : P → Boundary h surface) (hd : BoundaryPlot d) : VertexLabel P where
  conf p := (d p).points
  pp := hd.forget

namespace LabelPair

lemma pp (x : LabelPair P) : BackgroundPlot x.background :=
  Cylinder.span_piecewiseSmooth x.1.pp x.2.pp

lemma same {x y : LabelPair P} (e : x.background = y.background) : x = y :=
  have a p : x.1.conf p = y.1.conf p ∧ x.2.conf p = y.2.conf p :=
    Cylinder.plus_inj (congrArg (fun s => s.boundary.points) (congrFun e p))
  Prod.ext (VertexLabel.ext fun p => (a p).1) (VertexLabel.ext fun p => (a p).2)

def fromBackground (s : P → Background h diskCylinder) (hs : BackgroundPlot s) : LabelPair P :=
  (VertexLabel.ofBoundary _ (Cylinder.inl.markedPoint_piecewiseSmooth hs.boundary),
      VertexLabel.ofBoundary _ (Cylinder.inr.markedPoint_piecewiseSmooth hs.boundary))

lemma fromBackground_forget (s : P → Background h diskCylinder) (hs : BackgroundPlot s) (p : P) :
    (fromBackground s hs).background p = (s p).forget :=
  Background.unphased_ext (Cylinder.split_plus _)

lemma fromBackground_background (s : P → Background .bare diskCylinder) (hs : BackgroundPlot s) :
    (fromBackground s hs).background = s :=
  funext fun _ => Background.unphased_ext (Cylinder.split_plus _)

lemma fromBackground_self (x : LabelPair P) :
    fromBackground x.background x.pp = x := same (fromBackground_background ..)

variable {T : Decorations (diskCylinderSignatures .bare)}

def toColor (T : Decorations (diskCylinderSignatures .bare)) (x : LabelPair P) (hx : x.Feasible) :
    Color T P :=
  ⟨(), x.background, hx, x.pp⟩

def fromColor {T : Decorations (diskCylinderSignatures h)} (c : Color T P) : LabelPair P :=
  fromBackground _ c.pp

lemma fromColor_feasible {T : Decorations (diskCylinderSignatures h)} (c : Color T P) :
    (fromColor c).Feasible := by
  intro p
  rw [fromColor, fromBackground_forget]
  exact (show Nonempty (DecoratedTangle (c.signature p)) from c.allowed p).map
    DecoratedTangle.forget

lemma from_toColor (x : LabelPair P) (hx : x.Feasible) :
    fromColor (toColor T x hx) = x := fromBackground_self x

lemma boxColor_ext {T : Decorations (diskCylinderSignatures h)} {c d : Color T P}
    (e : c.signature = d.signature) : c = d := by
  cases c; cases d; cases e; rfl

lemma to_fromColor (c : Color T P) :
    toColor T (fromColor c) (fromColor_feasible c) = c :=
  boxColor_ext (fromBackground_background ..)

def colorEquiv (T : Decorations (diskCylinderSignatures .bare)) (P : Topology.Prism) :
    {x : LabelPair P // x.Feasible} ≃ Color T P :=
  ⟨fun x => toColor T _ x.prop, fun c => ⟨fromColor c, fromColor_feasible c⟩,
   fun x => Subtype.ext (from_toColor x.val x.prop), to_fromColor⟩

end LabelPair

end

end OAI.Geometry.Skein.CouponArray

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra PhasedTangle TangleCategory EnhancedSewing Set LittleDisks

structure Decoration where
  Carrier : Type
  [inst : Group Carrier]
  plots (P : Topology.Prism) : Subgroup (P → Carrier)
  const (P : Topology.Prism) (x : Carrier) : (fun _ => x) ∈ plots P
  pull {P Q : Topology.Prism} (r : Q ⟶ P) {f} : f ∈ plots P → (fun q => f (r q)) ∈ plots Q

namespace Decoration

attribute [instance] inst
abbrev Plot (H : Decoration) (P : Topology.Prism) := ↥(H.plots P)

variable {P Q R : Topology.Prism} {H G : Decoration}

def Plot.shift (x : Plot H P) (r : Q ⟶ P) : Plot H Q := ⟨_, H.pull r x.2⟩

def Plot.get (x : Plot H P) (p : P) : H.Carrier := x.1 p

lemma Plot.ext {x y : Plot H P} (e : ∀ p, x.get p = y.get p) : x = y :=
  Subtype.ext (funext e)

def plain : Decoration where
  Carrier := Unit
  plots _ := ⊤
  const _ _ := trivial
  pull _ _ _ := trivial

instance : Unique Decoration.plain.Carrier := inferInstanceAs (Unique Unit)

instance : Subsingleton (Plot Decoration.plain P) :=
  ⟨fun _ _ => Plot.ext fun _ => Subsingleton.elim _ _⟩

end Decoration

abbrev BoxPlacement := Manifold.Collars.OrientedEmbedding diskCylinder.inside diskCylinder.inside

def HasFactors (e : BoxPlacement) (d : LittleDisk Plane) (r : LittleDisk ℝ) : Prop :=
  ∀ z, (e.f z).1.val = d.f z.1.val ∧ (e.f z).2.val = r.f z.2.val

lemma HasFactors.refl : HasFactors (.refl _) 1 1 :=
  fun _ => ⟨(LittleDisk.one_f (E := Plane) _).symm, (LittleDisk.one_f _).symm⟩

lemma HasFactors.seq {e f : BoxPlacement} {d d' r r'} (x : HasFactors e d r)
    (y : HasFactors f d' r') :
    HasFactors (e.comp f) (d' * d) (r' * r) := by
  intro z
  rw [LittleDisk.mul_f, LittleDisk.mul_f, ← (x z).1, ← (x z).2]
  exact y _

variable {P Q : Topology.Prism}

def Rectangular (e : P → BoxPlacement) : Prop :=
  ∃ (d : Disk P) (r : Height P), ∀ p, HasFactors (e p) (d.get p) (r.get p)

lemma Rectangular.refl : Rectangular (fun _ : P => .refl _) :=
  ⟨1, 1, fun _ => .refl⟩

lemma Rectangular.seq {e f : P → BoxPlacement} (x : Rectangular e) (y : Rectangular f) :
    Rectangular (fun p => (e p).comp (f p)) := by
  rcases x with ⟨d, r, x⟩; rcases y with ⟨d', r', y⟩
  exact ⟨d'*d, r'*r, fun p => (x p).seq (y p)⟩

lemma Rectangular.pull {e : P → BoxPlacement} (x : Rectangular e) (r : Q ⟶ P) :
    Rectangular (fun q => e (r q)) := by
  rcases x with ⟨d, h, k⟩
  exact ⟨d.pull r, h.pull r, fun _ => k _⟩

def Rectangles (H : Decoration) : Decorations (diskCylinderSignatures .bare) where
  Tag := H.Carrier
  one := 1
  composeTags _ x y := y * x
  composeTags_one _ _ := one_mul _
  one_composeTags _ _ := mul_one _
  composeTags_assoc _ _ _ _ _ := mul_assoc ..
  Ok {P} _ _ e x := Rectangular e ∧ x ∈ H.plots P
  ok_one _ _ := ⟨.refl, (H.plots _).one_mem⟩
  ok_composeTags a b := ⟨a.1.seq b.1, (H.plots _).mul_mem b.2 a.2⟩
  ok_pull a r := ⟨a.1.pull r, H.pull r a.2⟩

abbrev RectangleIndex (H : Decoration) := Index (Rectangles H)

namespace Decoration
variable {H G : Decoration}

def change (s : H.Carrier →* G.Carrier)
    (ok : ∀ {P} (x : Plot H P), (fun p => s (x.get p)) ∈ G.plots P) :
    DecorationMap (Rectangles H) (Rectangles G) where
  mapTag _ x := s x
  one _ := s.map_one
  map_admissible a := ⟨a.1, ok ⟨_, a.2⟩⟩
  mapComposition _ _ _ := s.map_mul ..

def trivialMap (H G : Decoration) : DecorationMap (Rectangles H) (Rectangles G) :=
  change 1 (fun _ => G.const ..)

abbrev forgetDecoration (H : Decoration) := trivialMap H Decoration.plain

abbrev trivialDecoration (H : Decoration) := trivialMap Decoration.plain H

variable {ι κ : Type} {b : ι → Color (Rectangles H) P} {c : Color (Rectangles H) P}
variable {d : κ → Color (Rectangles H) P}

def decorationAt (z : Operation b c) {i} (a : i ∈ z.used) : H.Plot P :=
  ⟨_, (z.operationFamily.admissible ⟨i, a⟩).2⟩

lemma decorationAt_pull (z : Operation b c) {i} (a : i ∈ z.used) (r : Q ⟶ P) :
    decorationAt (z.pull r) a = (decorationAt z a).shift r := rfl

lemma decorationAt_sub [Finite ι] (z : Operation b c) (w : ∀ i, Operation d (b i))
    (s : DisjointUses w)
    {i j} (hi : i ∈ z.used) (hj : j ∈ (w i).used) :
    decorationAt (z.sub w s) ⟨⟨i, hi⟩, hj⟩ = decorationAt z hi * decorationAt (w i) hj :=
  Plot.ext fun p => congrArg Leg.tag (z.leg_sub w s p hi hj)

def decorate (z : Operation b c) (t : z.used → H.Plot P) : Operation b c where
  used := z.used
  operationFamily := {
    op := z.op
    pp := z.operationFamily.pp
    tag i p := (t i).get p
    admissible i := ⟨(z.operationFamily.admissible i).1, (t i).2⟩ }

def extract (z : Operation b c) :
    Σ u : Operation ((Decoration.forgetDecoration H).color ∘ b)
      ((Decoration.forgetDecoration H).color c), u.used → H.Plot P :=
  ⟨_, fun i : ((Decoration.forgetDecoration H).operation z).used => decorationAt z i.2⟩

def split (b : ι → Color (Rectangles H) P) (c : Color (Rectangles H) P) :
    Operation b c ≃ (Σ u : Operation ((Decoration.forgetDecoration H).color ∘ b)
        ((Decoration.forgetDecoration H).color c), u.used → H.Plot P) where
  toFun := extract
  invFun x := decorate ((trivialDecoration H).operation x.1) x.2
  left_inv _ := rfl
  right_inv _ := rfl

lemma ext {z w : Operation b c} (k : (Decoration.forgetDecoration H).operation z =
      (Decoration.forgetDecoration H).operation w)
    (t : ∀ i (a : i ∈ z.used) (b : i ∈ w.used), decorationAt z a = decorationAt w b) :
    z = w := by
  apply (split b c).injective
  generalize hz : split b c z = Z
  generalize hw : split b c w = W
  erw [← (split b c).eq_symm_apply] at hz hw
  subst z w
  rcases Z with ⟨u, r⟩; rcases W with ⟨v, s⟩
  change u = v at k
  subst v
  have : r = s := funext fun i => t _ i.2 i.2
  cases this
  rfl

end Decoration

end

end OAI.Geometry.Skein.CouponArray

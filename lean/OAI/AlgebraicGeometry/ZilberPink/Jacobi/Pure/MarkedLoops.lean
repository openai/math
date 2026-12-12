module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.GaloisAction
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# From marked paths to loops

In the style of `OAI.NumberTheory.Transcendence.PeriodSystems`, use a simply connected marking
space. We package the observation that this means we are really
working with loops at our basepoint. The resulting group is
functorial in lifted maps, without requiring them to preserve the
marked basepoint.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves.Paths Site Curves _root_.AlgebraicGeometry CategoryTheory Route
open PeriodBounds.MarkedSystems

attribute [local instance] etaleAnFacts

variable {D E : Type} [TopologicalSpace D] [TopologicalSpace E]
variable {X Y : Scheme.{0}}

/-- A marking space, with basepoint. -/
structure LoopMarking (D : Type) [TopologicalSpace D] (X : Scheme.{0}) where
  o : D
  mark : C(D,X.pt ℂ)
  base : X ⟶ Sp ℚ

namespace LoopMarking
variable (B : LoopMarking D X)

abbrev R (x y : D) := ComplexEtalePath (B.mark x) (B.mark y)
abbrev A := B.R B.o B.o
abbrev χ : B.A →* Color := colorHom B.base _
abbrev N : Subgroup B.A := B.χ.ker

variable [SimplyConnectedSpace D]

def trail (x y) : B.R x y :=
  Arch.path B.mark (.mk (PathConnectedSpace.somePath ..))

variable {x y z : D}

lemma trail_eq (p : πpath x y) : B.trail x y = Arch.path B.mark p :=
  congrArg _ (Subsingleton.elim ..)

lemma trail_self (x) : B.trail x x = .refl _ :=
  (B.trail_eq (.refl x)).trans (Arch.path_refl _)

lemma trail_trans (x y z) : (B.trail x y).trans (B.trail y z) = B.trail x z :=
  (Arch.path_trans ..).symm.trans (B.trail_eq _).symm

/-- A marked path gives a loop. -/
def read (x y) (r : B.R x y) : B.A :=
  ((B.trail B.o x).trans r).trans (B.trail y B.o)

lemma read_trans (r : B.R x y) (s : B.R y z) :
    B.read x z (r.trans s) = B.read y z s * B.read x y r := by
  change _ = (B.read ..).trans _
  simp only [read,FPath.trans_assoc]
  rw [← FPath.trans_assoc (B.trail y _),trail_trans,trail_self,FPath.refl_trans]

lemma continuous_read (x y) : Continuous (B.read x y) :=
  FPath.continuous_trans.comp
    ((FPath.continuous_trans.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)

lemma χ_read (r : B.R x y) : B.χ (B.read x y r) = color B.base r := by
  have e (x y) : color B.base (B.trail x y) = 1 := color_arch ..
  change color _ _ = _
  rw [read,color_trans,color_trans,e,e,mul_one,one_mul]

lemma read_self (r : B.A) : B.read B.o B.o r = r := by simp [read, trail_self]

lemma read_trail (x y) : B.read x y (B.trail x y) = 1 := by
  rw [read,trail_trans,trail_trans,trail_self]
  rfl

structure Map {D E : Type} [TopologicalSpace D] [TopologicalSpace E]
    (B : LoopMarking D X) (C : LoopMarking E Y) where
  spec : X ⟶ Y
  lift : C(D,E)
  comm (x : D) : spec.pt (B.mark x) = C.mark (lift x)

namespace Map
variable {B} [SimplyConnectedSpace E] {C : LoopMarking E Y} (f : Map B C)

def hom : B.A →* C.A := MonoidHom.mk' (fun r : B.A =>
  C.read _ _ (mapEtalePath f.spec (f.comm B.o) (f.comm B.o) r)) (by
    intro a b
    change C.read _ _ (mapEtalePath _ _ _ (b.trans a)) = _
    rw [mapEtalePath_trans _ _ (f.comm B.o),read_trans])

omit [SimplyConnectedSpace D] in
lemma continuous : Continuous f.hom :=
  (C.continuous_read ..).comp (continuous_mapEtalePath ..)

omit [SimplyConnectedSpace D] in
lemma color (a) : C.χ (f.hom a) = B.χ a :=
  (C.χ_read ..).trans (color_send ..)

lemma trail (x y) :
    mapEtalePath f.spec (f.comm x) (f.comm y) (B.trail x y) = C.trail (f.lift x) (f.lift y) :=
  (mapEtalePath_arch (i := C.mark.comp f.lift) _ f.comm _).trans
    ((Arch.path_map ..).symm.trans (C.trail_eq _).symm)

lemma read (r : B.R x y) : f.hom (B.read x y r) =
    C.read _ _ (mapEtalePath f.spec (f.comm x) (f.comm y) r) := by
  change C.read _ _ (mapEtalePath _ _ _ _) = _
  rw [LoopMarking.read.eq_1 B,mapEtalePath_trans _ _ (f.comm y),mapEtalePath_trans _ _ (f.comm x),
    read_trans, read_trans, trail, trail, read_trail, read_trail,one_mul,mul_one]

lemma read_eq (r : B.R x y) {a b} (ex : f.lift x = a) (ey : f.lift y = b)
    (hx : f.spec.pt (B.mark x) = C.mark a) (hy : f.spec.pt (B.mark y) = C.mark b) :
    f.hom (B.read x y r) = C.read a b (mapEtalePath _ hx hy r) := by subst a b; exact f.read r

end Map

end LoopMarking

end OAI.AlgebraicGeometry.ZilberPink.Jacobi

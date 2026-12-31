module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base

/-!
# Fields for estimates on a zone

`Zone`: a family (`[UIdx]`) of compact spacetime subdomains.
`Jet z E`: smooth fields on a zone with values in the real normed space E. Extension
required: some smooth field (ambient `V 4`, `ContDiffAt` along the domain) restricts to
this one. Everything stipulated on the **nose**, for every index. No identifications
modulo the ultrafilter, or modulo lower-dimensional sets. Pointwise operations.

We use the name 'Jet' because these fields support exact everywhere differentiation.
Apart from the basic structure and differentiation, see also:
* Jet.Ops: additive / scalar operations, simp lemmas
* Jet.Calculus: differentiation rules
* Pen and paper idea: a field such as F(X) differentiated using the rule for F;
  likewise estimates for F(X) from those on X.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open SmoothBranching.Ultra Set Filter
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- A family of compact subdomains of spacetime. -/
structure Zone where
  set : Hy (Set (V 4))
  nonempty : ∀ [UIdx], set.Nonempty
  compact : ∀ [UIdx], IsCompact set
  dense : ∀ [UIdx], set ⊆ closure (interior set)

abbrev Zone.Loc (z : Zone) [UIdx] := ↥(show Set (V 4) from z.set)

namespace Zone

variable (z : Zone) [UIdx]

/-- Arbitrarily clip the point to the zone. -/
def loc (x : V 4) : z.Loc := by
  classical exact if h : x ∈ (z.set : Set (V 4)) then ⟨x, h⟩ else ⟨_, z.nonempty.choose_spec⟩

@[simp] theorem loc_val (x : z.Loc) : z.loc x.val = x := dite_eq_left x.property

variable {z}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `g` is a smooth representative for `f` on the zone at this index. -/
structure Represents (f : z.Loc → E) (g : V 4 → E) : Prop where
  cd (x : z.Loc) : ContDiffAt ℝ ∞ g x.val
  eq (x : z.Loc) : g x.val = f x

def Smooth (f : z.Loc → E) : Prop := ∃ g, Represents f g

end Zone

/-- A field on a zone, with smooth extension for each index. -/
structure Jet (z : Zone) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  run : ∀ [UIdx], z.Loc → E
  smooth : ∀ [UIdx], Zone.Smooth run

namespace Jet

variable {z : Zone} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance : CoeFun (Jet z E) fun _ => ∀ [UIdx], z.Loc → E := ⟨run⟩

@[ext] lemma ext {f g : Jet z E} (h : ∀ [UIdx] (x : z.Loc), f x = g x) : f = g := by
  cases f; cases g
  exact (mk.injEq ..).mpr (funext fun _ => funext fun x => h x)

section

variable [UIdx] (f : Jet z E)

/-- Evaluation at an arbitrary spacetime point via clipping.
Convenient in integrands, not necessarily continuous at the boundary. -/
def out (x : V 4) : E := f (z.loc x)

@[simp] lemma out_val (x : z.Loc) : f.out x.val = f x := congrArg f.run (z.loc_val x)

/-- A choice of extension. -/
def rep : V 4 → E := f.smooth.choose

lemma represents : Zone.Represents f.run f.rep := f.smooth.choose_spec

lemma cd (x : z.Loc) : ContDiffAt ℝ ∞ f.rep x.val := f.represents.cd x

@[simp] lemma rep_val (x : z.Loc) : f.rep x.val = f x := f.represents.eq x

lemma eqOn : EqOn f.rep f.out z.set := fun x hx =>
  (f.rep_val ⟨x,hx⟩).trans (f.out_val ⟨x,hx⟩).symm

lemma contDiffOn : ContDiffOn ℝ ∞ f.out z.set :=
  ContDiffOn.congr (fun x hx => (f.cd ⟨x,hx⟩).contDiffWithinAt) f.eqOn.symm

lemma continuousOn : ContinuousOn f.out z.set := f.contDiffOn.continuousOn

end

/-- Jet with given smooth representative. -/
def of (z : Zone) (g : Hy (V 4 → E)) (h : ∀ [UIdx] (x : z.Loc), ContDiffAt ℝ ∞ g x.val) :
    Jet z E where
  run x := g x.val
  smooth := ⟨g,h,fun _ => rfl⟩

/-- Spatially and temporally constant field. -/
def const (z : Zone) (c : Hy E) : Jet z E :=
  of z (fun _ => c) (fun _ => contDiffAt_const)

def coord (z : Zone) : Jet z (V 4) :=
  of z id fun _ => contDiffAt_id

/-- Ambient derivative of a representative. -/
def jac (f : Jet z E) : Jet z (V 4 →L[ℝ] E) :=
  of z (fderiv ℝ f.rep) fun x => (f.cd x).fderiv_right_succ

/-- Directional derivative along `Z`. -/
def D (Z : Jet z (V 4)) (f : Jet z E) : Jet z E where
  run x := f.jac x (Z x)
  smooth := ⟨fun y => f.jac.rep y (Z.rep y),
    fun x => (f.jac.cd x).clm_apply (Z.cd x),
    fun x => by rw [rep_val, rep_val]⟩

/-- Coordinate partial derivative. -/
def P (i : Fin 4) (f : Jet z E) : Jet z E :=
  D (const z (Pi.single i 1)) f

def Ds {ι : Type*} (Z : ι → Jet z (V 4)) (l : List ι) (f : Jet z E) : Jet z E :=
  List.rec (motive := fun _ => Jet z E) f (fun i _ => D (Z i)) l

def Ps (l : List (Fin 4)) (f : Jet z E) : Jet z E :=
  Ds (fun i => const z (Pi.single i 1)) l f

end Jet
end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

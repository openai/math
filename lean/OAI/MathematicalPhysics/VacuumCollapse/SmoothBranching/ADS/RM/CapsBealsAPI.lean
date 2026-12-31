module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalGeo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolMesh

/-!
# Beals theorem on the cylinder

Here is our version of the criterion testing iterated commutators.
We use it freely in place of smooth pseudodifferential order.
Weights, families and commutators with large coordinates allow for a
calculus uniform in the cylinder radius and handle the needed quantitative
pseudolocality. See ADS XLocal.

`BealsAPI`:

* to recognize Smooth operators, it suffices to test a small finite
  alphabet in the definition;
* Smooth operators localize as left pseudodifferential operators,
  with corresponding symbolic bounds on the exact symbols;
* conversely, chart constructions including quantization via a mesh
  partition preserve Smooth;
* one can recognize lower order using bounds on the exact symbols.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Finite alphabet -/

section

variable {I J : Type}

/-- Frame derivatives, the spherical coordinates and the two complex clock modes. -/
inductive Touch
  | frame (i : Fin 4)
  | coord (i : Fin 4)
  | clock (forward : Bool)
  deriving DecidableEq, Fintype

namespace Touch

def op [Period] : Touch → COp I I
  | .frame i => frameOp i
  | .coord i => scalarOp (fun p => (p.2.1 i : ℂ))
  | .clock f => scalarOp (clockFn f)

def ad [Period] (u : Touch) (T : COp I J) : COp I J :=
  u.op ⊚ T - T ⊚ u.op

def gain : Touch → ℝ
  | .frame _ => 0
  | .coord _ | .clock _ => 1

def steps (l : List Touch) : ℝ := (l.map Touch.gain).sum

variable [Period]

/-- Iterated commutator; the first letter acts on the outside. -/
def test (l : List Touch) (T : COp I J) : COp I J :=
  l.foldr ad T

@[simp] theorem test_nil (T : COp I J) : test [] T = T := rfl

@[simp] theorem test_cons (u : Touch) (l : List Touch) (T : COp I J) :
    test (u :: l) T = u.ad (test l T) := rfl

attribute [irreducible] test

end Touch

/-- Beals estimates tested on a finite alphabet. -/
def Touches [HPeriod] (b : Budget) (A : Hy ℝ) (m : ℝ) (T : Hy (COp I J)) : Prop :=
  ∀ l : List Touch, Shift b A (m - Touch.steps l) .F .F (Touch.test l T)

end

class BealsAPI : Prop where
  -- Finite criterion
  of_touches [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)}
    (h : Touches b A m T) : Smooth b A m T
  touches [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)}
    (h : Smooth b A m T) : Touches b A m T

  -- Exact left symbol
  probe [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)}
    (h : Smooth b A m T)
    {d : Hy (V 4 → ℝ)} (hd : Bump b 1 d) (s : Hy Patch)
    (x ξ : Hy (V 4)) {r : ℝ} (hr : r < 25/64) (hx : Ev (‖x‖ ≤ r)) :
    SymbolAt b A m (s.probe d T) x ξ

  pull_eq [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)}
    (h : Smooth b A m T)
    {d e : Hy (V 4 → ℝ)} (hd : Bump b 1 d) (he : Bump b 1 e) (s : Hy Patch) :
    Ev (s.pull d ⊚ T ⊚ (s.pull e)† = torLeft (s.pullSym d e T))
  pullSym [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)}
    (h : Smooth b A m T)
    {d e : Hy (V 4 → ℝ)} (hd : Bump b 1 d) (he : Bump b 1 e) (s : Hy Patch) :
    TorSymbol b A m (s.pullSym d e T)

  -- Construction
  smooth_implant [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (MSym 4 I J)}
    (ha : TorSymbol b A m a)
    {d e : Hy (V 4 → ℝ)} (hd : Bump b 1 d) (he : Bump b 1 e) (s : Hy Patch) :
    Smooth b A m (s.implant d e (torLeft a))

  smooth_mesh_implant [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {a : [UIdx] → Pane × Bool → MSym 4 I J}
    {d e : [UIdx] → Pane × Bool → V 4 → ℝ}
    (ha : ∀ i : [UIdx] → Pane × Bool, TorSymbol b A m (a i))
    (hd : ∀ i : [UIdx] → Pane × Bool, Bump b 1 (d i))
    (he : ∀ i : [UIdx] → Pane × Bool, Bump b 1 (e i)) :
    Smooth b A m (∑ i, (meshChart i).implant (d i) (e i) (torLeft (a i)))

  /-- Criterion for a short-range operator. -/
  of_local [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)}
    (hT : Ev (MMaps 1 1 T))
    (hnear : Ev (∀ i,
      scalarOp (fun q => ((meshChart i).weight mesh q : ℂ)) ⊚
      T ⊚ scalarOp (fun q => 1 - ((meshChart i).weight meshCap q : ℂ)) = 0))
    (hp : ∀ (s : Hy Patch) (x ξ : Hy (V 4)), Ev (‖x‖ ≤ 1/8) →
      SymbolAt b A m (s.probe meshCap T) x ξ) :
    Smooth b A m T

  -- Localization
  sub_meshNear [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)}
    (h : Smooth b A m T) (n : ℝ) :
    Smooth b A n (T - meshNear T)

  lower_probe [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m n : ℝ} {T : Hy (COp I J)}
    (h : Smooth b A m T)
    (hp : ∀ (s : Hy Patch) (x ξ : Hy (V 4)), Ev (‖x‖ ≤ 1/8) →
      SymbolAt b A n (s.probe meshCap T) x ξ) :
    Smooth b A n T

  -- Planes used in probing
  full_plane [HPeriod] {I : Type} [Fintype I]
    {b : Budget} {A : Hy ℝ} {d : Hy (V 4 → ℝ)}
    (hd : Bump b A d) (s : Hy Patch) (ξ : Hy (V 4)) (v : Hy (I → ℂ)) :
    Full (s.plane d ξ v)
  fn_plane [HPeriod] {I : Type} [Fintype I]
    {b : Budget} {A : Hy ℝ} {d : Hy (V 4 → ℝ)}
    (hd : Bump b A d) (s : Hy Patch) (ξ : Hy (V 4)) (v : Hy (I → ℂ)) :
    Ev (toFn (s.plane d ξ v) = s.pushFn d (fun x => plusExp ξ x • v))

namespace Smooth
export BealsAPI (of_touches touches probe pull_eq pullSym of_local sub_meshNear lower_probe)
end Smooth

namespace TorSymbol
export BealsAPI (smooth_implant)
end TorSymbol

export BealsAPI (smooth_mesh_implant)

namespace Bump
export BealsAPI (full_plane fn_plane)
end Bump

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

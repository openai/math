module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Packing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Tick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KSize
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Tick
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KSize

/-!
# Arithmetic for wall lengths

A local convenience wrapper for the KSolve tactics (`wks`, in scope
`Wall.Light`). Use with Starlight. In addition to the capabilities and
limitations in KSolve:

* `wks [facts]`: knows `p` is positive and very small (and has its square root
  also); also `ep`.
* `wks l [facts]` with `l : Light h` adds the slot machinery for
  `h.d ^ s q` (for literal valid `q`) and also knows `h.s`.
  (Not `h.d` itself. Make sure the syntax of `h` matches.)
* Also e.g. `wks +size l [facts] with [aliases]` for `ksize` functionality
  and/or `ksolve` aliases.
* Also knows e.g. interval membership when definitionally a conjunction
  of comparisons.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open Ultra ZoomCalc
open Zinc

noncomputable section
open scoped KSolve

/-! ## Lengths -/

section
open scoped ZoomCalc.KGrow
variable [Zoom] [Grain]

theorem positive_p : 0 < p := by
  simpa only [map_zero] using K.real_strictMono Grain.pos

theorem small_p : p ≤ 1e-100 := by
  have g : Grain.p ≤ 1e-100 := Grain.tiny.trans (by norm_num)
  kgrow [g]

theorem polar_len : ep = p.sqrt * p := by
  simp only [p, ep, Grain.ep, map_mul, K.sqrt_real]

theorem positive_ep : 0 < ep := by
  simpa only [map_zero] using K.real_strictMono Grain.ep_pos

variable [Request] [Design] [Block]

/-- Relative scales for wall estimates. -/
structure Light (h : Hall K) : Prop where
  dpos : 0 < h.d
  ps : h.d ≤ p
  spin : h.s = h.d ^ s 400 / K.sqrt (h.d ^ s 300)

theorem Light.small {h : Hall K} (l : Light h) : 0 < h.d ∧ h.d ≤ 0.5 :=
  ⟨l.dpos, l.ps.trans (small_p.trans (by norm_num))⟩

theorem Light.width {h : Hall K} (l : Light h) :
    0 < h.s ∧ h.s ≤ 1e-100 := by
  ksolve (dial := l.small) [] with [l.spin]

end

/-! ## Wrapper -/

namespace Light
open KSolve (Tick)
variable [Zoom] [Grain]

/-- Fixed name to use in the plugin. -/
def root := p.sqrt

theorem grain : p = root ^ 2 := (K.sq_sqrt positive_p.le).symm
theorem polar : ep = root * p := polar_len
theorem sqrt : p.sqrt = root := rfl
theorem sqrt_real : K.sqrt (K.real Grain.p) = root := rfl

variable [Starlight]

theorem stamp : Tick p root where
  pos := K.sqrt_pos.mpr positive_p
  large := by
    unfold root
    ksolve [positive_p, small_p]
  small := Starlight.small

theorem tick [Request] [Design] [Block] {h : Hall K} (l : Light h) :
    Tick h.d root where
  pos := stamp.pos
  large := l.ps.trans stamp.large
  small := stamp.small

end Light
end

namespace Light
meta section

open Lean Meta Elab Tactic

def membership (x : Expr) : MetaM (Option Expr) := do
  if x.isAppOf ``Membership.mem then
    let y ← whnf x
    if y != x then return some y
  return none

def wsolver (size : Bool) (l : Option Term) (hs as : Array Term) :
    TacticM Unit := do
  let cfg : KSolve.Config := { reduce? := membership }
  let cfg := if size then {cfg with extra := KSize.extra} else cfg
  let hints := #[← `(Light.grain), ← `(Light.polar), ← `(Light.sqrt), ← `(Light.sqrt_real)]
  match l with
  | none =>
    KSolve.Tick.eval cfg none (← `(Light.stamp)) hs (hints ++ as)
  | some l =>
    KSolve.Tick.eval cfg (some (← `(Light.small $l))) (← `(Light.tick $l))
      hs (hints.push (← `(Light.spin $l)) ++ as)

scoped syntax "wks" (" +" &"size")? " [" term,* "]"
    (" with " "[" term,* "]")? : tactic
scoped syntax "wks" (" +" &"size")? ppSpace term:max " [" term,* "]"
    (" with " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| wks $[+size%$size]? [$hs,*] $[with [$as,*]]?) =>
    wsolver size.isSome none hs.getElems (as.map (·.getElems) |>.getD #[])
  | `(tactic| wks $[+size%$size]? $l [$hs,*] $[with [$as,*]]?) =>
    wsolver size.isSome (some l) hs.getElems (as.map (·.getElems) |>.getD #[])

end
end Light

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

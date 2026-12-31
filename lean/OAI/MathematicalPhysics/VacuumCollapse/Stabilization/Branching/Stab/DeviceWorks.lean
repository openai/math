module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Device
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.MR.Plot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVPairRadius
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Regularity requirements for east meters

We allow an arbitrary finite array of readings, with regular behavior on a
live set in the same moving-plot calculus as for other meters. Only physical
window regularity, no periodicity, is assumed on plots submitted to the
device. Concrete devices typically incorporate a periodization step.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab

open Filter Set SmoothBranching.Bichar
open scoped Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-- Closed footprint of east measurements. -/
def eastWindow : Set (V 4) := {x | 0.123 ≤ radF (sp x)}

namespace EastDevice

structure Works (d : EastDevice) (n : ℕ) : Prop where
  /-- Built-in exact localization. We require this even off the live set, for
  convenience; the device can have a canonical restriction as its first step. -/
  locality {g g' : Met} {k k'} (hg : EqOn g g' eastWindow) (hk : EqOn k k' ↑d.keys) :
    (d.Live g k ↔ d.Live g' k') ∧
    EqOn (d.val g k) (d.val g' k') ↑d.rows ∧ d.update g k = d.update g' k'
  plot {ι : Type} {l : Filter ι} {X : Type}
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      {x : X} {g : X → Met} {gi : ι → X → Met}
      {k : X → Hb.Knob → ℝ} {ki : ι → X → Hb.Knob → ℝ}
      {m : ℕ} (hm : m ≤ 6) (h : d.Live (g x) (k x))
      (hg : ∀ y ∈ eastWindow, PlotAt n l gi g (x, y))
      (hk : ∀ a ∈ d.keys, TendsCAt m l (fun i y => ki i y a) (fun y => k y a) x) :
    (∀ᶠ p in l ×ˢ 𝓝 x, d.Live (gi p.1 p.2) (ki p.1 p.2)) ∧
    ∀ a ∈ d.rows, TendsCAt m l
      (fun i y => d.val (gi i y) (ki i y) a) (fun y => d.val (g y) (k y) a) x

namespace Works
open SmoothBranching.Extensions

open SmoothBranching.Stab.MR

variable {n : ℕ} {d : EastDevice} (hw : d.Works n)
  {g : Met} {k : Hb.Knob → ℝ}
  {ι : Type} {l : Filter ι} {P : ℝ}

include hw

theorem dval_congr {g' : Met} {k'} (hg : EqOn g g' eastWindow) (hk : EqOn k k' ↑d.keys)
    {h h' : Met} {dk dk'} (hh : EqOn h h' eastWindow) (hd : EqOn dk dk' ↑d.keys) :
    EqOn (d.dval g k h dk) (d.dval g' k' h' dk') ↑d.rows := by
  intro i hi
  unfold dval
  congr 1
  funext t
  refine (hw.locality ?_ ?_).2.1 hi
  · exact fun _ hx => congrArg₂ (· + t • ·) (hg hx) (hh hx)
  · exact fun _ hx => congrArg₂ (· + t • ·) (hk hx) (hd hx)

theorem stable (hn : 2 ≤ n) (hl : d.Live g k)
    (hg : Form n eastWindow P g) (hs : ∀ x ∈ eastWindow, Sliced (g x)) {i} (hi : i ∈ d.rows) :
    Stable n eastWindow P ↑d.keys (fun g k => d.val g k i) g k l
      (fun _ g k => d.val g k i) where
  two := hn
  base := hg
  sliced := hs
  plot bg bz hm _ _ hz := by
    subst g
    subst k
    exact (hw.plot (m := 1) (by decide) hl hm hz).2 i hi

theorem persists (hn : 2 ≤ n) (hl : d.Live g k)
    {gi : ι → Met} {ki}
    (hg : Moving n eastWindow P l gi g) (hs : ∀ x ∈ eastWindow, Sliced (g x))
    (hk : AtKeys ↑d.keys l ki k) :
    ∀ᶠ i in l, d.Live (gi i) (ki i) := by
  refine (tendsto_id.prodMk tendsto_const_nhds).eventually
    (hw.plot (x := (0 : ℝ)) (g := fun _ => g) (gi := fun i _ => gi i)
      (k := fun _ => k) (ki := fun i _ => ki i) (m := 0)
      (Nat.zero_le _) hl ?_ (fun a ha => tendsCAt_const (hk a ha))).1
  intro x hx
  have q : Tendsto Prod.snd (𝓝 ((0 : ℝ), x)) (𝓝 x) := continuousAt_snd
  refine plotAt_of_symm (contDiffAt_snd.tendsCAt.andThen (hg.tends x hx))
    (by exact_mod_cast hn) (hs x hx)
    (q.eventually (hg.base.symm x hx)) ?_
  exact ((tendsto_id (x := l)).prodMap q).eventually (hg.symm x hx)

end Works
end EastDevice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

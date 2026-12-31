module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Kernel operators with auxiliary variables

The transition operators are lifts over the whole frequency lattice,
including jointly with spacetime data and any auxiliary parameters.
Here a predicate for the property we need and the immediate consequences
for acting on fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Axis ZoomCalc

variable [Zoom] {i : Type} [Finite i]

def process (u : Kernel i) {X : Type} (f : Clock i → X × K4 → KM) :
    Clock i → X × K4 → KM :=
  fun k z => u k (fun x => f k (z.1, x)) z.2

def play (u : Kernel i) {X : Type} (y : Clock i × X × K4 → KM) :
    Clock i × X × K4 → KM :=
  Clock.paint (process u (Clock.mode y))

/-- A liftable unit-length path operator on lattice modes. -/
structure Path (i : Type) [Finite i] where
  move : Clock i → K4 → K → K4
  b : Clock i → K4 → K → KM → KM
  lin (k) : CartInt k → ∀ x t, IsLinearMap KC (b k x t)
  lifts : Clock.LiftsSeq (fun k => Function.uncurry (move k))
  field : Clock.LiftsSeq (fun k (z : K4 × K × KM) => b k z.1 z.2.1 z.2.2)

def Path.op (p : Path i) : Kernel i := Kernel.path p.move p.b

/-- A kernel agreeing (on used data) with a finite sum of paths. -/
def Pathed (u : Kernel i) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → Path i),
    ∀ ⦃k⦄, CartInt k → ∀ ⦃f⦄, Lifts f → u k f = ∑ j, (p j).op k f

structure Nylon (u : Kernel i) : Prop extends u.Good where
  joint : ∀ {X R : Type} [Reps X R] {f : Clock i → X × K4 → KM},
    Clock.LiftsSeq f → Clock.LiftsSeq (process u f)

namespace Nylon

variable {u : Kernel i} {X R : Type} [Reps X R] {s : Set (Clock i)}
variable {y : Clock i × X × K4 → KM}

private theorem supported (h : Nylon u) (hy : Clock.Band s y) :
    Clock.Supported s (process u (Clock.mode y)) := by
  intro k hk ho
  funext z
  rw [process, hy.spectrum k hk ho, show (fun x => (0 : X × K4 → KM) (z.1, x)) = 0 from rfl,
    (h.linear _ hk).map_zero]
  rfl

variable [ClockTheory]

theorem band (h : Nylon u) (hy : Clock.Band s y) (hs : Clock.Bounded s) :
    Clock.Band s (play u y) :=
  ClockTheory.band_paint (h.joint (ClockTheory.lifts_mode_seq hy.lifts)) hs (h.supported hy)

theorem mode (h : Nylon u) (hy : Clock.Band s y) (hs : Clock.Bounded s)
    {k} (hk : CartInt k) :
    Clock.mode (play u y) k = process u (Clock.mode y) k :=
  ClockTheory.mode_paint (h.joint (ClockTheory.lifts_mode_seq hy.lifts)) hs (h.supported hy) hk

end Nylon

/-- Agrees with the ordinary kernel action for fixed parameter. -/
theorem play_eq (u : Kernel i) {X : Type} (y : Clock i × X × K4 → KM) (θ a x) :
    play u y (θ, a, x) = u.play (fun z => y (z.1, a, z.2)) (θ, x) :=
  rfl

/-! ### From paths to joint liftability -/

variable [IntegrationTheory] [GenericTheory]
variable {X R : Type} [Reps X R] {s : Set X} {k : X → Clock i}
variable {x : X → K4} {f : X → MF}

theorem Path.lifts_op (p : Path i) (hk : LiftsOn k s)
    (hl : Set.MapsTo k s (Clock.lattice i)) (hx : LiftsOn x s)
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ)) :
    LiftsOn (fun z => p.op (k z) (f z) (x z)) s := by
  let u := s ×ˢ (boxZ (0 : K) 1).set
  have fst := (LiftsOn.id (U := u)).fst
  have K' := hk.comp fst (fun _ h => h.1)
  have X' := hx.comp fst (fun _ h => h.1)
  have t := (LiftsOn.id (U := u)).snd
  have g := p.lifts.comp (K'.pair (X'.pair t)) (fun _ h => hl h.1)
  have y := hf.comp (fst.pair g) (fun _ h => ⟨h.1, Set.mem_univ _⟩)
  have r := p.field.comp (K'.pair (X'.pair (t.pair y))) (fun _ h => hl h.1)
  unfold op Kernel.path
  exact LiftsOn.integralZ_finite r

theorem Pathed.lifts_op {u : Kernel i} (hu : Pathed u) (hk : LiftsOn k s)
    (hl : Set.MapsTo k s (Clock.lattice i)) (hx : LiftsOn x s)
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ)) :
    LiftsOn (fun z => u (k z) (f z) (x z)) s := by
  obtain ⟨ι, _, p, hp⟩ := hu
  refine (LiftsOn.sum (s := Finset.univ) fun j _ => (p j).lifts_op hk hl hx hf).congr ?_
  intro z hz
  have h : Lifts (f z) :=
    hf.comp ((LiftsOn.const z).pair .id) (fun _ hw => ⟨hz, hw⟩)
  simp only [hp (hl hz) h, Finset.sum_apply]

theorem Pathed.nylon {u : Kernel i} (hu : Pathed u)
    (h : ∀ k, CartInt k → IsLinearMap KC (u k)) : Nylon u where
  linear := h
  lifts := by
    intro y hy
    exact hu.lifts_op LiftsOn.id.fst (fun _ p => p) LiftsOn.id.snd
      (hy.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ p => p.1))
  joint := by
    intro X R _ y hy
    let f := fun z : Clock i × X × K4 => fun a => y z.1 (z.2.1, a)
    exact hu.lifts_op (f := f) LiftsOn.id.fst (fun _ p => p) LiftsOn.id.snd.snd
      (hy.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair LiftsOn.id.snd)) (fun _ p => p.1))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

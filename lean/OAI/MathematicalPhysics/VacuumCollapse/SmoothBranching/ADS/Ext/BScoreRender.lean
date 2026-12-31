module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.BRawReel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OReadBasic

/-!
# A real implementation of a score

This is for proving actual realization of multi-step WKB constructions.
We can replay a whole score over a given set of representative inputs,
with representative outputs usable at possibly many zooms. As in the
underlying vacuum and optical rendering theorems, the inputs need not be
smooth representatives. The data should include a choice of two cost
scales.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

variable {t : Tune} {σ β ρ : Type}

structure ScoreR.Pipe (i : Type) where
  ops : Raw.OpsR (ClockR i)
  device : Avg.DeviceR i

structure ScoreR (t : Tune) where
  Λ : ℂ
  pipe : (a : t.Note) → ClocksR t.key → ScoreR.Pipe (t.key a)

namespace ScoreR

structure Ink (t : Tune) (σ : Type) where
  bed : Series σ MFR
  seed : Logic.ThreadsR σ t.key

def form (m : KMR) (p : K4R) : ℂ :=
  ∑ i, ∑ j, m i j * (p i : ℂ) * (p j : ℂ)

def principal [Finite σ] (m : Logic.MeterR σ t.key) : Series σ (GOR t.key) :=
  ⟨fun n p => form (Logic.upperR m n (p.1, p.2.1)) p.2.2⟩

variable [Finite σ] (s : ScoreR t) (c : RenderCost) (k : Ink t σ)

def loom : Logic.LoomR t.key where
  Λ := s.Λ
  ops a := Raw.OpsR.act a (fun θ => (s.pipe a θ).ops)

def rig : Avg.RigR t.key where
  dev a θ := (s.pipe a θ).device

def Ink.meter : Logic.MeterR σ t.key := ⟨fun n => inert (k.bed n)⟩

/-
Lock the implementations, to avoid defeq expansion costs through the
deep algorithms.
-/

opaque waveImpl : { f // f = fun (s : ScoreR t) (c : RenderCost) (k : Ink t σ) =>
    s.loom.solve c k.meter k.seed } := ⟨_, rfl⟩

opaque fabricImpl : { f // f = fun (s : ScoreR t) (c : RenderCost) (k : Ink t σ) =>
    s.loom.fabric c k.meter k.seed } := ⟨_, rfl⟩

opaque corrImpl : { f // f = fun (s : ScoreR t) (c : RenderCost) (k : Ink t σ) =>
    s.loom.corr c k.meter k.seed } := ⟨_, rfl⟩

opaque densImpl : { f // f = fun (s : ScoreR t) (c : RenderCost) (k : Ink t σ) =>
    Logic.densR c.scale s.loom.Λ (s.loom.fabric c k.meter k.seed) } := ⟨_, rfl⟩

opaque hamImpl : { f // f = fun (s : ScoreR t) (c : RenderCost) (k : Ink t σ) =>
    s.rig.cut c (principal (s.loom.fabric c k.meter k.seed)) } := ⟨_, rfl⟩

def wave : Logic.ThreadsR σ t.key := waveImpl.val s c k
def fabric : Logic.MeterR σ t.key := fabricImpl.val s c k
def corr : Logic.MeterR σ t.key := corrImpl.val s c k
def dens : Logic.MeterR σ t.key := densImpl.val s c k
def ham : Set t.Note → Series σ (GOR t.key) := hamImpl.val s c k

def h (u : Set t.Note) : Logic.MeterR σ t.key :=
  ⟨fun n => Clocks.beforeR u (s.fabric c k n)⟩

def e (u : Set t.Note) : Logic.MeterR σ t.key :=
  ⟨fun n => Clocks.beforeR u (s.dens c k n)⟩

end ScoreR

namespace Score
variable [Zoom]

structure Pilot.Runs {i : Type} [Finite i] (p : Pilot i) (Ω : Avg.Port)
    (r : Hy (ScoreR.Pipe i)) : Prop where
  ops : p.ops.Runs p.zone r.ops
  device : p.device.Runs (p.guard Ω) Ω r.device

structure Hall.Plays (H : Hall σ β ρ) (L : Lines t σ β ρ) (b : Cases β ρ)
    (r : Hy (ScoreR t)) : Prop where
  lambda : Reads (H.Λ b) r.Λ
  pilot (a) ⦃θ : Clocks t.key⦄ ⦃Θ : Hy (ClocksR t.key)⦄ :
    Reads θ Θ → ((L a).pilot b θ).Runs (H.Ω b) (r.pipe a Θ)

structure Ink.Renders (k : Ink t σ) (D : Set (MI σ)) (l : Hy (ScoreR.Ink t σ)) : Prop where
  bed : k.bed.Renders D l.bed
  seed (a) : (k.seed a).Renders D (l.seed a)

structure Renders [Finite σ] (s : Score t) (k : Ink t σ) (D : Set (MI σ))
    (Ω : Avg.Port) (r : Hy (ScoreR t)) (c : Hy RenderCost)
    (l : Hy (ScoreR.Ink t σ)) : Prop where
  h (u) : (s.h k u).Renders D (r.h c l u)
  e (u) : (s.e k u).Renders D (r.e c l u)
  ham ⦃u⦄ : IsLowerSet u → (s.ham k u).RendersOn D (r.ham c l u) (Avg.over Ω)
  dens : (s.dens k).Renders D (r.dens c l)
  corr : (s.corr k).Renders D (r.corr c l)
  wave (a) : (s.wave k a).Renders D (r.wave c l a)
  fabric : (s.fabric k).Renders D (r.fabric c l)

class RenderTheory : Prop where
  renders [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ]
    {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ} {k : Inputs t σ β ρ}
    {b : Cases β ρ} {D : Set (MI σ)}
    {r : Hy (ScoreR t)} {c : Hy RenderCost} {l : Hy (ScoreR.Ink t σ)} :
    H.Played L G k →
    H.Plays L b r →
    MI.Down D → D ⊆ H.D →
    RenderCost.Clean c (max H.w H.ow) H.gain →
    (k b).Renders D l →
    (∀ n ∈ D, n ≠ 0 → Price (-(10^8 * H.w)) ((k b).bed n)) →
    (∀ n ∈ D, n ≠ 0 → ∀ a, Price (-(10^8 * H.w)) ((k b).seed a n)) →
    (H.score L b).Renders (k b) D (H.Ω b) r c l

namespace Hall.Played
export RenderTheory (renders)
end Hall.Played

end Score

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

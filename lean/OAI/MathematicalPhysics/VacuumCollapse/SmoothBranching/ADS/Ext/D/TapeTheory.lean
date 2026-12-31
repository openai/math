module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Tapes by generators; changing spectators; differentiation

Tools for making tapes (ADS dann station computations; see `D.Tape`).

* `Track.sound_close`: build a tape by generators, giving rules on
  the generators for moves, translations and products.
* `Track.Sound.pull`: another way to build a tape, by changing the
  parameters and spectators of an existing tape. Tests in the
  resulting tape are hull-automatic from tests on pullbacks.
* `Track.Sound.dx`: intersecting with grammars offering uniform
  width allows differentiation without leaving the tape.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Hull

/-- Differentiation by translations (fixed spectators). -/
class TapeTheory : Prop where
  dx_of_shift : ∀ [Zoom] {β ρ : Type} [Finite ρ] {P : Strip β ρ → Prop}
    {f} {q w : ℝ}, Stable P → P f →
    (∀ h, Price q h → P (Strip.shift h f)) →
    (∀ b, UniformZ w (f b)) →
    ∀ i, P (Strip.dx i f)

variable [Zoom] {B β γ ρ η σ : Type}
variable {run : Track B} {π : β × (ρ → K) → B}
variable {D : Set (MI σ)} {G : Tape σ β ρ}

theorem Track.Sound.dx [Finite ρ] [TapeTheory] (h : run.Sound π D G)
    {d f} (hd : d ∈ D) (hf : G d f) {w} (hu : ∀ b, UniformZ w (f b))
    (i : Fin 4) : G d (Strip.dx i f) := by
  obtain ⟨_, ht⟩ := h.translate
  exact TapeTheory.dx_of_shift (h.stable hd) hf (ht hd hf) hu i

/-! ## By generators -/

/-- Close each degree separately, by forming its hull. -/
def Tape.close (G : Tape σ β ρ) : Tape σ β ρ :=
  fun d => Hull (G d)

variable [HullTheory] [Finite ρ] [Finite η]

theorem Strip.normal_shift (h : K4) :
    IsNormal (shift (β := β) (ρ := ρ) h) := by
  refine normal_pull id (u := fun _ (z : Perch ρ) => (z.1, z.2 + h)) fun _ => ?_
  exact .pair (.fst .id) (.add (.snd .id) (.const h))

/-- Build a tape by generators. For example the generators can be
old tape members plus new wake terms. The checks reduce to
rules on generators (non-liftable generators are ignored). -/
theorem Track.sound_close (clear : run.Clear π) (down : MI.Down D)
    (one : G.close 0 1)
    (mul : ∀ {d e f g}, d + e ∈ D → G d f → Good f → G e g → Good g →
      G.close (d + e) (f * g))
    (signal : ∀ {f}, f ∈ run.cue → G.close 0 (Track.signal π f))
    (echo : ∀ {E d f}, E ∈ run.move → d ∈ D → G d f → Good f →
      G.close d (Track.echo π E f))
    (translate : ∃ w, ∀ {d f}, d ∈ D → G d f → Good f → ∀ h, Price w h →
      G.close d (Strip.shift h f)) :
    run.Sound π D G.close where
  down := down
  stable _ := Hull.stable
  one := one
  mul hd hf hg :=
    Hull.mul hf hg fun _ _ p q f g => mul hd p f q g
  signal := signal
  echo he hd hf :=
    Hull.map hf (clear.2 _ he) fun _ => echo he hd
  translate := by
    obtain ⟨w, h⟩ := translate
    exact ⟨w, fun hd hf z hz =>
      Hull.map hf (Strip.normal_shift z) fun _ p g => h hd p g z hz⟩

/-! ## Changing cases -/

variable (i : γ → β) (u : γ → (η → K) → ρ → K)

/-- Change parameters by `i` and spectators by `u`, on individual fields. -/
def Strip.pull (f : Strip β ρ) : Strip γ η :=
  fun c z => f (i c) (u c z.1, z.2)

/-- Close after changing parameters and spectators.
(The tape argument goes first for dot notation.) -/
def Tape.pull (G : Tape σ β ρ) (i : γ → β) (u : γ → (η → K) → ρ → K) :
    Tape σ γ η :=
  Tape.close (fun d f => ∃ g, G d g ∧ f = Strip.pull i u g)

variable {u}

theorem Strip.normal_pull (hu : ∀ c, Lifts (u c)) :
    IsNormal (pull i u) := by
  refine Hull.normal_pull i (u := fun c (z : Perch η) => (u c z.1, z.2)) fun c => ?_
  exact .pair (.post (.fst .id) (hu c)) (.snd .id)

theorem Track.Sound.mem_pull (h : run.Sound π D G)
    (hu : ∀ c, Lifts (u c)) {d f} (hd : d ∈ D) (hf : G d f) :
    G.pull i u d (Strip.pull i u f) :=
  Hull.mem ⟨f, hf, rfl⟩ ((Strip.normal_pull i hu).good ((h.stable hd).good hf))

/-- Change cases in a tape. One can specialize parameters and spectators,
add dummy ones, or even replace the spectator variables nonlinearly.
We ask for a lift separately at each new parameter, and for good behavior
of the constructor roster over the new cases. -/
theorem Track.Sound.pull (h : run.Sound π D G)
    (hu : ∀ c, Lifts (u c))
    (clear : run.Clear (fun p => π (i p.1, u p.1 p.2))) :
    run.Sound (fun p => π (i p.1, u p.1 p.2)) D (G.pull i u) := by
  refine Track.sound_close clear h.down ?_ ?_ ?_ ?_ ?_
  · exact h.mem_pull i hu h.down.zero h.one
  · rintro _ _ _ _ hd ⟨_, hf, rfl⟩ - ⟨_, hg, rfl⟩ -
    exact h.mem_pull i hu hd (h.mul hd hf hg)
  · intro _ hf
    exact h.mem_pull i hu h.down.zero (h.signal hf)
  · rintro _ _ _ he hd ⟨_, hf, rfl⟩ -
    exact h.mem_pull i hu hd (h.echo he hd hf)
  · obtain ⟨w, ht⟩ := h.translate
    refine ⟨w, ?_⟩
    rintro _ _ hd ⟨_, hf, rfl⟩ - z hz
    exact h.mem_pull i hu hd (ht hd hf z hz)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

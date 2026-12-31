module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.Config
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank.LoadAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
import OAI.MathematicalPhysics.VacuumCollapse.IVEastRebase
import all OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.Germ
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cuff
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Retiring the allocator

The temporary expanding setup at the end of stabilization still
contains allocator channels. The auxiliary stability certificate
survives deleting those channels: at a base with zero allocator output,
the auxiliary equations do not see these channels. By contrast, removing
the channels can change full metric stability.
This lets us promote the temporary setup (instead of the spectral marker
setup) to the final examples, preserving all local settings.

There are two changes of setup:

1. At the actual solution, drop the allocator channels. By zero output,
   this leaves the environment entirely unchanged, and so by inspection
   it also leaves the auxiliary equations unchanged.
2. Replace the outside extension with the canonical one, rebasing to set
   the constraint globally to zero. By the germ calculations, everything
   in the chamber is unchanged.
-/

set_option autoImplicit false
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.East
open scoped ENat Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

@[expose] public def SmoothBranching.Ha.Setup.mute (a : Setup) : Setup :=
  { a with na := 0, recvA := 0, sendA := 0 }

namespace Stabilization.Transfer.MuteAPI

section Mute

public theorem locus (a : Setup) : a.mute.locus ⊆ a.locus := by
  apply union_subset_union
  all_goals
    apply iUnion_mono
    intro i
    simp [Setup.mute, footprint_zero]

variable {a : Setup} {ξ : Slots ℝ} {v : U} {P : ℝ}

theorem right (h : a.RightE ⊤ P) : a.mute.RightE ⊤ P where
  smooth := { h.smooth with
    recvA := fun _ => Profile.zero
    sendA := fun _ => Profile.zero }
  periodic := { h.periodic with
    recvA := fun _ _ => rfl
    sendA := fun _ _ => rfl }
  timed := by
    obtain ⟨pad, hp, ht⟩ := h.timed
    exact ⟨pad, hp, { ht with
      recvA := fun _ => Early.zero
      sendA := fun _ => Late.zero
      zeroA := fun _ _ => ⟨rfl, rfl⟩ }⟩
  supp := (locus a).trans h.supp

local notation "e" => a.expand ξ
local notation "m" => a.mute.expand 0

theorem env (out : (e).output v = 0) : (m).env v = (e).env v := by
  have send (s : Scene) :
      push s.setup.span s.setup.na s.AWire (s.signals v).a =
        push s.setup.span s.setup.na s.AWire (s.output v) := rfl
  unfold Scene.env Doctrine.env Scene.act
  rw [send, send (e), out]
  have he : push (e).setup.span (e).setup.na (e).AWire 0 = 0 := by
    funext t x; simp [push]
  have hm : push (m).setup.span (m).setup.na (m).AWire ((m).output v) = 0 := by
    funext t x; simp [push, Setup.expand, Setup.mute]
  rw [he, hm]
  rfl

theorem C (out : (e).output v = 0) : (m).C v = (e).C v := by
  unfold Scene.C Doctrine.Cfull
  rw [show orthodox.env (m) v = _ from env out]

theorem aux (out : (e).output v = 0) (b : Aux) : (m).aux b v = (e).aux b v := by
  unfold Scene.aux Scene.auxLC Scene.auxDelay Scene.auxState
  rw [env out]
  rfl

theorem armor {θ} (out : (e).output v = 0) (h : ArmorE θ a ξ 0.196 v P) :
    (m).Damped P v core ∧ (m).Armored v core shop := by
  constructor
  · unfold Scene.Damped
    rw [env out, C out]
    exact h.guard.damped
  · intro b w hw hf
    rw [aux out]
    exact h.stable b w hw hf

end Mute

local notation "W" => sp ⁻¹' core

public theorem ok [ClipAPI] [Bank.LoadAPI] {d : ℕ} {c : Config d} {θ P} {v : Ground (Ten ℝ)}
    (h : c.Live θ P (met v))
    {a : Setup} {ξ : Slots ℝ} (ha : a.RightE ⊤ P)
    (actual : HallE a ξ 0.196 v 601000 P)
    (out : (a.expand ξ).output v = 0)
    (gauge : ∀ t x, x ∈ core → (a.expand ξ).C v t x = 0)
    (arm : ArmorE θ a ξ 0.196 v P) :
    a.mute.RightE ⊤ P ∧
    Stable θ c.γ P 600000 (a.mute.rebase (c.u P (met v))) (c.u P (met v)) ∧
    ∀ t x, x ∈ core →
      (a.mute.rebase (c.u P (met v))).localS t x = a.localS t x := by
  have b := h.frame
  let u := c.u P (met v)
  have hs := right ha
  have hu : Profile 600001 u :=
    c.u_profile h.sound.valid (lt_of_lt_of_le zero_lt_one b.one) (fun _ _ =>
      Reduced.decode_cd (actual.profile.cd.contDiffAt.of_le (by decide)))
  have hr : (a.mute.rebase u).RightE 600000 P :=
    (hs.of_le le_top).rebase b.ready hu b.hall.periodic
  have gauge' : ∀ t, ∀ x ∈ core, (a.mute.expand 0).C v t x = 0 := by
    rw [C out]; exact gauge
  have hl : a.mute.locus ⊆ W := fun _ hz =>
    mem_core.mpr (le_trans (by norm_num) (hs.supp hz).1.le)
  have hk : W ⊆ closure (interior W) := fun _ hz => closure_sp_ke (by norm_num) hz
  have g := Germ.of_recenter 1 hk hl (hs.smooth.localS.of_le le_top)
    (hr.smooth.localS.of_le (by decide)) gauge'
    (jets_core hk (actual.profile.of_le (by decide)) (hu.of_le (by decide))
      (fun t x hx => (h.clear.decoded actual.periodic actual.studio.good t x hx).symm))
  obtain ⟨damped, armored⟩ := armor out arm
  refine ⟨hs, { b with
    no_alloc := rfl
    hall := { b.hall with studio := { b.hall.studio with
      setup := hr
      valid := Setup.valid_zero } }
    damped := g.damped 1 (fun _ hx => hx) damped
    armored := g.armored 1 (fun _ hx => hx) armored }, ?_⟩
  intro t x hx
  exact congrArg Prod.fst (g.settings (show tx t x ∈ _ by simpa)).symm

end Stabilization.Transfer.MuteAPI

end

end OAI.MathematicalPhysics.VacuumCollapse

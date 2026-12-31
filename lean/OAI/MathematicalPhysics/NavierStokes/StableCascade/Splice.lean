module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Game
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SmTrace
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
public import OAI.Analysis.AsymptoticField.ValuationHistory.Retime

/-!
# Playback of the deleted reading

The microphone reading recomputed without direct emission through
the aperture, in unchanged surroundings. See Paper IV §CA.3.
The two films needn't correspond to actual neighboring slots here:
we compute through from left departure to right capture.

For the comparison with an itinerary without direct contact across
the aperture, it's helpful to use the very same exterior payload type:
just delete the local water during that interval. This gives a single
projection on the leg payload, with good price including for
perturbations and through replays.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open Set Analysis.AsymptoticField
open scoped FastCol

namespace Breeze

variable {m : ℕ}

/-- Turn off for an interval. -/
def mute (a b : ℝ) (f : Breeze m) : Breeze m :=
  mk (fun t => if t ∈ Ico a b then 0 else f t) fun k => by
    have hc : IsCad (fun _ : ℝ => (0 : Sm k)) := IsCad.const 0
    convert (f.isCad_all k).splice (hc.splice (f.isCad_all k) b) a using 1
    funext t
    by_cases h : t < a
    · simp [mem_Ico, h.not_ge, h]
    · by_cases ht : t < b <;> simp [mem_Ico, not_lt.mp h, h, ht]

@[simp] theorem mute_apply (a b : ℝ) (f : Breeze m) (t) :
    mute a b f t = if t ∈ Ico a b then 0 else f t := rfl

theorem mute_add (a b : ℝ) (f g : Breeze m) :
    mute a b (f + g) = mute a b f + mute a b g := by
  ext t : 1
  by_cases h : t ∈ Ico a b <;> simp [h]

theorem mute_smul (a b c : ℝ) (f : Breeze m) :
    mute a b (c • f) = c • mute a b f := by
  ext t : 1
  by_cases h : t ∈ Ico a b <;> simp [h]

theorem norm_mute (a b : ℝ) (f : Breeze m) : ‖mute a b f‖ ≤ ‖f‖ := by
  apply (norm_le_iff (mute a b f)).mpr
  intro t
  rw [mute_apply]
  split
  · simp
  · exact norm_apply_le f t

end Breeze

namespace CascadeTransport

open TwoRegionControl ResponseSwitch

variable [Scale] [Params]

def openAt : Hyper ℝ := (Hyper.exists_projectsTo tApproach).choose
def shutAt : Hyper ℝ := (Hyper.exists_projectsTo tPack).choose

theorem openAt_rep : openAt.ProjectsTo tApproach :=
  (Hyper.exists_projectsTo tApproach).choose_spec
theorem shutAt_rep : shutAt.ProjectsTo tPack :=
  (Hyper.exists_projectsTo tPack).choose_spec

variable [Width]

def Raw.deleteNear (p : Phase) (i) : (Near p).raw i → (Near p).raw i :=
  fun f j => (f j).mute (openAt.seq i) (shutAt.seq i)

def deleteNear (p) : (Near p).X →L[𝓡] (Near p).X := cLin _ _ (Raw.deleteNear p)

theorem deleteNear_tracks (p) : LinDesc (deleteNear p) (Raw.deleteNear p) := by
  unfold deleteNear
  apply LinDesc.contract
  · intro _ x y; funext j; exact Breeze.mute_add _ _ (x j) (y j)
  · intro _ c x; funext j; exact Breeze.mute_smul _ _ c (x j)
  · intro _ x
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    exact fun j => (Breeze.norm_mute _ _ (x j)).trans (norm_le_pi_norm x j)

theorem deleteNear_trace (p) (f : (Near p).X) (j) (t : Hyper ℝ) :
    Breeze.trace (cget (deleteNear p f) j) t =
      if t ∈ Ico openAt shutAt then 0 else Breeze.trace (cget f j) t := by
  obtain ⟨F, hF⟩ := exists_represents f
  have ht : Represents t.seq t := t.mk_seq
  have h1 := Breeze.trace_represents (hF.cget (represents_reprSeq j)) ht
  have h2 := Breeze.trace_represents (((deleteNear_tracks p).rep hF).cget (represents_reprSeq j)) ht
  apply h2.eq
  simp only [Raw.deleteNear, Breeze.mute_apply, mem_Ico]
  split
  · rename_i h
    have : Ev i, openAt.seq i ≤ t.seq i ∧ t.seq i < shutAt.seq i := by
      transfer i [h]; exact h
    exact Represents.zero.congr (this.mono fun _ h => (ite_eq_left h).symm)
  · rename_i h
    have : Ev i, ¬(openAt.seq i ≤ t.seq i ∧ t.seq i < shutAt.seq i) := by
      transfer i [h]; exact h
    exact h1.congr (this.mono fun _ h => (ite_eq_right h).symm)

/-- Delete near water through the aperture, keeping the rest of the exterior. -/
def delete (l : Leg) : (Air l).X →L[𝓡] (Air l).X :=
  (ContinuousLinearMap.id _ _).prodMap
    ((deleteNear (route l)).prodMap (ContinuousLinearMap.id _ _))

theorem delete_apply (l) (x) :
    delete l x = (x.1, deleteNear (route l) x.2.1, x.2.2) := rfl

theorem delete_trace (l) (x) (j) (t : Hyper ℝ) :
    Breeze.trace (cget (delete l x).2.1 j) t =
      if t ∈ Ico openAt shutAt then 0 else Breeze.trace (cget x.2.1 j) t :=
  deleteNear_trace ..

theorem delete_le (l) (x) : ‖delete l x‖ ≤ ‖x‖ :=
  max_le_max le_rfl (max_le_max ((deleteNear_tracks (route l)).bound x.2.1) le_rfl)

end CascadeTransport
end StableCascade

namespace StableCascade.Deletion
open Analysis.AsymptoticField CascadeTransport RegularStages CapsuleExposure

variable [Scale] [Params] [Width]

/-- Through to the cut (before tuners). -/
def balance (dr y : Dot Mic.X) : Dot Mic.X :=
  (ControllerOperation.hear Width.panel dr.val y.val,
   ControllerOperation.hear Width.panel dr.val y.vel +
     ControllerOperation.hear Width.panel dr.vel y.val)

/-- Silence local water during aperture. -/
def silence (l : Leg) (x : Dot (Air l).X) : Dot (Air l).X :=
  (CascadeTransport.delete l x.val, CascadeTransport.delete l x.vel)

lemma silence_self {l} {y : Dot (Air l).X} (hy : y.r.l = 0) : silence l y = y := by
  rcases y with ⟨⟨_, _, _⟩, _, _, _⟩
  rcases Prod.mk.inj hy with ⟨rfl, rfl⟩
  simp [silence, delete_apply]

variable [Express] [Fleet] [Gates]

/-- Playback under prescribed sail and issue air. -/
def playback (a : Dot (Air .sail).X) (b : Dot (Air .issue).X)
    (d : Dot (Batch .send .mic).X) [Activation.Screens]
    (g : Film) : Dot Mic.X :=
  let x := (CascadeTransport.ride .sail .mic).run ⦗a, d⦘
  let y := (CascadeTransport.ride .issue .mic).run ⦗b, x⦘
  let z := (CascadeTransport.ride .arrive .mic).run ⦗g.air0, y⦘
  (Gates.read .late .mic).run ⦗g.fog, g.enter, g.flash, z⦘

def splice [Activation.Screens] (f g : Film) : Dot Mic.X :=
  playback (silence _ f.air1) (silence _ f.air2) f.mintMic g

end StableCascade.Deletion

end

end OAI.MathematicalPhysics.NavierStokes

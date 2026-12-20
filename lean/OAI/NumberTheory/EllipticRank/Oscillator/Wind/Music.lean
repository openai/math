module
public import OAI.NumberTheory.EllipticRank.Oscillator.Wind.Change
public import OAI.NumberTheory.RankCircuits.Ramp.Scalar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

namespace Drift

open Arena.Pt

variable {A : Arena topS} {V : A.Obj}

/-- Final smoothed curve. -/
def riff (f : ℝˢ → V.Pt) := wind f endTime

variable {f : ℝˢ → V.Pt}

/-- Calibration chord priced at leading order
with tail control (Bill). -/
def Measured (f : ℝˢ → V.Pt) :=
  let x := riff f 0
  let y := riff f reach
  (x.d y).val ^ 2 - reach ^ 2 / 2 ≺ reach ^ 2 ∧ Bill x y reach

namespace Spinning
variable [Oven V]

theorem tick_note {i} (h : i ≤ count) : tick i ∈ Notes :=
  ⟨.ticks _,by trop [tick_nonneg i,tick_bound h]⟩

def trial (s : Spinning f) (w : WideEnough f) : Sample V where
  curve z := riff f (notate z)
  legal_curve := by have lf : Legal f := s.legal; unfold riff; legal
  big := by trop
  start := by
    rw [Locked.zero.notate,Locked.one.notate]
    exact s.fast w
  local_bound i p := by
    rw [(Locked.ticks _).notate,(Locked.ticks _).notate,(Locked.ticks _).notate]
    rw [tick_succ (i+1),tick_succ]
    exact s.defect_limit w ⟨_,tick_note (by standardize with p; omega)⟩

variable (s : Spinning f) (w : WideEnough f) (m : Measured f)

theorem trial_val (x) : (s.trial w).curve x = riff f (notate x) := rfl
include m

theorem calibrate : (s.trial w).Calibrating where
  stationary {i} p := by
    simp only [Sample.jump,trial_val,Locked.zero.notate,Locked.one.notate,(Locked.ticks _).notate]
    have x : mesh ∈ Notes := ⟨.one,by trop⟩
    have e : ((riff f (0+tick i)).d (riff f (mesh+tick i))).val =ₐ[scl.v]
        ((riff f 0).d (riff f mesh)).val :=
      s.spin le_rfl le_rfl 0 ⟨_,x⟩ ⟨_,tick_note p.le⟩
    rw [zero_add,add_comm mesh] at e
    rw [tick_succ]
    unfold AlmostEq
    rw [sq_sub_sq]
    have h : ((riff f 0).d (riff f mesh)).val ≼ mesh := s.fast w
    trop
  pick {_} p b := by rw [trial_val,Sample.path,trial_val,(Locked.ticks _).notate,notate_pick p b]
  far := by
    rw [Sample.jump,trial_val,trial_val,Locked.zero.notate,Locked.ticks_reach.notate]
    exact m.1

include s w

theorem music :
    ∃ p : Profile, ∀ z, 0 ≤ z → z ≤ reach →
      let x := riff f 0
      let y := riff f (notate z)
      (x.d y).val ^ 2 =ₐ[Q 790] p.sq z ∧ Bill x y (z + (Q 790)⁻¹) := by
  have k := s.calibrate w m
  obtain ⟨p,e⟩ := k.profile
  refine ⟨p, fun z l u => ?_⟩
  have b := k.bill (by
    rw [trial_val,trial_val,Locked.zero.notate,Locked.ticks_reach.notate]
    exact m.2) l u
  simpa only [Sample.jump,trial_val,Locked.zero.notate] using And.intro (e z l u) b

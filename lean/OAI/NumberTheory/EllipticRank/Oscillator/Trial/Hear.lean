module
public import OAI.NumberTheory.EllipticRank.Oscillator.Trial.Bows
public import OAI.NumberTheory.EllipticRank.Oscillator.Trial.Deep
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Split

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

namespace Console

open Drift Arena.Pt

namespace EarLane
variable (E)

/-- Marker lane precision. -/
@[internal] def noteP (z : ℝˢ) : ℝˢ :=
  depthN E * bitMass E - (5*W+z)

theorem middle {z : ℝˢ} (b : |z| ≤ 2*W) :
    Middle E (depthN E) (noteP E z) := by
  unfold noteP; trop

theorem width (z : ℝˢ) :
    widthSD (masterN E) (noteP E z) = markSD z := by
  unfold widthSD markSD noteP
  rw [master_cast,log_master,depthN_cast,bitMass]
  congr 1; ring

theorem course (j : Marker) : Course (note E j) (depthN E) :=
  ⟨⟨by standardize; rfl,note_uniform E j,tone_log E⟩, by trop, by brief, by brief, by brief⟩

variable {E} [Oven V] (c : Console E V) (j : Marker)

theorem near_full {z} (b : |z| ≤ 2*W) (a : Briefly z) :
    (c.stringAt (note E j) z).d (c.center + c.beam (note E j)) ≤ topS.res (5*W) := by
  rw [stringAt,← width]
  exact (course E j).deep c (by trop [middle E b]) (by brief) (by unfold noteP; trop)

theorem wide : WideEnough (c.stringAt (note E j)) := by
  have p := near_full c j (z:=preview*mesh) (by trop [preview_bounds]) (by brief)
  have q := near_full c j (z:=preview*mesh+W) (by trop [preview_bounds]) (by brief)
  exact (d_triangle _ (c.center + c.beam (note E j)) _).trans (by
    rw [d_comm (c.center + _)]
    rtrop)

omit [Oven V] in
theorem riff_eq (z : ℝˢ) : riff (c.stringAt (note E j)) z =
    c.rise (brine (note E j) (noteP E z)) := by
  rw [riff, c.wind_bow]
  congr 1
  apply arr_ext; intro n
  rw [bow_end,brine_val,
    show noteP E z - stamp n = noteP E (z+stamp n) by unfold noteP; ring,width]

theorem far {x y : ℝˢ} (a : |x| ≤ reach) (b : |y| ≤ reach)
    (p : Briefly x) (q : Briefly y) :
    let X := riff (c.stringAt (note E j)) x
    let Y := riff (c.stringAt (note E j)) y
    (X.d Y).val ^ 2 - (y-x)^2/2 ≺ reach ^ 2 ∧
    ∀ {z : topS.R}, 0 ≤ z → reach ≺ z.val → (X.tail Y (-z)).val ≺ reach := by
  let σ := hsqrt ((y-x)^2/2)
  have sq : σ^2 = (y-x)^2/2 := by unfold σ; standardize; exact Real.sq_sqrt (by positivity)
  have s : 0 ≤ σ := by unfold σ; standardize; positivity
  have rate : σ ≼ reach := by trop
  have e : noteP E x - noteP E y = y - x := by unfold noteP; ring
  have h := (course E j).tally c (middle E (z:=x) (by trop)) (middle E (z:=y) (by trop))
    (by brief) (by brief) (by trop) (δ:=y-x) (by trop)
  rw [← sq] at h

  obtain ⟨d,t⟩ := h.motion s (by trop) (by brief) (unitIndep _) (tunes_mute _)
    (c.mute_left h.playable_left).symm (c.mute_left h.playable_right).symm
  rw [riff_eq,riff_eq,← sq]
  dsimp only
  constructor
  · rw [sq_sub_sq]; rtrop only [rate,d]
  · intro z nz rz
    rtrop only [rate,t (-z), Normal.rtail_ui (σ:=topS.res σ) (by trop) (by rtrop) nz rz]

end EarLane

/-- Calibration from briny lane playback and DialPair. -/
theorem heard [Oven V] (c : Console E V) : c.Heard := by
  intro j
  have z : |(0:ℝˢ)| ≤ reach := by trop
  have r : |reach| ≤ reach := by trop
  have b : Briefly reach := by unfold reach count; brief
  obtain ⟨d,u⟩ := EarLane.far c j z r (by brief) b
  rw [sub_zero] at d
  exact ⟨EarLane.wide c j,d,fun _ p q => ⟨u p q,(EarLane.far c j r z b (by brief)).2 p q⟩⟩

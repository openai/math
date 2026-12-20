module
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.String
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Strip
public import OAI.NumberTheory.RankCircuits.Marker.Dilation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

open Drift

/-- At this leaf, log(width²) minus `5*W`. -/
@[internal] def beat (p : Pass) (n : ℕˢ) := freq p + packet (bar p) n * mesh
@[internal] def shift (L : Line) (n : ℕˢ) : MVec :=
  opack fun j => beat (L j) n - stamp n

/-- Rail corresponding to the line's drifting scalar channels. -/
@[internal] def timing (L : Line) : Rail := opack fun n => dil (-shift L n)

@[scoped brief] theorem terse_timing (L : Line) : Terse (timing L) := by brief

variable (L : Line) (n : ℕˢ)

theorem shift_val (j) : shift L n j = beat (L j) n - stamp n := by standardize; rfl

theorem timing_val : timing L n = dil (-shift L n) := by standardize; rfl

private theorem frob {x : MVec} (h : ∀ j, |x j| ≤ U^961) :
    glacierS.Mod (hfrob (hm (dil x))) := by
  have v : glacierS.Mod (hcard Marker) := by trop [mark_volume]
  apply hfrob_mod v v
  intro j k
  have le : hexp (x j / 2) ≤ expU 999 := by
    rw [← Log.le (Log.pos _) (by trop),Log.exp,log_expU]
    simp only [Nat.reduceAdd]
    trop [h j]
  rw [dil_entry]
  split <;> trop [Log.pos (x j/2)]

theorem mild {x : MVec} (h : ∀ j, |x j| ≤ U^961) :
    NSA.Mild glacierS (dil (-x)) :=
  ⟨frob (fun j => by simpa using h j), by rw [← dil_neg,neg_neg]; exact frob h⟩

theorem mild_timing : NSA.Mild glacierS (timing L n) := by
  rw [timing_val]
  apply mild
  intro j
  rw [shift_val,beat,add_sub_assoc]
  trop [smear (bar_bound (L j)) n]

private theorem mass_hsum (x : MVec) : hvnorm x ^ 2 = hsum fun i => (x i)^2 := by
  rw [hvnorm_sq]; standardize
  rw [FMeasure.eval_count]
  simp only [pow_two,dotProduct]
  congr 1
  ext; simp

private theorem scale (z t : ℝˢ) :
    markSD z = hexp ((z-t)/2) * markSD t := by
  unfold markSD
  rw [show (5*W+z)/2 = (z-t)/2 + (5*W+t)/2 by ring]
  standardize; exact Real.exp_add ..

@[internal] def pitchCost (p : Pass) (n : ℕˢ) (x y : Tone E) :=
  saltCost (markSD (beat p n)) x y

theorem voice_val (j : Marker) (p : Pass) :
    voice (E:=E) (lead j) p n = boil (fun z => pitchCost p n (marks z j)) := by
  standardize; rfl

/-- Gibbs thermal cost separates on this diagonal rail. -/
theorem timing_cost (x y : Marks E) :
    Ice.cost (timing L n) n x y = hsum fun j => pitchCost (L j) n (x j) (y j) := by
  rw [Ice.cost,Ice.jump,timing_val,massQuad,mass_hsum]
  apply congrArg hsum; funext j
  rw [dil_mulVec,pitchCost,saltCost,scale (beat (L j) n) (stamp n)]
  congr 1
  standardize
  simp only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul,neg_mul,Real.exp_neg,Pi.sub_apply,
    div_eq_mul_inv,mul_inv_rev]
  exact (show ∀ a b c : ℝ, a*(b*c)=c*(b*a) from by intros; ring) _ _ _

module
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Run
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Split

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

namespace Track

open Drift MatTrop

private theorem fixed_timing {x : MVec} (b : ∀ j, |x j| ≤ U) (n) :
    timing (bands x) n = dil (-annotate x) := by
  have v : shift (bands x) n = annotate x := by
    apply arr_ext; intro j
    obtain ⟨a,f⟩ := buy_val (t:=endTime) le_rfl
      (locked_notate (x j)) (by trop [b j])
    rw [shift_val,beat,bands_val,snap,a,f,packet_final,annotate_val]
    ring
  rw [timing_val,v]

private theorem zero_timing (n) : timing (bands 0) n = 1 := by
  have e : annotate 0 = 0 := by
    apply arr_ext; intro j
    simp [annotate_val,Locked.zero.notate]
  rw [fixed_timing (fun _ => by simpa using (show 0 ≤ U by trop)), e, neg_zero,dil_zero]

variable {c : Console E V} [Oven V]

/-- Slide to transfer the vector result to the frame motion. -/
theorem Book.frame_echo (k : Book c) (t : Tile)
    {x : MVec} (b : ∀ j, |x j| ≤ U) :
    Echo snipS (run c (frame t) 0) (run c (frame t) x)
      (c.aim (frame t)) (c.aim (dil (-annotate x) * frame t)) := by
  have a := terse_annotate b
  have h : Briefly (frame t) := by brief
  have r : Briefly (uni (frame t)) := by brief
  have s : Briefly (uni (dil (-annotate x) * frame t)) := by brief
  rw [Console.aim,Console.aim,← front_uni,← front_uni]
  exact (slide (by brief) (by brief) h (mild_timing _) (mild_timing _)
    (by trop [frame_bounds t]) r s
    (fun n => by rw [zero_timing,one_mul,uni_val])
    (fun n => by rw [fixed_timing b,uni_val])).trans (k.peel r s)

theorem Book.placed (k : Book c) (h : c.Heard) : c.Placed := by
  obtain ⟨j⟩ : Nonempty Marker := inferInstance
  obtain ⟨f,r⟩ := k.sings j (h j).1 (h j).2
  refine ⟨f,fun {x} b t => ?_⟩
  have g : Briefly (frame t) := by brief
  have e := k.frame_echo t b
  refine ⟨by trop [e.dsq,r.vector k g b], fun v => ?_⟩
  have s := r.ui k g b v
  exact
    { pos := fun {a} p d => by rtrop [s.pos p d,e.tail (-a)]
      neg := fun {a} p d => by rtrop [s.neg p d,e.flip (-a)] }

end Track

theorem Console.place [Oven V] [Stove.Forge V] (q : Quarry E V) :
    ∃ c : Console E V, c.toQuarry = q ∧ (c.Heard → c.Placed) := by
  obtain ⟨c,r,k⟩ := Track.book q
  exact ⟨c,r,k.placed⟩

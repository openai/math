module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Arena.Mound.CallLimit
import OAI.NumberTheory.Langlands.BlochKato.SR.Arena.Loop.OnAir
import OAI.NumberTheory.Langlands.BlochKato.SR.Encore
import OAI.NumberTheory.Langlands.BlochKato.SR.GentleSlope

/-!
# Recovery and bounds for the Grove degrees
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Arena.Mound
variable {A : Arena T} {r : Root A.toVenue} (h : A.Mound r)
include h

variable (o : Bool) {x : A.g.X a} {u : ∀ i, T.W i a}

private lemma switch (a) :
    Switch ((A.bare a).side o) (side (A.g.d a) o) (A.bass o) := by
  have s := (h.toLoop.onAir r.booked.leased).loud.base false a o
  cases o <;> exact s

lemma reserve (a) : (A.g.d a).HasReserve 0 :=
  (h.toLoop.onAir r.booked.leased).broadcast.reserve h.good a

lemma recover (a) :
    (h.tracks a).ur.Recovers ((A.bare a).side o) (fun i => (T.frame i a).side o)
      (r.level o) := by
  cases o
  · exact (h.recovery a).h
  · exact (h.recovery a).v

lemma upper (hx : A.Sees x u) {v} {c : T.I → ℝ} (hc : Tendsto c T.U.f (𝓝 v))
    (low : ∀ᶠ i in T.U.f, u i ∈ ((T.frame i a).side o).dom ∧ c i ≤ r.note o i (u i)) :
    x ∈ (side (A.g.d a) o).dom ∧ v ≤ side (A.g.d a) o x := by
  rw [(h.switch o a).dom,(h.switch o a).val, ← sub_le_iff_le_add]
  refine (h.recover o a).upper (h.realizes.mpr hx) (hc.sub (h.correction o hx)) ?_
  filter_upwards [low] with i hi
  simp only [UltraRealization.value,Tracks.scale,one_pow,one_mul]
  refine ⟨hi.1, ?_⟩
  unfold Root.face
  linarith [hi.2]

lemma lifts_note (hu : (h.tracks a).ur.Lifts ((A.bare a).side o)
    (fun i => (T.frame i a).side o) (r.level o) u x) :
    Tendsto (fun i => r.note o i (u i)) T.U.f (𝓝 (side (A.g.d a) o x)) := by
  rw [(h.switch o a).val]
  simpa [UltraRealization.value,Root.face] using
    hu.tendsto.add (h.correction o (h.realizes.mp hu.realizes))

lemma lift (hx : x ∈ (side (A.g.d a) o).dom) :
    ∃ u, A.Sees x u ∧
      (∀ᶠ i in T.U.f, u i ∈ ((T.frame i a).side o).dom) ∧
      Tendsto (fun i => r.note o i (u i)) T.U.f (𝓝 (side (A.g.d a) o x)) := by
  let := h.good.rich
  rw [(h.switch o a).dom] at hx
  obtain ⟨u,hu⟩ := (h.recover o a).exists_lift hx
  exact ⟨u,h.realizes.mp hu.realizes,hu.mem,h.lifts_note _ hu⟩

lemma both (hx : x ∈ (A.g.d a).dom) :
    ∃ u, A.Sees x u ∧
      (∀ᶠ i in T.U.f, u i ∈ (T.frame i a).dom) ∧
      ∀ o, Tendsto (fun i => r.note o i (u i)) T.U.f (𝓝 (side (A.g.d a) o x)) := by
  let := h.good.rich
  have hx' : x ∈ (A.bare a).dom := by
    rw [DegreePair.mem_dom_iff_side]
    intro o
    rw [← (h.switch o a).dom]
    cases o
    · exact hx.1
    · exact hx.2
  obtain ⟨u,hu⟩ := (h.recovery a).exists_lift hx'
  refine ⟨u,h.realizes.mp hu.h.realizes,hu.h.mem.and hu.v.mem, ?_⟩
  rintro (_|_)
  · exact h.lifts_note false hu.h
  · exact h.lifts_note true hu.v

lemma seat_low (a) :
    A.g.o a ∈ (side (A.g.d a) o).dom ∧ 0 ≤ side (A.g.d a) o (A.g.o a) :=
  h.upper o (h.seat a) (seat_note (r := r) o a)
    ((r.seat_face o a).1.mono fun _ hm => ⟨hm,le_rfl⟩)

lemma mem (a) : A.g.o a ∈ (A.g.d a).dom :=
  ⟨(h.seat_low false a).1,(h.seat_low true a).1⟩

lemma total (hx : x ∈ (A.g.d a).dom) :
    side (A.g.d a) false x + side (A.g.d a) true x ≤ bound n m * dist x (A.g.o a) := by
  have b : Real.sqrt (mass n m) ≤ bound n m :=
    Real.sqrt_le_iff.mpr (by
      have := mass_positive n m
      unfold bound
      constructor <;> nlinarith)
  obtain ⟨u,hu,mem,t⟩ := h.both hx
  have d := ((h.dist_tendsto hu (h.seat a)).const_mul (bound n m)).add
    h.good.toRunning.dust_small
  rw [add_zero] at d
  refine le_of_tendsto_of_tendsto ((t false).add (t true)) d ?_
  filter_upwards [mem,h.good.toRunning.primed] with i hi pi
  have st := (r.stash_speed i (u i) (r.seat i a)).trans
    (mul_le_mul_of_nonneg_right b dist_nonneg)
  rw [r.seat_stash] at st
  linear_combination st + r.notes_upper pi hi

lemma zero (a) : side (A.g.d a) o (A.g.o a) = 0 := by
  have d := h.total (h.mem a)
  rw [dist_self,mul_zero] at d
  cases o <;> linarith [(h.seat_low false a).2,(h.seat_low true a).2]

lemma capped : A.g.Capped (bound n m) where
  reserve := h.reserve
  mem := h.mem
  zero a o := h.zero o a
  upper a o x hx := by
    have b : 0 < bound n m := add_pos (mass_positive ..) zero_lt_one
    have g : side (A.g.d a) o x - side (A.g.d a) o (A.g.o a)
        ≤ bound n m * dist x (A.g.o a) + 0 := by
      rw [show side (A.g.d a) o = (A.g.d a).side o by cases o <;> rfl] at hx ⊢
      refine gentle_slope (h.reserve a) (h.mem a) b ?_ o x hx
      intro y hy
      rw [DegreePair.mix_one_one,DegreePair.mix_one_one,
        show (A.g.d a).h (A.g.o a) = 0 from h.zero false a,
        show (A.g.d a).v (A.g.o a) = 0 from h.zero true a,add_zero,sub_zero,add_zero]
      exact h.total hy
    simpa [h.zero] using g

end Arena.Mound
end OAI.NumberTheory.Langlands.BlochKato.SR

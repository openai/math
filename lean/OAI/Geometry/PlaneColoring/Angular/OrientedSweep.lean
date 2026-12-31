module

public import OAI.Geometry.PlaneColoring.Angular.Setup.Rules

/-! Oriented presentations of parallel sweep challenges

Here we let a slot determined by the challenge be slot zero and do not
normalize until producing the actual arc.
 -/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular
open Pipes Book SIMD

variable {H : Cover} {s : Score H}
variable {K A M : Type}

def Params.flatKey (p : Params K A M) (k : K) (i : EndId) (t : Tune) (z : Zone)
    (side : Bool) : PKey :=
  ⟨p.ptones k i t side, p.cells k z side⟩

namespace Setup
variable (w : Setup s K A M)

theorem note_oriented [Sound] [Census s] [SweepHypotheses s] (k : K) (col : Column A)
    (i : EndId) (q : Q) (z : Zone) (d : GapI) :
    w.Note k col i q z d →
    ∃ t,
      w.Beat k i t z ∧
      w.Parallel k col i (w.normArc k i t z d) ∧
      t.a0 = q ∧
      (w.softNote k q z d → quietTune t) := by
  intro h
  obtain ⟨c,a,b,rfl,ha,rfl,rfl,rfl,hs⟩ := h.smooth
  refine ⟨_, ⟨h.1, _, _, rfl, rfl, rfl⟩, w.normalize c h.1 a b ha, ?_, ?_⟩
  · rw [w.pipe_ok c i b h.1]
    exact tune_get_zero ..
  · exact fun hq => quietTune_of _ (hs hq).2

theorem preach_oriented (k : K) (col : Column A) (i : EndId) (fwd : Bool) (y : PKey) :
    w.PReach k col i fwd y →
    ∃ t z d,
      w.Beat k i t z ∧
      w.Parallel k col i (w.normArc k i t z d) ∧
      (d = 1 ∨ d = (if fwd then 0 else 2)) ∧
      w.ptones k i t fwd = y.tones ∧
      w.cells k z fwd = y.cells ∧
      (d = 1 →
        w.flatKey k i t z (!fwd) ≠ y ∧
        w.pμ k col i fwd (w.flatKey k i t z (!fwd)) < w.pμ k col i fwd y ∧
        w.PReach k col i fwd (w.flatKey k i t z (!fwd))) := by
  intro h
  obtain ⟨_, ⟨hi,hd,c,a,b,rfl,ha,rfl⟩, hk, hs⟩ := w.preach_step _ _ _ _ _ h
  change diff (w.ambient c) a b = 0 ∨ diff (w.ambient c) a b = 1 at hd
  rcases hd with hd | hd
  · have e : b = a := (diff_zero ..).mp hd
    subst b
    obtain ⟨b', hgap, rfl⟩ : ∃ b',
        diff (w.ambient c) a b' = (if fwd then 0 else 2) ∧
        w.raw c i b' fwd = y := by
      cases fwd
      · rw [w.pkey_left_seed _ hi] at hk
        have one : (1 : SlotId).valid := rfl
        exact ⟨_, (diff_exact _ _ _ one).mpr rfl, hk⟩
      · rw [w.pkey_right] at hk
        exact ⟨_, hd, hk⟩
    refine ⟨_, _, _, ⟨hi,c,b',rfl,rfl,rfl⟩, w.normalize c hi a b' ha, .inr hgap, rfl, rfl, ?_⟩
    intro he
    rw [hgap] at he
    cases fwd <;> simp at he
  · rw [w.pkey_one _ _ _ _ hd] at hk hs
    subst y
    refine ⟨_, _, _, ⟨hi,c,b,rfl,rfl,rfl⟩, w.normalize c hi a b ha, .inl hd, rfl, rfl, ?_⟩
    exact fun _ => hs (by simp [parc, PArc.seed, hd])

end Setup
end OAI.Geometry.PlaneColoring.Angular

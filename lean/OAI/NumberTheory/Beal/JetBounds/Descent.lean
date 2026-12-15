module

public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Probe
open Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {a b : Plane} {P : Probe L I X} {F G : Probe L I Y}
variable (f : ∀ i, X i →+ Y i)

/-- If `P` is between floor tap and ceiling tap, and reading it is
free on assignments in the kernel of `f`, it descends along `f`. -/
theorem exists_descend (hp : tap a ≤ P) (hc : P ≤ tap b)
    (hab : ∀ r ∈ I, temp r a ≤ temp r b)
    (hk : ∀ (W : World L) (x : W.Val X), W.Has (tap a : Probe L I X) x →
      (∀ i w, f i (x i w) = 0) → W.Has P x) :
    ∃ F : Probe L I Y, tap a ≤ F ∧ F ≤ tap b ∧ F.pull a f = P := by
  refine exists_pull_interval f _ _ (tap_mono hab) ?_ ?_
  · simpa only [pull_tap]
  refine le_iff.mpr fun W x h => ?_
  obtain ⟨hx, hf⟩ := World.has_pull.mp h
  -- Lift the ceiling-tapped image as functions of it, leaving kernel remainder.
  let g := fun i => Function.invFun (f i)
  let z : W.Val X := fun i w => g i (f i (x i w))
  have hz : W.Has (tap b : Probe L I X) z :=
    World.has_tap.mpr ⟨hf.typed.map g, (World.has_tap.mp hf).2.map g⟩
  have hd := hk W (x-z) (hx.sub (hz.mono (tap_mono hab))) (by
    intro i w
    simp only [z, g, Pi.sub_apply, map_sub, sub_eq_zero]
    exact (Function.invFun_eq ⟨_, rfl⟩).symm)
  simpa only [sub_add_cancel] using hd.add (hz.mono hc)

/-- Surjective pull preserves defect against a probe above the floor. -/
theorem defect_pull_of_surjective (h : tap a ≤ G)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    (F.pull a f).defect (G.pull a f) = F.defect G := by
  simp only [defect, ← pull_sup]
  simpa only [cap, sub_sub_sub_cancel_right] using
    congrArg₂ (· - ·) (cap_pull_of_surjective f (F ⊔ G) (h.trans le_sup_right) hf)
      (cap_pull_of_surjective f G h hf)

theorem pull_le_iff_of_surjective (h : tap a ≤ G)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    F.pull a f ≤ G.pull a f ↔ F ≤ G := by
  rw [← defect_eq_zero, defect_pull_of_surjective f h hf, defect_eq_zero]

theorem pull_eq_iff_of_surjective (h : tap a ≤ F) (h' : tap a ≤ G)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    F.pull a f = G.pull a f ↔ F = G := by
  simp_rw [le_antisymm_iff, pull_le_iff_of_surjective f h hf,
    pull_le_iff_of_surjective f h' hf]

end OAI.NumberTheory.Beal.ProbeCalculus.Probe

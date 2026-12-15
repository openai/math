module

public import OAI.NumberTheory.Beal.Sensor.Raise
public import OAI.NumberTheory.Beal.Sensor.NoiseProfile
public import OAI.NumberTheory.Beal.Profile.Laws

/-!
# Listening lemmas

 Hear a profile on a scaled input by
listening through a different profile on the input (and conversely).
-/

public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Sensor

open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {W : World L.series} {c : Cut} {I : Sector} {f : ℝ → ℝ} {a : ℝ}
  {x : W.Val L.R}

section Sectors

theorem has_piece_iff (hx : W.Typed c.J x) :
    W.Has (L.view c .id a f) x ↔ W.Has (L.win c.J .id a f) x := by
  rw [← L.view_res (c := c), World.has_res c.le, and_iff_right hx]

theorem has_auto_apart (hx : W.Typed I x) (hy : W.At (up a) x)
    (hi : I ≤ c.I) (ha : c.J.Apart I) :
    W.Has (L.view c .id a f) x := by
  refine ((World.has_res hi).mp ?_).2
  rw [ScaledModel.view, Probe.res_focus_apart _ _ c.le hi ha]
  exact World.has_tap.mpr ⟨hx, hy⟩

theorem has_full_iff [L.WindowLaws] {p : Finset Sector} (hp : I.Partition p)
    (hne : Nonempty ↥p) (hf : Radial a f) :
    W.Has (L.win I .id a f) x ↔
    ∀ J : p, W.Has (L.view ⟨I,J,hp.le J.property⟩ .id a f) x := by
  refine ⟨fun h J => h.mono (L.view_le_win hf), fun h => ?_⟩
  let P (J : p) : Probe L.series I L.R := L.view ⟨I,J,hp.le J.property⟩ .id a f
  have hu : W.Has (Finset.univ.sup' Finset.univ_nonempty P) x :=
    World.has_sup'.mpr (fun J _ => h J)
  refine hu.mono ((Probe.le_partition hp).mpr ?_)
  intro J hJ
  refine le_trans ?_ (Probe.res_mono (hp.le hJ) (Finset.le_sup' P (Finset.mem_univ (⟨J,hJ⟩ : p))))
  rw [L.win_res hf (hp.le hJ)]
  exact (L.view_res (c := ⟨I,J,hp.le hJ⟩)).ge

end Sectors

section Listen

variable [L.WindowLaws] {u : ∀ k, L.R k} {d : ℝ}

/-- Assuming the floor, listening on the input is equivalent to hearing
on the output. -/
theorem has_mul_iff (hf : Radial 0 f)
    (ha : 0 ≤ a) (hu : L.Val u d) (hx : W.Typed c.I x) (ht : W.At (up a) x) :
    W.Has (L.view c .id 0 f) (fun k w => u k * x k w) ↔
      (W.shift (-up a)).Has (L.view c .id 0 (listen a d f)) x := by
  have he : (fun r => listen a d f r + a) =
      (fun r => max a (max 0 (f r - d / r))) := by
    ext r
    rw [listen, ← max_add_add_right, zero_add,
      ← max_assoc, max_eq_left ha]
    congr 1
    ring
  have hz : W.At (up 0) x := ht.cool (by simp [ha])
  rw [World.has_shift_neg, L.view_shift (radial_listen ha hu.nonneg hf), zero_add, he,
    ← L.view_raise (hf.tilt hu.nonneg) ha, ← L.view_pull_scale hf hu,
    World.has_sup, World.has_pull, World.has_tap, World.has_tap,
    and_iff_left ⟨hx,ht⟩, and_iff_right ⟨hx,hz⟩]
  rfl

/-- Automatic listening when no positive depths are requested. -/
theorem has_mul_auto (hf : Radial 0 f)
    (ha : 0 ≤ a) (hu : L.Val u d) (hx : W.Typed c.I x) (ht : W.At (up a) x)
    (h : ∀ r, 0 < r → listen a d f r = 0) :
    W.Has (L.view c .id 0 f) (fun k w => u k * x k w) := by
  rw [has_mul_iff hf ha hu hx ht,
    L.view_congr (radial_listen ha hu.nonneg hf) (.const _) h,
    L.view_const, World.has_tap, World.shift_typed, World.shift_at,
    sub_neg_eq_add, up_zero, zero_add]
  exact ⟨hx,ht⟩

end Listen

end OAI.NumberTheory.Beal.Sensor

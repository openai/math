module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Refrain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Amphitheater
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Good


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

local infixr:70 " ⊗ₛ " => Subobject.tensor

variable [Shifts A] [H.Good A] {T : Tape A} [T.Good] [T.Detection]

private lemma near_knot (P : T.Shuttle F (T.obj 1 ⊗ X)) (k : Knot F X) (D : Finset TimeAxis)
    {ε : ℝ} (h : 0 < ε) :
    ∃ Q : T.Shuttle F (T.obj 1 ⊗ X), ∀ y ∈ D,
      DNear (Q.thread y) (P.thread y ⊓ ⊤ ⊗ₛ k.place y) ε := by
  have hm : 0 < mass k.Y + 1 := add_pos_of_nonneg_of_pos (mass_nonneg _) one_pos
  obtain ⟨R, _, hr⟩ := T.amphitheater k.v k.pos D (div_pos h hm)
  refine ⟨P.splice (_ ◁ k.f) ((R.amplify k.Y).adjust (β_ _ _)), ?_⟩
  intro y hy
  rw [Shuttle.thread_splice]
  have e := amplify_near (hr y hy) k.Y (β_ _ _)
  rw [down_amplify k.Y] at e
  rw [Knot.place, Subobject.top_tensor, Subobject.fmap_pull, ← Subobject.top_tensor]
  refine ((e.pull _).inf_left _).weaken ?_
  rw [← mul_div_assoc, div_le_iff₀ hm]
  linarith only [h]

private lemma near (P : T.Shuttle F X) (K : Finset (Knot F X)) (D : Finset TimeAxis)
    {ε : ℝ} (h : 0 < ε) :
    ∃ Q : T.Shuttle F (T.obj 1 ⊗ X), ∀ y ∈ D,
      DNear (Q.thread y) (⊤ ⊗ₛ (patch K y ⊓ P.thread y)) ε := by
  classical
  induction K using Finset.induction generalizing ε with
  | empty =>
    refine ⟨P.amplify _, fun y _ => ?_⟩
    rw [Shuttle.thread_amplify, patch_empty, top_inf_eq]
    exact (DNear.refl _).weaken h.le
  | insert k K _ ih =>
    obtain ⟨R, r⟩ := ih (half_pos h)
    obtain ⟨Q, q⟩ := near_knot R k D (half_pos h)
    refine ⟨Q, fun y hy => ?_⟩
    rw [patch_insert, inf_assoc, inf_comm, Subobject.top_tensor, Subobject.fmap_inf,
      ← Subobject.top_tensor, ← Subobject.top_tensor]
    exact ((q y hy).trans ((r y hy).inf_right _)).weaken (add_halves ε).le

variable [Neutral X]

omit [T.Detection] in
private lemma lift_patch (P : T.Shuttle F X) (hp : liftCut P.web = ⊤)
    (K : Finset (Knot F X)) (y : TimeAxis) :
    liftCut (patch K y ⊓ P.thread y) = ⊤ := by
  rw [liftCut_inf, liftCut_patch, Shuttle.lift_thread, hp, tr_top, inf_idem]

/-- HN covariance for a presented full lattice modified by any finite
system of linear place conditions. Inclusive levels including atoms. -/
lemma orbit_tone (P : T.Shuttle F X) (hp : liftCut P.web = ⊤)
    (K : Finset (Knot F X)) (t : ℝ) :
    T.Orbit F ((tone (patch K 1 ⊓ P.thread 1)).level t)
      (fun y => (tone (patch K y ⊓ P.thread y)).level (y.R * t)) := by
  classical
  have hm : 0 < mass (T.obj 1) := by simp [T.mass_obj]
  have lv (y a) : cylR (T.obj 1) ((tone (patch K y ⊓ P.thread y)).level a) =
      (tone (⊤ ⊗ₛ (patch K y ⊓ P.thread y))).level a := by
    have := tensorSlope_good A
    rw [tone_tensor (liftCut_top _) (lift_patch P hp K y), tone_top, pitch_neutral,
      Score.zero_boxtimes, Score.level_rightCy]
    rfl
  refine Orbit.uncyl ?_ hm
  simp_rw [lv]
  refine orbit_of_shuttle (fun y => ⊤ ⊗ₛ (patch K y ⊓ P.thread y)) ?_ ?_ t
  · intro y
    rw [liftCut_tensor, liftCut_top, lift_patch P hp, tensorCut_top_top]
  · intro y r hr
    obtain ⟨Q, q⟩ := near P K {1,y} hr
    exact ⟨Q, by simpa using q 1 (by simp), q y (by simp)⟩

lemma orbit_patch (T : Tape A) [T.Good] [T.Detection]
    (K : Finset (Knot F X)) (t : ℝ) :
    T.Orbit F ((tone (patch K 1)).level t) (fun y => (tone (patch K y)).level (y.R * t)) := by
  simpa only [Shuttle.thread_blank, inf_top_eq] using orbit_tone (Shuttle.blank T F X)
    (by rw [← Shuttle.thread_one, Shuttle.thread_blank, liftCut_top]) K t

lemma dgap_wind (P : T.Shuttle F X) (hp : liftCut P.web = ⊤)
    (v : Place F) {s : ℝ} (hs : 0 < s) (y : TimeAxis) :
    dgap (P.thread y) ((wind A F v s y).down X) =
      y.R * dgap P.web ((A.shiftAt F v s).down X) := by
  let k : Knot F X := ⟨X, inferInstance, 𝟙 _, v, s, hs⟩
  let K : Finset (Knot F X) := {k}
  have t := subdeg_of_orbit _ (lift_patch P hp K) (orbit_tone P hp K) y
  have eq (z) : patch K z = (wind A F v s z).down X := by simp [patch, K, k, Knot.place]
  rw [eq, eq, wind_one, Shuttle.thread_one] at t
  rw [dgap_eq, inf_comm, t, P.subdeg_thread, ← mul_sub, inf_comm, dgap_eq]

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer

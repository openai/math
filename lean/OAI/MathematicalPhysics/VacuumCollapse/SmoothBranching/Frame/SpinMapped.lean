module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.IntrinsicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Spin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpinChange

/-!
# The recurrent spin under a conformal gauge

The cosine of the angle through a period is invariant; even an
orientation reversing change is allowed here. Use a screen unit
vector dotted with its transport.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Bichar Spin
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [ReadingAPI] {a : ℕ} {g h : Met} {P : ℝ} {e f : Phase} {r s : Rates}

namespace Red

variable (hg : Red a P g e r)
include hg

lemma inPatch (t) : InPatch 0 g 0 e t :=
  ⟨hg.facts.lives t, fun _ _ => (hg.facts.outward _).ne'⟩

private lemma point_echo (t) : point g e (t + P) = point g e t + tx P 0 := by
  rw [point, hg.facts.echo, point, ← tx_add, add_zero]; rfl

variable [CurvatureAPI]

lemma turnAngle_eq (t) : turnAngle 0 g 0 e t = turn g e t :=
  (turn_eq_angle (hg.facts.lives _) (fun _ _ => hg.facts.outward _)).symm

lemma turnAngle_period (t) :
    turnAngle 0 g t (ray g 0 e t) (t + P) = turn g e P := by
  have w := (hg.inPatch t).comp (hg.inPatch (t + P))
  rw [hg.turnAngle_eq, hg.turnAngle_eq, hg.facts.echo_turn, ← hg.spin] at w
  exact add_left_cancel w

lemma moved_period_std (t) :
    let E := std 0 (g (point g e t)) (ray g 0 e t).2
    moved g t (ray g 0 e t) (t + P) E = rot E (cis (turn g e P)) := by
  have w := ((hg.inPatch t).changeStart (hg.inPatch (t + P))).moved_std
  rw [(hg.inPatch t).lives.comp (hg.inPatch (t + P)).lives,
      ← point, ← point, hg.point_echo, hg.periodic, hg.turnAngle_period,
      hg.facts.echo, rescale_snd, std_rescale (Real.exp_pos _)] at w
  exact w

lemma moved_period (t) {E : Pair} (he : Pos (g (point g e t)) (ray g 0 e t).2 E) :
    moved g t (ray g 0 e t) (t + P) E = rot E (cis (turn g e P)) := by
  have hs :=
    std_pos (G := g (point g e t)) (hg.inPatch t).lives.finish.1.sliced (hg.inPatch t).finish
  rw [← hs.rot_ratio he, moved_rot, hg.moved_period_std, rot_rot, rot_rot, mul_comm]

lemma cos_period {t} {x} (hx : Trans (ray g 0 e t).2 x)
    (hv : bil (g (point g e t)) x x = 1) :
    bil (g (point g e t)) x (move g t (ray g 0 e t) (t + P) x) = Real.cos (turn g e P) := by
  obtain ⟨E, he⟩ := exists_pos (hg.inPatch t).lives.finish.1.sliced (hg.inPatch t).lives.finish.2

  change Pos (g (point g e t)) (ray g 0 e t).2 E at he
  let z := coord (g (point g e t)) E x
  have hz : ‖z‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ((he.norm_coord_sq he.ne hx).trans
      (by rw [hv, one_pow]))
  have hf := he.rotate hz
  rw [show x = rot E z 0 from (he.vec_coord he.ne hx).symm]
  change bil _ _ (moved g t (ray g 0 e t) (t + P) (rot E z) 0) = _
  rw [hg.moved_period t hf, ← cis_re]
  exact congrArg Complex.re (hf.ratio_rot _)

end Red

variable {C : Change}

namespace MapOn

omit [ReadingAPI]

private lemma time_echo (m : MapOn P C g e h) (z) : C.time (z + tx P 0) = C.time z + P := by
  rw [Change.time, m.echo_f, Pi.add_apply, tx_zero]; rfl

private lemma frame_periodic (m : MapOn P C g e h) : Function.Periodic C.frame (tx P 0) := by
  intro z
  rw [Change.frame, m.echo_w, Change.jac]
  simp only [jacmat, pd]
  rw [← fderiv_comp_add_right, funext m.echo_f, fderiv_add_const]; rfl

end MapOn

namespace Mapped
variable (m : Mapped P C g e h f) (hg : Red a P g e r) (hh : Red a P h f s)
include m hg

local notation "τ" => (C.time ∘ point g e)

omit hg [ReadingAPI] in
private lemma targ {t : ℝ} :
    ∃ c : ℝ, 0 < c ∧ C.push g (point g e t) (ray g 0 e t).2 = c • (ray h 0 f (τ t)).2 :=
  m.phase_maps.imp fun _ hm => ⟨hm.1, congrArg Prod.snd (hm.2 t)⟩

include hh in
lemma link (t) : Link (g (point g e t)) (ray g 0 e t).2 (h (point h f (τ t)))
    (ray h 0 f (τ t)).2 (C.frame (point g e t)) := by
  obtain ⟨c, hc, ec⟩ := m.targ (t := t)
  have l := (m.valid t).link (hg.facts.lives t).finish.2
  rw [m.point_maps, ec] at l
  refine ⟨l.src, ⟨l.dst.sliced, (hh.facts.lives _).finish.2⟩, l.pull, ?_⟩
  simpa only [tang_smul _ _ hc] using! l.lift

variable [CurvatureAPI] [ConformalAPI]

lemma move_map {t : ℝ} {x} (hx : Trans (ray g 0 e t).2 x) (u) :
    let A v := send (h (point h f (τ v))) (ray h 0 f (τ v)).2 (C.frame (point g e v))
    move h (τ t) (ray h 0 f (τ t)) (τ u) (A t x)
      = A u (move g t (ray g 0 e t) u x) := by
  have eq v := (hg.facts.lives t).comp (hg.facts.lives v)
  have L : Through g (range (point g e)) t (ray g 0 e t) u := by
    refine ⟨(hg.facts.lives t).changeStart (hg.facts.lives u), fun v _ => ?_⟩
    rw [eq]; exact ⟨v, rfl⟩
  have w := L.move_map (by rintro _ ⟨v, rfl⟩; exact m.valid v) hx
  dsimp only [event, momentum] at w
  obtain ⟨c, hc, p⟩ := m.phase_maps
  obtain ⟨_, ht, et⟩ := m.targ (t := t)
  obtain ⟨_, hu, eu⟩ := m.targ (t := u)
  rw [eq, p, move_rescale hc, ← point, ← point, et, eu, m.point_maps, m.point_maps] at w
  simp only [send, Spin.proj, tang_smul _ _ ht, tang_smul _ _ hu] at w
  exact w

include hh

private lemma turn_cos_aux (t) (x) (hx : Trans (ray g 0 e t).2 x)
    (hv : bil (g (point g e t)) x x = 1) :
    Real.cos (turn g e P) = Real.cos (turn h f P) := by
  have l := m.link hg hh t
  have w := m.move_map hg hx (t + P)
  dsimp only at w
  have eτ : τ (t + P) = τ t + P := by
    simp only [Function.comp_apply, hg.point_echo, m.time_echo]
  rw [eτ, hg.point_echo, hh.point_echo, hh.periodic, hh.facts.echo, m.frame_periodic] at w
  have hm := move_trans ((hg.facts.lives t).changeStart (hg.facts.lives (t + P))) hx
  rw [(hg.facts.lives t).comp (hg.facts.lives _), hg.facts.echo, rescale_snd] at hm
  have hm' := hm.rescale (Real.exp (-P * r.κ))⁻¹
  rw [inv_smul_smul₀ (Real.exp_pos _).ne'] at hm'
  rw [← hg.cos_period hx hv, ← hh.cos_period (l.send_trans hx) ((l.bil_send hx hx).trans hv),
      w, ← l.bil_send hx hm']
  simp only [send, Spin.proj, rescale_snd, tang_smul _ _ (Real.exp_pos _)]

lemma turn_cos : Real.cos (turn g e P) = Real.cos (turn h f P) := by
  have l := m.link hg hh 0
  obtain ⟨_, k⟩ := exists_pos l.src.sliced l.src.ne
  exact m.turn_cos_aux hg hh 0 _ (k.trans 0) (k.gram 0 0)

end Mapped

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

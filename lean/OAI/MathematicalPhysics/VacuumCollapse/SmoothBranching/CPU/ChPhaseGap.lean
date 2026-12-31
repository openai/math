module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Relative errors for rays

Calculus of phase-space error bounds (momentum *relative*, not absolute).
Convenient for concatenating comparisons and estimating kicks through
limited durations on logarithmic-time trips (Ch–i).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped FilterAll
open Bichar Ultra Param
open scoped FastInstances FastInstances.Normed

local notation "yc" => Budget.level YY

/-- Two phase points agree through cost `d` (up to a loss budget `b`)
and have comparable, nonzero momenta. -/
structure PhaseGap (b : Budget) (d : Hy ℝ) (e f : Hy Phase) : Prop where
  level : yc ≤ b
  left : Ev (e.2 ≠ 0)
  ratio : ‖e.2‖ ≐[yc] ‖f.2‖
  bound : phaseErr ‖e.2‖ e f ≲[b] d

variable {B C : Budget} {d d' k : Hy ℝ} {e f u : Hy Phase}

private lemma part₁ {x y : Hy ℝ} (hx : Ev (0 ≤ x)) (hy : Ev (0 ≤ y))
    (h : x + y ≲[B] d) : x ≲[B] d :=
  .trans (.of_le hx (hy.mono fun hy => le_add_of_nonneg_right hy)) h

private lemma part₂ {x y : Hy ℝ} (hx : Ev (0 ≤ x)) (hy : Ev (0 ≤ y))
    (h : x + y ≲[B] d) : y ≲[B] d :=
  .trans (.of_le hy (hx.mono fun hx => le_add_of_nonneg_left hx)) h

lemma phaseErr_bound_iff (hk : Ev (0 < k)) :
    (phaseErr k e f ≲[B] d) ↔ ‖e.1 - f.1‖ ≲[B] d ∧ ‖e.2 - f.2‖ ≲[B] d * k := by
  have hx : Ev (0 ≤ ‖e.1 - f.1‖) := .of_forall (norm_nonneg _)
  have hy : Ev (0 ≤ ‖e.2 - f.2‖ / k) := hk.mono fun h => div_nonneg (norm_nonneg _) h.le
  exact ⟨fun h => ⟨part₁ hx hy h, (part₂ hx hy h).div_unscale (hk.mono (·.ne'))⟩,
    fun h => h.1.add h.2.div_scale⟩

namespace PhaseGap

lemma mk' (level : yc ≤ B) (left : Ev (e.2 ≠ 0))
    (ratio : ‖e.2‖ ≐[yc] ‖f.2‖)
    (xgap : ‖e.1 - f.1‖ ≲[B] d) (kgap : ‖e.2 - f.2‖ ≲[B] d * ‖e.2‖) :
    PhaseGap B d e f :=
  ⟨level, left, ratio,
    (phaseErr_bound_iff (left.mono (fun h => norm_pos_iff.mpr h))).mpr ⟨xgap, kgap⟩⟩

variable (h : PhaseGap B d e f)
include h

lemma left_pos : Ev (0 < ‖e.2‖) := h.left.mono fun h => norm_pos_iff.mpr h

lemma xgap : ‖e.1 - f.1‖ ≲[B] d := ((phaseErr_bound_iff h.left_pos).mp h.bound).1

lemma kgap : ‖e.2 - f.2‖ ≲[B] d * ‖e.2‖ := ((phaseErr_bound_iff h.left_pos).mp h.bound).2

lemma kgap_at (hk : ‖e.2‖ ≲[B] k) : ‖e.2 - f.2‖ ≲[B] d * k :=
  h.kgap.trans (.mul .rfl hk)

lemma bound_at (hk : ‖e.2‖ ≲[B] k) : phaseErr k e f ≲[B] d :=
  h.xgap.add (h.kgap_at hk).div_scale

lemma diff (hl : ‖e.2‖ ≲[B] 1) : ‖e - f‖ ≲[B] d :=
  h.xgap.max <| h.kgap.trans (.mul_right .rfl hl)

lemma right : Ev (f.2 ≠ 0) :=
  (h.ratio.1.nz (h.left_pos.mono (·.ne'))).mono fun h => norm_ne_zero_iff.mp h

lemma symm : PhaseGap B d f e :=
  .mk' h.level h.right h.ratio.symm h.xgap.norm_gap_symm
    (h.kgap_at (h.ratio.1.mono h.level)).norm_gap_symm

lemma trans (g : PhaseGap B d f u) : PhaseGap B d e u :=
  .mk' h.level h.left (h.ratio.trans g.ratio) (h.xgap.norm_gap_trans g.xgap)
    (h.kgap.norm_gap_trans (g.kgap_at (h.ratio.2.mono h.level)))

lemma mono (hd : d ≲[B] d') : PhaseGap B d' e f :=
  ⟨h.level, h.left, h.ratio, h.bound.trans hd⟩

lemma grow (le : B ≤ C) : PhaseGap C d e f :=
  ⟨h.level.trans le, h.left, h.ratio, h.bound.mono le⟩

omit h

lemma refl (level : yc ≤ B) (left : Ev (e.2 ≠ 0)) : PhaseGap B d e e :=
  .mk' level left .rfl .norm_gap_self .norm_gap_self

lemma of_eq (level : yc ≤ B) (left : Ev (e.2 ≠ 0)) (he : Ev (e = f)) :
    PhaseGap B d e f := by
  have r : PhaseGap B d e e := .refl level left
  exact ⟨level, left, .of_ev_eq (he.mono fun h => by rw [h]),
    .trans (.of_ev_eq (he.mono fun h => by rw [h])) r.bound⟩

include h in
lemma congr {e' f' : Hy Phase} (he : Ev (e = e')) (hf : Ev (f = f')) :
    PhaseGap B d e' f' :=
  ((of_eq h.level h.left he).symm.trans h).trans (of_eq h.level h.right hf)

lemma of_err (level : yc ≤ B) (left : Ev (e.2 ≠ 0)) (tiny : d ≺[B] 1)
    (err : phaseErr ‖e.2‖ e f ≲[B] d) : PhaseGap B d e f := by
  have hp : Ev (0 < ‖e.2‖) := left.mono fun h => norm_pos_iff.mpr h
  have hs : d * ‖e.2‖ ≺[B] ‖e.2‖ :=
    (tiny.mul_bound .rfl (hp.mono (·.ne'))).trans_bound
      (.of_ev_eq (.of_forall (one_mul _)))
  have hk := ((phaseErr_bound_iff hp).mp err).2
  exact ⟨level, left,
    (Budget.SameOrder.norm_of_close (hk.norm_gap_symm.trans_strict hs)).symm, err⟩

lemma of_parts (level : yc ≤ B) (left : Ev (e.2 ≠ 0)) (tiny : d ≺[B] 1)
    (hx : ‖e.1 - f.1‖ ≲[B] d) (hk : ‖e.2 - f.2‖ ≲[B] d * ‖e.2‖) :
    PhaseGap B d e f := of_err level left tiny (hx.add hk.div_scale)

lemma of_diff (level : yc ≤ B) (hl : 1 ≲[B] ‖e.2‖) (tiny : d ≺[B] 1)
    (hd : ‖e - f‖ ≲[B] d) : PhaseGap B d e f := by
  have he := hl.nz (.of_forall one_ne_zero)
  refine of_parts level (he.mono fun h => norm_ne_zero_iff.mp h) tiny
    (.norm_of_le (.of_forall (le_max_left ..)) hd)
    (.norm_of_le (.of_forall (le_max_right ..)) (hd.trans ?_))
  exact .trans (.of_ev_eq (.of_forall (mul_one _).symm)) (.mul .rfl hl)

lemma of_err_at (level : yc ≤ B) (left : Ev (e.2 ≠ 0)) (tiny : d ≺[B] 1)
    (hk : Ev (0 < k)) (hc : k ≲[B] ‖e.2‖)
    (err : phaseErr k e f ≲[B] d) : PhaseGap B d e f :=
  let p := (phaseErr_bound_iff hk).mp err
  of_parts level left tiny p.1 (p.2.trans (.mul .rfl hc))

include h

lemma scale (hk : Ev (k ≠ 0)) : PhaseGap B d (rescale k e) (rescale k f) := by
  refine mk' h.level (filter_all _ => smul_ne_zero ¡hk ¡h.left) ?_ h.xgap ?_
  · simp only [rescale_snd, norm_smul]
    exact .mul .rfl h.ratio
  · simp only [rescale_snd, ← smul_sub, norm_smul]
    exact (.trans (.mul .rfl h.kgap) (.of_ev_eq (.of_forall (mul_left_comm ..))))

omit h

private lemma dir_le {n : ℕ} (x y : V n) (hy : y ≠ 0) :
    ‖dir x - dir y‖ * ‖x‖ ≤ (1 + √n) * ‖x - y‖ := by
  rw [mul_comm _ ‖x‖]
  refine (mul_le_mul_of_nonneg_right (norm_le_rad _) (norm_nonneg _)).trans ?_
  have eq : rad x • (dir x - dir y) = x - y + (rad y - rad x) • dir y := by
    rw [smul_sub, sub_smul, rad_smul_dir, rad_smul_dir, sub_add_sub_cancel]
  rw [← Real.norm_of_nonneg (rad_nonneg x), ← norm_smul, eq, add_mul, one_mul]
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
  simpa only [mul_one] using mul_le_mul
    ((abs_rad_sub_rad_le x y).trans (rad_le _)) ((norm_le_rad _).trans (rad_dir hy).le)
    (norm_nonneg _) (by positivity)

include h in
lemma normed_gap : ‖normed e - normed f‖ ≲[B] d := by
  refine h.xgap.max ?_
  show ‖dir e.2 - dir f.2‖ ≲[B] d
  refine Budget.Bound.cancel_right ?_ (h.left_pos.mono (·.ne'))
  refine .trans (.of_le (.of_forall (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (h.right.mono fun hy => dir_le _ _ hy)) ?_
  exact .mul_left (.const _) h.kgap

end PhaseGap

variable [Scale] {g : Hy Met} {o s t s' t' : Hy ℝ}

namespace Medium
variable (h : Medium o g)
include h

lemma gap_times (hs : NearTime o s) (ht : Lim (t - s))
    (hs' : Lim (s' - s)) (ht' : Lim (t' - s'))
    (ds : s - s' ≲[B] d) (dt : t - t' ≲[B] d)
    (p : PhaseGap B d e f) :
    PhaseGap B d (ray g s e t) (ray g s' f t') := by
  have hf := h.freq hs ht p.left
  have hf' := h.freq (hs.trans (.of_lim h.ok hs')) ht' p.right
  have hp := hf.2.nz (p.left_pos.mono (·.ne'))
  have herr : phaseErr ‖e.2‖ (ray g s e t) (ray g s' f t') ≲[B] d :=
    ((h.lip_ray hs ht ht' hs' p.left p.right).mono p.level).trans
      ((ds.abs.add dt.abs).add p.bound)
  obtain ⟨hx, hk⟩ := (phaseErr_bound_iff p.left_pos).mp herr
  exact .mk' p.level (hp.mono fun h => norm_ne_zero_iff.mp h)
    ((hf.trans p.ratio).trans hf'.symm) hx
    (hk.trans (.mul .rfl (hf.2.mono p.level)))

lemma gap (hs : NearTime o s) (ht : Lim (t - s))
    (p : PhaseGap B d e f) :
    PhaseGap B d (ray g s e t) (ray g s f t) :=
  h.gap_times hs ht Budget.Bound.gap_self ht .gap_self .gap_self p

lemma gap_disp (hs : NearTime o s) (ht : Lim (t - s)) (he : Ev (e.2 ≠ 0)) :
    PhaseGap yc (t - s) (ray g s e t) e :=
  (h.gap_times hs ht Budget.Bound.gap_self Budget.Bound.gap_self .gap_self
    .rfl (.refl le_rfl he)).congr (.of_forall rfl) (.of_forall (ray_self ..))

lemma ray_comp (hs : NearTime o s) (ht : NearTime o t) (ht' : NearTime o t')
    (he : Ev (e.2 ≠ 0)) :
    Ev (ray g t (ray g s e t) t' = ray g s e t') :=
  filter_all _ => (¡(h.lives hs ht he)).comp ¡(h.lives hs ht' he)

lemma ray_nonzero (hs : NearTime o s) (ht : NearTime o t) (he : Ev (e.2 ≠ 0)) :
    Ev ((ray g s e t).2 ≠ 0) :=
  (h.lives hs ht he).mono fun l => l.finish.2

lemma rebase {o' : Hy ℝ} (hn : NearTime o o') : Medium o' g where
  ok := h.ok
  regular n := h.regular (hn.trans n)
  lives n m := h.lives (hn.trans n) (hn.trans m)
  vel n := h.vel (hn.trans n)
  norm_cov n := h.norm_cov (hn.trans n)
  lip_cov n m := h.lip_cov (hn.trans n) (hn.trans m)
  sep_cov n := h.sep_cov (hn.trans n)
  freq n := h.freq (hn.trans n)
  disp n := h.disp (hn.trans n)
  lip_ray n := h.lip_ray (hn.trans n)

end Medium

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

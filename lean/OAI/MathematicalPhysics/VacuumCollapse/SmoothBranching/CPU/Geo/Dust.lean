module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoBeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCkMarker
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Relative errors

For use in Ch3, Cj etc. When chaining estimates for additive
errors—often relative to local frequency—we are interested in
various thresholds of smallness. Here `Dust` abstracts a downward
closed cut at any infinitesimal threshold; thus the errors can
remain arbitrarily small. This suffices for chaining through any
fixed (finite) number of steps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Ultra.Grow

open Bichar Ultra Param

local notation "ly" => Budget.level YY

/-- An initial segment of infinitesimals by magnitude. -/
structure Dust where
  Has : Hy ℝ → Prop
  zero : Has 0
  small {x : Hy ℝ} : Has x → x ≺[ly] 1
  lesser {x y : Hy ℝ} : Has x → y ≲[ly] x → Has y

variable {d : Dust} {r s t : Hy ℝ}

theorem Dust.Has.tiny (h : d.Has r) : r ≺[ly] 1 := d.small h

namespace Dust.Has

theorem down (h : d.Has r) (e : s ≲[ly] r) : d.Has s := d.lesser h e

theorem of (h : d.Has r) (e : s ≲ r) : d.Has s := h.down ((ly).of_bound e)

theorem congr (h : d.Has r) (e : Ev (r = s)) : d.Has s := h.down (by ugrow [e])

theorem of_le (h : d.Has r) (nn : Ev (0 ≤ s)) (e : Ev (s ≤ r)) : d.Has s :=
  h.of (.of_le nn e)

theorem mix (h : d.Has r) (g : d.Has s) (e : t ≲[ly] r ∨ t ≲[ly] s) : d.Has t :=
  e.elim h.down g.down

theorem lim (h : d.Has r) : Lim r := h.tiny.bound

theorem neg (h : d.Has r) : d.Has (-r) := h.down (by ugrow [])
theorem abs (h : d.Has r) : d.Has |r| := h.down (by ugrow [])
theorem of_abs (h : d.Has |r|) : d.Has r := h.down (by ugrow [])
theorem add (h : d.Has r) (g : d.Has s) : d.Has (r + s) := h.mix g (by ugrow [])
theorem sub (h : d.Has r) (g : d.Has s) : d.Has (r - s) := h.mix g (by ugrow [])

theorem mul (h : d.Has r) (e : Lim s) : d.Has (r * s) :=
  h.down (by unfold Lim at e; ugrow [e])

theorem div (h : d.Has r) (e : 1 ≲[ly] s) : d.Has (r / s) :=
  h.down (by ugrow [e])

theorem of_eq_zero (e : Ev (s = 0)) : d.Has s := d.zero.congr (e.mono Eq.symm)

end Dust.Has

namespace Dust

/-- Infinitesimal. -/
def fine : Dust where
  Has x := x ≺[ly] 1
  zero := by ugrow []
  small h := h
  lesser h e := by ugrow [h, e]

section
variable [Scale]

/-- Small even against logarithmic powers. -/
def snow : Dust where
  Has x := x ≺[Budget.poly YY L] 1
  zero := by ugrow []
  small h := by ugrow [h, Budget.level_le_poly YY L]
  lesser h e := by ugrow [h, e, Budget.level_le_poly YY L]

/-- Through a given cost (taking the exponent to be
appreciably positive). -/
def fare {a : Hy ℝ} (ha : hh ^ a ≺[sub] 1) : Dust where
  Has x := x ≲[sub] hh ^ a
  zero := by ugrow []
  small h := by ugrow [ha, h, level_le_sub]
  lesser h e := by ugrow [h, e, level_le_sub]

theorem fare_snow {a : Hy ℝ} (ok : Scale.Ok) (ha : hh ^ a ≺[sub] 1)
    (h : (fare ha).Has r) : snow.Has r := by
  change r ≲[sub] hh ^ a at h
  change r ≺[Budget.poly YY L] 1
  exact fun q => ha ((q.mono ok.huge.poly_log_le).trans h)

end

end Dust

/-! ## Absolute and relative proximity -/

variable {E : Type*} [NormedAddCommGroup E] {x y z : Hy E}

def Close (d : Dust) (x y : Hy E) : Prop := d.Has ‖x - y‖

def Like (d : Dust) (x y : Hy E) : Prop :=
  Ev (x ≠ 0) ∧ d.Has (‖x - y‖ / ‖x‖)

namespace Close

theorem val (h : Close d x y) : d.Has ‖x - y‖ := h

theorem tiny (h : Close d x y) : ‖x - y‖ ≺[ly] 1 := h.val.tiny

theorem of_eq (h : Ev (x = y)) : Close d x y :=
  Dust.Has.of_eq_zero (h.mono (by simp [sub_eq_zero]))

theorem refl (x : Hy E) : Close d x x := .of_eq (.of_forall rfl)

theorem symm (h : Close d x y) : Close d y x :=
  h.val.congr (.of_forall (norm_sub_rev ..))

theorem trans (h : Close d x y) (g : Close d y z) : Close d x z :=
  (h.val.add g.val).of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sub_le_norm_sub_add_norm_sub ..))

theorem norm (h : Close d x y) : Close d ‖x‖ ‖y‖ :=
  h.val.of_le (.of_forall (norm_nonneg _))
    (.of_forall (abs_norm_sub_norm_le ..))

theorem of_real (h : d.Has (r - s)) : Close d r s := h.abs

theorem real (h : Close d r s) : d.Has (r - s) := h.val.of_abs

theorem of_zero (h : d.Has ‖x‖) : Close d x 0 := by unfold Close; simpa only [sub_zero]

theorem zero (h : Close d x 0) : d.Has ‖x‖ := by simpa only [Close, sub_zero] using h

end Close

private theorem triangle (x y z : Hy E) :
    ‖x - z‖ ≲ ‖x - y‖ + ‖y - z‖ :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le_norm_sub_add_norm_sub ..))

theorem nz_iff : Ev (x ≠ 0) ↔ Ev (‖x‖ ≠ 0) := by simp

namespace Like

theorem of_eq (nz : Ev (x ≠ 0)) (e : Ev (x = y)) : Like d x y :=
  ⟨nz, Dust.Has.of_eq_zero (e.mono (by intros; simp [*]))⟩

theorem refl (nz : Ev (x ≠ 0)) : Like d x x := .of_eq nz (.of_forall rfl)

theorem tiny (h : Like d x y) : ‖x - y‖ ≺[ly] ‖x‖ := by
  ugrow [h.2.tiny, nz_iff.mp h.1]

theorem norm (h : Like d x y) : Like d ‖x‖ ‖y‖ := by
  refine ⟨nz_iff.mp h.1, h.2.of_le (.of_forall (div_nonneg (norm_nonneg _) (norm_nonneg _)))
    (.of_forall ?_)⟩
  intro
  rw [norm_norm]
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le ..) (norm_nonneg _)

theorem mag (h : Like d x y) : ‖x‖ ≐[ly] ‖y‖ := by
  have e := h.norm.tiny
  simp only [Real.norm_eq_abs] at e
  ugrow [e]

theorem ne (h : Like d x y) : Ev (y ≠ 0) := by
  rw [nz_iff]
  ugrow [h.mag, nz_iff.mp h.1]

theorem symm (h : Like d x y) : Like d y x := by
  refine ⟨h.ne, h.2.down ?_⟩
  simp only [norm_sub_rev]
  ugrow [h.mag]

theorem trans (h : Like d x y) (g : Like d y z) : Like d x z :=
  ⟨h.1, h.2.mix g.2 (by ugrow [triangle x y z, h.mag])⟩

theorem of_close (mx : 1 ≲[ly] ‖x‖) (h : Close d x y) : Like d x y :=
  ⟨nz_iff.mpr (by ugrow [mx]), h.val.div mx⟩

theorem close (h : Like d x y) (mx : ‖x‖ ≲[ly] 1) : Close d x y :=
  h.2.down (by ugrow [mx, nz_iff.mp h.1])

theorem smul_same [NormedSpace ℝ E] (h : Like d x y) (ns : Ev (s ≠ 0)) :
    Like d (s • x) (s • y) := by
  refine ⟨?_, h.2.down ?_⟩
  · filter_upwards [h.1, ns] with i hx hs using smul_ne_zero hs hx
  · simp only [← smul_sub, norm_smul, Real.norm_eq_abs]
    ugrow []

theorem smul_of_same [NormedSpace ℝ E] (h : Like d r s) (nx : Ev (x ≠ 0)) :
    Like d (r • x) (s • x) := by
  refine ⟨?_, h.2.down ?_⟩
  · filter_upwards [h.1, nx] with i hr hx using smul_ne_zero hr hx
  · simp only [← sub_smul, norm_smul]
    ugrow []

theorem smul [NormedSpace ℝ E] (h : Like d r s) (g : Like d x y) :
    Like d (r • x) (s • y) :=
  (h.smul_of_same g.1).trans (g.smul_same h.ne)

theorem mul {t' : Hy ℝ} (h : Like d r s) (g : Like d t t') :
    Like d (r * t) (s * t') := h.smul g

theorem inv (h : Like d r s) : Like d r⁻¹ s⁻¹ := by
  refine ⟨h.1.mono (fun h => inv_ne_zero h), h.2.down ?_⟩
  have e : Ev (r⁻¹ - s⁻¹ = -(r - s) / (r * s)) := by
    filter_upwards [h.1, h.ne] with i hr hs
    rw [inv_sub_inv hr hs, neg_sub]
  simp only [Real.norm_eq_abs]
  have m := h.mag
  simp only [Real.norm_eq_abs] at m
  ugrow [m, e]

theorem normalized [NormedSpace ℝ E] (h : Like d x y) :
    Close d (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) :=
  (h.norm.inv.smul h).close (by simp only [norm_smul, norm_inv, norm_norm]; ugrow [])

end Like

section

variable {n : ℕ} {u v : Hy (V n)}

theorem radCompare (u : Hy (V n)) : rad u ≐ ‖u‖ := by
  constructor
  · have h : rad u ≲ Real.sqrt n * ‖u‖ :=
      .of_le (.of_forall (rad_nonneg _)) (.of_forall (rad_le _))
    ugrow [h]
  · exact .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_rad _))

theorem unit_norm (h : Ev (rad u = 1)) : ‖u‖ ≐[ly] 1 := by
  ugrow [radCompare u, h]

theorem radDiff (u v : Hy (V n)) : rad u - rad v ≲ ‖u - v‖ :=
  Bound.trans (.of_abs_le (.of_forall ((abs_rad_sub_rad_le ..).trans (le_abs_self _))))
    (radCompare (u - v)).1

theorem Close.rad (h : Close d u v) : Close d (rad u) (rad v) :=
  .of_real (h.val.of (radDiff ..))

theorem Like.rad (h : Like d u v) : Like d (rad u) (rad v) := by
  refine ⟨h.1.mono (fun h => rad_eq_zero.not.mpr h), h.2.down ?_⟩
  simp only [Real.norm_eq_abs]
  ugrow [radDiff u v, radCompare u]

theorem Like.dir (h : Like d u v) : Close d (dir u) (dir v) :=
  (h.rad.inv.smul h).close
    (unit_norm (h.1.mono fun hu => rad_dir hu)).1

end

section

variable {F : Type*} [NormedAddCommGroup F]
  {a b : Hy (E × F)} {u v : Hy F}

theorem Close.fst (h : Close d a b) : Close d a.1 b.1 :=
  h.val.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_fst_le (a - b)))

theorem Close.snd (h : Close d a b) : Close d a.2 b.2 :=
  h.val.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_snd_le (a - b)))

theorem Close.pair (h : Close d x y) (g : Close d u v) : Close d (x, u) (y, v) :=
  (h.val.add g.val).of_le (.of_forall (norm_nonneg _)) (.of_forall
    (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))))

end

section

variable {n : ℕ} {a b : Hy (V (n+1))} {u v : Hy (V n)}

theorem Close.tx (h : Close d r s) (g : Close d u v) : Close d (tx r u) (tx s v) := by
  simp only [Close, ← tx_sub, norm_tx]
  exact (h.pair g).val

theorem Close.time (h : Close d a b) : Close d (a 0) (b 0) :=
  h.val.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm (a - b) _))

theorem Close.sp (h : Close d a b) : Close d (sp a) (sp b) :=
  h.val.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sp_le (a - b)))

theorem Like.sp (h : Like d a b) (e : ‖a‖ ≲[ly] ‖sp a‖) :
    Like d (sp a) (sp b) := by
  have f := nz_iff.mp h.1
  refine ⟨nz_iff.mpr (by ugrow [e, f]), h.2.down ?_⟩
  have p : Ev (‖SmoothBranching.sp a - SmoothBranching.sp b‖ ≤ ‖a - b‖) := .of_forall (norm_sp_le (a - b))
  ugrow [p, e, f]

end

/-! ## Phase-space errors -/

variable {e f g : Hy Phase}

/-- Small relative phase-space error. -/
def Alike (d : Dust) (e f : Hy Phase) : Prop :=
  Close d e.1 f.1 ∧ Like d e.2 f.2

namespace Alike

theorem of_eq (nz : Ev (e.2 ≠ 0)) (q : Ev (e = f)) : Alike d e f :=
  ⟨.of_eq (q.mono (congrArg _)), .of_eq nz (q.mono (congrArg _))⟩

theorem refl (nz : Ev (e.2 ≠ 0)) : Alike d e e := .of_eq nz (.of_forall rfl)

theorem left (h : Alike d e f) : Ev (e.2 ≠ 0) := h.2.1

theorem right (h : Alike d e f) : Ev (f.2 ≠ 0) := h.2.ne

theorem mag (h : Alike d e f) : ‖e.2‖ ≐[ly] ‖f.2‖ := h.2.mag

theorem symm (h : Alike d e f) : Alike d f e := ⟨h.1.symm, h.2.symm⟩

theorem trans (h : Alike d e f) (k : Alike d f g) : Alike d e g :=
  ⟨h.1.trans k.1, h.2.trans k.2⟩

theorem err (h : Alike d e f) : d.Has (phaseErr ‖e.2‖ e f) :=
  h.1.val.add h.2.2

theorem of_err (nz : Ev (e.2 ≠ 0)) (q : d.Has (phaseErr ‖e.2‖ e f)) : Alike d e f := by
  refine ⟨q.down ?_, nz, q.down ?_⟩ <;> unfold phaseErr <;> ugrow []

theorem err_at (h : Alike d e f) (m : ‖e.2‖ ≲[ly] r) : d.Has (phaseErr r e f) := by
  refine h.1.val.add (h.2.2.down ?_)
  ugrow [m, nz_iff.mp h.left]

theorem of_err_at (mr : Ev (0 < r)) (m : r ≲[ly] ‖e.2‖)
    (q : d.Has (phaseErr r e f)) : Alike d e f := by
  have nz : Ev (‖e.2‖ ≠ 0) := by ugrow [mr, m]
  refine ⟨q.down ?_, nz_iff.mpr nz, q.down ?_⟩ <;> unfold phaseErr <;> ugrow [mr, m]

theorem rescale (h : Alike d e f) (p : Ev (r ≠ 0)) :
    Alike d (rescale r e) (rescale r f) :=
  ⟨h.1, h.2.smul_same p⟩

theorem normed (h : Alike d e f) : Close d (normed e) (normed f) :=
  h.1.pair h.2.dir

end Alike

section

variable {u v : Hy (V 4)}

theorem Like.dirErr (h : Like d u v) : d.Has (dirErr u v) := h.normalized.val

theorem Dust.Has.axisErr (h : d.Has (dirErr u v)) : d.Has (axisErr u v) :=
  h.of_le (.of_forall (axisErr_nonneg ..)) (.of_forall (axisErr_le_dirErr ..))

end

variable {a b c : Hy Beam}

/-- Small beam gap. No control of sign or magnitude. -/
def Glint (d : Dust) (a b : Hy Beam) : Prop := d.Has (a.gap b)

namespace Glint

theorem val (h : Glint d a b) : d.Has (a.gap b) := h

theorem tiny (h : Glint d a b) : a.gap b ≺[ly] 1 := h.val.tiny

theorem pos (h : Glint d a b) : Close d a.x b.x :=
  h.val.of_le (.of_forall (norm_nonneg _)) (.of_forall (Beam.pos_le_gap ..))

theorem time (h : Glint d a b) : Close d a.time b.time := h.pos.time

theorem axis (h : Glint d a b) : d.Has (axisErr a.k b.k) :=
  h.val.of_le (.of_forall (axisErr_nonneg ..))
    (.of_forall (le_add_of_nonneg_left (norm_nonneg _)))

theorem mk (p : Close d a.x b.x) (k : d.Has (axisErr a.k b.k)) : Glint d a b :=
  p.val.add k

theorem of_eq (e : Ev (a = b)) : Glint d a b :=
  Dust.Has.of_eq_zero (e.mono (by intros; simp_all [Beam.gap_self]))

theorem refl (d) (a : Hy Beam) : Glint d a a := .of_eq (.of_forall rfl)

theorem symm (h : Glint d a b) : Glint d b a :=
  h.val.congr (.of_forall (Beam.gap_comm ..))

theorem trans (h : Glint d a b) (k : Glint d b c) : Glint d a c :=
  (h.val.add k.val).of_le (.of_forall (Beam.gap_nonneg ..)) (.of_forall (Beam.gap_triangle ..))

end Glint

/-! ## Medium -/

theorem sp_cov (g : Met) (t : ℝ) (e : Phase) : sp (cov g t e) = e.2 := sp_wav ..

theorem cov_rescale (g : Met) (t : ℝ) (e : Phase) (r : ℝ) (hr : 0 ≤ r) :
    cov g t (rescale r e) = r • cov g t e := wav_smul _ _ hr

theorem beam_k (g : Met) (t : ℝ) (f : Track) : (f.beam g t).k = cov g t (f t) := rfl

theorem onRay_time (g : Met) (t : ℝ) (e : Phase) : (onRay g t e).time = t := rfl

theorem beam_time (g : Met) (t : ℝ) (f : Track) : (f.beam g t).time = t := rfl

section

variable [Scale] {o : Hy ℝ} {m : Hy Met} (M : Medium o m)
include M

theorem near_step (hs : NearTime o s) (l : Lim (t - s)) : NearTime o t :=
  hs.trans (.of_lim M.ok l)

theorem Alike.cov (hs : NearTime o s) (h : Alike d e f) (st : Close d s t) :
    Like d (cov m s e) (cov m t f) := by
  have mg := M.norm_cov hs h.left
  have lp := M.lip_cov hs (near_step M hs st.symm.real.lim) h.left h.right
  have nz := nz_iff.mp h.left
  refine ⟨nz_iff.mpr (by ugrow [mg, nz]), (st.real.abs.add h.err).down ?_⟩
  ugrow [mg, lp]

theorem Alike.glint (hs : NearTime o s) (h : Alike d e f) (st : Close d s t) :
    Glint d (onRay m s e) (onRay m t f) :=
  .mk (st.tx h.1) (h.cov M hs st).dirErr.axisErr

omit [Scale] M in
private theorem scale_axis (x y : V 4) (hx : 0 < ‖x‖) {z : V 4}
    (hz : z = (‖x‖ / ‖y‖) • y) :
    (axisErr x y = dirErr x y ∧ axisErr x y = ‖x - z‖ / ‖x‖) ∨ axisErr x y = ‖x + z‖ / ‖x‖ := by
  have h : ‖x‖⁻¹ • z = ‖y‖⁻¹ • y := by
    rw [hz, smul_smul, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]
  rw [axisErr, dirErr, ← h, ← smul_sub, ← smul_add, norm_smul, norm_smul, norm_inv, norm_norm,
    ← div_eq_inv_mul, ← div_eq_inv_mul]
  exact (min_choice _ _).imp (fun h => ⟨h, h⟩) id

private theorem restore_axis
    (hs : NearTime o s) (ne : Ev (e.2 ≠ 0)) (nf : Ev (f.2 ≠ 0))
    (h : Glint d (onRay m s e) (onRay m t f)) :
    Ev (axisErr (cov m s e) (cov m t f) = dirErr (cov m s e) (cov m t f)) ∧
    ∃ r : Hy ℝ, Ev (0 < r) ∧ Alike d e (rescale r f) := by
  let u : Hy (V 4) := cov m s e
  let v : Hy (V 4) := cov m t f
  have st : Close d s t := h.time
  have pos : Close d e.1 f.1 := by
    simpa only [onRay, sp_tx] using h.pos.sp
  have ax : d.Has (axisErr u v) := h.axis
  have mu : ‖u‖ ≐[ly] ‖e.2‖ := M.norm_cov hs ne
  have pu : Ev (0 < ‖u‖) := by ugrow [mu, nz_iff.mp ne]
  have pv : Ev (0 < ‖v‖) := by
    have mv : ‖v‖ ≐[ly] ‖f.2‖ := M.norm_cov (near_step M hs st.symm.real.lim) nf
    ugrow [mv, nz_iff.mp nf]
  let r : Hy ℝ := ‖u‖ / ‖v‖
  have pr : Ev (0 < r) := by
    filter_upwards [pu, pv] with i a b using div_pos a b
  have cv : Ev (cov m t (rescale r f) = r • v) := pr.mono (fun q => cov_rescale _ _ _ _ q.le)

  let w : Hy (V 4) := cov m t (rescale r f)
  have sep : ‖u‖ ≲[ly] ‖u + w‖ := by
    refine mu.1.trans (M.sep_cov hs ?_ ne ?_)
    · exact (st.real.abs.add pos.val).tiny
    · filter_upwards [nf, pr] with i a b using smul_ne_zero b.ne' a
  have sc : Ev ((axisErr u v = dirErr u v ∧ axisErr u v = ‖u - w‖ / ‖u‖) ∨
                axisErr u v = ‖u + w‖ / ‖u‖) := by
    filter_upwards [pu, cv] with i hu eq using scale_axis u v hu eq
  rcases ev_or.mp sc with q | q
  · have h : Like d u w :=
      ⟨pu.mono (fun hu => norm_pos_iff.mp hu), ax.congr q.right⟩
    refine ⟨q.left, r, pr, pos, ?_⟩
    simpa only [u, w, sp_cov] using h.sp (by simpa only [u, sp_cov] using mu.1)
  · exfalso
    ugrow [q, ax.tiny, sep, pu]

/-- Restore relative frequency and orientation from beam gap, on a
common branch. -/
theorem Glint.restore
    (hs : NearTime o s) (ne : Ev (e.2 ≠ 0)) (nf : Ev (f.2 ≠ 0))
    (h : Glint d (onRay m s e) (onRay m t f)) :
    ∃ r : Hy ℝ, Ev (0 < r) ∧ Alike d e (rescale r f) := by
  exact (restore_axis M hs ne nf h).2

theorem orient (hs : NearTime o s) (ne : Ev (e.2 ≠ 0)) (nf : Ev (f.2 ≠ 0))
    (h : (onRay m s e).gap (onRay m t f) ≺[ly] 1) :
    Ev (axisErr (cov m s e) (cov m t f) = dirErr (cov m s e) (cov m t f)) :=
  (restore_axis M (d := .fine) hs ne nf h).1

theorem Alike.ray
    (hs : NearTime o s) {r t' : Hy ℝ}
    (h : Alike d e f) (l : Lim (t - s))
    (a : Close d s r) (b : Close d t t') :
    Alike d (ray m s e t) (ray m r f t') := by
  have lim : Lim (t' - r) := by
    simpa only [sub_add_sub_cancel] using
      (b.symm.real.lim.add l).add a.real.lim
  have lp := M.lip_ray hs l lim a.symm.real.lim h.left h.right
  refine .of_err_at (h.left.mono (fun he => norm_pos_iff.mpr he)) (M.freq hs l h.left).2 ?_
  exact ((a.real.abs.add b.real.abs).add h.err).down lp

end

/-! ## Chaining short ray steps -/

/-- A step cost relative to medium `M`, which accounts for the basic
input conditions too. -/
def Step [Scale] {o : Hy ℝ} {m : Hy Met} (_ : Medium o m)
    (d : Dust) (s : Hy ℝ) (e : Hy Phase) (t : Hy ℝ) (f : Hy Phase) : Prop :=
  NearTime o s ∧ Ev (e.2 ≠ 0) ∧ Lim (t - s) ∧ Alike d (ray m s e t) f

namespace Step

variable [Scale] {o : Hy ℝ} {m : Hy Met} {M : Medium o m} (h : Step M d s e t f)

include h

theorem start : NearTime o s := h.1
theorem left : Ev (e.2 ≠ 0) := h.2.1
theorem lim : Lim (t - s) := h.2.2.1
theorem endpoint : Alike d (ray m s e t) f := h.2.2.2

theorem finish : NearTime o t := near_step M h.start h.lim

theorem right : Ev (f.2 ≠ 0) := h.endpoint.right

theorem lives : Ev (Lives m s e t) := M.lives h.start h.finish h.left

theorem freq : ‖f.2‖ ≐[ly] ‖e.2‖ := by
  ugrow [h.endpoint.mag, M.freq h.start h.lim h.left]

theorem err : d.Has (phaseErr ‖e.2‖ (ray m s e t) f) :=
  h.endpoint.err_at (M.freq h.start h.lim h.left).1

theorem dir : Close d (pRay m s e t) (normed f) := h.endpoint.normed

theorem onward (l : Lim (r - t)) :
    Alike d (ray m s e r) (ray m t f r) := by
  have q := h.endpoint.ray M h.finish l (.refl t) (.refl r)
  refine .trans ?_ q
  refine .symm (.of_eq q.left ?_)
  filter_upwards [h.lives, M.lives h.start (near_step M h.finish l) h.left] with i a b
  exact Lives.comp a b

theorem trans (k : Step M d t f r g) : Step M d s e r g :=
  ⟨h.start, h.left, by simpa only [sub_add_sub_cancel] using k.lim.add h.lim,
    (h.onward k.lim).trans k.endpoint⟩

theorem symm : Step M d t f s e := by
  have l : Lim (s - t) := by simpa only [neg_sub] using h.lim.neg
  refine ⟨h.finish, h.right, l, ?_⟩
  simpa only [ray_self] using (h.onward l).symm

theorem rescale (pr : Ev (0 < r)) : Step M d s (rescale r e) t (rescale r f) := by
  have q := h.endpoint.rescale (pr.mono (fun p => p.ne'))
  refine ⟨h.start, ?_, h.lim, (.trans ?_ q)⟩
  · filter_upwards [h.left, pr] with i n p using smul_ne_zero p.ne' n
  · exact .symm (.of_eq q.left (pr.mono fun p => (ray_rescale p).symm))

omit h
variable (M)

theorem of_err (hs : NearTime o s) (nz : Ev (e.2 ≠ 0)) (l : Lim (t - s))
    (err : d.Has (phaseErr ‖e.2‖ (ray m s e t) f)) :
    Step M d s e t f :=
  ⟨hs, nz, l, .of_err_at (nz.mono fun n => norm_pos_iff.mpr n) (M.freq hs l nz).2 err⟩

theorem rest (hs : NearTime o s) (nz : Ev (e.2 ≠ 0)) (q : Close d s t) :
    Step M d s e t e :=
  .of_err M hs nz q.symm.real.lim (q.symm.real.down (M.disp hs q.symm.real.lim nz))

theorem short (hs : NearTime o s) (q : Close d s t) (k : Alike d e f) :
    Step M d s e t f :=
  let h := rest M hs k.left q
  ⟨hs, k.left, h.lim, h.endpoint.trans k⟩

variable {M}
include h

theorem alike (q : Close d s t) : Alike d e f :=
  (rest M h.start h.left q).endpoint.symm.trans h.endpoint

theorem glint (q : Close d s t) : Glint d (onRay m s e) (onRay m t f) :=
  (h.alike q).glint M h.start q

end Step

/-! ## Beats -/

section
open Set

variable [Scale] {o l l' r' : Hy ℝ} {m : Hy Met} {M : Medium o m} {F : Hy Track}

/-- Travel at arbitrary error threshold. -/
structure Beats (M : Medium o m) (d : Dust) (l r : Hy ℝ) (F : Hy Track) : Prop where
  start : NearTime o l
  finish : NearTime o r
  follows : Follows l r F
  step {s t : Hy ℝ} :
    Ev (s ∈ Icc l r) → Ev (t ∈ Icc l r) → Lim (t - s) →
      Step M d s (F s) t (F t)

theorem near_mem (hl : NearTime o l) (hr : NearTime o r) (hs : Ev (s ∈ Icc l r)) :
    NearTime o s := by
  refine hl.trans ?_
  unfold NearTime
  refine Budget.Bound.trans (y := r - l) ?_ (hl.symm.trans hr)
  exact .of_le (hs.mono fun h => sub_nonneg.mpr h.1)
    (hs.mono fun h => sub_le_sub h.2 le_rfl)

namespace Beats
variable (h : Beats M d l r F)

include h

theorem left : Ev (l ∈ Icc l r) := h.follows.left
theorem right : Ev (r ∈ Icc l r) := h.follows.right

theorem near (hs : Ev (s ∈ Icc l r)) : NearTime o s := near_mem h.start h.finish hs

theorem nz (hs : Ev (s ∈ Icc l r)) : Ev ((F s).2 ≠ 0) := (h.follows.ok hs).left

theorem err (hs : Ev (s ∈ Icc l r)) (ht : Ev (t ∈ Icc l r)) (a : Lim (t - s)) :
    d.Has (F.err m s t) := (h.step hs ht a).err

theorem mono (hl : Ev (l ≤ l')) (hlr : Ev (l' ≤ r')) (hr : Ev (r' ≤ r)) :
    Beats M d l' r' F := by
  have f := h.follows.mono hl hlr hr
  have mem {s : Hy ℝ} (hs : Ev (s ∈ Icc l' r')) : Ev (s ∈ Icc l r) := by
    filter_upwards [hl, hr, hs] with i a b c using Icc_subset_Icc a b c
  exact ⟨h.near (mem f.left), h.near (mem f.right), f, fun a b => h.step (mem a) (mem b)⟩

omit h

theorem make (M : Medium o m) (hl : NearTime o l) (hr : NearTime o r)
    (f : Follows l r F)
    (err : ∀ {s t : Hy ℝ}, Ev (s ∈ Icc l r) → Ev (t ∈ Icc l r) → Lim (t - s) →
      d.Has (F.err m s t)) :
    Beats M d l r F :=
  ⟨hl, hr, f, fun a b l =>
    .of_err M (near_mem hl hr a) (f.ok a).left l (err a b l)⟩

include h in
theorem dust {d' : Dust} (le : ∀ {x : Hy ℝ}, d.Has x → d'.Has x) :
    Beats M d' l r F :=
  .make M h.start h.finish h.follows (fun a b l => le (h.err a b l))

include h in
theorem fine : Beats M Dust.fine l r F := h.dust (·.tiny)

theorem travels (h : Beats M Dust.snow l r F) : Travels m l r F :=
  ⟨h.follows, h.start.symm.trans h.finish, fun _ _ => h.err⟩

theorem slow (M : Medium o m) (hl : NearTime o l) (h : Travels m l r F) :
    Beats M Dust.snow l r F :=
  .make M hl (hl.trans h.duration) h.follows (fun a => h.slow a)

variable {p : Hy ℝ} {hp : hh ^ p ≺[sub] 1}

theorem snow (h : Beats M (Dust.fare hp) l r F) : Beats M Dust.snow l r F :=
  h.dust (Dust.fare_snow M.ok hp)

theorem fast (h : Beats M (Dust.fare hp) l r F) : FastBeat m p l r F := fun _ _ => h.err

theorem of_fast (M : Medium o m) (hl : NearTime o l) (hp : hh ^ p ≺[sub] 1)
    (h : Travels m l r F) (k : FastBeat m p l r F) :
    Beats M (Dust.fare hp) l r F :=
  .make M hl (hl.trans h.duration) h.follows (fun a => k a)

end Beats

def gain (r : ℝ) (f : Track) : Track := fun s => rescale r (f s)

theorem Beats.rescale (h : Beats M d l r F) (ps : Ev (0 < s)) :
    Beats M d l r (gain s F) := by
  refine ⟨h.start, h.finish, ?_, fun a b l => (h.step a b l).rescale ps⟩
  filter_upwards [h.follows, ps] with i f p
  exact ⟨f.1, fun x hx => ⟨smul_ne_zero p.ne' (f.2 x hx).1, (f.2 x hx).2⟩⟩

/-! ## Splicing -/

variable {u v : Hy ℝ}

omit [Scale] in
theorem lim_swap (h : Lim (u - v)) : Lim (v - u) := by simpa only [neg_sub] using h.neg

omit [Scale] in
theorem lim_join (h : Lim (s - u)) (k : Lim (t - s)) : Lim (t - u) := by
  simpa only [sub_add_sub_cancel] using k.add h

omit [Scale] in
theorem lim_split (a : Ev (u ≤ r)) (b : Ev (l' ≤ v)) (h : Lim (l' - r)) (k : Lim (v - u)) :
    Lim (r - u) ∧ Lim (v - l') := by
  have g : Lim ((r - u) + (v - l')) := by
    exact Budget.Bound.trans (.of_abs_le (.of_forall (by
      intro; rw [show (r - u) + (v - l') = (v - u) + (r - l') by abel])))
      (k.add (lim_swap h))
  have nu := a.mono (fun h => sub_nonneg.mpr h)
  have nv := b.mono (fun h => sub_nonneg.mpr h)
  exact ⟨Budget.Bound.trans (.of_le nu (nv.mono le_add_of_nonneg_right)) g,
    Budget.Bound.trans (.of_le nv (nu.mono le_add_of_nonneg_left)) g⟩

variable {G : Hy Track}

private theorem relay (f : Beats M d l r F) (g : Beats M d l' r' G)
    (j : Step M d r (F r) l' (G l')) (hu : Ev (u ∈ Icc l r)) (hv : Ev (v ∈ Icc l' r'))
    (k : Lim (v - u)) :
    Step M d u (F u) v (G v) :=
  let w := lim_split hu.right hv.left j.lim k
  (f.step hu f.right w.1).trans (j.trans (g.step g.left hv w.2))

theorem Step.retime (h : Step M d u e v f) (a : Close d s u) (b : Close d t v)
    {e' f' : Hy Phase} (x : Ev (e' = e)) (y : Ev (f' = f)) : Step M d s e' t f' :=
  (Step.short M h.start a.symm (.of_eq h.left (x.mono Eq.symm))).symm.trans
    (h.trans (Step.short M h.finish b.symm (.of_eq h.right (y.mono Eq.symm))))

theorem Beats.union (f : Beats M d l r F) (g : Beats M d l' r' G)
    (j : Step M d r (F r) l' (G l')) (lr : Ev (l ≤ r')) (H : Hy Track)
    (each : ∀ s : Hy ℝ, Ev (s ∈ Icc l r') →
      ∃ u : Hy ℝ, Close d s u ∧
        ((Ev (u ∈ Icc l r) ∧ Ev (H s = F u)) ∨ (Ev (u ∈ Icc l' r') ∧ Ev (H s = G u)))) :
    Beats M d l r' H := by
  refine ⟨f.start, g.finish, ?_, ?_⟩
  · rw [Follows, ev_and, ev_forall]
    refine ⟨lr, fun s => ev_imp.mpr fun hs => ?_⟩
    obtain ⟨u, -, a|a⟩ := each s hs
    · filter_upwards [a.2, f.follows.ok a.1] with i b c
      unfold Track.Ok; rw [b]; exact c
    · filter_upwards [a.2, g.follows.ok a.1] with i b c
      unfold Track.Ok; rw [b]; exact c
  · intro s t hs ht k
    obtain ⟨u, a, x⟩ := each s hs
    obtain ⟨v, b, y⟩ := each t ht
    have w : Lim (v - u) := lim_join (lim_join a.real.lim k) b.symm.real.lim
    rcases x with x|x <;> rcases y with y|y
    · exact (f.step x.1 y.1 w).retime a b x.2 y.2
    · exact (relay f g j x.1 y.1 w).retime a b x.2 y.2
    · exact (relay f g j y.1 x.1 (lim_swap w)).symm.retime a b x.2 y.2
    · exact (g.step x.1 y.1 w).retime a b x.2 y.2

/-- Spliced with positive frequency rescaling on the suffix. Away
from the cut the identities have no error at all. -/
def Spliced (l r : ℝ) (F : Track) (l' r' : ℝ) (G : Track) (x : ℝ) (H : Track) : Prop :=
  0 < x ∧ H l = F l ∧ H r' = gain x G r' ∧
  (∀ s < min r l', H s = F s) ∧ (∀ s, max r l' < s → H s = gain x G s)

theorem Beats.splice (f : Beats M d l r F) (g : Beats M d l' r' G)
    (h : Glint d (F.beam m r) (G.beam m l')) (lr : Ev (l < r')) :
    ∃ (x : Hy ℝ) (H : Hy Track), Beats M d l r' H ∧ Ev (Spliced l r F l' r' G x H) := by
  have q : Close d r l' := h.time
  obtain ⟨x, p, alike⟩ := h.restore M f.finish (f.nz f.right) (g.nz g.left)
  have j : Step M d r (F r) l' (gain x G l') := .short M f.finish q alike
  let H : Hy Track := fun s => if s ≤ l ∨ s < l' then F (min s r) else gain x G s
  refine ⟨x, H, f.union (g.rescale p) j (lr.mono le_of_lt) H ?_, ?_⟩
  · intro s hs
    by_cases a : Ev (s ≤ l ∨ s < l')
    · refine ⟨min s r, ?_, .inl ⟨?_, a.mono fun b => ite_eq_left b⟩⟩
      · refine Close.of_real (q.symm.real.of (.of_abs_le ?_))
        filter_upwards [a, f.follows.le] with i hi e
        rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left ..))]
        rcases le_total s r with h|h
        · rw [min_eq_left h, sub_self]
          exact abs_nonneg _
        · rw [min_eq_right h]
          exact hi.elim
            (fun a => (sub_nonpos.mpr (a.trans e)).trans (abs_nonneg _))
            (fun a => (sub_le_sub a.le le_rfl).trans (le_abs_self _))
      · filter_upwards [hs, f.follows.le] with i hi e using
          ⟨le_min hi.1 e, min_le_right ..⟩
    · replace a := ev_not.mpr a
      refine ⟨s, .refl _, .inr ⟨?_, a.mono fun b => ite_eq_right b⟩⟩
      filter_upwards [hs, a] with i hi b using
        ⟨le_of_not_gt (fun v => b (.inr v)), hi.2⟩
  · filter_upwards [p, lr, f.follows.le, g.follows.le] with i p h a b
    refine ⟨p, ?_, ?_, ?_, ?_⟩
    · simp [H, min_eq_left a]
    · exact ite_eq_right (not_or.mpr ⟨not_le.mpr h, not_lt.mpr b⟩)
    · intro s hs
      obtain ⟨x,y⟩ := lt_min_iff.mp hs
      simp [H, y, min_eq_left x.le]
    · intro s hs
      obtain ⟨x,y⟩ := max_lt_iff.mp hs
      exact ite_eq_right (not_or.mpr ⟨not_le.mpr (a.trans_lt x), not_lt.mpr y.le⟩)

end

/-! ## From unit steps -/

section
open scoped Ultra.LocalTactic
open Set

private theorem lim_covers (h : Lim t) : ∃ n : Hy ℕ, Std YY n ∧ Ev (t ≤ n) := by
  obtain ⟨C, hC, e⟩ := (ly).bound_one.mp h
  refine ⟨⌈C⌉₊, hC.map _, ?_⟩
  filter_upwards [e] with i hi
  exact (le_abs_self _).trans (hi.trans (Nat.le_ceil _))

variable [Scale] {o l : Hy ℝ} {m : Hy Met} {F : Hy Track}

theorem Beats.of_unit (M : Medium o m) (ld : Local YY d.Has)
    (hl : NearTime o l) (hr : NearTime o r) (f : Follows l r F)
    (h : ∀ s t : Hy ℝ, Ev (s ∈ Icc l r) → Ev (t ∈ Icc l r) → Ev (|t - s| ≤ 1) →
      d.Has (F.err m s t)) :
    Beats M d l r F := by
  have unit (s t : Hy ℝ) (a : Ev (s ∈ Icc l r)) (b : Ev (t ∈ Icc l r)) (c : Ev (|t - s| ≤ 1)) :
      Step M d s (F s) t (F t) :=
    .of_err M (near_mem hl hr a) (f.ok a).left (by unfold Lim; ugrow [c]) (h s t a b c)
  let P (n : Hy ℕ) := ∀ s t : Hy ℝ, Ev (s ∈ Icc l r) → Ev (t ∈ Icc l r) →
    Ev (s ≤ t) → Ev (t - s ≤ n) → Step M d s (F s) t (F t)
  have loc : Local YY P := by show_local [ld]
  have ind : ∀ n : Hy ℕ, Std YY n → P n := by
    refine loc.induction (fun s t a b c d => unit s t a b ?_) ?_
    · filter_upwards [c,d] with i c d
      rw [abs_of_nonneg (sub_nonneg.mpr c)]
      exact d.trans (by simp)
    · intro n _ ih s t a b c d
      by_cases k : Ev (|t - s| ≤ 1)
      · exact unit s t a b k
      have e : Ev (s + 1 ≤ t) := by
        filter_upwards [c, ev_not.mpr k] with i c k
        rw [abs_of_nonneg (sub_nonneg.mpr c)] at k
        exact le_sub_iff_add_le'.mp (le_of_not_ge k)
      have m : Ev (s + 1 ∈ Icc l r) := by
        filter_upwards [a,b,e] with i a b e
        exact ⟨a.1.trans (le_add_of_nonneg_right zero_le_one), e.trans b.2⟩
      refine (unit _ _ a m (.of_forall (by simp))).trans (ih _ _ m b e ?_)
      filter_upwards [d] with i d
      simpa only [← sub_sub, sub_le_iff_le_add, Nat.cast_add, Nat.cast_one] using d
  refine ⟨hl, hr, f, ?_⟩
  intro s t a b k
  by_cases e : Ev (s ≤ t)
  · obtain ⟨n, h, i⟩ := lim_covers k
    exact ind n h s t a b e i
  · obtain ⟨n, h, i⟩ := lim_covers (lim_swap k)
    exact (ind n h t s b a ((ev_not.mpr e).mono le_of_not_ge) i).symm

end

/-! ## Comparing media -/

section
variable [Scale] {o l : Hy ℝ} {m n : Hy Met}

/-- Through a specified error threshold. -/
structure Meet (d : Dust) (o : Hy ℝ) (m n : Hy Met) : Prop where
  cov {s : Hy ℝ} {e : Hy Phase} :
    NearTime o s → Ev (e.2 ≠ 0) → Like d (cov m s e) (cov n s e)
  ray {s t : Hy ℝ} {e : Hy Phase} :
    NearTime o s → Ev (e.2 ≠ 0) → Lim (t - s) →
      Alike d (ray m s e t) (ray n s e t)

namespace Meet

theorem of_mediumNear (M : Medium o m) {p : Hy ℝ} (h : MediumNear o m n p)
    (fit : ∀ {x : Hy ℝ}, x ≲[sub] hh ^ p → d.Has x) :
    Meet d o m n where
  cov hs nz := by
    have f := M.norm_cov hs nz
    refine ⟨nz_iff.mpr (by ugrow [f, nz_iff.mp nz]), (fit (h.cov hs nz)).down ?_⟩
    ugrow [f]
  ray hs nz l :=
    .of_err_at (nz.mono fun n => norm_pos_iff.mpr n) (M.freq hs l nz).2
      (fit (h.ray hs l nz))

theorem symm (x : Meet d o m n) : Meet d o n m :=
  ⟨fun a b => (x.cov a b).symm, fun a b c => (x.ray a b c).symm⟩

theorem glint (x : Meet d o m n) (a : NearTime o s) (b : Ev (e.2 ≠ 0)) :
    Glint d (onRay m s e) (onRay n s e) :=
  .mk (.of_eq (.of_forall (by intro; rfl))) (x.cov a b).dirErr.axisErr

end Meet

variable {M : Medium o m} {F : Hy Track}

theorem Step.switch (N : Medium o n) (h : Step M d s e t f) (x : Meet d o m n) :
    Step N d s e t f :=
  ⟨h.start, h.left, h.lim, (x.ray h.start h.left h.lim).symm.trans h.endpoint⟩

theorem Beats.switch (N : Medium o n) (h : Beats M d l r F) (x : Meet d o m n) :
    Beats N d l r F :=
  ⟨h.start, h.finish, h.follows, fun a b c => (h.step a b c).switch N x⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

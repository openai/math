module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Halo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VPrice

/-!
# Motion and chord estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section
open SmoothBranching
open scoped SmoothBranching.Ultra.Grow SmoothBranching.Ultra.VPrice

open Set Filter SmoothBranching.Ultra SmoothBranching.Stat
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

open SmoothBranching.Stat.Freq (N)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An internal path and velocity on the unit interval. -/
def Run (f v : Hy (ℝ → E)) : Prop := Ev (Rate band f v)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma gap_fst (x y : Hy (E × F)) : ‖x.1 - y.1‖ ≲ ‖x - y‖ := by
  change ‖(x - y).1‖ ≲ ‖x - y‖
  vgrow []

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma gap_snd (x y : Hy (E × F)) : ‖x.2 - y.2‖ ≲ ‖x - y‖ := by
  change ‖(x - y).2‖ ≲ ‖x - y‖
  vgrow []

namespace Run

variable {f f' v v' : Hy (ℝ → E)}
variable {b : Budget} {r s t : Hy ℝ}

lemma ev (h : Run f v) : Ev (Rate band f v) := h

lemma cont (h : Run f v) : Ev (ContinuousOn f band) :=
  h.ev.mono fun h => h.cont

lemma sub (h : Run f v) (h' : Run f' v') :
    Run (fun t => f t - f' t) (fun t => v t - v' t) :=
  h.ev.mp (h'.ev.mono fun h' h => h.sub h')

lemma line (x : Hy E) : Run (fun t => t • x) (fun _ => x) := Ev.of_forall (Rate.line x)

lemma witness (h : Run f v) (hs : Ev (s ∈ band)) (ht : Ev (t ∈ band)) :
    ∃ u : Hy ℝ, Ev (u ∈ band) ∧ ‖f t - f s‖ ≲ ‖v u‖ := by
  obtain ⟨u, hu⟩ := ev_exists.mp
    (((h.ev.and hs).and ht).mono fun hh => hh.1.1.witness (convex_Icc ..) hh.1.2 hh.2)
  exact ⟨u, hu.left, by vgrow [hu.right, band_bound hs, band_bound ht]⟩

lemma bound (h : Run f v) (hs : Ev (s ∈ band)) (ht : Ev (t ∈ band))
    (hv : ∀ u : Hy ℝ, Ev (u ∈ band) → ‖v u‖ ≲[b] r) :
    ‖f t - f s‖ ≲[b] r := by
  obtain ⟨u, hu, w⟩ := h.witness hs ht
  exact Budget.Bound.trans (b.of_bound w) (hv u hu)

lemma fst {f v : Hy (ℝ → E × F)} (h : Run f v) :
    Run (fun t => (f t).1) (fun t => (v t).1) :=
  h.ev.mono fun h => h.fst

lemma chord (h : Run f v) (ht : Ev (t ∈ band)) {x : Hy E}
    (hv : ∀ u : Hy ℝ, Ev (u ∈ band) → ‖v u - x‖ ≲[b] r) :
    ‖f t - (f 0 + t • (f 1 - f 0))‖ ≲[b] r := by
  have err {s : Hy ℝ} (hs : Ev (s ∈ band)) :
      ‖f s - f 0 - s • x‖ ≲[b] r := by
    simpa only [zero_smul, sub_zero, sub_right_comm] using
      (h.sub (line x)).bound ev_band_zero hs hv
  have e : Ev (f t - (f 0 + t • (f 1 - f 0)) =
      (f t - f 0 - t • x) - t • (f 1 - f 0 - x)) := .of_forall (by
    intro i
    rw [smul_sub t _ x, sub_sub_sub_cancel_right, sub_add_eq_sub_sub])
  refine (Budget.Bound.norm_ev_eq e).trans ((err ht).norm_sub ?_)
  have e := err ev_band_one
  simp only [one_smul] at e
  vgrow [e, band_bound ht]

end Run
end

variable {U : Set (V 3)} {a : Hy G}

namespace Site

variable {x y : Hy State}

lemma bound (h : Site U a x) : ‖x‖ ≲ 1 := by
  vgrow [h.point.finite, h.finite]

lemma nz (h : Site U a x) : Ev (x.2 0 0 ≠ 0) :=
  h.nondeg.2.nz (.of_forall one_ne_zero)

lemma lapse_order (h : Site U a x) : lapse x.2 ≐ 1 := by
  unfold lapse
  ugrow [h.nondeg]

lemma lapse_diff {a' : Hy G} (h : Site U a x) (k : Site U a' y) :
    ‖lapse x.2 - lapse y.2‖ ≲ ‖x - y‖ := by
  have swap : Ev (‖lapse x.2 - lapse y.2‖ = ‖lapse y.2 - lapse x.2‖) := .of_forall (norm_sub_rev ..)
  have e : Ev (lapse y.2 - lapse x.2 = (x.2 0 0 - y.2 0 0) / (y.2 0 0 * x.2 0 0)) :=
    (k.nz.and h.nz).mono fun m => inv_sub_inv m.1 m.2
  have w : Ev (‖x.2 0 0 - y.2 0 0‖ ≤ ‖x.2 - y.2‖) :=
    .of_forall ((Matrix.norm_le_iff (norm_nonneg (x.2 - y.2))).mp le_rfl 0 0)
  ugrow [swap, w, gap_snd x y, e, h.nondeg, k.nondeg]

lemma velocity_gap (h : Site U a x) (k : Site U a y) :
    ‖(field a x).1 - (field a y).1‖ ≲ ‖x - y‖ := by
  change ‖lapse x.2 • x.2.col 0 - lapse y.2 • y.2.col 0‖ ≲ ‖x - y‖
  mvgrow! [h.lapse_order, h.lapse_diff k, k.finite, gap_snd x y]

end Site

variable [Freq]

/-- Sub-power field bounds at sites. -/
def FieldBound (U : Set (V 3)) (a : Hy G) :=
  ∀ {x : Hy State}, Site U a x → ‖field a x‖ ≲ₛ 1

lemma Corrector.fieldBound {g : G} {S : Hy (State → Screen)}
    (c : Corrector U g a S) : FieldBound U a := @c.field_bound

namespace Step

variable {d : Hy ℝ} {z : Hy (ℝ → State)} (h : Step U a d z)
include h

lemma run : Run z (fun t => d • field a (z t)) := h.ode

lemma start : Site U a (z 0) := h.site 0 ev_band_zero
lemma stop : Site U a (z 1) := h.site 1 ev_band_one

lemma time_diff : Ev (((z 1).1 - (z 0).1) 0 = d) := by
  have nz : Ev (∀ t ∈ band, (z t).2 0 0 ≠ 0) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => (h.site t ht).nz
  filter_upwards [h.run.fst.ev, nz] with i hi ne
  have r : Rate band (fun t => (z t).1 0) (fun _ => d) :=
    (hi.apply 0).eq fun t ht => by
      change d * (((z t).2 0 0)⁻¹ * (z t).2 0 0) = d
      rw [inv_mul_cancel₀ (ne t ht), mul_one]
  simpa only [Pi.sub_apply, sub_zero, one_smul] using
    r.straight d (convex_Icc ..) band_zero band_one

variable (b : FieldBound U a) {s t : Hy ℝ}
include b

lemma gap (ht : Ev (t ∈ band)) (hs : Ev (s ∈ band)) : ‖z t - z s‖ ≲ₛ d :=
  h.run.bound hs ht fun u hu => by vgrow [b (h.site u hu)]

lemma move (ht : Ev (t ∈ band)) : ‖z t - z 0‖ ≲ₛ d :=
  h.gap b ht ev_band_zero

lemma chord_short : Short ‖(z 1).1 - (z 0).1‖ := by
  apply h.short.of_same
  constructor
  · exact (subpow.of_bound (gap_fst ..)).trans (h.move b ev_band_one)
  · mvgrow [h.time_diff]

lemma chord_gap (ht : Ev (t ∈ band)) :
    ‖(z t).1 - ((z 0).1 + t • ((z 1).1 - (z 0).1))‖ ≺ₛ N⁻¹ := by
  refine Budget.Bound.trans_strict (h.run.fst.chord (x := d • (field a (z 0)).1) ht ?_) h.short.sq
  intro u hu
  change ‖d • (field a (z u)).1 - d • (field a (z 0)).1‖ ≲ₛ d ^ 2
  simp only [← smul_sub]
  vgrow [(h.site u hu).velocity_gap h.start, h.move b hu]

end Step

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic

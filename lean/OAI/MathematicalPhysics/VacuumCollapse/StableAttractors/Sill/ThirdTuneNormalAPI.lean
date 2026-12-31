module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Lift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneCalm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Mount.SeatLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Extensions.Filter.Tendsto -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarLabels -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterLabel

/-!
# Labeling on normal gates

Low-frequency calculus, including inversion near the gate. "Near" here is ordinary
infinitesimal proximity. No accuracy of the chart beyond `Normal` is needed here;
we use first-order normality for the phase Hessian. Key regular maps are the coordinate
chart itself and the labels on its launch slice (`Ready.labels`). All estimates are in
terms of abstract good gate data (not their construction).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill

set_option autoImplicit false
noncomputable section

open Ep (K H)
open scoped Accelerate -- internal

public section
open scoped Dominance

section Inverse

variable {n : ℕ}

/-- Map with controlled local inverse at a point. -/
structure Regular (f : ℋ (X n → X n)) (x : ℋ (X n)) : Prop where
  drift {y : ℋ (X n)} : Cv (y - x) 0 → ordinary.Drift ⊤ f y 1 1
  det : ordinary.Dom (1 : ℋ ℝ) (jac f x).det

namespace Regular

variable {f : ℋ (X n → X n)} {x y : ℋ (X n)} (h : Regular f x)
include h

-- begin internal

private theorem calm : Calm f x := fun _ => h.drift

private theorem chart {r : ℋ ℝ} (hr : Cv r 0) (hr' : Ev (r ≠ 0)) :
    ordinary.IsChart ⊤ f x 1 r := by
  refine ⟨le_top, Ev.all one_ne_zero, hr', ?_, ?_, ?_⟩
  · dominance only [cv_zero_iff.mp hr]
  · intro z hz
    simpa using! h.drift (hz.cv_zero hr)
  · have d := mat_inverse h.calm.jac_val h.det
    refine ⟨(jac f x).inv.clm, d.clm Mat.clmEquiv.toContinuousLinearMap, ?_⟩
    have hn : Ev ((jac f x).det ≠ 0) := by dominance only [h.det]
    evt [hn] with hn
    have left : Function.LeftInverse (jac f x).inv.clm (fderiv ℝ f x) := by
      intro v; rw [← jac_mv, Mat.clm_apply, Mat.inv_mv_mv hn]
    have right : Function.LeftInverse (fderiv ℝ f x) (jac f x).inv.clm := by
      intro v; rw [← jac_mv, Mat.clm_apply, Mat.mv_inv_mv hn]
    exact ⟨left, right.injective⟩

-- end internal

theorem near (hy : Cv (y - x) 0) : Cv (f y - f x) 0 := /-impl-/
  h.calm.near hy

theorem at_of (hy : Cv (y - x) 0) : Regular f y := /-impl-/ by
  exact ⟨fun hz => h.drift (Near.trans hz hy),
    det_near h.calm.jac_val (h.calm.shift hy).jac_val (h.calm.jac.near hy) h.det⟩

theorem left_germ (hy : Cv (y - x) 0) :
    Ev (nearestInv f x ∘ f =ᶠ[nhds y] id) := /-impl-/ by
  obtain ⟨r, hr, hr', hd⟩ := near_radius hy
  exact (h.chart hr hr').left_germ hd

theorem right_germ (hy : Cv (y - f x) 0) :
    Ev (f ∘ nearestInv f x =ᶠ[nhds y] id) := /-impl-/ by
  obtain ⟨r, hr, hr', hd⟩ := near_radius hy
  exact (h.chart hr hr').right_germ hd

theorem inv_near (hy : Cv (y - f x) 0) :
    Cv (nearestInv f x y - x) 0 := /-impl-/ by
  obtain ⟨r, hr, hr', hd⟩ := near_radius hy
  exact ((h.chart hr hr').right_near hd).1.cv_zero hr

theorem left (hy : Cv (y - x) 0) :
    Ev (nearestInv f x (f y) = y) := /-impl-/
  (h.left_germ hy).mono fun e => e.eq_of_nhds

theorem right (hy : Cv (y - f x) 0) :
    Ev (f (nearestInv f x y) = y) := /-impl-/
  (h.right_germ hy).mono fun e => e.eq_of_nhds

theorem inv : Regular (nearestInv f x) (f x) := /-impl-/ by
  have cal : Calm (nearestInv f x) (f x) := by
    intro y hy
    obtain ⟨r, hr, hr', hd⟩ := near_radius hy
    simpa using! (h.chart hr hr').inv hd
  refine ⟨fun hy => cal hy, det_left_inv h.calm.jac_val ?_⟩
  evt [h.left Near.refl, h.right_germ Near.refl, h.calm.here.uc.diff le_top,
    cal.here.uc.diff le_top] with a b c d
  have e := jac_congr b
  rw [jac_comp _ d, a, jac_id] at e
  · exact e
  · rwa [a]

/-- Two regular maps agreeing modulo d to all orders, with near centers, have
inverse charts also agreeing modulo d to all orders. Compare f⁻¹ ∘ f ∘ g⁻¹ and f⁻¹ ∘ g ∘ g⁻¹. -/
theorem close_inv {g : ℋ (X n → X n)} {x' : ℋ (X n)} (hg : Regular g x')
    {d : ℋ ℝ} (hd : Cv d 0) (hx : Cv (x' - x) 0)
    (hfg : ∀ {z : ℋ (X n)}, Cv (z - x) 0 → ordinary.Sym ⊤ (f - g) z 1 d)
    (hy : Cv (y - f x) 0) :
    ordinary.Sym ⊤ (nearestInv f x - nearestInv g x') y 1 d := /-impl-/ by
  have cal := h.inv.calm
  have gx : Near (f x) (g x') :=
    Near.trans ((hfg Near.refl).val.cv_zero hd) (hg.near (Near.symm hx))
  have hy' := Near.trans hy gx
  have v := hg.inv.calm hy'
  have hz' := hg.inv_near hy'
  have hz := Near.trans hz' hx
  have a := (cal.shift (h.near hz)).comp_sub (h.drift hz) (hg.drift hz') (hfg hz) hd
  have b := a.comp v.fits_one
  apply b.neg.congr
  evt [h.left_germ hz, hg.right_germ hy', v.uc.diff le_top] with left right der
  filter_upwards [left.comp_tendsto der.continuousAt, right] with t ht e
  simp only [Function.comp_apply, id_eq, Pi.sub_apply] at ht e ⊢
  rw [ht, e, neg_sub]

end Regular

end Inverse

section Shift
variable (s : Sill) (d : ℝ) (L : Label)

theorem time_shift : (s.shift d).time = s.time + d := /-impl-/ by
  simp [time, shift]

theorem coframe_shift : (s.shift d).coframe = s.coframe := /-impl-/ by
  apply Mat.ext_mv; intro v
  simp [coframe, shift, jac_mv, sub_eq_add_neg, fderiv_comp_add_right]

theorem center_shift : (s.shift d).center L = s.center L := /-impl-/ by
  simp only [center, cov, coframe_shift]
  simp [shift]

variable [Epoch] [Cur] (c : Chirp)

theorem labels_shift : (s.shift d).labels L c = s.labels L c := /-impl-/ by
  funext x
  have e : (s.shift d).coords ((s.shift d).slice x) = s.coords (s.slice x) := by
    simp only [slice, time_shift]
    simp [shift, ← X.cons_sub]
  simp [labels, nominal, plane, e]

theorem position_shift : (s.shift d).position L c = s.position L c := /-impl-/ by
  simp only [position, labels_shift]; simp [shift]

theorem pose_shift : (s.shift d).pose L c = s.pose L c := /-impl-/ by
  funext; simp [pose, position_shift, labels_shift]

end Shift

/-- Port-adapted spacetime frame at the gate. -/
@[expose] def frame (s : Sill) (L : Label) : Mat 4 := s.coframe.inv.mm L.frame

variable {s t : ℋ Sill} {g g' : ℋ (X 4 → Mat 4)} {d : ℋ ℝ}

theorem Close.shift (h : Close s t d) (r : ℋ ℝ) :
    Close (s.shift r) (t.shift r) d := /-impl-/ by
  refine ⟨h.small, ?_, ?_, ?_⟩
  · simpa only [time_shift] using h.time.mono (fun e => congrArg (· + r) e)
  · simpa [Sill.shift] using h.dx
  · intro z hz
    have v : Cv (z + -X.cons r 0 - s.x) 0 := by
      simpa only [Sill.shift, ← sub_eq_add_neg, sub_sub, add_comm] using hz
    exact (h.coords v).translate

namespace Solid

variable (h : Solid s g)
include h

theorem factor_cv {z : ℋ (X 4)} (hz : Cv (z - s.x) 0) :
    Cv (s.omega z ^ 2) 1 := /-impl-/ by
  have om : Calm s.omega s.x := fun _ n => (h.omega n).drift
  have a : Cv (s.omega s.x) 1 := cv_const.congr_ev (h.normal.mono fun w => w.omega.symm)
  simpa using ((om.near hz).add a).pow 2

-- begin internal

private theorem centered : Near (s.coords s.x) 0 := .of_eq (h.normal.mono fun h => h.center)

private theorem calm : Calm s.coords s.x := fun _ hx => (h.coords hx).drift

-- end internal

theorem regular : Regular s.coords s.x := /-impl-/ by
  refine ⟨fun hx => h.calm hx, ?_⟩
  obtain ⟨_, _, fr, _, a⟩ := h.limit_frame
  exact lower_cv (cv_det a) fr.det_ne

theorem inv : Regular s.inv 0 := /-impl-/
  h.regular.inv.at_of h.centered.symm

theorem left {x : ℋ (X 4)} (hx : Cv (x - s.x) 0) : Ev (s.inv (s.coords x) = x) := /-impl-/
  h.regular.left hx

theorem right {y : ℋ (X 4)} (hy : Cv y 0) : Ev (s.coords (s.inv y) = y) := /-impl-/
  h.regular.right ((near_zero.mpr hy).trans h.centered.symm)

theorem coframe : ordinary.Dom s.coframe 1 := /-impl-/
  h.calm.jac_val

theorem coframe_inv : ordinary.Dom s.coframe.inv 1 := /-impl-/
  mat_inverse h.coframe h.regular.det

theorem close_coframe (ht : Solid t g') (hd : Close s t d) :
    ordinary.Dom (s.coframe - t.coframe) d := /-impl-/ by
  have hn : Near s.x t.x := hd.dx.cv_zero hd.small
  have u := (sym_jac_sub h.calm.here (ht.calm hn) (hd.coords Near.refl)).val
  have v := ht.calm.jac.lip hn hd.dx
  exact (u.add v).congr (Ev.all (by intro; exact sub_add_sub_cancel ..))

end Solid

namespace Ready
open Extensions

variable [Epoch] {L : ℋ Label} {c : ℋ Chirp}
variable {x y : ℋ (X 3)}
variable (h : Ready s g L c)
include h

-- begin internal

private theorem limit : ∃ l : Label, l.Ok ∧ Cv L l := by
  obtain ⟨C, hC, slot⟩ := h.slot_range
  obtain ⟨l, hl, h⟩ := exists_cv_mem (Kit.Mount.slot_compact hC) slot
  exact ⟨l, hl.1, h⟩

private theorem limits :
    ∃ S : Kit.Seat, ∃ G₀ l, Coframe G₀ S.A ∧ Label.Ok l ∧
      Cv (s.frame L) (S.frame l) ∧ Cv (s.center L).2 (S.center l).2 := by
  obtain ⟨l, ok, c⟩ := h.limit
  obtain ⟨G₀, A, fr, _, a⟩ := h.limit_frame
  let S : Kit.Seat := ⟨0, A⟩
  let T : ℋ Kit.Seat := s.asSeat
  exact ⟨S, G₀, l, fr, ok, Kit.Mount.frame_limit (c := S) (c' := @T) fr ok a c,
    Kit.Mount.center_limit (c := S) (c' := @T) a c⟩

-- end internal

/-- Same port up to eventual equality. -/
theorem port_congr {M : ℋ Label} {c' : ℋ Chirp}
    (hl : Ev (L = M)) (hc : Ev (c = c')) : Ready s g M c' := /-impl-/ by
  obtain ⟨C, hC, slot⟩ := h.slot_range
  exact ⟨h.toSolid, ⟨C, hC, by evt [slot, hl]; rwa [← hl]⟩,
    fun _ hy => (h.weak hy).congr (by evt [hc]; rw [hc])⟩

theorem proj : ordinary.Dom L.proj 1 := /-impl-/ by
  obtain ⟨_, _, c⟩ := h.limit
  exact (c.post Label.continuous_proj.continuousAt).dom

theorem label_cov : ordinary.Dom L.cov 1 := /-impl-/ by
  obtain ⟨_, _, c⟩ := h.limit
  exact (c.post Label.continuous_cov.continuousAt).dom

theorem plane {z : ℋ (X 4)} (hz : Cv (z - s.x) 0) :
    ordinary.Sym ⊤ (s.plane L) z 1 1 := /-impl-/
  sym_mv h.proj (h.coords hz)

theorem nominal {z : ℋ (X 4)} (hz : Cv (z - s.x) 0) :
    ordinary.Sym ⊤ (s.nominal L c) z 1 1 := /-impl-/ by
  have u := h.plane hz
  exact u.add (((h.weak.correction u.val).mono tiny.dom).comp u.drift.fits_one)

theorem frame : ordinary.Dom (s.frame L) 1 := /-impl-/ by
  obtain ⟨_, _, _, _, _, w, _⟩ := h.limits; exact w.dom

/-- The carrier vector transported through coframes has a limit with positive time
component as long as the coframe limit is good. -/
theorem ray_limit {g₀ A₀ : Mat 4} {A : ℋ (Mat 4)} (fr : Coframe g₀ A₀) (ha : Cv A A₀) :
    ∃ v, Cv (A.inv.mv L.ray) v ∧ 0 < v 0 := /-impl-/ by
  obtain ⟨l, ok, c⟩ := h.limit
  let S : Kit.Seat := ⟨0, A₀⟩
  exact ⟨S.A.inv.mv l.ray,
    (ha.mat_inv fr.det_ne).mv (c.post Label.continuous_ray.continuousAt),
    by rw [← S.first]; exact S.frame_time fr ok⟩

/-- Time component of the carrier vector in cylinder coordinates. -/
theorem rate :
    K.Mag 0 (s.coframe.inv.mv L.ray 0) ∧ Ev (0 < s.coframe.inv.mv L.ray 0) := /-impl-/ by
  obtain ⟨_, _, fr, _, a⟩ := h.limit_frame
  obtain ⟨_, c, hp⟩ := h.ray_limit fr a
  have ht := cv_at c 0
  exact ⟨by dominance only [ht.dom, lower_cv ht hp.ne'], ht.ev (lt_mem_nhds hp)⟩

theorem center_cov : ordinary.Dom (s.center L).2 1 := /-impl-/ by
  obtain ⟨_, _, _, _, _, _, w⟩ := h.limits; exact w.dom

theorem center_lower : ordinary.Dom (1 : ℋ ℝ) ‖(s.center L).2‖ := /-impl-/ by
  obtain ⟨S, _, _, a, b, _, w⟩ := h.limits
  exact lower_cv w.norm (norm_ne_zero_iff.mpr (len_pos.mp (S.freq_pos a b)))

-- begin internal

private theorem lab (hx : Near x (X.tail s.x)) :
    ordinary.Drift ⊤ (s.labels L c) x 1 1 :=
  ((h.nominal (near_slice hx)).comp drift_slice.fits_one).drift

private theorem wall : ordinary.Sym ⊤ (s.plane L ∘ s.slice) (X.tail s.x) 1 1 :=
  (h.plane (near_slice .refl)).comp drift_slice.fits_one

private theorem minus :
    ordinary.Sym ⊤ (s.labels L c - s.plane L ∘ s.slice)
      (X.tail s.x) 1 (K.val ^ (-0.999 : ℝ)) := by
  apply ((h.weak.correction h.wall.val).comp h.wall.drift.fits_one).congr
  apply Ev.all
  intro
  filter_upwards with x
  simp [Sill.labels, Sill.nominal, correction]

private theorem minus_jac :
    ordinary.Sym ⊤ (jac (s.labels L c) - jac (s.plane L ∘ s.slice))
      (X.tail s.x) 1 (K.val ^ (-0.999 : ℝ)) :=
  sym_jac_sub (h.lab .refl) h.wall.drift h.minus

-- end internal

theorem label_center :
    ordinary.Dom (s.labels L c (X.tail s.x)) (K.val ^ (-0.999 : ℝ)) := /-impl-/ by
  refine h.minus.val.congr ?_
  evt [h.normal] with hn
  simp [slice_center, Sill.plane, hn.center, Mat.mv_zero]

theorem jac_label :
    ordinary.Dom (jac (s.labels L c) (X.tail s.x) - Ray.jbase (s.frame L))
      (K.val ^ (-0.999 : ℝ)) := /-impl-/ by
  refine h.minus_jac.val.congr ?_
  evt [h.normal, h.ok] with hn ho
  rw [Pi.sub_apply, jac_wall_center hn ho]; rfl

/-- Phase Hessian matches the prescription from vanishing covariant Hessian,
up to the small chirp cost. -/
theorem hess_label :
    ordinary.Dom
      (jac (fun x => jac (s.labels L c) x 2) (X.tail s.x) -
        Ray.Γdot g 0 s.time (s.center L)) (K.val ^ (-0.999 : ℝ)) := /-impl-/ by
  have u := sym_jac_sub ((sym_jac (h.lab .refl)).apply 2).drift
    ((sym_jac h.wall.drift).apply 2).drift (h.minus_jac.apply 2)
  refine u.val.congr ?_
  evt [h.normal, h.ok] with hn ho
  rw [Pi.sub_apply, hess_wall_center hn ho]

-- begin internal

private theorem near_label (hy : Cv y 0) : Near y (s.labels L c (X.tail s.x)) :=
  (near_zero.mpr hy).trans (near_zero.mpr (h.label_center.cv_zero tiny)).symm

-- end internal

/-- Local invertibility of port labels. Use the limiting frame to control determinant. -/
theorem labels : Regular (s.labels L c) (X.tail s.x) := /-impl-/ by
  refine ⟨fun hx => h.lab hx, ?_⟩
  obtain ⟨S, _, l, a, b, cf, _⟩ := h.limits
  have det := (S.frame_det a b).ne'
  have cv := cf.post (Ray.jbase_reg det).continuousAt
  apply det_near cv.dom (sym_jac (h.lab .refl)).val (h.jac_label.cv_zero tiny)
  apply lower_cv (cv_det cv)
  rw [Ray.jbase_det det]
  exact div_ne_zero (S.frame_time a b).ne' det

theorem position : Regular (s.position L c) 0 := /-impl-/
  h.labels.inv.at_of (h.near_label cv_const)

theorem left (hx : Cv (x - X.tail s.x) 0) :
    Ev (s.position L c (s.labels L c x) = x) := /-impl-/
  h.labels.left hx

theorem right (hy : Cv y 0) :
    Ev (s.labels L c (s.position L c y) = y) := /-impl-/
  h.labels.right (h.near_label hy)

theorem position_near (hy : Cv y 0) : Cv (s.position L c y - X.tail s.x) 0 := /-impl-/
  h.labels.inv_near (h.near_label hy)

theorem pose (hy : Cv y 0) : ordinary.Drift ⊤ (s.pose L c) y 1 1 := /-impl-/ by
  have u := h.position.drift (near_zero.mpr hy)
  exact u.prodMk (((sym_jac (h.lab (h.position_near hy))).apply 2).drift.comp u.fits_one)

/-- At label zero, launch is close to gate-center launch. -/
theorem pose_center :
    ordinary.Dom (s.pose L c 0 - s.center L) (K.val ^ (-0.999 : ℝ)) := /-impl-/ by
  have w : ordinary.Dom
      (s.pose L c (s.labels L c (X.tail s.x)) - s.center L)
      (K.val ^ (-0.999 : ℝ)) := by
    have z : ordinary.Dom (0 : ℋ (X 3)) (K.val ^ (-0.999 : ℝ)) := by dominance only
    apply (z.prodMk (h.minus_jac.apply 2).val).congr
    evt [h.normal, h.ok, h.left Near.refl] with hn ho he
    have e : Ray.jbase (s.asSeat.frame L) 2 = (s.center L).2 := by
      change X.tail ((s.asSeat.frame L).inv (Fin.succ 2)) = X.tail (s.asSeat.cov L)
      rw [← s.asSeat.proj_eq hn.frame ho, s.asSeat.proj_last]
    simp only [Pi.sub_apply, jac_wall_center hn ho, e, Sill.pose, he]
    exact Prod.ext (sub_self _).symm rfl
  have cal : Calm (s.pose L c) 0 := fun _ hy => h.pose (near_zero.mp hy)
  have u := cal.lip (h.near_label cv_const).symm (r := K.val ^ (-0.999 : ℝ))
    (by simpa using h.label_center)
  simpa using u.neg.add w

variable (ht : Ready t g' L c) (hd : Close s t d)
include ht hd

/-- Full jet stability of gate labels at the scale d of gate data stability.
Important for tuning. -/
theorem close_labels (hx : Cv (x - X.tail s.x) 0) :
    ordinary.Sym ⊤ (s.labels L c - t.labels L c) x 1 d := /-impl-/ by
  have hy := near_slice hx
  have hy' := hy.trans (hd.dx.cv_zero hd.small)
  have p : ordinary.Sym ⊤ (s.plane L - t.plane L) (s.slice x) 1 d := by
    apply (sym_mv h.proj (hd.coords hy)).congr
    apply Ev.all; intro
    filter_upwards with z
    exact (Mat.mv_sub ..).symm
  have u := h.plane hy
  have v := (h.weak.calm u.val).comp_sub u.drift (ht.plane hy').drift p hd.small
  apply ((p.add v).comp drift_slice.fits_one).congr
  evt [hd.time] with e
  filter_upwards with z
  simp only [Function.comp_apply, Pi.sub_apply, Sill.labels, Sill.nominal,
    correction, slice, e]
  abel

theorem close_frame : ordinary.Dom (s.frame L - t.frame L) d := /-impl-/ by
  obtain ⟨_, ok, c⟩ := h.limit
  have u := h.coframe_inv.mat_inv_sub ht.coframe_inv
    (h.normal.mono fun h => h.frame.det_ne)
    (ht.normal.mono fun h => h.frame.det_ne)
    (h.close_coframe ht.toSolid hd)
  simpa [Sill.frame, Mat.sub_mm] using u.mm (c.post (Kit.Mount.frame_cont ok)).dom

theorem close_center : ordinary.Dom (s.center L - t.center L) d := /-impl-/ by
  have u : ordinary.Dom (s.cov L - t.cov L) d := by
    simpa [Sill.cov, Mat.tp_sub, Mat.sub_mv] using
      (h.close_coframe ht.toSolid hd).tp.mv h.label_cov
  exact (hd.dx.clm (X.tailL 3)).prodMk (u.clm (X.tailL 3))

end Ready
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill

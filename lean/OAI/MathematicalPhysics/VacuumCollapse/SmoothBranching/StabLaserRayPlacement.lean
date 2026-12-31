module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Narrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Pool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayTailStationTail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.StabLaserRayDeployment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteGallery
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Sensor

/-!
# Placing beams

1. Jackets (for a packet already narrowed).
2. Campaign selection (the laser layout).
3. Probe deployment and interaction geometry.

Cf. Hl–Hm and Xo for layout; Hj and Xp for probes.
-/

/-!
# Jackets to the expansion annulus

Extend the aperture, eikonal and age using incidence in Cartesian
coordinates, including echo copies. Age uses the Cartesian stamp
**of the fundamental visit**, thus is exactly echo-invariant.
Rendezvous gives the closed-edge control for cutting off.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
public section

section
namespace Stab.Laser.Ray

open Set Filter Port Cal Cyl Bichar Geometry
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Transporting the jacket conditions -/

def readAt (j : Next.Beam) (f : V 4 → V 4) : Next.Beam :=
  ⟨j.ρ ∘ f, j.φ ∘ f, j.age ∘ f⟩

variable {g g' : Met} {x : V 4} {j : Next.Beam} {m : ℕ}

def current (g : Met) (j : Next.Beam) (x : V 4) : V 4 :=
  -((g x)⁻¹ *ᵥ grad j.φ x)

lemma At.make (ρ : ContDiffAt ℝ m j.ρ x)
    (φ : ContDiffAt ℝ m j.φ x) (a : ContDiffAt ℝ m j.age x)
    (ne : 0 ≤ j.ρ x)
    (low : j.ρ x < 13 → Wav (g x) (grad j.φ x) ∧
      fderiv ℝ j.ρ x (current g j x) = 0 ∧ 0 < fderiv ℝ j.age x (current g j x)) :
    At j g m x :=
  ⟨ρ, φ, a, ne, fun h => (low h).1, fun h => (low h).2.1, fun h => (low h).2.2⟩

open Matrix in
lemma At.read [ChangeAPI] (hm : (m : ℕ∞ω) ≠ 0) {C : Change}
    (h : At j g' m (C.f x)) (c : C.At g g' x) (hs : C.σ = 1)
    (hf : ContDiffAt ℝ m C.f x) : At (readAt j C.f) g m x := by
  refine At.make (h.cd_ρ.comp x hf) (h.cd_φ.comp x hf) (h.cd_age.comp x hf) h.nonneg fun l => ?_
  have d := hf.differentiableAt hm
  have gr : grad (readAt j C.f).φ x = (C.jac x)ᵀ *ᵥ grad j.φ (C.f x) := by
    funext i
    rw [grad, pd, readAt, fderiv_comp x (h.cd_φ.differentiableAt hm) d,
      ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum_pd, ← jacmat_mulVec]
    simp [mulVec, dotProduct, Pi.single_apply, Change.jac, grad, mul_comm]
  constructor
  · have w := h.wav l
    rw [gr, w.eq c.target.sliced, ← one_smul ℝ (_ *ᵥ _), ← hs, ← c.wav_back]
    exact wav_spec c.source.sliced (c.back_ne (w.sp_ne c.target.sliced))
  have push : fderiv ℝ C.f x (current g (readAt j C.f) x) = (C.w x ^ 2)⁻¹ • current g' j (C.f x) := by
    rw [← jacmat_mulVec, ← Change.jac, current, current, gr, c.pull_jac, mat_inv_real_smul,
      smul_mulVec, mulVec_neg, mulVec_smul, smul_neg, pull, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec, mul_nonsing_inv _ c.jac_unit, one_mulVec,
      mulVec_mulVec _ _ (C.jac x)ᵀ, nonsing_inv_mul _ (by rw [det_transpose]; exact c.jac_unit),
      one_mulVec]
  unfold readAt at push
  rw [readAt, fderiv_comp x (h.cd_ρ.differentiableAt hm) d,
    fderiv_comp x (h.cd_age.differentiableAt hm) d, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, push, map_smul, map_smul, current, h.invariant l, smul_zero]
  exact ⟨rfl, mul_pos (inv_pos.mpr (pow_pos c.pos _)) (h.duration l)⟩

lemma At.plus_tick {s : Shell} {k : ℤ} (h : At j g m x)
    (p : BeamPer j s.P) (hg : Function.Periodic g (tx s.P 0)) :
    At j g m (x + tick s k) := by
  have cd {f : V 4 → ℝ} (hf : Function.Periodic f (tx s.P 0))
      (cf : ContDiffAt ℝ m f x) : ContDiffAt ℝ m f (x + tick s k) := by
    rw [← add_sub_cancel_right x (tick s k)] at cf
    exact (cf.comp (x + tick s k) (f := fun y => y - tick s k)
      (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq
      (.of_forall fun _ => ((per_tick hf k).sub_eq _).symm)
  have d {f : V 4 → ℝ} (hf : Function.Periodic f (tx s.P 0)) :
      fderiv ℝ f (x + tick s k) = fderiv ℝ f x := by
    rw [← fderiv_comp_add_right, show (fun y => f (y + tick s k)) = f from funext (per_tick hf k)]
  refine At.make (cd p.per_ρ h.cd_ρ) (cd p.per_φ h.cd_φ) (cd p.per_age h.cd_age)
    (by rw [per_tick p.per_ρ]; exact h.nonneg) ?_
  have gr : grad j.φ (x + tick s k) = grad j.φ x := by
    funext; rw [grad, pd, d p.per_φ]; rfl
  rw [per_tick p.per_ρ, d p.per_ρ, d p.per_age, current, gr, per_tick hg]
  exact fun l => ⟨h.wav l, h.invariant l, h.duration l⟩

/-! ## In impact coordinates -/

def pattern (d a t : ℝ) : ℝ × ℝ × ℝ := (trim d, amp d * a, amp d * t)
def readout (j : Next.Beam) (x) := (j.ρ x, j.φ x, j.age x)

variable {n : ℕ} {f : Fleet n} {l : Label}

lemma Fleet.size_nonneg (f : Fleet n) (l) : 0 ≤ f.size l := by
  unfold Fleet.size; positivity

lemma At.off (h : ∀ᶠ y in 𝓝 x, readout j y = (14, 0, 0)) :
    At j g m x := by
  simp only [readout, Prod.mk.injEq] at h
  have e := h.self_of_nhds.1
  refine At.make (contDiffAt_const.congr_of_eventuallyEq (h.mono fun _ => And.left))
    (contDiffAt_const.congr_of_eventuallyEq (h.mono fun _ a => a.2.1))
    (contDiffAt_const.congr_of_eventuallyEq (h.mono fun _ a => a.2.2)) ?_ ?_ <;> rw [e] <;> norm_num

private lemma current_eq {p : ℝ → V 4} {v : V 4} {t : ℝ}
    (hp : HasDerivAt p ((v 0)⁻¹ • v) t) (hv : 0 < v 0)
    {a : V 4 → ℝ} (ha : DifferentiableAt ℝ a (p t))
    {w} (hd : HasDerivAt (a ∘ p) w t) :
    fderiv ℝ a (p t) v = v 0 * w := by
  rw [hd.unique (ha.hasFDerivAt.comp_hasDerivAt t hp), map_smul, smul_eq_mul,
    mul_inv_cancel_left₀ hv.ne']

lemma At.of_impact [LensAPI] {A : Label → Sky} {t}
    (h : Nozzle g A l) (ht : Lives g (A l).t (A l).phase t)
    (hl : Lens g (A l).t (A l).phase t)
    (s : Switch m (impact g A) (l, t))
    (got : ∀ᶠ y in 𝓝 (l, t),
      readout j (impact g A y) = pattern (f.size y.1) y.1.1 y.2) :
    At j g m (impact g A (l, t)) := by
  have sz : ContDiffAt ℝ m (f.size ∘ Prod.fst) (l, t) :=
    f.cd_size.contDiffAt.comp _ contDiffAt_fst
  have am := (cd_amp (m := (m : ℕ∞))).contDiffAt.comp _ sz
  simp only [readout, pattern, Prod.mk.injEq] at got
  have rr : ContDiffAt ℝ m j.ρ (impact g A (l, t)) := s.descend
    (((cd_trim (m := (m : ℕ∞))).contDiffAt.comp _ sz).congr_of_eventuallyEq
      (got.mono fun _ a => a.1))
  have age : ContDiffAt ℝ m j.age (impact g A (l, t)) := s.descend
    ((am.mul contDiffAt_snd).congr_of_eventuallyEq (got.mono fun _ a => a.2.2))
  have e := got.self_of_nhds.1
  refine At.make rr (s.descend ((am.mul contDiffAt_fst.fst).congr_of_eventuallyEq
    (got.mono fun _ a => a.2.1))) age (e.symm ▸
      (le_min (f.size_nonneg l) (by norm_num)).trans trim_ge) fun low => ?_
  have low' := (trim_lt le_rfl).mp (e.symm.trans_lt low)
  have ph := h.phase_gradient ht hl (φ := j.φ) (by
    filter_upwards [got, sz.continuousAt.eventually (eventually_lt_nhds low')] with y ey hy
    change f.size y.1 < 13 at hy
    exact ey.2.1.trans (by rw [amp_small hy.le, one_mul]))
  have vertical := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually got
  rw [current, ph]
  have w := shoot_wav ht
  have v := impact_velocity ht
  refine ⟨w, (current_eq v (neg_pos.mpr w.neg) (rr.differentiableAt s.order)
    ((hasDerivAt_const t (trim (f.size l))).congr_of_eventuallyEq
      (vertical.mono fun _ a => a.1))).trans (mul_zero _), ?_⟩
  have d : HasDerivAt (j.age ∘ fun t => impact g A (l, t)) 1 t :=
    (hasDerivAt_id t).congr_of_eventuallyEq (vertical.mono fun _ a => a.2.2.trans (by
      simp only [amp_small low'.le, one_mul, id_eq]))
  rw [current_eq v (neg_pos.mpr w.neg) (age.differentiableAt s.order) d, mul_one]
  exact neg_pos.mpr w.neg

/-! ## Extending the labels -/

structure Visit (g : Shell) (f : Fleet n) (x : V 4) (i : Fin n) (k : ℤ) (l : Label) : Prop where
  small : l ∈ f.labels
  trace : Trace g (f.sky i l) (x - f.step k)
  ne : x - f.step k ≠ (f.sky i l).1

def basket (g : Shell) (f : Fleet n) (x : V 4) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ i k l, Visit g f x i k l ∧
    p = pattern (f.size l) l.1 (stamp (x - f.step k))}

open Classical in
def paint (b : Set (ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ :=
  if h : b.Nonempty then h.choose else (14, 0, 0)

def coat (g : Shell) (f : Fleet n) : Next.Beam :=
  let a := paint ∘ basket g f
  ⟨fun x => (a x).1, fun x => (a x).2.1, fun x => (a x).2.2⟩

section

variable {g : Shell} {i : Fin n} {k : ℤ}

lemma basket_shift (x) (j) : basket g f x ⊆ basket g f (x + f.step j) := by
  rintro _ ⟨i, k, l, ⟨hl, tr, ne⟩, eq⟩
  refine ⟨i, k+j, l, ⟨hl, ?_, ?_⟩, ?_⟩ <;>
    rwa [f.step_add, add_sub_add_right_eq_sub]

lemma per_coat (g : Shell) (f : Fleet n) : BeamPer (coat g f) f.P := by
  have h : Function.Periodic (basket g f) (tx f.P 0) := fun x => by
    rw [show tx f.P 0 = f.step 1 by simp [Fleet.step]]
    exact Subset.antisymm (by simpa using (basket_shift (g := g) (f := f) (x + f.step 1) (-1)))
      (basket_shift ..)
  exact ⟨h.comp (fun b => (paint b).1), h.comp (fun b => (paint b).2.1),
    h.comp (fun b => (paint b).2.2)⟩

lemma paint_mem (h : Visit g f x i k l) : readout (coat g f) x ∈ basket g f x := by
  have a : (basket g f x).Nonempty := ⟨_, _, _, _, h, rfl⟩
  change paint _ ∈ _
  rw [paint, dite_eq_left a]; exact a.choose_spec

lemma paint_cases :
    readout (coat g f) x ∈ basket g f x ∨ readout (coat g f) x = (14, 0, 0) := by
  by_cases a : (basket g f x).Nonempty
  · obtain ⟨_, i, k, l, h, _⟩ := a; exact .inl (paint_mem h)
  · exact .inr (show paint _ = _ by rw [paint, dite_eq_right a])

lemma coat_off (h : ∀ i k l, Visit g f x i k l → 14 ≤ f.size l) :
    readout (coat g f) x = (14, 0, 0) := by
  refine paint_cases.elim ?_ id
  rintro ⟨i, k, l, hl, eq⟩
  rw [eq, pattern, trim_large (h _ _ _ hl), amp_large (h _ _ _ hl), zero_mul, zero_mul]

lemma low_mem (h : (coat g f).ρ x < 14) : readout (coat g f) x ∈ basket g f x :=
  paint_cases.resolve_right fun e => h.ne (congrArg Prod.fst e)

lemma coat_bound (hw : 0 < f.width) (h : (coat g f).ρ x < 13) :
    ((coat g f).φ x)^2 ≤ f.width^2 * (coat g f).ρ x := by
  obtain ⟨_, _, l, -, e⟩ := low_mem (h.trans (by norm_num))
  simp only [readout, pattern, Prod.mk.injEq] at e
  have hl := ((trim_lt le_rfl).mp (e.1.symm.trans_lt h)).le
  rw [e.1, e.2.1, amp_small hl, one_mul, trim_small hl, Fleet.size,
    mul_div_cancel₀ _ (pow_pos hw _).ne']
  exact le_add_of_nonneg_right (sq_nonneg _)

end

namespace Route

variable {φ : Farm} {R : ℝ} {s : Show φ.θ} {J : Fin n → Node} {q : Shape n}
variable (r : Route φ R s J q) {i : Fin n} {k : ℤ}
include r

local notation "S" => s.site.shell
local notation "F" => packet s J q
local notation "M" => order φ
local notation "B" => coat S F

lemma per : BeamPer B (S).P :=
  r.period_eq.symm ▸ (show BeamPer B s.P from per_coat S F)

lemma paint_visit (hr : radius x ≤ R + q.width) (h : Visit S F x i k l) :
    readout B x = pattern ((F).size l) l.1 (stamp (x - (F).step k)) := by
  obtain ⟨_, _, _, h', e⟩ := paint_mem h
  obtain ⟨rfl, rfl, u⟩ := r.join h.trace h'.trace (Fleet.le_wide h.small)
    (Fleet.le_wide h'.small) hr
  obtain rfl := u.resolve_right h.ne
  exact e

lemma visit (hx : x ∈ (F).field) :
    Visit S F x i k l ↔ ∃ a, (F).Echo i k a l x := by
  constructor
  · intro h
    have v := r.via h.small h.trace ((r.radius_sub x k).trans_lt hx)
    have e := at_via v
    have ne : (x - (F).step k) 0 ≠ ((F).sky i l).t := by
      intro ht
      rw [ht, at_start] at e
      exact h.ne e.symm
    obtain ⟨a, ha⟩ := Fleet.exists_pass h.small v.through ne
    exact ⟨a, ha, e⟩
  · rintro ⟨a, h⟩
    rw [Fleet.Echo] at h
    exact ⟨h.small, r.trace h, fun e => h.ne (by rw [e]; rfl)⟩

lemma wears : Wears F B where
  lane h := by
    obtain ⟨_, _, _, e⟩ := Fleet.label_spec h
    have hx := (F).lanes_subset_field h
    have u := r.paint_visit ((r.radius_le hx).trans r.plus) ((r.visit hx).mpr ⟨_, e⟩)
    exact ⟨congrArg Prod.fst u, congrArg (Prod.fst ∘ Prod.snd) u⟩
  bare {x} h hn := by
    have e : readout B x = (14, 0, 0) := coat_off fun _ _ _ v =>
      False.elim (hn (((r.visit h).mp v).choose_spec.lanes))
    exact ⟨congrArg Prod.fst e, congrArg (Prod.fst ∘ Prod.snd) e⟩

lemma spot_or_off (hr : radius x ≤ R) (hx : x ∉ source S)
    (hne : ∀ i k l, l ∈ (F).labels → x - (F).step k ≠ ((F).sky i l).1) :
    (∃ i k l, Visit S F x i k l) ∨ (∀ᶠ y in 𝓝 x, readout B y = (14, 0, 0)) := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  filter_upwards [r.rendezvous hx hr (b := 14) (by norm_num)] with y hy
  refine coat_off fun i k l h => le_of_not_gt fun hl => ?_
  obtain ⟨u, hu, tr⟩ := hy i k l hl.le h.trace
  have um : u ∈ (F).labels := hu.trans_lt (by norm_num)
  exact hn ⟨_, _, _, um, tr, hne i k u um⟩

lemma order_one : (1 : ℕ∞ω) ≤ M := by
  exact_mod_cast le_trans (by decide : 1 ≤ 3) r.three

omit r in lemma order_top : (M : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

lemma live : Live (S).g :=
  r.base.good.live (fun _ hx => ((r.high.contDiffAt hx).of_le
    ((by decide : (2 : ℕ∞ω) ≤ 10).trans le_add_self)).contDiffWithinAt)

variable [LensAPI] [ChangeAPI]

/-- Cartesian conditions on the fundamental pass. -/
lemma principal (hl : l ∈ (F).labels) (tr : Trace S ((F).sky i l) x)
    (hr : radius x ≤ R) (ne : x ≠ ((F).sky i l).1) :
    At (readAt B toI) (met (S).g) M (ofI x) := by
  have p := r.at_label i hl
  have c := p.switch_high r.order_one order_top (fun _ hy =>
    contDiffAt_met ((r.high.contDiffAt hy.1).of_le (add_le_add le_rfl (by decide))))
    tr hr ne
  rw [← cart_at tr]
  refine At.of_impact (f := F) p.nozzle_cart tr.through.lives (p.lens tr hr ne) c ?_
  have ten : Tendsto (fun y => toI (cart S ((F).sky i) y)) (𝓝 (l, stamp x)) (𝓝 x) := by
    have ct := c.cd.continuousAt.tendsto
    rw [cart_at tr] at ct
    simpa only [toI_ofI, Function.comp_def] using
      ((contDiffAt_toI (ofI_mem x)).continuousAt.tendsto.comp ct)
  have launch := p.nozzle.cd.fst.continuousAt.tendsto.comp
    (continuous_fst.tendsto (l, stamp x))
  have lt := hr.trans_lt (lt_add_of_pos_right _ r.ok.width_pos)
  filter_upwards [p.cart_near tr, continuous_fst.continuousAt.eventually
    ((F).labels_open.eventually_mem hl), (ten.prodMk_nhds launch).eventually
    ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem ne), ten.eventually
    (cont_radius.continuousAt.eventually (eventually_lt_nhds lt))]
    with y hy ym yne yl
  have v : Visit S F (toI (cart S ((F).sky i) y)) i 0 y.1 :=
    ⟨ym, by simpa using hy.1, by rw [Fleet.step_zero, sub_zero]; exact yne⟩
  have e := r.paint_visit (le_of_lt yl) v
  rw [Fleet.step_zero, sub_zero, stamp, hy.2] at e
  exact e

omit [LensAPI] in
lemma chart {c : Ch} (h : At (readAt B toI) (met (S).g) M (place c x)) (hx : x ∈ face c (S).g) :
    At (readAt B (toI ∘ place c)) (Cyl.back c (S).g) M x :=
  h.read (zero_lt_one.trans_le r.order_one).ne' (r.live.atlas_at x hx) rfl
    (((contDiff_place c).of_le order_top).contDiffAt)

lemma west (hf : x ∈ (F).field) (he : x ∈ (F).exterior) (hx : x ∉ source S) :
    At B s.site.i M x := by
  have hr := r.radius_le hf
  rcases r.spot_or_off hr hx (by
      rintro i k l hl e
      apply he i k
      rw [e]
      exact r.ok.center_hole i ((r.ok.short hl).le.trans (by linarith only [r.ok.L_pos]))) with
    ⟨i, k, l, v⟩|off
  · have h := r.chart (c := .i)
      (r.principal v.small v.trace (by rwa [r.radius_sub]) v.ne)
      (r.base.face_i (((r.radius_sub x k).trans_lt hf).le.trans (by change 0.134 ≤ _; norm_num)))
    rw [show toI ∘ place .i = id from funext toI_ofI] at h
    replace h : At B s.site.i M _ := h
    have a := h.plus_tick (k := k) r.per r.periodic
    rwa [r.step, sub_add_cancel] at a
  · exact At.off off

lemma east (hx : radius x ∈ Icc 0.114 R) : At (swap B) (S).e M x := by
  have h : radius (World.switch x) ∈ Icc 0.114 R := by rwa [radius, World.sp_switch]
  rcases r.spot_or_off h.2 (fun e => by
      have le := h.1
      rw [radius, (show sp _ = _ from e)] at le
      exact (r.red_band _).2.not_ge ((by norm_num : (0.104 : ℝ) ≤ 0.114).trans le))
    (by
      intro i k l hl e
      have lt := (r.at_label i hl).launch_radius
      rw [← e, r.radius_sub] at lt
      exact h.1.not_gt (lt.trans (by norm_num))) with ⟨i, k, l, v⟩|off
  · have p := r.principal v.small v.trace (by rw [r.radius_sub]; exact h.2) v.ne
    rw [r.step, ← World.switch_add (v := tick S k) (sp_tx ..)] at p
    have a := r.chart (c := .e) (x := x + tick S k) p
      (r.base.face_e (by change _ ≤ radius _; rw [radius_tick]; exact le_trans (by norm_num) hx.1))
    rw [show toI ∘ place .e = World.switch from funext fun _ => toI_ofI _] at a
    replace a : At (swap B) (S).e M _ := a
    have t := a.plus_tick (k := -k) r.per.east (r.echo.back .e)
    rwa [tick_neg, add_neg_cancel_right] at t
  · exact At.off (World.contDiff_switch.continuous.continuousAt.eventually off)

lemma jacket : Jacket F B M (source S) (S).e R :=
  ⟨r.wears, per_coat S F, fun hf => r.west hf, fun hx => r.east hx,
    fun _ h => coat_bound r.ok.width_pos h⟩

omit [LensAPI] [ChangeAPI] in
lemma avoids (hx : radius x ≤ R) (low : (B).ρ x < 14) :
    sp x ∉ φ.locus := by
  obtain ⟨i, k, _, v, -⟩ := low_mem low
  have p := r.at_label i v.small
  intro bad
  refine p.vx.avoids (p.stage_iff.mpr ⟨v.trace, by rwa [r.radius_sub]⟩) ⟨ofI_mem _, ?_⟩
  rw [mem_ofPred_eq, toI_ofI, r.step, sp_sub, tick, sp_tx, sub_zero]
  exact bad

lemma safe : Safe F φ S B M R where
  full := r.full
  jacket := r.jacket
  tube hx := (r.collision hx).1
  clean := r.clean_lanes
  clean_collision := disjoint_left.mpr fun _ hx => (r.collision hx).2
  tangent := r.tangent
  avoids {x} hx h := by
    rw [← World.sp_switch x]
    exact r.avoids (by rw [radius, World.sp_switch]; exact hx.2) h

end Route

end Stab.Laser.Ray
end

/-!
# Campaign selection

Apply node perturbation to a pool to separate all central rays
modulo echoes, clear webs, and obtain the whole laser layout.
-/

namespace Stab.Laser.Ray

open Set Filter Port Cal Wedge Optics Geometry Bichar Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Repeating sets -/

@[expose] def Repeats (g : Shell) (S : Set (V 4)) : Prop :=
  ∀ x ∈ S, ∀ k, x + tick g k ∈ S

variable {g : Shell} {U V' : Set (V 4)}

lemma Repeats.sub (h : Repeats g U) {x} (hx : x ∈ U) (k) :
    x - tick g k ∈ U := by rw [sub_eq_add_neg, ← tick_neg]; exact h x hx _

lemma Repeats.compl (h : Repeats g U) : Repeats g Uᶜ :=
  fun _ hx k hy => hx (by simpa using h.sub hy k)

lemma Repeats.union (h : Repeats g U) (h' : Repeats g V') : Repeats g (U ∪ V') :=
  fun x hx k => hx.imp (fun u => h x u k) (fun v => h' x v k)

lemma Repeats.iUnion {ι : Type*} {U : ι → Set (V 4)} (h : ∀ i, Repeats g (U i)) :
    Repeats g (⋃ i, U i) := by
  intro x hx k
  obtain ⟨i, u⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i, h i x u k⟩

lemma Repeats.closure (h : Repeats g U) : Repeats g (closure U) :=
  fun _ hx k => (show MapsTo (· + tick g k) U U from fun x u => h x u k).closure
    (continuous_id.add continuous_const) hx

lemma repeats_of_web (h : Optics.Web g.P U) : Repeats g U := fun _ x => h.period x

lemma repeats_wire {E : Type} [Zero E] {f : Ground E} (hf : Function.Periodic f g.P) :
    Repeats g (Ha.footprint f) := by
  have h : Repeats g (Function.support f.uncurry) := by
    intro x hx k
    simp only [Function.mem_support, Ground.uncurry, Pi.add_apply, tick, sp_add,
      sp_tx, add_zero, tx_zero, ← zsmul_eq_mul]
    rw [hf.zsmul k]
    exact hx
  rintro x ⟨hx, u⟩ k
  exact ⟨h.closure x hx k, by simpa [tick, sp_add] using u⟩

lemma repeats_locus {s : Ha.Setup} (p : s.Periodic g.P) : Repeats g s.locus :=
  .union
    (.iUnion fun i => ((repeats_wire (p.recvX i)).union (repeats_wire (p.recvC i))).union
      (repeats_wire (p.recvA i)))
    (.iUnion fun i => ((repeats_wire (p.sendX i)).union (repeats_wire (p.sendC i))).union
      (repeats_wire (p.sendA i)))

class CrewAPI [Stage] : Prop where
  crew {e : Env} {l} {s : Show e.θ} : Rendered e l s → Crew e.farm (cap l) s
  locus {e : Env} {l} {s : Show e.θ} : Rendered e l s →
    IsClosed s.setup.locus ∧ Repeats s.site.shell s.setup.locus

theorem crewLaw [SiteCore] [SiteData] [HeaderFace] [BeamAPI]
    [Frame.ReadingAPI] [Frame.ZoomAPI] [Sheet.LabelAPI] [Sheet.ZoomGentleAPI]
    [Stage] [StoryAPI] [Cusp.Engine] [Gear.Climate] [Tracks]
    [Wedge.StageAPI] [RegularityAPI] [StationTailAPI] :
    CrewAPI where
  crew h := crew h (fun {_} hp ha {_ _} ht hl => h.tail hp ha ht hl)
  locus {_ _ s} h := by
    obtain ⟨_, hv⟩ := h.exists_vocal.exists
    obtain ⟨_, hv⟩ := hv.exists
    obtain ⟨_, v, -⟩ := hv _ zero_lt_one
    have b := v.base_on.studio.setup
    obtain ⟨_, -, t⟩ := b.timed
    exact ⟨t.isClosed_locus, repeats_locus
      ((show s.P = s.site.shell.P from h.bare.story.period) ▸ b.periodic)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Ray.crewLaw

/-! ## Banned neighborhood by strict distance comparison -/

section

open Metric

def moat (U V : Set (SmoothBranching.V 4)) : Set (SmoothBranching.V 4) := {x | infEDist x U < infEDist x V}

lemma open_moat : IsOpen (moat U V') :=
  isOpen_lt continuous_infEDist continuous_infEDist

lemma Repeats.distance (h : Repeats g U) (x k) :
    infEDist (x + tick g k) U = infEDist x U := by
  have a : (· + tick g k) '' U = U :=
    Subset.antisymm (image_subset_iff.mpr fun x hx => h x hx k)
      fun _ hx => ⟨_, h.sub hx k, sub_add_cancel ..⟩
  simpa only [a] using infEDist_image (t := U) (x := x) (isometry_add_right (tick g k))

lemma repeats_moat (h : Repeats g U) (h' : Repeats g V') : Repeats g (moat U V') :=
  fun _ hx _ => by rw [moat, mem_ofPred_eq, h.distance, h'.distance]; exact hx

lemma sub_moat (d : Disjoint U V') (h : IsClosed V') : U ⊆ moat U V' :=
  fun _ hx => (infEDist_zero_of_mem hx).trans_lt (pos_iff_ne_zero.mpr
    ((mem_iff_infEDist_zero_of_closed h).not.mp (disjoint_left.mp d hx)))

lemma moat_gap (d : Disjoint U V') (h : IsClosed U) :
    Disjoint V' (closure (moat U V')) := by
  refine disjoint_left.mpr fun x hx hx' => ?_
  exact (show infEDist x V' < infEDist x U from sub_moat d.symm h hx).not_ge
    (closure_minimal (t := {x | infEDist x U ≤ infEDist x V'})
      (fun x (hm : x ∈ moat U V') => show infEDist _ _ ≤ _ from le_of_lt hm)
      (isClosed_le continuous_infEDist continuous_infEDist) hx')

end

/-! ## Clearing a transverse web -/

section
variable {φ : Farm} {R : ℝ} {s : Show φ.θ} {n : ℕ} {J : Fin n → Node}
variable {w : Threat}
local notation "S" => s.site.shell

lemma Wake.web {x : Hy (V 4)} {a} (hx : Wake s a x)
    (c : Crew φ R s) (t : w.Valid (S).P (S).red) :
    Ev (x ∈ w.green → x ∈ source S) := by
  obtain ⟨δ, pos, web⟩ := t.trans
  have near := c.coord_near.mp (hx.coord c)
  filter_upwards [hx.tangent c (half_pos pos),
    near.open (isOpen_lt continuous_norm continuous_const) (by simpa using pos)]
    with _ h small xw
  by_contra ne
  have le := web (x 0) (sp x) (by rwa [tx_sp]) small
  exact (le.trans h).not_gt (mul_lt_mul_of_pos_right (half_lt_self pos)
    (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))

lemma Route.on_web {q} (r : Route φ R s J q) (t : w.Valid (S).P (S).red)
    (clear : ∀ i l x, (packet s J q).size l ≤ 18 → radius x ≤ R →
      Trace S ((packet s J q).sky i l) x → x ∈ w.green → x ∈ source S) :
    closure (packet s J q).lanes ∩ w.green ⊆ source S := by
  rintro x ⟨hx, web⟩
  by_contra ne
  obtain ⟨i, k, l, hl, tr⟩ := r.audit hx ne
  rw [r.step, sub_eq_add_neg, ← tick_neg] at tr
  exact ne ((r.source_per x _).mp (clear i l _ (hl.trans (by norm_num))
    (by rw [radius_tick]; exact r.audit_radius hx) tr (t.green.period web _)))

lemma Draft.green [Node.Theory] {q : Hy (Shape n)} (d : Draft φ R s J q)
    (t : w.Valid (S).P (S).red)
    (miss : ∀ i, Disjoint (arc S R (J i)) w.green) :
    Ev (Route φ R s J q → closure (packet s J q).lanes ∩ w.green ⊆ source S) := by
  suffices Ev (∀ i l x, (packet s J q).size l ≤ 18 → radius x ≤ R →
      Trace S (jets S (J i) l) x → x ∈ w.green → x ∈ source S) from
    this.mono fun h (r : Route _ _ _ _ _) => r.on_web t h
  refine eventually_all.mpr fun i => ev_forall.mpr fun u => ev_forall.mpr fun x =>
    ev_imp.mpr fun hu => ev_imp.mpr fun hr => ev_imp.mpr fun tr => ?_
  rcases d.prospect (d.pod i).spray (d.label hu) tr (Near.const R) hr with
    ⟨y, near, trace, rad⟩|⟨wake, -⟩
  · have hy := disjoint_left.mp (miss i) (show y ∈ arc _ _ _ from
      ⟨(d.pod i).trace_zero.mp trace, rad⟩)
    exact (near.open t.green.closed.isOpen_compl hy).mono fun h hg => (h hg).elim
  · exact wake.web d.toRoster.toCrew t

lemma Draft.protect {q : Hy (Shape n)} (d : Draft φ R s J q)
    (p : Repeats S U) (c : IsClosed U) (h : ∀ i, (J i).event ∉ U) :
    Ev (Disjoint (closure (packet s J q).collision) U) :=
  (d.shelter (fun i => c.isOpen_compl.mem_nhds (h i)) p.compl).mono
    fun sub => disjoint_left.mpr (fun _ hx => sub hx)

end

/-! ## Layout -/

namespace Selection

open Port.Control

private lemma distinct {x y P : ℝ} {k : ℤ}
    (hx : x ∈ Ioo 0 P) (hy : y ∈ Ioo 0 P) (h : x = y + k * P) :
    x = y := by
  have hp := (hx.1.trans hx.2).le
  rcases lt_trichotomy k 0 with neg | rfl | pos
  · have hn : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith only [mul_le_mul_of_nonneg_right hn hp, hx.1, hy.2, h]
  · simpa using h
  · have hn : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    linarith only [mul_le_mul_of_nonneg_right hn hp, hx.2, hy.1, h]

def hazard {n} (f : Fleet n) := closure f.lanes ∪ closure f.collision

lemma Route_hazard {φ : Farm} {R} {s : Show φ.θ} {n} {J : Fin n → Node} {q}
    (r : Route φ R s J q) : Repeats s.site.shell (hazard (packet s J q)) := by
  refine .union (.closure ?_) (.closure ?_)
  · intro x hx k
    rw [← r.step (J := J) (q := q)]
    exact Fleet.add_mem_lanes hx k
  · rintro x ⟨i, j, h⟩ k
    rw [← r.step (J := J) (q := q)]
    exact ⟨i, j+k, by rwa [Fleet.step_add, add_sub_add_right_eq_sub]⟩

variable [Base]

/-- Per-campaign choice. -/
structure Manifest (e : Env) where
  nodes : Fin (Base.count e) → Node
  shape : Shape (Base.count e)
  C : ℝ
  ε : ℝ

local instance (e : Env) : Nonempty (Manifest e) :=
  ⟨fun _ => 0, ⟨0, 0, fun _ => ⟨0,0,0,0,0,0,0⟩⟩, 0, 0⟩

variable [Threats] {e : Env}

local notation "s" => Base.show0 e
set_option quotPrecheck false in
local notation "S" => (s).site.shell
local notation "w" => Threats.threat e
local notation "R" => cap false

def Manifest.f (m : Manifest e) := packet s m.nodes m.shape

structure Manifest.Ready (m : Manifest e) : Prop where
  valid : (w).Valid (S).P (S).red
  pool : m.nodes ∈ Base.pool e
  route : Route e.farm R s m.nodes m.shape
  framed : m.f.Framed
  green : closure m.f.lanes ∩ (w).green ⊆ source S
  collision_green : Disjoint (closure m.f.collision) (w).green
  port : Disjoint (closure m.f.collision) (w).port
  locus : Disjoint (closure m.f.collision) (s).setup.locus
  eps : 0 < m.ε
  tail : m.f.Tail (s).toTake m.C
  halo : m.f.Halo (s).toTake m.ε m.C
  license : m.f.License s m.ε

def chosen (e : Env) : Manifest e := Classical.epsilon Manifest.Ready

@[expose, instance_reducible]
def layout : Layout where
  node e := (chosen e).nodes
  L e := (chosen e).shape.L
  width e := (chosen e).shape.width
  cone e := (chosen e).shape.cone
  cost e := (chosen e).C
  ε e := (chosen e).ε
  ban e := moat (Threats.threat e).bridge (hazard (chosen e).f)

@[expose, instance_reducible]
def suit : Layout.Suit where
  beam e := coat (Base.show0 e).site.shell (chosen e).f

lemma Manifest.Ready.bridge {m : Manifest e} (h : m.Ready) :
    Disjoint (w).bridge (hazard m.f) := by
  refine disjoint_left.mpr fun x hx hz => ?_
  have g := h.valid.sub hx
  rcases hz with l | c
  · have eq := h.green ⟨l, g⟩
    apply h.valid.off (x 0)
    rwa [← show sp x = _ from eq, tx_sp]
  · exact disjoint_left.mp h.collision_green c g

variable [Requested] [Stage] [RenderBaseAPI] [CrewAPI] [PoolAPI] [ThreatOK]
  [Node.Theory] [LocalTheory] [LensAPI] [ChangeAPI] [MoldAPI] [Lor.PathCalc]

theorem ready (he : Requested.valid e) : (chosen e).Ready := by
  apply Classical.epsilon_spec
  have v := RenderBaseAPI.rendered he
  have c := CrewAPI.crew v
  have p := PoolAPI.good he
  have t : (w).Valid (S).P (S).red := ThreatOK.valid he
  have pods : ∀ J ∈ Base.pool e, ∀ i, Pod e.farm R S (J i) := fun J hJ i =>
    let h := p.tuple hJ
    ⟨⟨c.toAtlas, h.beam i⟩, h.tube i, h.good i⟩
  obtain ⟨J, hJ, miss, apart⟩ := select c.compass p.isOpen p.nonempty pods
    (Thin.union t.green.thin t.port.thin)
  have h := p.tuple hJ
  have b : Roster e.farm R s J :=
    ⟨c, pods J hJ, fun i j _ eq => h.distinct (distinct (h.time i) (h.time j) eq),
      h.clearX, apart⟩
  have ne (i) : (J i).event ∉ (w).green ∪ (w).port :=
    disjoint_left.mp (miss i) ⟨(b.pod i).start,
      (b.pod i).launch_radius.le.trans (by norm_num [cap])⟩
  obtain ⟨closed, repeats⟩ := CrewAPI.locus v
  obtain ⟨q, d⟩ := b.initiate
  have pg := d.protect (repeats_of_web t.green) t.green.closed fun i hx => ne i (.inl hx)
  have pp := d.protect (repeats_of_web t.port) t.port.closed fun i hx => ne i (.inr hx)
  have pl := d.protect repeats closed h.notMem_locus
  have green := d.green t (fun i => (miss i).mono_right subset_union_left)
  obtain ⟨_, r, fr, g, cg, cp, cl⟩ := (d.route.and
    ((d.framing h.time).and (green.and (pg.and (pp.and pl))))).exists
  obtain ⟨C, ε, epos, tail, halo, lic⟩ := r.fees
  exact ⟨⟨J, _, C, ε⟩, t, hJ, r, fr, g r, cg, cp, cl, epos, tail, halo, lic⟩

attribute [local instance] layout suit

theorem basic : @Layout.Basic _ _ layout :=
  ⟨fun he => (ready he).pool, fun he => (ready he).route.full.toGeometry,
    fun he => (ready he).framed, fun he => lt_trans (by norm_num) (ready he).tail.cost,
    fun he => (ready he).eps⟩

theorem world : @Layout.World _ layout _ suit _ := by
  constructor
  intro e he
  have h := ready he
  have gap := moat_gap h.bridge h.valid.bridge.closed
  refine ⟨h.route.safe, open_moat, ?_, sub_moat h.bridge (isClosed_closure.union isClosed_closure),
    h.green, gap.mono_left subset_union_left, gap.mono_left subset_union_right,
    h.collision_green, h.port, h.locus⟩
  intro x hx k
  have hz := repeats_moat (repeats_of_web h.valid.bridge) (Route_hazard h.route) x hx k
  rw [← h.route.step (J := (chosen e).nodes) (q := (chosen e).shape)] at hz
  exact hz

theorem wedges : @Layout.Wedges _ _ layout :=
  ⟨fun he => (ready he).license, fun he => (ready he).tail⟩

theorem haloes : @Layout.Haloes _ _ layout :=
  ⟨fun he => (ready he).halo⟩

end Selection

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Stab.Laser.Ray.Selection.layout
  SmoothBranching.Stab.Laser.Ray.Selection.suit
  SmoothBranching.Stab.Laser.Ray.Selection.basic
  SmoothBranching.Stab.Laser.Ray.Selection.world
  SmoothBranching.Stab.Laser.Ray.Selection.wedges
  SmoothBranching.Stab.Laser.Ray.Selection.haloes

end Stab.Laser.Ray

end

/-!
# Deployment and interaction geometry of probes

Assemble solo packets with their observation windows (including the
limiting phase on the page) and capture all pairs of interacting
packets, modulo echo, in finitely many compact cells; confine the
interaction in the single-hit case.
-/

section
namespace Generic.Waves.Deployment

open Set Filter Stab Stab.Port Stab.Laser Cal Cyl Bichar Geometry Wedge Ultra
open Stab.Laser.Ray hiding shoot
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Emission

Pass from an impact chart with normalized angular coordinate
to the test with the full momentum.
-/

section

def swell (A : Label → Sky) (y : (Label × ℝ) × ℝ) : ℝ × V 3 × ℝ :=
  (y.1.1.1, y.2 • (A y.1.1).2, y.1.2)

variable {g : Met} {A : Label → Sky} {r t : ℝ}

lemma switch_swell (h : Nozzle g A 0) (hr : 0 < r) :
    Switch ∞ (swell A) ((0, t), r) := by
  refine Switch.make (by simp [Label, V, Module.finrank_prod]) (by simp)
    (contDiffAt_fst.fst.fst.prodMk ((contDiffAt_snd.smul
      ((h.cd.comp ((0,t),r) (f := fun p => p.1.1) contDiffAt_fst.fst).snd)).prodMk contDiffAt_fst.snd)) ?_
  rintro ⟨⟨v, b⟩, a⟩ hv
  have d := HasTan.id (((0 : Label), t), r) ((v, b), a)
  have e : (v.1, a • (A 0).2 + r • (fderiv ℝ A 0 v).2, b) = 0 :=
    ((d.fst.fst.fst.prod ((d.snd.smul (d.fst.fst.comp
      (HasTan.of_diff h.diff)).snd).prod d.fst.snd)).eq).symm.trans hv
  obtain ⟨he, eq, rfl⟩ := Prod.mk_eq_zero.mp e |>.imp_right Prod.mk_eq_zero.mp
  have vv := h.rank v (-(r⁻¹ * a)) he (by
    rw [neg_smul, mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right eq, inv_smul_smul₀ hr.ne'])
  subst v
  simpa [h.ne] using eq

lemma emits_of {z x : V 4} {p : V 3} {f : ℝ → ℝ} {φ : V 4 → ℝ}
    (h : Nozzle g A 0)
    (map : Filter.map (impact g A) (𝓝 (0, x 0)) = 𝓝 x)
    (center : ∀ l, (A l).1 = (Node.drift g).flow 0 z l.1)
    (hr : 0 < r) (hp : (A 0).2 = r • p)
    (read : ∀ᶠ y in 𝓝 (0, x 0), φ (impact g A y) = f y.1.1) :
    Emits g z p f φ x := by
  have eq : shoot g z ∘ swell A =ᶠ[𝓝 ((0, x 0), r⁻¹)] impact g A ∘ Prod.fst := by
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_gt_nhds
      (inv_pos.mpr hr))] with y hy
    simp only [Function.comp_apply, shoot, swell, ← center]
    change tx _ (ray g (A y.1.1).t (rescale y.2 (A y.1.1).phase) _).1 = _
    rw [ray_rescale hy]; rfl
  have e : Filter.map (swell A) (𝓝 ((0, x 0), r⁻¹)) = 𝓝 (0,p,x 0) := by
    rw [(switch_swell h (inv_pos.mpr hr)).map_nhds, swell, hp, inv_smul_smul₀ hr.ne']
    rfl
  constructor
  · rw [← e, map_map, map_congr eq, ← map_map, map_fst_nhds]; exact map
  · rw [← e, eventually_map]
    filter_upwards [eq, continuous_fst.continuousAt.eventually read] with _ e v
    exact (congrArg φ e).trans v

end

/-! ## Compact windows -/

/-- Thicken a narrow target set, testing conditions on every point
of the thickening in the limit of infinitesimal width. -/
lemma cushion {E : Type} [SeminormedAddCommGroup E] [ProperSpace E]
    (U : ℝ → Set E) (P : ℝ → E → Prop)
    (h : ∀ {a : Hy ℝ}, Near (𝓝[>] 0) a → ∀ {x : Hy E}, Ev (x ∈ U a) →
      ∃ z, Near (𝓝 z) x ∧ ∀ {y : Hy E}, Near (𝓝 z) y → Ev (P a y)) :
    ∃ a, 0 < a ∧ ∃ K, IsCompact K ∧ U a ⊆ interior K ∧ K ⊆ {x | P a x} := by
  have cond : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x ∈ U a, ∀ y, dist x y < a →
      y ∈ Metric.closedBall 0 a⁻¹ ∧ P a y := by
    refine eventually_iff_near.mpr fun a ha => ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      ev_forall.mpr fun y => ev_imp.mpr fun d => ?_
    obtain ⟨z, zx, p⟩ := h ha hx
    have zy := zx.trans_dist (near_zero_le ha.of_within
      (d.mono fun e => ⟨dist_nonneg, e.le⟩))
    obtain ⟨C, _, b⟩ := zy.bounded
    exact ((b.and (ha.ev (tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop C)))).and (p zy)).mono
      fun ⟨⟨e,r⟩,py⟩ => ⟨mem_closedBall_zero_iff.mpr (e.le.trans r),py⟩
  obtain ⟨a, pos, c⟩ := ((show ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a from self_mem_nhdsWithin).and cond).exists
  change 0 < a at pos
  let A := {y | ∃ x ∈ U a, dist x y < a/2}
  have sub (y) (hy : y ∈ closure A) : y ∈ Metric.closedBall 0 a⁻¹ ∧ P a y := by
    obtain ⟨z, ⟨x,hx,d⟩, d'⟩ := Metric.mem_closure_iff.mp hy _ (half_pos pos)
    refine c x hx y ((dist_triangle x z y).trans_lt ?_)
    rw [dist_comm z y]
    exact (add_lt_add d d').trans_eq (add_halves _)
  refine ⟨a, pos, closure A, (isCompact_closedBall ..).of_isClosed_subset
    isClosed_closure (fun y hy => (sub y hy).1), ?_, fun y hy => (sub y hy).2⟩
  intro x hx
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (Metric.ball_mem_nhds _ (half_pos pos))
    fun y d => subset_closure ⟨x, hx, (dist_comm x y).trans_lt d⟩)

lemma seen {f : Fleet 1} {m red} (g : f.Full m red)
    {x : V 4} {h : Half} (hx : f.On 0 h 0 x) {w} (hw : 0 < w)
    {a : Hy ℝ} (ha : Near (𝓝 0) a) {y : Hy (V 4)} (hy : Near (𝓝 x) y) :
    Ev (Seen f w a y) := by
  have near := hy.map_nhds (g.smooth.label hx.lanes hx.field).continuousAt
  rw [g.on_label hx] at near
  have sm := near.map_nhds (f.cd_size (m := ∞)).continuous.continuousAt
  rw [f.size_zero] at sm
  have clk := (show Near (𝓝 0) (f.phase y) from near.fst).map_nhds
    (g.clock_cd 0 0 (by simpa using g.maxT_pos)).continuousAt
  have e : f.clock 0 0 = (f.node 0).time := Node.stamp_zero ..
  have pos : 0 < h.sign * (x 0 - f.clock 0 0) := hx.side
  filter_upwards [hy.ev (g.near_on hx), sm.ev (eventually_lt_nhds hw),
    ha.ev_lt ((Near.const _).mul ((hy.apply 0).sub clk)) pos,
    ha.ev_lt ((Near.const _).mul ((hy.apply 0).sub (Near.const _))) pos] with _ on sm mn mz
  exact ⟨_, on, sm, mn.le, by rw [← e]; exact mz.le⟩

/-! ## Pair control through I -/

section

variable {f : Fleet 1} {h : Half} {x y : V 4}

def heading (f : Fleet 1) := fun x => dir (sp (f.k x))

lemma heading_cont {m red} (g : f.Full m red) (hl : x ∈ f.lanes) :
    ContinuousAt (heading f) x := by
  have hf := f.lanes_subset_field hl
  have hk : ContinuousAt f.k x := by
    rw [continuousAt_pi]
    intro i
    exact ((g.smooth.phase hl hf).continuousAt_fderiv
      ((by decide : (0 : ℕ∞ω) < 3).trans_le g.smooth.order).ne').clm_apply continuousAt_const
  exact (differentiableAt_dir ((g.wav hl).sp_ne (g.reg hf).sliced)).continuousAt.comp
    (x := x) (f := sp ∘ f.k) (continuous_sp.continuousAt.comp hk)

lemma reroot {g U z p} (a : RayOn g U z p x) :
    RayOn g U x (ray g (z 0) (sp z, p) (x 0)).2 y ↔ RayOn g U z p y := by
  have e : (sp x, (ray g (z 0) (sp z, p) (x 0)).2) = ray g (z 0) (sp z, p) (x 0) :=
    Prod.ext a.pos.symm rfl
  constructor
  · rintro ⟨b, eq⟩
    rw [e] at b eq
    have c := a.through.trans b
    rw [a.through.lives.comp c.lives] at eq
    exact ⟨c, eq⟩
  · rintro ⟨b, eq⟩
    exact ⟨by rw [e]; exact a.through.changeStart b,
      by rw [e, a.through.lives.comp b.lives]; exact eq⟩

lemma relay [SiteCore] [BeamAPI] [Node.Theory] (g : f.Geometry) (hx : f.On 0 h 0 x) :
    RayOn f.g f.field x (heading f x) y ↔
      RayOn f.g f.field (f.node 0).event (f.node 0).p y := by
  obtain ⟨b, hb, eq⟩ := (g.good 0).spot_zero
  have a := hx.via
  conv_rhs => rw [← rayOn_smul hb]
  change _ ↔ Via _ _ ((f.node 0).event, b • (f.node 0).p) _
  rw [← eq, heading, rayOn_dir, g.k_fly hx, Sky.cov, sp_wav]
  exact reroot a

lemma head_back [SiteCore] [BeamAPI] [Node.Theory] (g : f.Geometry) (hx : f.On 0 h 0 x) :
    RayOn f.g f.field x (heading f x) (f.node 0).event := by
  obtain ⟨b, hb, e⟩ := (g.good 0).spot_zero
  have a := hx.via
  rw [Fleet.sky, e] at a
  replace a := (rayOn_smul hb).mp a
  exact (relay g hx).mpr ⟨a.through.sub left_mem_uIcc, by rw [ray_self]⟩

end

variable {e : Env} {laser : Bool} {s : Show e.θ}
  {l l' : Pose} {d d' : Deployment} {x : V 4}

local notation "F" => d.fleet s l
local notation "G" => d'.fleet s l'
local notation "S" => s.site.shell
local notation "R" => cap laser

lemma pass_tick (c : Crew e.farm R s) {z p}
    (a : RayOn s.site.i chamber z p x) (k : ℤ) :
    RayOn s.site.i chamber (z + tick S k) p (x + tick S k) := by
  have eq : Bichar.shift (k * (S).P) s.site.i = s.site.i := funext (per_tick c.periodic k)
  constructor
  · simp only [tick, Pi.add_apply, sp_add, sp_tx, add_zero, tx_zero]
    exact (through_shift _ (U := chamber)
      (fun y => show radius y < _ ↔ radius (y + tick S k) < _ by rw [radius_tick])).mp
      (by rw [eq]; exact a.through)
  · simp only [tick, Pi.add_apply, sp_add, sp_tx, add_zero, tx_zero]
    rw [← ray_shift, eq]
    exact a.pos

lemma nav (c : Crew e.farm R s) (v : l.Valid e.farm R S) :
    Nav e.farm R S l.source := ⟨c.toAtlas, v.beam⟩

lemma Valid.step (v : d.Valid e laser s l) (k) : (F).step k = tick S k := by
  rw [tick, v.period]; rfl

section

variable (c : Crew e.farm (cap laser) s)
  (v : d.Valid e laser s l) (v' : d'.Valid e laser s l')
  (p : Pose.Pair s.site.shell l l')
include c v v' p

lemma transverse [SiteCore] [BeamAPI] [Node.Theory] {h h' k}
    (hx : (F).On 0 h 0 x)
    (hy : (G).On 0 h' 0 (x + tick S k)) :
    heading F x ≠ heading G (x + tick S k) := by
  intro eq
  have a := pass_tick c (head_back v.safe.full.toGeometry hx) k
  rw [eq] at a
  have b := (relay v'.safe.full.toGeometry hy).mp a
  exact p.right k ((nav c v'.pose).chamber_iff.mp b).1

omit v v' p in
lemma near_stem (b : l.Valid e.farm R S)
    {a : Hy ℝ} (ha : Near (𝓝[>] 0) a)
    {x : Hy (V 4)} (hx : Ev (x ∈ l.stem S a)) :
    ∃ z : Hy Sky, Near (𝓝 l.source) z ∧ Ev (Sight e.farm S z.1 z.2) ∧
      Ev (ReachI S z.1 z.2 x) := by
  obtain ⟨z, hz⟩ := ev_exists.mp hx
  have n : Near (𝓝 l.source) z := (Near.const _).trans_dist
    (near_zero_le ha.of_within (hz.mono fun h => ⟨dist_nonneg,
      (dist_comm ..).trans_le h.1.le⟩))
  exact ⟨z, n, (n.ev ((nav c b).near b.strict)).mono fun h => h.beam.sight, hz.right⟩

lemma near_joint (pl : PortLimit e.farm R (fun [UIdx] => S) S)
    {a : Hy ℝ} (ha : Near (𝓝[>] 0) a) {w : Hy (ℤ × V 4)}
    (hw : Ev (radius w.2 ≤ 0.1335 ∧ w.2 ∈ l.stem S a ∧
      w.2 + tick S w.1 ∈ l'.stem S a)) :
    ∃ k x, Near (𝓝 (k,x)) w ∧ x ∈ chamber ∧
      x ∈ jointI S l.source l'.source k := by
  obtain ⟨_, h₁, s₁, r₁⟩ := near_stem c v.pose ha hw.right.left
  obtain ⟨_, h₂, s₂, r₂⟩ := near_stem c v'.pose ha hw.right.right
  obtain ⟨k, eq, u⟩ := (pl.joints v.pose.beam v'.pose.beam h₁ h₂ s₁ s₂).i (k := w.1)
    (y := w.2) (r₁.and r₂)
  obtain ⟨x, hx, near⟩ := u.resolve_left (p.labels k)
  have le : radius x ≤ 0.1335 :=
    le_of_tendsto (near.map_nhds cont_radius.continuousAt).tendsto hw.left
  exact ⟨k, x, ((Near.const k).tendsto.congr' (eq.mono fun h => h.symm)).prodMk_nhds near.tendsto,
    le.trans_lt (by norm_num), hx⟩

variable [SiteCore] [BeamAPI] [Node.Theory]

lemma cells (pl : PortLimit e.farm R (fun [UIdx] => S) S)
    {w : ℝ} (hw : 0 < w) {U : Set (V 4)} (hu : U ∈ 𝓝 l.e) :
    ∃ K, Cells laser s l l' d d' w U K := by
  let T (a : ℝ) := {z : ℤ × V 4 | radius z.2 ≤ 0.1335 ∧ z.2 ∈ l.stem S a ∧
    z.2 + tick S z.1 ∈ l'.stem S a}
  let P (a : ℝ) (z : ℤ × V 4) := (Seen F w a z.2 ∧ Seen G w a (z.2 + tick S z.1)) ∧
    heading F z.2 ≠ heading G (z.2 + tick S z.1) ∧
    (l.SingleHit R S l' → z.1 = 0 ∧ z.2 ∈ U) ∧ ¬ l.Apart S l'
  have cond : ∀ {a : Hy ℝ}, Near (𝓝[>] 0) a → ∀ {z : Hy (ℤ × V 4)}, Ev (z ∈ T a) →
      ∃ z₀, Near (𝓝 z₀) z ∧ ∀ {y : Hy (ℤ × V 4)}, Near (𝓝 z₀) y → Ev (P a y) := by
    intro a ha z hz
    obtain ⟨k, x, zx, xc, a₁, a₂⟩ := near_joint c v v' p pl ha hz
    change ReachI S l.z l.p x at a₁
    change ReachI S l'.z l'.p (x + tick S k) at a₂
    refine ⟨_, zx, ?_⟩
    intro y hy
    obtain ⟨_, hx⟩ := v.center xc (fun e => p.right k (e ▸ a₂)) a₁
    have xct : x + tick S k ∈ chamber := (Ray.radius_tick k x).trans_lt xc
    obtain ⟨_, ht⟩ := v'.center xct (by
      intro e
      apply p.left (-k)
      rw [← e, show Pose.step S (-k) = tick S (-k) from rfl,
        tick_neg, add_neg_cancel_right]; exact a₁) a₂
    have eq : Ev (y.1 = k) := hy.fst.open (isOpen_discrete ({k} : Set ℤ)) rfl
    have n : Near (𝓝 (x + tick S k)) (y.2 + tick S y.1) :=
      hy.snd.add (hy.fst.map_nhds (continuous_of_discreteTopology (f := tick S)).continuousAt)
    have tr := transverse c v v' p hx ht
    have h₁ := hy.snd.map_nhds (heading_cont v.safe.full hx.lanes)
    have h₂ := n.map_nhds (heading_cont v'.safe.full ht.lanes)
    have one : Ev (l.SingleHit R S l' → y.1 = 0 ∧ y.2 ∈ U) := by
      refine ev_imp.mpr fun sng => ?_
      have a := ((nav c v.pose).vx.chamber.mp a₁).1
      have b := ((nav c v'.pose).vx.chamber.mp a₂).1
      rw [ofI_tick] at b
      obtain ⟨rfl, q⟩ := (ev_const.mp sng).only a b
      obtain rfl := Cyl.injective_ofI q
      exact eq.and (hy.snd.mem hu)
    exact ((seen v.safe.full hx hw ha.of_within hy.snd).and
      (seen v'.safe.full ht hw ha.of_within n)).and
      ((h₁.ev_ne h₂ tr).and (one.and (.of_forall fun ap => ap k x a₁ a₂)))
  obtain ⟨a, ha, K, ck, tk, kp⟩ := cushion T P cond
  refine ⟨fun k => Prod.mk k ⁻¹' K, ?_, ?_, ⟨a, ha, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro k
    exact (ck.image continuous_snd).of_isClosed_subset
      (ck.isClosed.preimage (continuous_const.prodMk continuous_id)) (fun x h => ⟨(k,x),h,rfl⟩)
  · refine ((ck.image continuous_fst).finite_of_discrete).subset ?_
    rintro k ⟨x, hx⟩
    exact ⟨(k,x), hx, rfl⟩
  · intro k x h
    rw [v.step]; exact (kp h).1
  · intro k x h
    rw [v.step]; exact (kp h).2.1
  · exact fun hit _ _ h => (kp h).2.2.1 hit
  · exact fun ap _ => eq_empty_of_forall_notMem fun _ h => (kp h).2.2.2 ap
  · filter_upwards [v.narrow ha, v'.narrow ha] with _ h h' k x rr hx hy
    rw [v.step] at hy
    have t : (k,x) ∈ interior K := tk ⟨rr, h hx, h' hy⟩
    exact mem_interior_iff_mem_nhds.mpr (continuous_const.prodMk continuous_id
      |>.continuousAt (mem_interior_iff_mem_nhds.mp t))

end

/-! ## Pair clearance through expansion -/

lemma Valid.zero_east (v : d.Valid e laser s l) (hx : radius x ∈ Icc 0.114 R)
    (z : (swap d.j).ρ x = 0) :
    ∃ k, ReachX R S l.z l.p (ofI (World.switch x + tick S k)) := by
  obtain ⟨k, h⟩ := v.east hx z
  exact ⟨k, by rw [ofI_tick, v.period]; exact h⟩

lemma Valid.per_east (v : d.Valid e laser s l) (x) (k) :
    (swap d.j).ρ (x + tick S k) = (swap d.j).ρ x :=
  per_tick (s := S) (by rw [v.period]; exact v.safe.jacket.toBeamPer.east.per_ρ) k x

lemma eastern
    (c : Crew e.farm R s) (v : d.Valid e laser s l) (v' : d'.Valid e laser s l')
    (p : l.SingleHit R S l') :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x : V 4, radius x ∈ Icc 0.114 R →
      (swap d.j).ρ x ≤ a → a < (swap d'.j).ρ x := by
  let W := {x | radius x ∈ Icc 0.114 R}
  let r := (swap d.j).ρ
  let r' := (swap d'.j).ρ
  have pos (x) (hx : x ∈ W) : 0 < max (r x) (r' x) := by
    by_contra! h
    obtain ⟨i, a⟩ := v.zero_east hx
      (le_antisymm ((le_max_left ..).trans h) (v.safe.jacket.east hx).nonneg)
    obtain ⟨j, b⟩ := v'.zero_east hx
      (le_antisymm ((le_max_right ..).trans h) (v'.safe.jacket.east hx).nonneg)
    have e := Cyl.injective_ofI (p.only (k := -i+j) a (by
      rw [← ofI_tick, add_assoc, ← tick_add, add_neg_cancel_left]
      exact b)).2
    have h := c.gap_small v.pose.gap
    rw [← e, radius_tick, radius, World.sp_switch] at h
    exact h.not_ge (le_trans (by norm_num) hx.1)
  let K := W ∩ {x | x 0 ∈ Icc 0 (S).P}
  have ck : IsCompact K := by
    refine (isCompact_closedBall 0 (max (S).P R)).of_isClosed_subset
      ((isClosed_Icc.preimage cont_radius).inter
        (isClosed_Icc.preimage (continuous_apply _))) ?_
    rintro x ⟨hx, ht⟩
    rw [mem_closedBall_zero_iff, ← tx_sp x, norm_tx, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact max_le_max ht.2 ((norm_le_rad _).trans hx.2)
  have cc : ContinuousOn (fun x => max (r x) (r' x)) K :=
    fun _ hx => ((v.safe.jacket.east hx.1).cd_ρ.continuousAt.max
      (v'.safe.jacket.east hx.1).cd_ρ.continuousAt).mono_left nhdsWithin_le_nhds
  obtain ⟨u, pu, lo⟩ : ∃ u, 0 < u ∧ ∀ x ∈ K, u ≤ max (r x) (r' x) := by
    rcases K.eq_empty_or_nonempty with h|h
    · exact ⟨1, zero_lt_one, by rw [h]; simp⟩
    obtain ⟨x,hx,min⟩ := ck.exists_isMinOn h cc
    exact ⟨_, pos x hx.1, fun _ hy => min hy⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pu)] with a ha x hx h
  obtain ⟨i, hi⟩ := existsUnique_add_zsmul_mem_Ico c.period (x 0) 0 |>.exists
  rw [zero_add, zsmul_eq_mul] at hi
  have wk : x + tick S i ∈ K := ⟨by change radius _ ∈ Icc _ _; rwa [radius_tick],
    ⟨hi.1, hi.2.le⟩⟩
  have b := lo _ wk
  unfold r r' at b
  rw [v.per_east, v'.per_east] at b
  exact (lt_max_iff.mp (lt_of_lt_of_le ha b)).resolve_left h.not_gt

/-! ## Deploying -/

def nest (l : Pose) (a : V 3) : Fin 1 → Node := fun _ => (l.z, l.p, a)

def shape (d : Deployment) : Shape 1 := ⟨d.L, d.width, fun _ => d.cone⟩

lemma aux_exists (p : V 3) : ∃ a : V 3, a - (p ⬝ᵥ a) • p ≠ 0 := by
  by_contra! h
  have e : Function.Surjective (LinearMap.toSpanSingleton ℝ (V 3) p) := fun a =>
    ⟨_, (sub_eq_zero.mp (h a)).symm⟩
  simpa [V] using LinearMap.finrank_le_finrank_of_surjective e

lemma roster (c : Crew e.farm R s) (v : l.Valid e.farm R S) :
    ∃ a, Roster e.farm R s (nest l a) := by
  obtain ⟨a, ha⟩ := aux_exists ((nest l 0 0).pole s.site.i)
  have n := nav c v
  exact ⟨a, c, fun _ => ⟨n, v.strict, c.good ⟨v.beam.sight.ne,ha⟩ n.launch_radius⟩,
    fun _ _ _ _ => Subsingleton.elim .., fun _ => v.clear,
    fun _ _ hn => False.elim (hn (Subsingleton.elim ..))⟩

section
variable (e laser s l d)

structure Active : Prop where
  pose : l.Valid e.farm R S
  route : Route e.farm R s (nest l d.aux) d.shape
  safe : Safe F e.farm S d.j (order e.farm) R
  tail : (F).Tail s.toTake d.cost
  license : (F).License s d.ε
  halo : (F).Halo s.toTake d.ε d.cost
  positive : 0 < d.ε
  pitch (v) : |v| ≤ 5 * d.width → 0 < deriv l.f v
  coat : d.j = coat S F
  seat : (F).σ s.toTake 0 0 = address s l

end

lemma shape_cases (q : Shape 1) : ∃ L w b, q = ⟨L,w,fun _ => b⟩ := by
  obtain ⟨L,w,b⟩ := q
  exact ⟨L,w,b 0, congrArg _ (funext fun i => congrArg b (Subsingleton.elim i 0))⟩

lemma activate [LensAPI] [LocalTheory] [Node.Theory] [MoldAPI] [Lor.PathCalc] [ChangeAPI]
    (c : Crew e.farm R s) (v : l.Valid e.farm R S) {U h}
    (hu : U ∈ 𝓝 (address s l)) (hh : 0 < h) :
    ∃ d : Deployment, d.Active e laser s l ∧ d.L < h ∧
      closure ((d.fleet s l).page s.toTake 0) ⊆ U := by
  obtain ⟨a, r⟩ := roster c v
  obtain ⟨q, dq⟩ := r.initiate
  have pitch : Ev (∀ t, |t| ≤ 5 * q.width → 0 < deriv l.f t) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    have tn := near_zero_bound (by simpa using (Near.const 5).mul dq.width)
      (x := t) (by simpa only [Real.norm_eq_abs] using ht)
    exact tn.ev ((v.cd.continuous_deriv (by simp)).continuousAt.eventually
      (eventually_gt_nhds v.pos))
  have result : Ev (∃ d : Deployment, d.Active e laser s l ∧ d.L < h ∧
      closure ((d.fleet s l).page s.toTake 0) ⊆ U) := by
    filter_upwards [pitch, dq.route, dq.depth.ev (eventually_lt_nhds hh),
      dq.page_in (i := 0) (by rw [r.seat_zero]; exact hu)] with _ p rt lt sub
    obtain ⟨L,w,b,eq⟩ := shape_cases q
    rw [eq] at rt sub lt p
    obtain ⟨C,eps,he,t,o,f⟩ := rt.fees
    exact ⟨⟨a,L,w,b,_,C,eps⟩, ⟨v,rt,rt.safe,t,f,o,he,p,rfl,r.seat_zero 0⟩,lt,sub⟩
  exact ev_const.mp result

lemma axis_normal {g : Met} {j : Node} (h : j.Axis g 0) :
    Sky.cov g (j.spot g 0) ⬝ᵥ sliceNormal (g j.event) = 1 := by
  have hx : j.frame g 0 *ᵥ tx 1 0 = sliceNormal (g j.event) := by
    simp [h.frame_tx, tx_zero_zero]
  rw [← hx, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [Sky.cov, Node.spot, Prod.fst_zero, Prod.snd_zero,
    h.frame_wav (rad_skyDir (by simp : rad (0 : V 2) ≤ 1)),
    Bichar.dot_tx, tx_zero, one_mul, dotProduct_zero, add_zero]

lemma grad_reparam {n} {f : ℝ → ℝ} (df : ContDiff ℝ ∞ f)
    {u : V n → ℝ} {z} (du : DifferentiableAt ℝ u z) :
    grad (f ∘ u) z = deriv f (u z) • grad u z := by
  ext i
  rw [grad, pd, ((df.differentiable (by simp) _).hasDerivAt.hasFDerivAt.comp
    z du.hasFDerivAt).fderiv]
  exact mul_comm _ _

namespace Active

variable (a : d.Active e laser s l) {h : Half}
include a

lemma n : Nav e.farm R S l.source := nav a.route.toCrew a.pose

omit a in lemma zero : 0 ∈ (F).labels := by
  show (F).size 0 < _
  rw [Fleet.size_zero]; norm_num

lemma value (hx : (F).On 0 h 0 x) : (F).phase x = 0 :=
  congrArg Prod.fst (a.safe.full.on_label hx)

lemma grad_eq (hx : x ∈ (F).lanes) :
    grad (l.f ∘ (F).phase) x = deriv l.f ((F).phase x) • (F).k x :=
  grad_reparam a.pose.cd ((a.safe.full.smooth.phase hx ((F).lanes_subset_field hx)).differentiableAt
    ((by decide : (0 : ℕ∞ω) < 3).trans_le a.safe.full.smooth.order).ne')

section
variable [Node.Theory]

lemma factor : 0 < l.rate S ∧ (F).sky 0 0 = (l.z,(l.rate S)⁻¹ • l.p) := by
  have hg := a.safe.full.good 0
  obtain ⟨b, hb, eq⟩ := hg.spot_zero
  have h := axis_normal hg.origin
  rw [eq, Sky.cov] at h
  simp only [wav_smul _ _ hb.le, smul_dotProduct, smul_eq_mul] at h
  rw [show l.rate S = b⁻¹ from eq_inv_of_mul_eq_one_right h, inv_inv]
  exact ⟨inv_pos.mpr hb, eq⟩

lemma scale : 0 < (l.rate S)⁻¹ := inv_pos.mpr a.factor.1

lemma center (hf : x ∈ (F).field) (ne : x ≠ l.z) (hx : l.reaches S x) :
    ∃ h, (F).On 0 h 0 x := by
  have v : Via (F).g (F).field ((F).sky 0 0) x := by
    rw [a.factor.2]
    exact (rayOn_smul a.scale).mpr (a.n.chamber_iff.mpr ⟨hx,hf⟩)
  have eq := at_via v
  have n : x 0 ≠ ((F).sky 0 0).t := fun t => ne (by rwa [t, at_start, a.factor.2, eq_comm] at eq)
  obtain ⟨h,p⟩ := Fleet.exists_pass zero v.through n
  exact ⟨h,p,eq⟩

lemma grad_center (hx : (F).On 0 h 0 x) :
    grad (l.f ∘ (F).phase) x = l.q S x := by
  rw [a.grad_eq hx.lanes, a.value hx, a.safe.full.k_fly hx, Fleet.fly, a.factor.2,
    Sky.atTime, Pose.q, div_eq_mul_inv, mul_smul]
  change _ • Sky.cov _ (Sky.ofPhase _ (ray (F).g (l.z 0) (rescale _ (sp l.z,l.p)) _)) = _
  rw [ray_rescale a.scale]
  rw [Sky.cov, Sky.cov, ← wav_smul _ _ a.scale.le]
  rfl

lemma emits [LensAPI] (hx : (F).On 0 h 0 x) :
    Emits (F).g l.z l.p l.f (l.f ∘ (F).phase) x := by
  have w : (F).Wide := a.route.wide
  have n := w.nozzle 0 zero
  refine emits_of n ?_ (fun _ => rfl) a.scale (congrArg Prod.snd a.factor.2) ?_
  · rw [(n.switch_one hx.through.lives (w.lens hx.toPass)).map_nhds]
    exact congrArg nhds hx.eq
  exact (w.read_impact hx.toPass).mono fun _ eq => congrArg (l.f ∘ Prod.fst) eq

lemma narrow {ε} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (F).skin t ⊆ l.stem S ε := by
  let A (u) := ((F).sky 0 u).1
  let p (u) := ((F).sky 0 u).2
  let B : Label → Sky := fun u => (A u,l.rate S • p u)
  have b : B 0 = l.source := by
    unfold B A p
    rw [a.factor.2, smul_inv_smul₀ a.factor.1.ne']; rfl
  have c := (a.safe.full.nozzle 0 zero).cd.continuousAt
  have t : Tendsto B (𝓝 0) (𝓝 l.source) := by
    rw [← b]; exact c.fst.prodMk_nhds (tendsto_const_nhds.smul c.snd)
  have n := (a.n.near a.pose.strict).and (show ∀ᶠ u in 𝓝 l.source, dist u l.source < ε from
    Metric.ball_mem_nhds _ he)
  obtain ⟨r, hr, ball⟩ := Metric.eventually_nhds_iff.mp
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually n)
  filter_upwards [a.safe.full.small_size (t.eventually n),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with _ hh lt
  rintro x (⟨_,u,hx,hu⟩|hx)
  · obtain ⟨nu, dist⟩ := hh u hu.le
    exact ⟨_, dist, (nu.chamber_iff.mp ((rayOn_smul a.factor.1).mpr hx.via)).1⟩
  · obtain ⟨nx, dist⟩ := ball (lt_trans hx lt)
    exact ⟨_, dist, nx.check_iff.mpr
      ⟨nx.start, nx.launch_radius.le.trans (by norm_num [Geometry.Sector.R])⟩⟩

lemma east (hx : radius x ∈ Icc 0.114 R) (z : (swap d.j).ρ x = 0) :
    ∃ k : ℤ, ReachX R S l.z l.p (Real.exp (-(k * s.P)) • Cyl.ofE x) := by
  rw [a.coat] at z
  change (Ray.coat S F).ρ (World.switch x) = 0 at z
  obtain ⟨i,k,u,v,w⟩ := low_mem (z.trans_lt (by norm_num))
  have hu : (F).size u ≤ 0 := (trim_le (by norm_num)).mp ((congrArg Prod.fst w.symm).trans z).le
  obtain rfl : 0 = u := by
    by_contra ne
    obtain ⟨b, r, hb⟩ := ((a.safe.full.small_size (eventually_ne_nhds ne)).and
      (show ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b from self_mem_nhdsWithin)).exists
    exact r _ (hu.trans hb.le) rfl
  have p : Pod e.farm R S ((F).node i) := ⟨a.n,a.pose.strict,a.safe.full.good i⟩
  have tr := p.trace_zero.mp v.trace
  refine ⟨-k, ?_⟩
  rw [← a.route.period_eq]
  change ReachX _ _ _ _ (_ • Cyl.ofI (World.switch x))
  rw [← ofI_tick]
  apply a.n.stage_iff.mpr
  refine ⟨?_, by rw [radius_tick, radius, World.sp_switch]; exact hx.2⟩
  rw [tick_neg, ← sub_eq_add_neg]
  rw [show (F).step k = tick S k by rw [tick, a.route.period_eq]; rfl] at tr
  exact tr
end

/-! ### Phase on the limiting page -/

lemma address_copy (g : Met) (eq : ∀ y, radius y < 0.106 → g y = s.site.i y) :
    (Frame.label g s.rates s.ref.s (l.z 0) (sp l.z,l.p)).1 = address s l :=
  congrArg Prod.fst (a.n.copy (a.route.compass.mark a.n).label eq).label_eq

omit a in
lemma inside {φ r g z} (n : Nav φ r g z)
    (hx : Via g.i chamber z x) (gap : g.sheet.gap x ≤ 0)
    {t} (ht : t ≤ x 0) :
    Through g.i {x | radius x < 0.106} (x 0) (ray g.i z.t z.phase (x 0)) t := by
  have sub : Through g.i {x | radius x < 0.106} z.t z.phase (x 0) := by
    rcases le_total (x 0) z.t with h|h
    · exact n.inside_past h
    refine ⟨hx.through.lives, fun u hu => ?_⟩
    have hy := via_at (hx.through.sub hu)
    rw [uIcc_of_le h] at hu
    exact (n.gap_small (n.gap_before (n.chamber_iff.mp hy).1
      (n.chamber_iff.mp hx).1 hu.2 gap)).trans (by norm_num)
  apply sub.changeStart
  rcases le_total t z.t with h|h
  · exact n.inside_past h
  exact sub.sub (mem_uIcc.mpr (Or.inl ⟨h,ht⟩))

omit a in
lemma transfer {b} {g f : Met} {r slot t p q} (m : Frame.Label (a := b) f r slot t p q)
    (h : ∀ u ≤ t, Through f {x | radius x < 0.106} t p u)
    (eq : ∀ x, radius x < 0.106 → g x = f x) : Frame.Label g r slot t p q := by
  have pass u hu := (h u hu).congr (g' := g) fun x hx =>
    (cont_radius.continuousAt.eventually (eventually_lt_nhds hx)).mono eq
  refine ⟨m.pos, fun u hu => (pass u hu).1.lives, m.tendsto.congr' ?_⟩
  filter_upwards [eventually_le_atBot t] with u hu
  rw [(pass u hu).2]

lemma ink_event [Node.Theory] (hx : (F).On 0 h 0 x) (gap : (S).sheet.gap x ≤ 0)
    (g : Met) (eq : ∀ y, radius y < 0.106 → g y = s.site.i y) :
    Frame.Label g s.rates s.ref.s (x 0) (sp x, sp (l.q S x))
      (address s l, grad (d.ink s l) (address s l)) := by
  let z := (F).sky 0 0
  have tag : 0 ∈ (F).tags := Fleet.tags_of zero
  let y := (F).σ s.toTake 0 0
  let u (w) := ((F).ofPage s.toTake 0 w).1
  have ud : DifferentiableAt ℝ u y :=
    (a.route.ofPage_cd ⟨_,tag,rfl⟩).fst.differentiableAt (by simp)
  have ue : u y = 0 := congrArg Prod.fst (a.route.left 0 tag)
  have m := (a.route.compass.zoom.labelFacts (a.route.page_wav 0 tag)).shift hx.through.lives
  have b : (sp x, sp (l.q S x)) = rescale (deriv l.f 0) (ray (F).g z.t z.phase (x 0)) := by
    rw [← a.grad_center hx, a.grad_eq hx.lanes, a.value hx, sp_smul,
      a.safe.full.k_fly hx, Sky.cov, sp_wav]
    exact Prod.ext hx.via.pos.symm rfl
  rw [b, ← a.seat, show d.ink s l = l.f ∘ u from rfl, grad_reparam a.pose.cd ud, ue]
  refine transfer ((a.route.compass.zoom.labelFacts m).rescaled a.pose.pos) (fun t ht => ?_) eq
  exact (through_rescale a.pose.pos).mpr (inside (a.route.at_label 0 zero).toNav hx.via gap ht)

/-! ### Observation -/

lemma field (g : (S).sheet.gap x ≤ 0) : x ∈ (F).field :=
  (a.n.gap_small g).trans (by change _ < 0.134; norm_num)

lemma event [Node.Theory] : ∃ h, (F).On 0 h 0 l.e :=
  a.center (a.field a.pose.gap) a.pose.ne a.pose.event

lemma look [Node.Theory] {δ} (hδ : 0 < δ) (hx : x ∈ l.look S δ) :
    (S).sheet.gap x ≤ 0 ∧ ∃ h, (F).On 0 h 0 x := by
  rcases hx with rfl | ⟨r,g,b⟩
  · exact ⟨a.pose.gap, a.event⟩
  exact ⟨g, a.center (a.field g) (by rintro rfl; simpa using hδ.trans_le b.1) r⟩

lemma look_near {δ} {x : Hy (V 4)} (hx : Ev (x ∈ l.look S δ)) :
    ∃ y, Near (𝓝 y) x ∧ y ∈ l.look S δ := by
  rcases ev_or.mp hx with he|hr
  · exact ⟨_, (Near.const _).congr (he.mono fun h => h.symm), l.event_mem_look ..⟩
  rcases a.n.classify (x := x) (Near.const _) (ev_const.mpr a.n)
    (hr.mono fun h => (a.n.check_iff.mp h.1).1) (Near.const _)
    (hr.mono fun h => ((a.n.check_iff.mp h.1).2.trans a.n.lo_sector)) with ⟨y,n,t,-⟩ | past
  · have g := n.closed a.n.closed_inside hr.right.left
    exact ⟨y,n,.inr ⟨a.n.check_iff.mpr ⟨t, (a.n.gap_small g).le.trans (by norm_num)⟩,g,
      Near.closed ((n.apply 0).sub (Near.const _)).abs isClosed_Icc hr.right.right⟩⟩
  obtain ⟨_,lt,b⟩ := ((past.1.ev (eventually_lt_atBot (l.z 0 - δ⁻¹))).and hr.right.right).exists
  exact False.elim (lt.not_ge (by linarith only [(abs_le.mp b.2).1]))

lemma wav (hx : x ∈ (F).lanes) :
    Wav ((S).i x) (grad (l.f ∘ (F).phase) x) := by
  rw [a.grad_eq hx]
  refine (a.safe.full.wav hx).smul (a.pitch _ ?_)
  have b := Fleet.label_bound a.safe.full.width_pos (Fleet.le_wide (Fleet.label_small hx))
  rw [Prod.norm_def, Real.norm_eq_abs] at b
  exact (max_le_iff.mp b).1

lemma window [Node.Theory] [LensAPI] [MoldAPI] {M : Mold} {δ w}
    (b : M.Built s.ref) (hδ : 0 < δ) (hw : 0 < w) :
    ∃ W, d.Placed s l M δ w W := by
  obtain ⟨N,c,sm⟩ := a.route.mold
  have core := a.license.core c sm (u := 0) (w := 0) (by norm_num) (by norm_num)
  have p : |(-2 : ℝ)| ≤ 2 := by norm_num
  let P (η) (x : V 4) := radius x < 0.106 ∧ x ∈ M.D s.view (-2) (-2) ∧
    x ∈ N.D s.view 0 0 ∧ Seen F w η x
  obtain ⟨η,pos,K,ck,sub,safe⟩ := cushion (fun _ => l.look S δ) P (by
    intro t ht x hx
    obtain ⟨z,n,hz⟩ := a.look_near hx
    obtain ⟨g,h,on⟩ := a.look hδ hz
    have ne := a.safe.full.away on.lanes
    obtain ⟨_,_,fit⟩ := MoldAPI.fit b
    exact ⟨z,n,fun hy =>
      ((hy.map_nhds cont_radius.continuousAt).ev
       (eventually_lt_nhds ((a.n.gap_small g).trans (by norm_num)))).and
      ((hy.mem ((fit.roomy_D p p).isOpen.mem_nhds (a.route.in_D b p p g ne))).and
        ((hy.mem (core.openD.mem_nhds (a.route.in_D c (by norm_num) (by norm_num) g ne))).and
          (seen a.safe.full on hw ht.of_within hy)))⟩)
  have cl : closure (interior K) ⊆ K := closure_minimal interior_subset ck.isClosed
  have lane (x) (hx : x ∈ interior K) : x ∈ (F).lanes :=
    Fleet.wing_lanes _ _ (safe (interior_subset hx)).2.2.2.wing
  refine ⟨⟨interior K, l.f ∘ (F).phase⟩, ?_, rfl,
    ck.of_isClosed_subset isClosed_closure cl, fun hx => (safe (cl hx)).1,
    fun _ hx => (safe (cl hx)).2.1, η, pos, fun _ hx => (safe (cl hx)).2.2.2⟩
  exact {
    isOpen := isOpen_interior
    cd := fun hx => a.pose.cd.contDiffAt.comp _ (core.smooth.phase (lane _ hx)
      (.inl (safe (interior_subset hx)).2.2.1))
    wav := fun hx => a.wav (lane _ hx)
    rate := a.factor.1
    cloud := sub
    emits := fun hx => a.emits (a.look hδ hx).2.choose_spec
    value := fun hx => congrArg l.f (a.value (a.look hδ hx).2.choose_spec)
    grad := fun hx => a.grad_center (a.look hδ hx).2.choose_spec
  }

lemma valid [Node.Theory] [LensAPI] [MoldAPI] : d.Valid e laser s l where
  pose := a.pose
  safe := a.safe
  tail := a.tail
  license := a.license
  positive := a.positive
  period := a.route.period_eq
  pitch := a.pitch
  center := a.center
  at_event := a.event
  grad_center := a.grad_center
  east := a.east
  σ := a.seat
  address_copy := a.address_copy
  ink_event := a.ink_event a.event.choose_spec a.pose.gap
  narrow := a.narrow
  window := a.window
  halo := a.halo

end Active

public theorem theory [SiteCore] [SiteData] [Stage] [StoryAPI] [CrewAPI]
    [Node.Theory] [LocalTheory] [LensAPI] [ChangeAPI]
    [MoldAPI] [Lor.PathCalc] [BeamAPI] [HeaderWeak] [PortAPI] : DeployAPI where
  deploy h v hu hh := by
    obtain ⟨d,a,p⟩ := activate (CrewAPI.crew h) v hu hh
    exact ⟨d,a.valid,p⟩
  solo h v hδ := by
    obtain ⟨_,a,-⟩ := activate (CrewAPI.crew h) v univ_mem zero_lt_one
    obtain ⟨_,b,-⟩ := a.route.mold
    obtain ⟨w,p⟩ := a.window b hδ zero_lt_one
    exact ⟨w,p.ready⟩
  pair h v v' p hw hu := by
    have b := h.bare.story.posture.header
    exact cells (CrewAPI.crew h) v v' p (b.strongLimit b.coated.strong_const).ports hw hu
  east h v v' := eastern (CrewAPI.crew h) v v'

end Generic.Waves.Deployment
end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.Waves.Deployment.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

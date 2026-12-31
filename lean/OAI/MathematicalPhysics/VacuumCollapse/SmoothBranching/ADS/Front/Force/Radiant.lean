module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force.Hearth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIParaCups
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysAPI

/-!
# Localizing the launch waves

We estimate the medium and hard incoming source rung by rung in frequency,
starting with one filament. Commute the microlocal products with drift
vector fields and scalar factors. This gives concentration on the launch
sheet, control of derivatives *along* that sheet, and negligible energy
lost by time tapering.
The second part is the radial reduction for observables acting on
this rung wave, giving the microlocal drive estimates at the rung level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open Ultra Micro RM Years Action MeasureTheory Set Filter Gauge
open scoped Real ContDiff Topology Years.TimePrice FastInstances FastInstances.Normed

variable [Request] [Design] [Scene]
  {I J : Type} [Fintype I] [Fintype J]

section

variable {X : Hy (COp I J)} {p a : Hy ℝ} {f : Hy (ESU → Arr I)}
local notation "Ob" => OBall faint
local notation "G" => L2 cylVol

/-- TF order -½, localized to the rung in the sense of bounds to all orders. -/
structure Weld (p a : Hy ℝ) (X : Hy (COp I J)) : Prop where
  pos : Ev (0 < p)
  op (t : ℝ) : Rough faint (m⁻¹ * a * p^t) (-0.5 - t) .T .F X

def heat [UIdx] (X : COp I J) (f : ESU → Arr I) : ESU → Arr J :=
  toFn (X (coeff f))

variable [RoughAPI]

lemma Weld.ball (w : Weld p a X) {r : Hy ℝ} {t k : ℝ}
    (h : Ob (temp k) (coeff f) (m*r)) :
    Ob (full t) (X (coeff f)) (a * r * p^(t-0.5-k)) :=
  let y : OMB faint (temp k) (full t) X _ :=
    (w.op (t-0.5-k)).shift.omb (by linarith)
  (y.ap h).trans (by price [])

variable [BaseAPI]

omit [RoughAPI] in
lemma full_clean (hf : Ev (Clean f)) : Full (coeff f) :=
  fun t => hf.mono fun h => fits_full_coeff_infty h.per h.cm t

lemma Weld.wfull (w : Weld p a X) (hf : Ev (Clean f)) : Full (X (coeff f)) :=
  (w.op 0).ready.ap (full_clean hf).conorm

lemma Weld.eq (w : Weld p a X) (hf : Ev (Clean f)) :
    Ev (coeff (heat X f) = X (coeff f)) :=
  (w.wfull hf).rep.mono CRep.coeff_eq

lemma Weld.cost (w : Weld p a X) {r : Hy ℝ} (hf : Ev (Clean f))
    (h : Ob (temp (-0.5)) (coeff f) (m*r)) :
    heat X f ≲g[faint, G] (a*r) := by
  apply (cyl_iff (w.wfull hf).rep).mpr
  simpa using (w.ball (t := 0) h)

lemma Weld.at_point (w : Weld p a X) {r : Hy ℝ}
    (h : Ob (temp (-0.5)) (coeff f) (m*r)) (x : Hy ESU) :
    ‖heat X f x‖ ≲[faint] a*r*p^3 := by
  have c := w.ball (t := 3) h
  have g : Ev (‖heat X f x‖ ≤ 16 * wnorm (full 3) (X (coeff f))) :=
    c.fits.mono fun z => norm_toFn_le z _
  price [g, c.norm, w.pos]

def scale (b : ESU → ℝ) (f : ESU → Arr I) := fun x => b x • f x

def blade [Period] (b : ESU → ℝ) (X : COp I J) : COp I J :=
  scalarOp (fun x => b x) ⊚ X - X ⊚ scalarOp (fun x => b x)

variable {b : Hy (ESU → ℝ)}

omit [BaseAPI] in
lemma Weld.cut (w : Weld p a X) (hb : Coeff faint 1 b) :
    Weld p (a/p) (blade b X) where
  pos := w.pos
  op t := by
    refine ((w.op (t-1)).comm_scalarOp hb.ofReal).adjust ?_ (by linarith)
    price [w.pos]

lemma scale_coeff (hb : Coeff faint 1 b) (hf : Ev (Continuous f)) :
    Ev (scalarOp (fun x => b x) (coeff f) = coeff (scale b f)) := by
  filter_upwards [hb.ofReal.memLp (p := 2), hf] with _ y z
  rw [scalarOp_coeff y (memLp_cylVol z)]
  unfold scale
  simp

lemma Weld.coeff_scale (w : Weld p a X) (hf : Ev (Clean f))
    (hb : Coeff faint 1 b) :
    Ev (coeff (scale b (heat X f)) = blade b X (coeff f) + X (coeff (scale b f))) := by
  have x := (w.op 0).ready
  have y := (full_clean hf).conorm
  have g : Ev (Continuous (heat X f)) := ((w.wfull hf).cm 1).mono fun z => z.continuous
  filter_upwards [hb.ofReal.smooth_scalarOp.ready.mul_ap x y,
    x.mul_ap hb.ofReal.rough_scalarOp.ready y, w.eq hf, scale_coeff hb g,
    scale_coeff hb (hf.mono fun z => z.cm.continuous)] with _ r s t u v
  rw [Force.blade, MatOp.sub_ap, r, s, v, sub_add_cancel, ← t, u]

lemma Weld.scale_heat (w : Weld p a X) (hf : Ev (Clean f)) (hb : Coeff faint 1 b)
    (g : Ev (Clean (scale b f))) :
    Ev (scale b (heat X f) = heat (blade b X) f + heat X (scale b f)) := by
  have i := w.wfull hf
  have j := (w.cut hb).wfull hf
  have k := w.wfull g
  filter_upwards [w.coeff_scale hf hb, hb.per, hb.cont, i.rep, i.cm 0, j.rep, j.cm 0, k.rep, k.cm 0]
    with _ e y z r s u v l q
  rw [← toFn_coeff (f := scale b (heat X f)) _ (z.smul s.continuous), e]
  · exact (u.add l).toFn_eq (v.continuous.add q.continuous)
  · intro x
    unfold scale heat
    rw [y _, r.per _]

lemma Weld.vanish (w : Weld p a X) (hf : Ev (Clean f)) (hb : Coeff faint 1 b)
    (off : Ev (scale b f = 0)) :
    Ev (scale b (heat X f) = heat (blade b X) f) := by
  filter_upwards [w.coeff_scale hf hb, hb.per, hb.cont, (w.wfull hf).rep, (w.wfull hf).cm 0, off]
    with _ e y z r s k
  rw [← toFn_coeff (f := scale b (heat X f)) _ (z.smul s.continuous), e, k, (CRep.zero).coeff_eq,
    map_zero, add_zero]
  · rfl
  · intro x
    unfold scale heat
    rw [y _, r.per _]

lemma Weld.chill (w : Weld p a X) (hf : Ev (Clean f)) (hb : Coeff faint 1 b)
    (off : Ev (scale b f = 0)) (h : Ob (temp (-0.5)) (coeff f) m)
    (n : ℕ) :
    scale (b^n) (heat X f) ≲g[faint, G] (a / p^n) := by
  induction n generalizing a X with
  | zero =>
    unfold scale
    simpa using w.cost (r := 1) hf (by simpa)
  | succ n ih =>
    have k := ih (w.cut hb)
    refine (k.trans ?_).congr ?_
    · simp only [pow_succ]
      price []
    · filter_upwards [w.vanish hf hb off] with _ e
      rw [← e]
      funext x
      simp [scale, pow_succ, mul_smul]
lemma Weld.drift_ball (w : Weld p a X) (hf : Ev (Clean f))
    {v : Hy (ESU → V 4)} (hv : Coeff faint 1 v) (ht : Ev (IsTangent v))
    (h : Ob (temp (-0.5)) (coeff f) m)
    (g : Ob (temp (-0.5)) (coeff (vfDer v f)) m) :
    Ob 1 (coeff (vfDer v (heat X f))) a := by
  let D : Hy (COp I J) := RM.diffOp v ⊚ X - X ⊚ RM.diffOp v
  have wc : Weld p a D := ⟨w.pos, fun t => by
    simpa [D] using (w.op t).comm_diffOp hv ht⟩
  have u : Ob 1 (D (coeff f)) a := by
    simpa using wc.ball (t := 0) (k := -0.5) (r := 1) (by simpa)
  have r : Ob 1 (X (coeff (vfDer v f))) a := by
    simpa using w.ball (f := vfDer v f) (t := 0) (k := -0.5) (r := 1) (by simpa)
  apply (u.add r).congr
  have k := (w.op 0).ready
  have y := (full_clean hf).conorm
  filter_upwards [k.mul_ap (hv.ready_diffOp ht) y, hv.smooth_diffOp.ready.mul_ap k y,
    hf, hv.cont, (w.wfull hf).rep, (w.wfull hf).cm 1] with _ s t i j r l
  rw [show D = _ from rfl, MatOp.sub_ap, t, s, diffOp_coeff j i.per
    (i.cm.of_le (by simp)), sub_add_cancel, ← r.coeff_eq, diffOp_coeff j r.per (by simpa using l)]
  rfl

lemma Weld.lag_ball (w : Weld p a X) (hf : Ev (Clean f)) (hb : Coeff faint 1 b)
    (h : Ob (temp (-0.5)) (coeff f) m)
    (g : Ob (temp 0.5) (coeff (scale b f)) m) (t : ℝ) :
    Ob (full t) (coeff (scale b (heat X f))) (a*p^(t-1)) := by
  have k := (w.cut hb).ball (t := t) (r := 1) (k := -0.5) (f := f) (by simpa)
  have l := w.ball (t := t) (r := 1) (k := 0.5) (f := scale b f) (by simpa)
  refine ((k.trans ?_).add (l.trans ?_)).congr ((w.coeff_scale hf hb).mono Eq.symm)
  all_goals price [w.pos]

end
/-! ## Welded action of the injection, at a frequency rung -/

def hoop := plateau 1 8

def headOp [UIdx] (p : ℝ) : COp WaveIx WaveIx :=
  MatOp.diag fun i => ((hoop (lam i.1 / p) * gauzeBand (tau i.1.1 / p) : ℝ) : ℂ)

omit [Request] [Design] [Scene] in
lemma hoop_cut : RingCut hoop := by
  refine ⟨plateau.smooth .., 10, by norm_num, fun x h => ?_⟩
  have k : x ∈ Ioo (1-0.01) (8+0.01) := by_contra fun g => h (plateau.zero g)
  exact ⟨by linarith [k.1], by linarith [k.2]⟩

lemma head_eq [UIdx] [JointAPI] {p : ℝ} (hp : 1 ≤ p) {x : Wave} (hx : InCone 0.01 x) :
    headOp p x = rung p x := by
  funext i
  have e : headOp p x i = hoop (lam i.1 / p) • rung p x i := by
    rw [rung, MatOp.sub_ap, Pi.sub_apply, lo_apply, lo_apply, ← sub_smul, ← mul_smul]
    simp [headOp, gauzeBand, MatOp.diag_ap, div_div, mul_comm]
  rw [e]
  by_cases h : rung p x i = 0
  · rw [h, smul_zero]
  obtain ⟨k, a, b⟩ := interval_support (by linarith) (by linarith) h
  rw [hoop, plateau.one, one_smul]
  refine ⟨(one_le_div (by linarith)).mpr (a.trans
    ((abs_tau_le _).trans (tlam_le_lam _))), (div_le_iff₀ (by linarith)).mpr ?_⟩
  obtain ⟨_, _, r⟩ := cone_support hx k
  have : lam i.1 ≤ |tau i.1.1| + slam i.1.2 := by
    apply le_of_sq_le_sq _ (add_nonneg (abs_nonneg _) (slam_pos _).le)
    rw [lam_sq, add_sq, sq_abs]
    nlinarith [abs_nonneg (tau i.1.1), slam_pos i.1.2]
  linarith

section

variable {p : Hy ℝ} [GlideAPI]

lemma head_zoom (hp : Ev (1 ≤ p)) : ZoomSmooth .base 1 p (headOp p) := by
  classical
  have g : ContDiff ℝ ∞ gauzeBand := by
    have h : ContDiff ℝ ∞ gauze :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact (h.comp (contDiff_id.div_const 2)).sub h
  exact fun t => ((focus_lam_mul hoop_cut g hp).zoom t).smooth

variable [Kit]

def arc [UIdx] (p : ℝ) (X : COp I Ix.State) : COp I WaveIx :=
  m⁻¹ • (headOp p ⊚ (injectU† ⊚ X))

variable {X : Hy (COp I Ix.State)} [KitCost] [RoughAPI]

lemma arc_weld (hp : Ev (1 ≤ p)) (hx : Smooth .base 1 (-1) X) :
    Weld p 1 (arc p X) where
  pos := hp.mono (lt_of_lt_of_le zero_lt_one)
  op t := by
    have r := ((head_zoom hp (-t)).rough.mul (KitCost.u.dag.mul (hx.tt (by norm_num)))).rsmul m⁻¹
    exact (r.mono_budget faint.base_le).adjust (by price [hp]) (by linarith)

lemma arc_eq [JointAPI] (hp : Ev (1 ≤ p)) (hx : Smooth .base 1 (-1) X)
    (ins : Ev (Insert 0.01 injectU)) {x : Hy (CField I)} (h : Full x) :
    Ev (step p (X x) = arc p X x) := by
  have y := KitCost.u.dag
  have z := hx.tt (by norm_num)
  filter_upwards [ins, hp, y.ready.mul_ap z.ready h.conorm,
    (head_zoom hp 0).ready.mul_ap (y.mul z).ready h.conorm] with _ a b c d
  rw [arc, MatOp.smul_ap, d, c, step, head_eq b]
  rw [InCone, ← (rowFin_coneCut _).mul_ap, ← dag_coneCut, ← MatOp.dag_mul, a.cone]

end
/-! ## Localization of one launch rung -/

/-- Output launched from one generating filament at one rung. -/
structure Flare (a hot : Bool) (p : Hy ℝ) (u : Hy Wave) : Prop where
  chime : Ev (Chime hot p u)
  fired : ∃ (I : Type) (_ : Fintype I) (X : Hy (COp I WaveIx))
    (s : Hy Slide) (f : Hy (ESU → Arr I)),
    Weld p 1 X ∧ Fil a s faint 1 f ∧ Ev (u = X (coeff f))

lemma spark [Kit] [KitCost] [JointAPI] [BaseAPI] [GlideAPI] [RoughAPI]
    {X : Hy (COp I Ix.State)} {s : Hy Slide} {a hot : Bool}
    {p : Hy ℝ} {f : Hy (ESU → Arr I)} (ins : Ev (Insert 0.01 injectU))
    (hp : Ev (Stair hot p)) (hf : Fil a s faint 1 f) (hx : Smooth .base 1 (-1) X) :
    Flare a hot p (step p (X (coeff f))) where
  chime := (ins.and hp).mono fun ⟨i, j⟩ => rung_chime i j _
  fired :=
    let k := hp.mono Stair.one
    ⟨I, _, _, _, _, arc_weld k hx, hf, arc_eq k hx ins hf.full⟩

local notation "Gl" => L2 cylVol
local notation "Ob" => OBall faint

variable {a hot : Bool} {p : Hy ℝ} {u : Hy Wave} [BaseAPI]

lemma Fil.payload [Sparse] {s : Hy Slide} {f : Hy (ESU → Arr I)}
    (h : Fil a s faint 1 f) :
    Ob (RM.temp (-0.5)) (coeff f) m :=
  (h.line Cost.tone_faint).temp_cost Cost.tone_faint

variable [JointAPI]

lemma Chime.fin [UIdx] {p x} (h : Chime hot p x) : FinSupp x :=
  h.window.fin h.stair.levels

namespace Flare

variable (F : Flare a hot p u)
include F

omit [BaseAPI] [JointAPI] in
lemma high : Ev (1 ≤ p) := F.chime.mono fun k => k.stair.one

lemma rep : Ev (CRep u (toFn u)) :=
  F.chime.mono fun k => .to_fn (k.fin.fits _)

lemma fresh : Ev (Clean (toFn u)) :=
  (F.rep.and F.chime).mono fun ⟨i, k⟩ => ⟨i.per, cm_toFn_fin k.fin⟩

variable [Sparse] [RoughAPI]

omit [JointAPI] in
lemma energy (t : ℝ) : Ob (full t) u (p^t) := by
  obtain ⟨I, _, _, _, f, w, h, e⟩ := F.fired
  have r := w.ball (f := f) (k := -0.5) (t := t) (r := 1) (by simpa using h.payload)
  exact (r.trans (by price [w.pos])).congr (e.mono Eq.symm)

lemma size : toFn u ≲g[faint, Gl] 1 :=
  (cyl_iff F.rep).mpr (by simpa using F.energy 0)
end Flare

omit [JointAPI] [BaseAPI] in
lemma Tile.clean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (ESU → E)} (h : Tile f) : Ev (Clean f) :=
  (h.coeff.per.and h.smooth).mono fun ⟨p, m⟩ => ⟨p, m⟩

section
omit [JointAPI]

variable {f : Hy (ESU → Arr I)} {B : Hy ℝ}

lemma wrap (hf : Ev (Clean f)) (h : Ob 1 (coeff f) B) :
    f ≲g[faint, Gl] B :=
  (cyl_iff (hf.mono fun z => ⟨z.per, memLp_cylVol z.cm.continuous, rfl⟩)).mpr h

variable [RoughAPI]

lemma wrap_d (hf : Ev (Clean f)) (h : Ob (full 1) (coeff f) B) (i : Fin 4) :
    Ederiv i f ≲g[faint, Gl] B := by
  apply wrap (hf.mono fun z => z.e i)
  have r : OMB faint (full 1) 1 (frameOp (I := I) i) 1 :=
    (Rough.frameOp i).shift.omb_one
  exact ((r.ap h).congr (hf.mono fun z => (coeff_Ederiv z.per z.one i).symm)).trans (by price [])

omit [BaseAPI] in
lemma wrap_scale (h : f ≲g[faint, Gl] B) {b : Hy (ESU → ℝ)} (hb : Coeff faint 1 b) :
    scale b f ≲g[faint, Gl] B := by
  refine (h.lscale (s := 1) ?_).trans (by price [])
  intro x
  unfold scale
  simp only [norm_smul]
  price [hb.val x]

omit [BaseAPI] [RoughAPI] in
lemma d_scale (hf : Ev (Clean f)) {b : Hy (ESU → ℝ)} (hb : Ev (Clean b)) (i : Fin 4) :
    Ev (Ederiv i (scale b f) = scale (Ederiv i b) f + scale b (Ederiv i f)) :=
  (hf.and hb).mono fun ⟨x, y⟩ => funext fun _ => frD_smul _ (y.one _) (x.one _) _

end

namespace Flare

variable [RoughAPI] [Sparse] (F : Flare a hot p u)
include F

lemma d_cost (i) : Ederiv i (toFn u) ≲g[faint, Gl] p := by
  apply wrap_d F.fresh
  simpa using (F.energy 1).congr (F.rep.mono fun z => z.coeff_eq.symm)

lemma drift_cost (i) : vfDer (drift a i) (toFn u) ≲g[faint, Gl] 1 := by
  have t := tile_drift a i
  apply wrap ((F.fresh.and t.clean).mono fun ⟨x, y⟩ => x.vf y)
  obtain ⟨_, _, _, _, _, w, h, e⟩ := F.fired
  apply (w.drift_ball h.clean (t.coeff.mono_budget Cost.tone_faint) (drift_tangent a i)
    h.payload (h.d_drift i).payload).congr
  filter_upwards [e] with _ k
  rw [k]; rfl

section
variable [SpectralAPI]

omit [JointAPI] in
lemma delayed (t : ℝ) : Ob (full t) (coeff (scale (query a) (toFn u))) (p^(t-1)) := by
  obtain ⟨_, _, _, _, _, w, h, e⟩ := F.fired
  have r := w.lag_ball h.clean ((query_coeff a).mono_budget Cost.tone_faint)
    h.payload (h.delay.temp Cost.tone_faint) t
  refine (r.trans (by price [])).congr ?_
  filter_upwards [e] with _ k
  rw [k]; rfl

omit [SpectralAPI] [RoughAPI] in
lemma dq_clean : Ev (Clean (scale (query a) (toFn u))) :=
  (F.fresh.and (query_clean a)).mono fun ⟨x, y⟩ => x.smul y

lemma dq : scale (query a) (toFn u) ≲g[faint, Gl] p⁻¹ :=
  wrap F.dq_clean ((by simpa using F.delayed 0 :
    Ob 1 _ (p ^ (-1:ℝ))).trans (by price [F.high]))

lemma dqdt : scale (query a) (Ederiv 0 (toFn u)) ≲g[faint, Gl] 1 := by
  have k := wrap_d F.dq_clean (B := 1) (by simpa using F.delayed 1) 0
  apply (k.lsub (wrap_scale F.size (((query_coeff a).mono_budget Cost.tone_faint).ederiv 0))).congr
  filter_upwards [d_scale F.fresh (query_clean a) 0] with _ e
  rw [e]
  funext x
  simp only [Pi.add_apply]
  abel
end

omit [JointAPI] in
lemma freeze {b : Hy (ESU → ℝ)} (hb : Coeff faint 1 b)
    (off : Ev (∀ x, Here a x → b x = 0)) (n : ℕ) :
    scale (b^n) (toFn u) ≲g[faint, Gl] (p^n)⁻¹ := by
  obtain ⟨_, _, _, _, f, w, h, e⟩ := F.fired
  refine ((w.chill h.clean hb ?_ h.payload n).trans (by price [])).congr ?_
  · filter_upwards [h.off hb.per off] with _ r
    funext x
    unfold scale
    by_cases k : f x = 0
    · rw [k, smul_zero]; rfl
    · rw [r x k, zero_smul]; rfl
  · filter_upwards [e] with _ k
    rw [k]; rfl

omit [JointAPI] in
lemma time_tail (n : ℕ) :
    (fun x => (1 - veil x) • toFn u x) ≲g[faint, Gl] (p^n)⁻¹ := by
  have k : Coeff faint 1 (fun x => 1 - inset x) :=
    .sub (.const_std _) (inset_coeff.mono_budget Cost.tone_faint)
  have g := F.freeze k (clear_ev.mono fun c x h => sub_eq_zero.mpr
    (inset_launch c h.1).symm) n
  have v : Coeff faint 1 (fun x => 1 - veil x) :=
    .sub (.const_std _) (veil_coeff.mono_budget Cost.tone_faint)
  apply (wrap_scale g v).congr
  exact .of_forall (by
    intro
    funext x
    unfold scale
    rcases inset_or x with y|y <;> simp [y])

end Flare

section
omit [BaseAPI] [JointAPI]

def fin [UIdx] (a : Bool) (x : S3) := vane a (0, x)

def shade [UIdx] (a : Bool) := mask a 0.3

lemma fin_eq [UIdx] (a : Bool) (x : ESU) : fin a x.2 = vane a x := by
  cases a <;> cases x <;> rfl

lemma shade_on [UIdx] {x : ESU} (h : shade a x ≠ 0) : Patch a 0.35 x :=
  by_contra fun g => h (mask_zero (by norm_num) g)

lemma finish [UIdx] {x : ESU} (h : Patch a 0.35 x) : fin a x.2 = aim a x := by
  rw [fin_eq, vane, h.mask, one_smul]

variable [Sparse] [RoughAPI]

omit [RoughAPI] in
lemma tile_shade (a : Bool) : Tile (shade a) := tile_mask a (by norm_num)

omit [Sparse] [RoughAPI] in
lemma steps {E K : Type} [NormedAddCommGroup E] (s : Finset K) {f : Hy (K → E)}
    {A : Hy ℝ} (h : ∀ i, ‖f i‖ ≲[faint] A) : ‖∑ i ∈ s, f i‖ ≲[faint] A := by
  classical
  induction s using Finset.induction with
  | empty => simp; price []
  | @insert i s k r =>
    simp only [Finset.sum_insert k]
    have k : Ev (‖f i + ∑ j ∈ s, f j‖ ≤ ‖f i‖ + ‖∑ j ∈ s, f j‖) :=
      .of_forall (norm_add_le ..)
    price [k, h i, r]

lemma tile_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Hy (ESU → E)} (t : Tile g)
    (x : Hy S3) (v : Hy (V 3)) :
    ‖g (0, x) - g (0, S3.exp v * x)‖ ≲[faint] ‖v‖ := by
  let d' : Hy (ℝ → E) := fun r => ∑ i, v i • Ederiv i.succ g (0, S3.exp (r • v) * x)
  have k (r : Hy ℝ) : ‖d' r‖ ≲[faint] ‖v‖ := by
    unfold d'
    apply steps
    intro i
    simp only [norm_smul]
    have k : Ev (‖v i‖ ≤ ‖v‖) := .of_forall (norm_le_pi_norm v i)
    price [k, ((t.coeff.ederiv i.succ).mono_budget Cost.tone_faint).val
      (0, S3.exp (r • v) * x)]
  obtain ⟨A, h, m⟩ := upper (fun y => ‖d' y‖) k
  have u : Ev (‖g (0, x) - g (0, S3.exp v * x)‖ ≤ A) := by
    filter_upwards [t.smooth, m] with _ y z
    have r (s : ℝ) : HasDerivAt (fun r => g (0, S3.exp (r • v) * x)) (d' s) s := by
      simpa [d'] using Slip.curve y (hasDerivAt_const s (0:ℝ)) v x
    simpa [S3.exp_zero] using (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (r s).hasDerivWithinAt) (fun s _ => z.2 s) (mem_univ 1) (mem_univ 0)
  price [h, u]

end

def shaded [UIdx] (a : Bool) (u : Wave) := scale (shade a) (toFn u)

namespace Flare

variable [Sparse] [RoughAPI] (F : Flare a hot p u)
include F

omit [JointAPI] in
lemma unlit : (toFn u - shaded a u) ≲g[faint, Gl] p⁻¹ := by
  have k : Coeff faint 1 (fun x => 1 - shade a x) :=
    .sub (.const_std _) ((tile_shade a).coeff.mono_budget Cost.tone_faint)
  refine ((F.freeze k ?_ 1).trans (by simp; exact .rfl)).congr ?_
  · exact .of_forall (fun _ h => sub_eq_zero.mpr (h.2.mono (by norm_num)).mask.symm)
  · exact .of_forall (by intro; funext x; simp [scale, shaded, sub_smul])

omit F [Sparse] [RoughAPI] [BaseAPI] [JointAPI] in
lemma e0_shade [UIdx] {a : Bool} (h : Clean (shade a)) (x : ESU) :
    Ederiv 0 (shade a) x = 0 := by
  rcases x with ⟨t, x⟩
  rw [Ederiv_time (h.one _)]
  rw [show (fun t => shade a (t, x)) = (fun _ => shade a (0, x)) by
    exact funext fun _ => mask_space _ _ rfl, deriv_const]

lemma tangent : Slip.Tangential faint p (fin a) (shaded a u) := by
  have v := tile_vane a
  have s := (tile_shade a).clean
  have k := (tile_shade a).coeff.mono_budget Cost.tone_faint
  have g : Ev (Clean (shaded a u)) :=
    (F.fresh.and s).mono fun ⟨x, y⟩ => x.smul y
  refine ⟨by price [F.high], ?_, ?_, g.mono Clean.cm, g.mono Clean.per, ?_, ?_⟩
  · exact v.smooth.mono fun x => x.continuous.comp (continuous_const.prodMk continuous_id)
  · intro x w i
    have j : Ev (|fin a x i - fin a (S3.exp w * x) i| ≤
        ‖fin a x - fin a (S3.exp w * x)‖) := .of_forall (norm_le_pi_norm (fin a x - fin a (S3.exp w * x)) i)
    unfold fin at *
    price [j, tile_step v x w]
  · apply (wrap_scale (F.d_cost 0) k).congr
    filter_upwards [s, d_scale F.fresh s 0] with _ k' e
    funext x
    rw [shaded, e, Pi.add_apply]
    unfold scale
    rw [e0_shade k', zero_smul, zero_add]
  · intro i
    apply ((wrap_scale F.size (k.ederiv i.succ)).ladd (wrap_scale (F.drift_cost i) k)).congr
    filter_upwards [s, d_scale F.fresh s 0, d_scale F.fresh s i.succ] with _ k' e d
    funext x
    rw [Slip.across, shaded, e, d, Pi.add_apply, Pi.add_apply]
    unfold scale
    rw [e0_shade k', zero_smul, zero_add]
    by_cases z : shade a x = 0
    · simp [z]
    have r := shade_on z
    rw [finish r, drift_vf, r.mask, one_smul, smul_add]
    rw [add_assoc, smul_comm (aim a x i) (shade a x)]

end Flare
/-! ## Angular energy

We test multiplication of the output by `f` of the angle. Split
the filament by an angular mask. The portion in the angular
support is small in temporal `H^{-1/2}` by the line argument.
The remaining portion is separated in angle from any output
where the test is appreciable; leakage is again very small, now
**pointwise**, by commuting with the squared angular separation.

This lets us work at the required angular resolution with no
quantitative dependence on the derivative thresholds of the
rough calculus.
-/

section
omit [JointAPI]

omit [BaseAPI] in
lemma Line.scale {f : Hy (ESU → Arr I)} (h : Line faint f)
    {b : Hy (ESU → ℝ)} (hb : Ev (Continuous b)) (bound : Ev (∀ x, |b x| ≤ 1)) :
    Line faint (scale b f) where
  cont := (hb.and h.cont).mono fun ⟨x, y⟩ => x.smul y
  sup x := by
    have k := bound.mono fun z => z x
    unfold Force.scale
    simp only [norm_smul]
    price [k, h.sup x]
  mass y := by
    have k : Ev ((∫ t, ‖Force.scale b f (t, y)‖ ∂timeVol) ≤ ∫ t, ‖f (t, y)‖ ∂timeVol) := by
      filter_upwards [bound, h.cont] with _ g c
      refine integral_mono_of_nonneg (by exact .of_forall fun t => norm_nonneg _)
        (?_) (.of_forall fun t => ?_)
      · exact (c.comp (continuous_id.prodMk continuous_const)).norm.integrableOn_Ioc
      · change ‖Force.scale b f (t, y)‖ ≤ _
        rw [Force.scale, norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (g _)
    have n : Ev (0 ≤ ∫ t, ‖Force.scale b f (t, y)‖ ∂timeVol) :=
      .of_forall (integral_nonneg (fun _ => norm_nonneg _))
    price [k, n, h.mass y]

/-- Safe reciprocal of an angular gap (argument already divided by
the threshold). -/
def jaw (x : ℝ) := 1 / (1 + Real.smoothTransition (x-1) * (x-1))

section
omit [Request] [Design] [Scene] [BaseAPI]

lemma jaw_pos (x : ℝ) : 1 ≤ 1 + Real.smoothTransition (x-1) * (x-1) := by
  rcases le_total 0 (x-1) with h|h
  · exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) h)
  · rw [Real.smoothTransition.zero_of_nonpos h, zero_mul, add_zero]

lemma jaw_smooth : ContDiff ℝ ∞ jaw :=
  contDiff_const.div
    (contDiff_const.add ((Real.smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const)).mul (contDiff_id.sub contDiff_const)))
    (fun x => (lt_of_lt_of_le zero_lt_one (jaw_pos x)).ne')

lemma jaw_size (x : ℝ) : |jaw x| ≤ 1 := by
  have k := jaw_pos x
  rw [jaw, abs_div, abs_one, abs_of_pos (by linarith), div_le_one (by linarith)]
  exact k

lemma jaw_eq {d x : ℝ} (hd : 0 < d) (h : 2*d ≤ x) :
    x * jaw (x/d) = d := by
  rw [jaw, Real.smoothTransition.one_of_one_le
    (by linarith [(le_div_iff₀ hd).mpr h]), one_mul, add_sub_cancel]
  have hx : 0 < x := by linarith
  field_simp
end

variable [RoughAPI] {X : Hy (COp I J)} {a' : Hy ℝ} {f : Hy (ESU → Arr I)}

omit [RoughAPI] in
lemma Clean.rep [UIdx] {f : ESU → Arr I} (h : Clean f) : CRep (coeff f) f :=
  ⟨h.per, memLp_cylVol h.cm.continuous, rfl⟩

lemma Weld.heat_add (w : Weld p a' X) (hf : Ev (Clean f))
    {g : Hy (ESU → Arr I)} (hg : Ev (Clean g)) :
    Ev (heat X (f+g) = heat X f + heat X g) := by
  have i := w.wfull hf
  have j := w.wfull hg
  filter_upwards [hf, hg, i.rep, i.cm 0, j.rep, j.cm 0] with _ x y r s u v
  rw [heat, (x.rep.add y.rep).coeff_eq, map_add]
  exact (r.add u).toFn_eq (s.continuous.add v.continuous)

lemma Weld.heat_smul (w : Weld p a' X) (hf : Ev (Clean f)) (d : Hy ℝ) :
    Ev (heat X (d • f) = d • heat X f) := by
  have i := w.wfull hf
  filter_upwards [hf, i.rep, i.cm 0] with _ x r s
  rw [← Complex.coe_smul, ← Complex.coe_smul d (heat X f)]
  rw [heat, (x.rep.smul _).coeff_eq, map_smul]
  exact (r.smul d).toFn_eq (continuous_const.smul s.continuous)

lemma Weld.spill [Sparse] (w : Weld p a' X) (hf : Ev (Clean f)) (hl : Line faint f)
    {d : Hy ℝ} (hd : Ev (0 < d)) {b : Hy (ESU → ℝ)}
    (hb : Coeff faint 1 b) (hc : Ev (Clean b))
    (ho : Ev (∀ x, f x ≠ 0 → 2*d ≤ b x))
    (x : Hy ESU) (hx : Ev (b x = 0)) (n : ℕ) :
    ‖heat X f x‖ ≲[faint] a' * p^3 / (p*d)^n := by
  induction n generalizing a' X f with
  | zero =>
    have k := hl.temp_cost Cost.tone_faint
    simpa using w.at_point (r := 1) (f := f) (by simpa) x
  | succ n ih =>
    let j : Hy (ESU → ℝ) := fun y => jaw (b y / d)
    let g : Hy (ESU → Arr I) := scale j f
    have hj : Ev (Clean j) := by
      filter_upwards [hc] with _ y
      exact ⟨fun x => by unfold j; rw [y.per _],
        y.cm.postcomp (jaw_smooth.comp (contDiff_id.div_const d))⟩
    have hg : Ev (Clean g) := (hf.and hj).mono fun ⟨x, y⟩ => x.smul y
    have lg := hl.scale (hj.mono fun z => z.cm.continuous) (.of_forall (fun _ => jaw_size _))
    have og : Ev (∀ y, g y ≠ 0 → 2*d ≤ b y) :=
      ho.mono fun h y z => h y (right_ne_zero_of_smul z)
    have k := ih (w.cut hb) hg lg og
    have e : Ev (d * ‖heat X f x‖ = ‖heat (blade b X) g x‖) := by
      filter_upwards [w.scale_heat hg hb ((hg.and hc).mono fun ⟨r, s⟩ => r.smul s),
        ho, hd, hx, w.heat_smul hf d] with _ eq r s z q
      have y : scale b g = d • f := by
        funext t
        change _ • (_ • _) = d • f t
        by_cases h : f t = 0
        · simp [h]
        · rw [smul_smul, show b t * j t = d from jaw_eq s (r t h)]
      rw [y, q] at eq
      have u := congrFun eq x
      rw [scale, z, zero_smul, Pi.add_apply, Pi.smul_apply] at u
      rw [eq_neg_of_add_eq_zero_left u.symm, norm_neg, norm_smul, Real.norm_of_nonneg s.le]
    simp only [pow_succ]
    price [hd, e, k, w.pos]

end
open Lamp

section
omit [BaseAPI] [JointAPI] [Request] [Design] [Scene]

def wedgeSet (a : Bool) (f : Bool → V 3 → ℝ) : Set S3 :=
  {x | f a (eps a • dir (S3.xyz x)) ≠ 0}

lemma wedgeCost (a : Bool) (f : Bool → V 3 → ℝ) (hf : Continuous (f a)) :
    MeasurableSet (wedgeSet a f) ∧ area3.real (wedgeSet a f) ≤ (8/3) * area f := by
  let L : V 3 →ₗ[ℝ] V 3 := eps a • LinearMap.id
  have m := Round.orthogonal L (fun x => by
    change rad (eps a • x) = _
    rw [rad_smul, eps_abs, one_mul])
  have h : MeasurableSet (Function.support (f a)) :=
    hf.measurable (measurableSet_singleton 0).compl
  have t := m.measurable h
  have s : MeasurableSet (wedgeSet a f) :=
    (S3.cm_xyz (k := 0)).continuous.measurable (Round.meas_dir t)
  refine ⟨s, (zonal s zero_le_one (fun x _ => ?_) t (fun _ z => z)).trans ?_⟩
  · rw [← S3.cos_chi]
    exact Real.abs_cos_le_one _
  rw [mul_one, measureReal_def, m.measure_preimage h.nullMeasurableSet]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun a => (roundArea 3).real (Function.support (f a)))
    (fun _ _ => measureReal_nonneg) (Finset.mem_univ a)) (by norm_num)

end

/-- Test by the launch angular multiplier, extended using the vane. -/
def paint [UIdx] (a : Bool) (f : Bool → V 3 → ℝ) (x : ESU) := f a (vane a x)

def stencil (d t : ℝ) : ℝ := Real.smoothTransition ((t/d)^2)

section
omit [BaseAPI] [JointAPI] [Request] [Design] [Scene]

lemma stencil_mem (d t) : stencil d t ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma stencil_zero (d) : stencil d 0 = 0 := by
  exact Real.smoothTransition.zero_of_nonpos (by simp)

lemma stencil_big {d t} (hd : 0 < d) (h : d ≤ |t|) : stencil d t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [← sq_abs, abs_div, abs_of_pos hd]
  exact one_le_pow₀ ((one_le_div hd).mpr h)

lemma stencil_smooth (d) : ContDiff ℝ ∞ (stencil d) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const d).pow _)

end

variable {f : Hy (Bool → V 3 → ℝ)} [Sparse]

omit [BaseAPI] [JointAPI] in
lemma paint_clean (a : Bool) (hf : Ev (ContDiff ℝ ∞ (f a))) :
    Ev (Clean (paint a f)) :=
  (hf.and (tile_vane a).clean).mono fun ⟨x, y⟩ =>
    ⟨fun z => by rw [paint, paint, y.per _], y.cm.postcomp x⟩

omit [JointAPI] in
/-- Split the filament into a sector part and the rest. -/
lemma Fil.swatch {s : Hy Slide} {g : Hy (ESU → Arr I)} (hg : Fil a s faint 1 g)
    (hf : Ev (ContDiff ℝ ∞ (f a))) {d : Hy ℝ} (hd : Ev (0 < d)) :
    ∃ g₁ g₂ : Hy (ESU → Arr I), Ev (g = g₁ + g₂) ∧ Ev (Clean g₁) ∧ Ev (Clean g₂) ∧
      Ob (RM.temp (-0.5)) (coeff g₁) (m * √(area f)) ∧ Line faint g₂ ∧
      Ev (∀ x, g₂ x ≠ 0 → |paint a f x| ≤ d) := by
  let b : Hy (ESU → ℝ) := fun x => stencil d (paint a f x)
  have hb : Ev (Clean b) :=
    (paint_clean a hf).mono fun y => ⟨fun x => by unfold b; rw [y.per _],
      y.cm.postcomp (stencil_smooth d)⟩
  have hc : Ev (Clean (1-b)) := hb.mono fun y =>
    ⟨(Per.const 1).sub y.per, cm_const.sub y.cm⟩
  have g₁ := (hg.clean.and hb).mono fun ⟨x, y⟩ => x.smul y
  have g₂ := (hg.clean.and hc).mono fun ⟨x, y⟩ => x.smul y
  have l := hg.line Cost.tone_faint
  have m₁ : Ev (∀ x, b x ∈ Icc 0 1) := .of_forall (fun _ => stencil_mem ..)
  have l₁ := l.scale (hb.mono fun x => x.cm.continuous)
    (m₁.mono fun h x => by rw [abs_of_nonneg (h x).1]; exact (h x).2)
  refine ⟨scale b g, scale (1-b) g, .of_forall ?_, g₁, g₂, ?_,
    l.scale (hc.mono fun x => x.cm.continuous) (m₁.mono fun h x =>
      abs_sub_le_of_nonneg_of_le zero_le_one le_rfl (h x).1 (h x).2), ?_⟩
  · intro
    funext x
    simp [scale, sub_smul]
  · have z := hf.mono fun h => wedgeCost a f h.continuous
    apply (l₁.sector Cost.tone_faint (z.mono And.left) ?_).trans
    · have k := z.mono And.right
      have v : Ev (0 ≤ area3.real (wedgeSet a f)) := .of_forall measureReal_nonneg
      price [k, v]
    · filter_upwards [g₁, hg.away, annulus] with _ h e k x off t
      obtain ⟨j, r⟩ := shift_into (t, x)
      rw [scale, ← h.per.zshift j]
      generalize hz : ESU.shift (j • Period.len) (t, x) = y at *
      by_cases h : Here a y
      · have v := h.2.mono (k := 0.35) (by norm_num)
        have q := (k _ _ (v.ann (by norm_num))).1
        have z : f a (eps a • dir (S3.xyz x)) = 0 := by_contra off
        rw [← show y.2 = x by rw [← hz]; rfl,
          q.xyz, dir_smul (Real.sin_pos_of_pos_of_lt_pi q.1 q.2), dir_eq q.rad_angle] at z
        unfold b paint
        rw [← fin_eq, finish v, aim, z, stencil_zero, zero_smul]
      · rw [(e y r h).eq_of_nhds]; exact smul_zero _
  · filter_upwards [hd] with _ dp x z
    by_contra! h
    rw [scale, Pi.sub_apply, Pi.one_apply] at z
    unfold b at z
    exact z (by rw [stencil_big dp h.le, sub_self, zero_smul])
omit [JointAPI]
variable [RoughAPI]

def mark [UIdx] (a : Bool) (x y : ESU) := rad (vane a x - vane a y)^2

omit [BaseAPI] in
lemma mark_tile (a : Bool) (x : Hy ESU) : Tile (mark a x) := by
  have t := tile_vane a
  refine ⟨?_, ?_, fun d => ?_⟩
  · filter_upwards [t.smooth] with _ k
    unfold mark
    simp only [rad_sq]
    apply (cm_const.sub k).postcomp (p := fun x => x ⬝ᵥ x) ?_
    unfold dotProduct
    fun_prop
  · filter_upwards [t.space] with _ k y z h
    rw [mark, k y z h]; rfl
  · have z : d.Ord tone 1 (fun y => vane a x - vane a y) :=
      .sub (.const (t.coeff.val x)) (t.ord d)
    unfold mark
    simp only [rad_sq]
    unfold dotProduct
    apply In.sum
    intro i _
    exact ((z.eval i).mul (z.eval i)).mono (by price [])

omit [BaseAPI] [Sparse] [RoughAPI] in
lemma spice_lip {r : ℝ} (hf : Optic.Spice r f) :
    Ev (∀ a x y, |f a x - f a y| ≤ N ^ (2*r) * ‖x-y‖) := by
  filter_upwards [hf.smooth, hf.jet 1] with _ s j a x y
  have k (z) : ‖fderiv ℝ (f a) z‖ ≤ N ^ (2*r) := by
    convert j a z using 1
    · simp
    · push_cast; ring_nf
  rw [← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (s a).differentiable (by simp) z) (fun z _ => k z) (mem_univ y) (mem_univ x)

omit [BaseAPI] [Sparse] [RoughAPI] in
lemma spice_rad {r : ℝ} (hf : Optic.Spice r f) :
    Ev (∀ a x y, |f a x - f a y| ≤ N ^ (2*r) * rad (x-y)) :=
  (spice_lip hf).mono fun h a x y => (h a x y).trans
    (mul_le_mul_of_nonneg_left (norm_le_rad _) (Real.rpow_nonneg N_pos.le _))
omit [BaseAPI] [RoughAPI] in
lemma unit_cost : (fun _ => (1:ℝ)) ≲g[faint, Gl] 1 := by
  apply GBound.lof_integral_sq (.of_forall (by intro; exact integrable_const _))
  simp only [norm_one, one_pow, integral_const, smul_eq_mul, mul_one]
  have h : Ev (cylVol.real univ = Yperiod * area3.real univ) :=
    .of_forall (by
      intro
      rw [measureReal_def, cylVol, ← univ_prod_univ, Measure.prod_prod, timeVol,
        Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal Period.len_pos.le]; rfl)
  price [Cost.period, h]

omit [BaseAPI] [Sparse] [RoughAPI] in
lemma mark_gap (lip : Ev (N ^ (2*angleRate) ≤ p ^ (0.03:ℝ)))
    (hf : Optic.Spice angleRate f) (hp : Ev (1 ≤ p))
    (a : Bool) :
    Ev (∀ x y, 3 * p ^ (-0.25:ℝ) ≤ |paint a f x| → |paint a f y| ≤ p ^ (-0.25:ℝ) →
      2 * p ^ (-0.60:ℝ) ≤ mark a x y) := by
  rw [ev_forall]
  intro x
  rw [ev_forall]
  intro y
  rw [ev_imp, ev_imp]
  intro hx hy
  have k : Ev (2 * p ^ (-0.25:ℝ) ≤ N ^ (2*angleRate) * rad (vane a x - vane a y)) := by
    filter_upwards [spice_rad hf, hx, hy] with _ g u v
    exact le_trans (by
      unfold paint at *
      linarith [abs_sub_abs_le_abs_sub (f a (vane a x)) (f a (vane a y))])
      (g a (vane a x) (vane a y))
  unfold mark
  price [k, lip, hp]

lemma Flare.painted (F : Flare a hot p u)
    (lip : Ev (N ^ (2*angleRate) ≤ p ^ (0.03:ℝ)))
    (hf : Optic.Spice angleRate f) (hb : Ev (∀ a x, |f a x| ≤ 1)) :
    scale (paint a f) (toFn u) ≲g[faint, Gl] (√(area f) + p ^ (-0.25:ℝ)) := by
  obtain ⟨_, _, X, _, _, w, h, e⟩ := F.fired
  have k := F.high
  obtain ⟨g, r, y, hg, hr, l, t, off⟩ := h.swatch (hf.smooth.mono fun z => z a)
    (d := p ^ (-0.25:ℝ)) (by price [k])
  have size (x : Hy ESU) : Ev (|paint a f x| ≤ 1) := hb.mono fun b => b _ _
  have cg : scale (paint a f) (heat X g) ≲g[faint, Gl] √(area f) := by
    refine ((w.cost hg l).lscale (s := 1) ?_).trans (by price [])
    intro x
    unfold scale
    simp only [norm_smul, Real.norm_eq_abs]
    price [size x]
  have r₁ := (w.cost (r := 1) hr (by simpa using t.temp_cost Cost.tone_faint)).trans
    (show 1*1 ≲[faint] 1 by price [])
  have cr : scale (paint a f) (heat X r) ≲g[faint, Gl] p ^ (-0.25:ℝ) := by
    refine ((r₁.lnorm.ladd unit_cost).lscale (s := p ^ (-0.25:ℝ)) ?_).trans (by price [])
    intro x
    unfold scale
    simp only [norm_smul, Real.norm_eq_abs]
    rcases ev_or.mp (show Ev (3*p^(-0.25:ℝ) ≤ |paint a f x| ∨ _) from
      .of_forall (le_total ..)) with z|z
    · have b := mark_tile a x
      have q : Ev (∀ y, r y ≠ 0 → 2 * p ^ (-0.60:ℝ) ≤ mark a x y) := by
        filter_upwards [mark_gap lip hf k a, z, off] with _ j u v y h
        exact j x y u (v y h)
      have j := w.spill hr t (by price [k]) (b.coeff.mono_budget Cost.tone_faint) b.clean q x
        (.of_forall (by intro; simp [mark, rad_zero])) 10
      price [k, j, size x]
    · price [k, z]
  refine ((cg.trans ?_).ladd (cr.trans ?_)).congr ?_
  · price [k]
  · price [k]
  · filter_upwards [w.heat_add hg hr, e, y] with _ g i j
    funext x
    unfold scale
    rw [i, j, ← smul_add]
    erw [← Pi.add_apply, ← g]
    rfl

end

/-!
## Radial reduction for a flare

Compare testing a launch wave with testing its intended momentum
as given by launch geometry (ADS force estimates). The spatial
pseudodifferential observable can be evaluated at radial momentum,
with its degree-one frequency factor (if present) implemented by a
time derivative. Indeed in the leading kernel integral we can replace
a step in space by a step in time using tangential control.
-/

open scoped Extensions.Matrix Ultra.Auction
open Ultra Micro RM Years MeasureTheory Set Gauge Lamp
open scoped Real ContDiff Years.TimePrice Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

abbrev Mat := Matrix WaveIx WaveIx ℂ
abbrev Pitch := Arr WaveIx

def rightApply (v : Pitch) : Mat →L[ℝ] Pitch :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A *ᵥ v
      map_add' := fun _ _ => Matrix.add_mulVec ..
      map_smul' := fun _ _ => Matrix.smul_mulVec .. }

def slant (p : ℝ) (n : V 3) (x : ESU) (z : V 3) : ESU :=
  (x.1 - ((-p⁻¹) • z) ⬝ᵥ n, x.2)

section
variable [Period]

lemma slant_phase (p : ℝ) (n : V 3) (x : ESU) (z : V 3) (k : CIdx) :
    cmode k (slant p n x z) =
      plusExp ((tau k.1/p) • n) (-z) * cmode k x := by
  simp only [cmode, tmode, tchar, slant, plusExp, smul_dotProduct, dotProduct_neg,
    smul_eq_mul, dotProduct_comm z n, div_eq_mul_inv, sub_eq_add_neg, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_mul]
  rw [mul_add, Complex.exp_add]
  ring_nf

def atom (u : Wave) (k : CIdx) (x : ESU) : Pitch :=
  fun i => cmode k x * u (k, i)

variable [BaseAPI] {u : Wave}

lemma atom_sum (hu : FinSupp u) (s : Finset CIdx) (hs : ∀ k i, u (k, i) ≠ 0 → k ∈ s)
    (x : ESU) : toFn u x = ∑ k ∈ s, atom u k x := by
  funext i
  simp only [Finset.sum_apply, atom]
  apply (hasSum_toFn_apply (hu.fits _) x i).unique
  exact hasSum_sum_of_ne_finset_zero (fun k hk => by
    rw [show u (k, i) = 0 by exact not_not.mp (mt (hs k i) hk), mul_zero])

lemma atom_der (hu : FinSupp u) (s : Finset CIdx) (hs : ∀ k i, u (k, i) ≠ 0 → k ∈ s)
    (x : ESU) : Ederiv 0 (toFn u) x =
      ∑ k ∈ s, (-Complex.I * tau k.1) • atom u k x := by
  rw [Ederiv_toFn (hu.fits _) 0]
  have k (i) (h : frameOp 0 u i ≠ 0) : u i ≠ 0 := by
    rw [frameOp_zero_apply] at h
    exact right_ne_zero_of_mul h
  have t : FinSupp (frameOp 0 u) := hu.subset (fun i => k i)
  rw [atom_sum t s (fun k' i h => hs k' i (k _ h))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  funext i
  rw [atom, Pi.smul_apply, atom, smul_eq_mul, frameOp_zero_apply]
  ring

structure Usable (σ : V 3 → Mat) : Prop where
  integrable (ξ) : Integrable (fun z => plusExp ξ (-z) • kernelIFT σ z)
  read (ξ) : ∫ z, plusExp ξ (-z) • kernelIFT σ z = σ ξ

lemma slant_sum (hu : FinSupp u) (p : ℝ) (n : V 3) (x : ESU)
    {σ : V 3 → Mat} (hi : Usable σ)
    (s : Finset CIdx) (hs : ∀ k i, u (k, i) ≠ 0 → k ∈ s) :
    Integrable (fun z => kernelIFT σ z *ᵥ toFn u (slant p n x z)) ∧
    ∫ z, kernelIFT σ z *ᵥ toFn u (slant p n x z) =
      ∑ k ∈ s, σ ((tau k.1/p) • n) *ᵥ atom u k x := by
  let g (k : CIdx) (z : V 3) := rightApply (atom u k x)
    (plusExp ((tau k.1/p) • n) (-z) • kernelIFT σ z)
  have t (k) : Integrable (g k) :=
    (rightApply _).integrable_comp (hi.integrable _)
  have e : (fun z => kernelIFT σ z *ᵥ toFn u (slant p n x z)) =
      fun z => ∑ k ∈ s, g k z := by
    funext z
    rw [atom_sum hu s hs, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have a : atom u k (slant p n x z) =
        plusExp ((tau k.1/p) • n) (-z) • atom u k x := by
      funext i
      rw [atom, slant_phase, Pi.smul_apply, smul_eq_mul, atom, mul_assoc]
    rw [a, Matrix.mulVec_smul, ← Matrix.smul_mulVec]
    rfl
  rw [e, integral_finsetSum _ (fun k _ => t k)]
  refine ⟨integrable_finsetSum _ (fun k _ => t k), Finset.sum_congr rfl (fun k _ => ?_)⟩
  rw [show g k = _ from rfl, (rightApply _).integral_comp_comm (hi.integrable _), hi.read]
  rfl

end

/-- Quarter turn on sign components. -/
def twist (v : Pitch) : Pitch := fun i => Complex.I * i.1.val * v i

lemma twist_size (v : Pitch) : ‖twist v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro i
  simpa [twist, Sense.abs_val] using norm_le_pi_norm v i

def degree (thick : Bool) (q : ℝ) := if thick then q else 1

lemma plate_one {q : ℝ} (h : q ∈ Icc 0.1 10) : Cups.plate q = 1 := by
  obtain ⟨x, y⟩ := h
  rw [Cups.plate, Ramp.step_one, Ramp.step_one, one_mul] <;> linarith
variable [Request] [Design] [Scene]

section
variable [UIdx] {p : ℝ} {u : Wave} {hot : Bool}

/-- Positive homogeneity on the relevant annulus. -/
def Ringing (hot thick : Bool) (A : Cups.Mark) : Prop :=
  ∀ (x : S3) (n : V 3), rad n = 1 → ∀ p q, Optic.Probe hot p → Optic.Probe hot q →
    A x (q • n) = degree thick (q/p) * A x (p • n)

lemma Stair.probe (s : Stair hot p) : Optic.Probe hot p :=
  ⟨by linarith only [s.lo, Optic.weLow_pos hot], by linarith only [s.hi, Optic.weHigh_pos hot]⟩

/-- Term predicted on the launch cone without the scalar symbol. -/
def chanted (thick : Bool) (p : ℝ) (u : Wave) (x : ESU) : Pitch :=
  if thick then p⁻¹ • twist (Ederiv 0 (toFn u) x) else toFn u x

variable [BaseAPI]

lemma chanted_sum (hu : FinSupp u) (s : Finset CIdx) (hs : ∀ k i, u (k, i) ≠ 0 → k ∈ s)
    (thick : Bool) (p : ℝ) (x : ESU) (i) :
    chanted thick p u x i =
      ∑ k ∈ s, degree thick (i.1.val * tau k.1 / p) • atom u k x i := by
  cases thick
  · simp [chanted, degree, atom_sum hu s hs]
  rw [chanted, ite_eq_left rfl, Pi.smul_apply, twist, atom_der hu s hs, Finset.sum_apply,
    Finset.mul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [degree, Complex.real_smul]
  linear_combination -((↑p)⁻¹ * i.1.val * tau k.1 * atom u k x i) * Complex.I_sq

variable [JointAPI]

lemma ringing_slant (c : Chime hot p u) {A : Cups.Mark} {thick : Bool}
    (h : Ringing hot thick A) (x : ESU) {n : V 3} (hn : rad n = 1)
    (hi : Usable (Cups.focus Cups.plate A p x.2)) :
    let g := fun z => kernelIFT (Cups.focus Cups.plate A p x.2) z *ᵥ toFn u (slant p n x z)
    Integrable g ∧ ∫ z, g z = A x.2 (p • n) • chanted thick p u x := by
  let s := (c.fin.image Prod.fst).toFinset
  have hs : ∀ k i, u (k, i) ≠ 0 → k ∈ s := fun k i z =>
    (Set.Finite.mem_toFinset _).mpr ⟨(k, i), z, rfl⟩
  obtain ⟨t, y⟩ := slant_sum c.fin p n x hi s hs
  refine ⟨t, y.trans ?_⟩
  funext i
  rw [Pi.smul_apply, chanted_sum c.fin s hs, Finset.sum_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Cups.focus, Cups.zoom, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_diagonal]
  by_cases z : u (k, i) = 0
  · simp [atom, z]
  obtain ⟨l, r⟩ := c.band _ z
  have pos : 0 < p := lt_of_lt_of_le zero_lt_one c.stair.one
  have pr : Optic.Probe hot |tau k.1| :=
    ⟨c.stair.probe.1.trans l, r.trans (by linarith [c.stair.hi, Optic.weHigh_pos hot])⟩
  have e := (cone_support c.cone z).1
  dsimp only at e l r
  rw [rad_smul, hn, mul_one, abs_div, abs_of_pos pos, plate_one, one_smul]
  · rw [smul_smul (i.1.val) _ n, ← mul_div_assoc, smul_smul, mul_div_cancel₀ _ pos.ne',
      e, h _ _ hn _ _ c.stair.probe pr, mul_comm (degree _ _), smul_smul]
    rfl
  · constructor
    · rw [le_div_iff₀ pos]; linarith
    · rw [div_le_iff₀ pos]; linarith

abbrev Record := SField WaveIx
abbrev Disc := SOp WaveIx WaveIx

omit [BaseAPI] in
lemma anchor_runs (c : Chime hot p u) (X : Disc) (t : ℝ) :
    Cups.anchor X p (draw u t) = X (draw u t) := by
  rw [Cups.anchor, MatOp.mul_diag_ap]
  congr 1
  funext i
  rw [MatOp.diag_ap]
  by_cases z : draw u t i = 0
  · rw [z, mul_zero]
  rw [draw, Pi.smul_apply] at z
  obtain ⟨k, h⟩ := time_ne (right_ne_zero_of_smul z)
  obtain ⟨l, r⟩ := c.band _ h
  obtain ⟨_, v, w⟩ := cone_support c.cone h
  dsimp only at l r v w
  have g := c.stair.lo
  have y := c.stair.levels.high
  rw [plate_one, Complex.ofReal_one, one_mul]
  constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

def song (u : Wave) (x : ESU) := veilLine x.1 • toFn u x

variable [TimeAPI]

lemma song_rep (c : Chime hot p u) (t : ℝ) :
    SRep (draw u t) (fun q => song u (t, q)) := by
  have h := ((CRep.to_fn (c.fin.fits _)).slice
    (cm_toFn_fin c.fin).continuous t).smul (veilLine t)
  rw [Complex.coe_smul, Complex.coe_smul] at h
  exact h

def see (X : ℝ → Disc) (u : Wave) (x : ESU) :=
  stoFn (X x.1 (draw u x.1)) x.2

def target (thick a : Bool) (A : ℝ → Cups.Mark) (p : ℝ) (u : Wave) (x : ESU) :=
  (veilLine x.1 * shade a x * A x.1 x.2 (p • fin a x.2)) • chanted thick p u x

def wheel (p : ℝ) (x : ESU) (z : V 3) : ESU :=
  (x.1, S3.exp ((-p⁻¹) • z) * x.2)

def compare (a : Bool) (A : ℝ → Cups.Mark) (X : ℝ → Disc)
    (p : ℝ) (u : Wave) (x : ESU) (z : V 3) :=
  stepKernel .space p (Cups.anchor (X x.1) p) x.2 z *ᵥ song u (wheel p x z) -
    veilLine x.1 • (kernelIFT (Cups.focus Cups.plate (A x.1) p x.2) z *ᵥ
      shaded a u (slant p (fin a x.2) x z))

variable [KernelAPI]

lemma see_rep (c : Chime hot p u) (X : ℝ → Disc) (t : ℝ)
    (hx : veilLine t ≠ 0 → RegularKernel .space (Cups.anchor (X t) p)) :
    SRep (X t (draw u t)) (fun q => see X u (t, q)) := by
  refine SRep.to_fn ?_
  by_cases k : veilLine t = 0
  · rw [draw, k, zero_smul, map_zero]; exact .zero
  rw [← anchor_runs c]
  obtain ⟨_, m⟩ := (hx k).exists_mbd
  obtain ⟨_, b⟩ := (song_rep c t).fits
  exact ⟨_, m.ap b⟩
structure SceneAt (thick a hot : Bool) (A : ℝ → Cups.Mark) (X : ℝ → Disc) (p : ℝ)
    (x : ESU) : Prop where
  reg : RegularKernel .space (Cups.anchor (X x.1) p)
  usable : Usable (Cups.focus Cups.plate (A x.1) p x.2)
  rings : Ringing hot thick (A x.1)
  angle : shade a x ≠ 0 → rad (fin a x.2) = 1

variable {X : ℝ → Disc} {a thick : Bool} {A : ℝ → Cups.Mark}

lemma compare_step (c : Chime hot p u) (x : ESU)
    (h : veilLine x.1 ≠ 0 → SceneAt thick a hot A X p x) :
    see X u x - target thick a A p u x = ∫ z, compare a A X p u x z := by
  by_cases v : veilLine x.1 = 0
  · have sz := (SRep.zero (I := WaveIx)).stoFn_eq continuous_const
    simp [see, target, draw, v, sz, compare, song, wheel]
  have y := h v
  have pos := lt_of_lt_of_le zero_lt_one c.stair.one
  let G := fun z =>
    stepKernel .space p (Cups.anchor (X x.1) p) x.2 z *ᵥ song u (wheel p x z)
  have g : Integrable G ∧ see X u x = ∫ z, G z := by
    rw [see, ← anchor_runs c]
    unfold G wheel
    simp_rw [neg_smul]
    exact ⟨y.reg.integrable_step_rep (song_rep c _) pos _, y.reg.step_rep (song_rep c _) pos _⟩
  let F (z : V 3) := kernelIFT (Cups.focus Cups.plate (A x.1) p x.2) z *ᵥ
      toFn u (slant p (fin a x.2) x z)
  have e : compare a A X p u x = fun z => G z - (veilLine x.1 * shade a x) • F z := by
    funext z
    have k : shade a (slant p (fin a x.2) x z) = shade a x :=
      mask_space _ _ rfl
    rw [compare, shaded, scale, k, Matrix.mulVec_smul, smul_smul]
  rw [g.2, target, e]
  by_cases z : shade a x = 0
  · simp [z]
  have r : Integrable F ∧ ∫ z, F z = A x.1 x.2 (p • fin a x.2) • chanted thick p u x :=
    ringing_slant c y.rings x (y.angle z) y.usable
  have i : Integrable (fun z => (veilLine x.1 * shade a x) • F z) := r.1.smul (veilLine x.1 * shade a x)
  rw [integral_sub g.1 i, integral_smul, r.2, smul_smul]

end

structure View (thick hot : Bool) (X : Hy (ℝ → Disc)) (A : Hy (ℝ → Cups.Mark))
    (p B : Hy ℝ) : Prop where
  hi : Ev (1 ≤ p)
  rings : Ev (∀ t, veilLine t ≠ 0 → Ringing hot thick (A t))
  snap (t : Hy ℝ) (ht : Ev (veilLine t ≠ 0)) :
    Snap .space faint B p 1 70 1 (Cups.anchor (X t) p) (Cups.focus Cups.plate (A t) p)

variable {X : Hy (ℝ → Disc)} {A : Hy (ℝ → Cups.Mark)} {u : Hy Wave}
  {p B : Hy ℝ} {a thick hot : Bool}

section
variable (h : View thick hot X A p B)
include h

lemma View.reg :
    Ev (∀ t, veilLine t ≠ 0 → RegularKernel .space (Cups.anchor (X t) p)) :=
  ev_forall.mpr fun t => ev_imp.mpr fun ht => (h.snap t ht).swift.reg

variable [SnapAPI]

omit h [Request] [Design] [Scene] in
lemma usable {B : Hy ℝ} {b : Budget} {σ : Hy (V 3 → Mat)} (h : RM.Fleet b B 70 σ) :
    Ev (Usable σ) := by
  filter_upwards [h.inversion (by decide) (by decide),
    (h.ift (n := 62) (by decide)).integrable_plus (by decide)] with _ i r
  refine ⟨fun ξ => ?_, i⟩
  have k := r (-ξ)
  simpa only [plusExp, dotProduct_neg, neg_dotProduct, dotProduct_comm ξ] using k

lemma View.at_ [Sparse] (a : Bool) :
    Ev (∀ x : ESU, veilLine x.1 ≠ 0 → SceneAt thick a hot A X p x) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  filter_upwards [hx, h.reg, h.rings, annulus, usable ((h.snap x.1 hx).profile.fleet x.2)]
    with _ i r k t y
  refine ⟨r _ i, y, k _ i, fun z => ?_⟩
  rw [finish (shade_on z)]
  exact (t _ _ ((shade_on z).ann (by norm_num))).1.rad_aim

end

/-! ## Error estimate -/

def shake [UIdx] (a : Bool) (p : ℝ) (u : Wave) (x : ESU) (z : V 3) :=
  p⁻¹ * ‖toFn u (wheel p x z)‖ +
  ‖(toFn u - shaded a u) (wheel p x z)‖ +
  ‖Slip.err (fin a) (shaded a u) ((-p⁻¹) • z) x‖

omit [Request] [Design] [Scene] in
lemma bilip (m n : Mat) (u v w : Pitch) (t : ℝ) (ht : t ∈ Icc 0 1) :
    ‖m *ᵥ (t • u) - t • (n *ᵥ w)‖ ≤
    Fintype.card WaveIx * (‖m-n‖ * ‖u‖ + ‖n‖ * (‖u-v‖ + ‖v-w‖)) := by
  rw [Matrix.mulVec_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.1]
  apply (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
  rw [show m *ᵥ u - n *ᵥ w = (m-n) *ᵥ u + n *ᵥ (u-w) by
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub]; abel]
  rw [mul_add]
  have act (B : Mat) (y : Pitch) : ‖B *ᵥ y‖ ≤ Fintype.card WaveIx * (‖B‖ * ‖y‖) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    exact (norm_sum_le Finset.univ (fun j => B i j * y j)).trans (Finset.sum_le_card_nsmul _ _ _ fun j _ =>
      (norm_mul_le ..).trans (mul_le_mul B.norm_entry_le_entrywise_sup_norm
        (norm_le_pi_norm y j) (norm_nonneg _) (norm_nonneg _)))
  refine (norm_add_le ..).trans (add_le_add (act ..) ((act ..).trans ?_))
  gcongr
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

lemma price_lip {m n : Hy Mat} (hm : ‖m-n‖ ≲[faint] B*p⁻¹)
    (hn : ‖n‖ ≲[faint] B) (hp : Ev (0 < p)) (u v w : Hy Pitch)
    {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 1)) :
    ‖m *ᵥ (t • u) - t • (n *ᵥ w)‖ ≲[faint]
      B * (p⁻¹ * ‖u‖ + ‖u-v‖ + ‖v-w‖) := by
  have k := ht.mono fun h => bilip m n u v w t h
  aprice [k, hm, hn, hp]

lemma View.shaky [SnapAPI] (h : View thick hot X A p B)
    (a : Bool) (x : Hy ESU) (z : Hy (V 3)) :
    ‖compare a A X p u x z‖ * (1 + ‖z‖)^6 ≲[faint] B * ‖shake a p u x z‖ := by
  rcases ev_or.mp (show Ev (veilLine x.1 = 0 ∨ _) from .of_forall (em _)) with t|t
  · have e : Ev (‖compare a A X p u x z‖ = 0) := by
      filter_upwards [t] with _ k; simp [compare, song, wheel, k]
    price [e]
  have s := h.snap _ t
  have r : SnapRange faint p 1 := ⟨h.hi, .of_forall le_rfl, by price [h.hi]⟩
  have k := s.step (n := 6) r x.2 z
  have l := ((s.profile.fleet x.2).ift (n := 62) (by decide)).val z
  have y : ‖compare a A X p u x z‖ ≲[faint] (B / (1+‖z‖)^6) * shake a p u x z :=
    price_lip (p := p) (B := B / (1+‖z‖)^6)
      (k.trans (by price [])) (l.trans (by price [])) (by price [h.hi])
      (toFn u (wheel p x z)) (shaded a u (wheel p x z))
      (shaded a u (slant p (fin a x.2) x z)) (.of_forall (veilLine_mem x.1))
  price [y]

local notation "Gl" => L2 cylVol

section
variable [BaseAPI]

lemma wheel_cost {f : Hy (ESU → Pitch)} (hf : Ev (Continuous f)) (hp : Ev (Per f))
    (h : f ≲g[faint, Gl] B) (p : Hy ℝ) (z : Hy (V 3)) :
    (fun x => f (wheel p x z)) ≲g[faint, Gl] B := by
  simpa [wheel] using Slip.cost_slip (S3.exp ((-p⁻¹) • z)) (d := fun _ => 0)
    (.of_forall continuous_const) hf hp h

variable [RoughAPI] [JointAPI] [Sparse]

lemma Flare.shaky (F : Flare a hot p u) (z : Hy (V 3)) :
    (fun x => shake a p u x z) ≲g[faint, Gl] ((1+‖z‖)^2 * p⁻¹) := by
  have t := F.tangent
  have s := F.fresh.mono fun h => h.cm.continuous
  have g := F.fresh.mono Clean.per
  have r := wheel_cost s g F.size p z
  have v := wheel_cost ((s.and t.cm).mono fun ⟨x, y⟩ => x.sub y.continuous)
    ((g.and t.per).mono fun ⟨x, y⟩ => x.sub y) F.unlit p z
  have q := Slip.shift t.dir (t.p.mono le_of_lt) t.lip t.cm t.per t.time t.space
    ((-p⁻¹) • z)
  unfold shake
  refine .ladd (.ladd ?_ (v.lnorm.trans ?_)) (q.lnorm.trans ?_)
  · refine (r.lscale (s := p⁻¹) ?_).trans (by price [t.p])
    intro
    price [t.p]
  · price []
  · simp only [norm_smul]
    price [t.p]

local instance : ContinuousMul S3 := ⟨(S3.cd_mul (k := 0)).continuous⟩

lemma Flare.steady (F : Flare a hot p u) :
    Ev (Continuous (fun y : V 3 × ESU => shake a p u y.2 y.1)) := by
  filter_upwards [F.fresh, F.tangent.cm, F.tangent.dir] with _ h k r
  have t := h.cm.continuous
  have s := k.continuous
  have e := (S3.cd_exp (k := 0)).continuous
  unfold shake wheel Slip.err
  fun_prop

variable [SnapAPI] [TimeAPI] [KernelAPI]

lemma Flare.reduction (F : Flare a hot p u) (h : View thick hot X A p B) :
    (see X u - target thick a A p u) ≲g[faint, Gl] (B * p⁻¹) := by
  have k := rapid_exchange (r := faint) (μ := cylVol) (t := p⁻¹) (s := B)
    (f := fun z x => shake a p u x z) (g := compare a A X p u)
    (.of_forall (by intro; infer_instance))
    (F.steady.mono fun h => h.aestronglyMeasurable) (F.shaky) (h.shaky a (u := u))
  apply k.congr
  filter_upwards [F.chime, h.at_ a] with _ c y
  exact funext fun x => (compare_step c x (y x)).symm
end

/-! ## Launch geometry and the J and Z observables -/

lemma pitch_chord [UIdx] (x : ESU) (o : Open a x) :
    rad (x.2.1 - (Optic.sheet a (aim a x) x.1).1) ≤ |lag a x| := by
  have y : S3.exp (radius a x • aim a x) * Optic.pole a = x.2 := by
    cases a
    · rw [aim, show eps false = 1 from rfl, one_smul,
        show Optic.pole false = 1 from rfl, mul_one]; exact o.exp_angle
    · rw [aim, show eps true = -1 from rfl, neg_one_smul, smul_neg, S3.exp_neg,
        o.exp_angle]
      change (S3.mirror x.2)⁻¹ * (-1) = x.2
      have z (y : S3) : y * (-1) = -y := by
        apply Subtype.ext
        change mulQ y.1 (-oneQ) = -y.1
        rw [mulQ_neg, mulQ_one]
      rw [z]
      exact S3.mirror_mirror _
  have e : radius a x = -lag a x + (x.1 - Optic.A) := by
    change radius a x = -((x.1-radius a x) - Optic.A) + _
    ring
  nth_rw 1 [← y]
  rw [Optic.sheet, S3.chord_right, e, S3.exp_add_smul]
  have k := S3.chord_right (S3.exp (-lag a x • aim a x)) 1
    (S3.exp ((x.1 - Optic.A) • aim a x))
  rw [one_mul] at k
  rw [k]
  refine (S3.chord_exp_le _).trans ?_
  rw [rad_smul, o.rad_aim, mul_one, abs_neg]

variable [Sparse]
section

open Action.Strip (time)

lemma veil_times : Ev (∀ t, veilLine t ≠ 0 → 0 < t ∧ |t| ≤ 0.15) := by
  filter_upwards [clear_ev] with _ c t h
  have g : t ∈ early := by_contra fun k => h (veilLine_early (t, 1) k)
  obtain ⟨l, r⟩ := c.day g
  exact ⟨l, by rw [abs_of_pos l]; linarith⟩

variable [Pace] [Timing]

lemma veil_hours : Ev (∀ t, veilLine t ≠ 0 → t ∈ hours) := by
  have y : Ev (1 ≤ noon) := by
    have p : Ev (0 < sigma) := by price [Timing.rates]
    have s : Ev (sigma ≤ 1) := by price [Timing.rates]
    have k : Ev (1 ≤ chi * Real.log N) := by price []
    filter_upwards [p, s, k] with _ a b c using (one_le_div a).mpr (b.trans c)

  filter_upwards [y, veil_times] with _ y k t h
  exact ⟨(k t h).1.le, by linarith [(k t h).2, le_abs_self t]⟩
end

/-- Uniform rung floor (also used to quantify negligible errors). -/
def floorR [UIdx] (hot : Bool) : ℝ := Optic.weLow hot

def miss [UIdx] (hot : Bool) := floorR hot ^ (-0.25:ℝ)

def zCost [UIdx] := N ^ (10^9 * Optic.tau)

attribute [local price_def] miss zCost Optic.tau Optic.A Optic.nu angleRate

lemma floor_hi (hot : Bool) : 1 ≺[faint] floorR hot := by
  unfold floorR Optic.weLow
  cases hot <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> price [Cost.faint_small]

lemma miss_small (hot : Bool) : miss hot ≺[faint] launchError hot := by
  unfold miss floorR Optic.weLow launchError
  cases hot <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> price [Cost.faint_small]

lemma zCost_small : zCost ≺[faint] N ^ (10 ^ 12 * Optic.tau) := by price [Cost.faint_small]

lemma room_low (hp : Ev (Stair hot p)) : Ev (N ^ (zed / 100) ≤ p) := by
  have k := hp.mono Stair.lo
  cases hot <;> simp only [Optic.weLow, Bool.false_eq_true, ↓reduceIte] at k <;> price [k]

lemma room_high (hp : Ev (Stair hot p)) : Ev (p ≤ m⁻¹ * N) := by
  have k := hp.mono Stair.hi
  cases hot <;> simp only [Optic.weHigh, Bool.false_eq_true, ↓reduceIte] at k <;>
    price [k, hp.mono Stair.one]

omit [Sparse] in
lemma floor_one (hot : Bool) : Ev (1 ≤ floorR hot) :=
  (we_high hot).mono (le_trans (by norm_num))

omit [Sparse] in
lemma room_miss (hp : Ev (Stair hot p)) : p ^ (-0.25:ℝ) ≲[faint] miss hot := by
  have k : Ev (1.2 * floorR hot ≤ p) := hp.mono Stair.lo
  price [k, floor_one hot]

omit [Sparse] in
lemma plain : Optic.Spice angleRate 1 := by
  refine ⟨.of_forall (fun _ => contDiff_const), fun k => ?_⟩
  have h : Ev (1 ≤ N ^ (angleRate * ((k:ℝ)+1))) := by price []
  filter_upwards [h] with _ y a x
  change ‖iteratedFDeriv ℝ k (fun _ => (1:ℝ)) x‖ ≤ _
  cases k
  · simpa using y
  · rw [iteratedFDeriv_succ_const]
    simpa using zero_le_one.trans y

omit [Sparse] in
lemma pad {w v : Hy (ESU → Pitch)} {C A D : Hy ℝ} (hv : v ≲g[faint, Gl] A)
    (small : C*A ≲[faint] D)
    (hq : scale (query a) v ≲g[faint, Gl] D)
    (h : Ev (∀ x, ‖w x‖ ≤ B * (C + |query a x|) * ‖v x‖)) :
    w ≲g[faint, Gl] (B * D) := by
  have z : (fun x => |C| * ‖v x‖) ≲g[faint, Gl] D :=
    (hv.lscale (s := C) (by intro; aprice [])).trans small
  apply (z.ladd hq.lnorm).lscale
  intro x
  have k := h.mono fun y => y x
  unfold scale
  simp only [norm_smul, Real.norm_eq_abs]
  aprice [k]

section
variable [Pace] [WGeo.Yard] [Optic.Geometry]

structure AimOk (a : Bool) [UIdx] (x : ESU) : Prop where
  unit : rad (fin a x.2) = 1
  time : |x.1| ≤ 0.15
  chord : rad (x.2.1 - (Optic.sheet a (fin a x.2) x.1).1) ≤ |query a x|

omit [Pace] [WGeo.Yard] [Optic.Geometry] in
lemma beam_ok (a : Bool) :
    Ev (∀ x, veilLine x.1 ≠ 0 → shade a x ≠ 0 → AimOk a x) := by
  filter_upwards [veil_times, annulus, clear_ev] with _ v k c x i j
  have z := shade_on j
  have o := (k a x (z.ann (by norm_num))).1
  refine ⟨by rw [finish z]; exact o.rad_aim, (v _ i).2, ?_⟩
  rw [finish z, query_eq c (by_contra fun h => i (veilLine_supp h)) z]
  exact pitch_chord x o

omit [Pace] [WGeo.Yard] [Optic.Geometry] [Sparse] in
lemma shade_bound [UIdx] (a : Bool) (x : ESU) : |veilLine x.1 * shade a x| ≤ 1 := by
  have q : shade a x ∈ Icc 0 1 := plateau.mem ..
  rw [abs_mul, abs_of_nonneg q.1, abs_of_nonneg (veilLine_mem _).1]
  exact (mul_le_of_le_one_left q.1 (veilLine_mem _).2).trans q.2

lemma z_envelope (hp : Ev (Stair hot p)) (b : Bool) (i : Fin 4) (a : Bool) :
    Ev (∀ x, ‖target true a (Optic.Z hot b i) p u x‖ ≤
      Optic.nu^2 * (Optic.A^2 + |query a x|) * ‖Ederiv 0 (toFn u) x‖) := by
  filter_upwards [Optic.Geometry.bounds, beam_ok a, hp] with _ g o s x
  have pos := s.probe.pos
  have k : |veilLine x.1 * shade a x *
      Optic.Z hot b i x.1 x.2 (p • fin a x.2)| ≤ Optic.nu^2 * p * (Optic.A^2 + |query a x|) := by
    by_cases z : veilLine x.1 * shade a x = 0
    · rw [z, zero_mul, abs_zero]; positivity
    have y := o x (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans
      ((g.Z_launch a b i y.unit s.probe y.time x.2).trans ?_)
    · exact shade_bound ..
    · gcongr; exact y.chord
  rw [target, norm_smul, Real.norm_eq_abs, chanted, ite_eq_left rfl, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul k (mul_le_mul_of_nonneg_left (twist_size _) (by positivity))
    (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

def expected [UIdx] (a : Bool) (f : Bool → V 3 → ℝ) (u : Wave) (x : ESU) :=
  (veilLine x.1 * shade a x) • scale (paint a f) (toFn u) x

variable {f : Hy (Bool → V 3 → ℝ)}

lemma j_envelope (hp : Ev (Stair hot p)) (a : Bool) (hf : Optic.Spice angleRate f)
    (hb : Ev (∀ a x, |f a x| ≤ 1)) :
    Ev (∀ x, ‖(target false a (Optic.J hot f) p u - expected a f u) x‖ ≤
      Optic.nu^3 * N ^ (2 * angleRate) * (Optic.A + |query a x|) * ‖toFn u x‖) := by
  filter_upwards [Optic.Geometry.bounds, beam_ok a, hp, hb, spice_lip hf,
    show Ev (1 ≤ N ^ (2 * angleRate)) by price []] with _ g o s b l k x
  rw [Pi.sub_apply, target, expected, scale, smul_smul, chanted, ite_eq_right (by decide),
    ← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs, paint, ← fin_eq]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have np := Optic.nu_pos
  have ap := Optic.A_pos
  by_cases z : veilLine x.1 * shade a x = 0
  · rw [z, zero_mul, abs_zero]; positivity
  have y := o x (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ((g.J_launch a y.unit s.probe
    y.time (fun a x => (b a x).trans k) l x.2).trans ?_)
  · exact shade_bound ..
  · gcongr; exact y.chord

variable [Cups] [CupsAPI] [Timing] [SnapAPI]

omit [Optic.Geometry] [Cups] [CupsAPI] [WGeo.Yard] in
lemma takeView {r : ℝ} (hx : Cups.Anchored hot thick r X A)
    (hr : Ev (∀ t, veilLine t ≠ 0 → Ringing hot thick (A t))) (hp : Ev (1 ≤ p)) :
    View thick hot X A p (Cups.cost thick r p) where
  hi := hp
  rings := hr
  snap t ht :=
    let k := (veil_hours.and ht).mono fun ⟨g, h⟩ => g t h
    ((hx.snap t p k hp).lower hp (by decide)).mono_budget faint.base_le

lemma jView (hf : Optic.Spice angleRate f) (hp : Ev (1 ≤ p)) (hot : Bool) :
    View false hot (Cups.J hot f) (Optic.J hot f) p (Cups.cost false angleRate p) :=
  takeView (CupsAPI.j _ _ hf) ((Optic.Geometry.bounds.and veil_times).mono
    fun ⟨g, k⟩ t h x n hn p q hp hq => by
      simpa [degree] using g.J_probe f hq hp hn (k t h).2 x) hp

lemma zView (hp : Ev (1 ≤ p)) (hot b : Bool) (i : Fin 4) :
    View true hot (Cups.Z hot b i) (Optic.Z hot b i) p (Cups.cost true Optic.tau p) :=
  takeView (CupsAPI.z ..) ((Optic.Geometry.bounds.and veil_times).mono
    fun ⟨g, k⟩ t h x n hn p q hp hq => by
      rw [degree, ite_eq_left rfl, div_mul_eq_mul_div, mul_div_assoc]
      rw [← g.Z_probe b i hq hp hn (k t h).2 x, mul_div_cancel₀ _ hq.pos.ne']) hp

namespace Flare

variable [BaseAPI] [RoughAPI] [JointAPI] [TimeAPI] [KernelAPI] [SpectralAPI]
    (F : Flare a hot p u)
include F

lemma z_cost (b : Bool) (i : Fin 4) :
    see (Cups.Z hot b i) u ≲g[faint, Gl] zCost := by
  have e := F.reduction (zView F.high hot b i)
  have k := F.chime.mono Chime.stair
  have m : Optic.A^2 * p ≲[faint] 1 := by price [F.high, room_high k]
  have y := pad (F.d_cost 0) m F.dqdt (z_envelope k b i a)
  refine ((e.trans ?_).ladd (y.trans ?_)).congr ?_
  · simp only [Cups.cost, ↓reduceIte]; price [F.high]
  · price []
  · exact .of_forall (by intro; funext; simp)

lemma j_prediction (hf : Optic.Spice angleRate f) (hb : Ev (∀ a x, |f a x| ≤ 1)) :
    (see (Cups.J hot f) u - expected a f u) ≲g[faint, Gl] miss hot := by
  have k := F.chime.mono Chime.stair
  have m : Optic.A * 1 ≲[faint] p ^ (-0.8:ℝ) := by price [F.high, room_high k]
  have y := pad F.size m (F.dq.trans (by price [F.high])) (j_envelope k a hf hb)
  have e := F.reduction (jView hf F.high hot)
  apply GBound.trans _ (room_miss k)
  refine ((e.trans ?_).ladd (y.trans ?_)).congr ?_
  · simp only [Cups.cost, Bool.false_eq_true, ↓reduceIte]; price [room_low k]
  · price [room_low k]
  · exact .of_forall (by intro; funext x; simp)

lemma j_cost (hf : Optic.Spice angleRate f) (hb : Ev (∀ a x, |f a x| ≤ 1)) :
    see (Cups.J hot f) u ≲g[faint, Gl] (√(area f) + miss hot) := by
  have k := F.chime.mono Chime.stair
  have y := F.painted (by price [room_low k]) hf hb
  have q : expected a f u ≲g[faint, Gl] (√(area f) + miss hot) := by
    refine (y.lscale (s := 1) ?_).trans ?_
    · intro x
      have y : Ev (|veilLine x.1 * shade a x| ≤ 1) := .of_forall (shade_bound ..)
      simp only [expected, norm_smul, Real.norm_eq_abs]
      aprice [y]
    · price [F.high, room_miss k, floor_one hot]
  refine (((F.j_prediction hf hb).trans ?_).ladd q).congr ?_
  · price [floor_one hot]
  · exact .of_forall (by intro; funext x; simp)

lemma caught :
    (see (Cups.J hot 1) u - song u) ≲g[faint, Gl] miss hot := by
  have e := F.j_prediction plain (.of_forall (by intro; simp))
  have v : (fun x : ESU => veilLine x.1 • (toFn u - shaded a u) x)
      ≲g[faint, Gl] miss hot := by
    apply GBound.trans _ (room_miss (F.chime.mono Chime.stair))
    refine (F.unlit.lscale (s := 1) ?_).trans ?_
    · intro x
      have k : Ev (|veilLine x.1| ≤ 1) :=
        .of_forall (by intro; rw [abs_of_nonneg (veilLine_mem _).1]; exact (veilLine_mem _).2)
      simp only [norm_smul, Real.norm_eq_abs]
      aprice [k]
    · price [F.high]
  apply (e.lsub v).congr
  exact .of_forall (by
    intro; funext x
    simp [shaded, scale, expected, paint, song, smul_sub, mul_smul])

end Flare

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force

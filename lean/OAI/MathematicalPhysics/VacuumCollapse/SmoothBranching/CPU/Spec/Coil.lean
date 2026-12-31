module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Damp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary

/-!
# Lens masks, two charts (Cn)

Compose the damped-integral construction with aperture powers. Use the real-to-rotated
argument in `Damp` to certify all required asymptotic error claims.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Coil

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open scoped Ultra.Grow Ultra.UPar

open Ultra Param Code Function
open scoped ContDiff Topology

theorem safe : Ev (Ready D) := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp ready
  have : Ev (n ≤ giant 1130) :=
    (not_std_iff.mp (not_std_giant (k := 0) (l := 1130) (by decide)) n (.const _)).mono
      (fun h => h.le)
  exact this.mono (fun he => hn _ he)

theorem m_pos : Ev (∀ ap, 0 < apM ap) := by
  have hw : Ev (0 < mW) := by upar
  have hi : Ev (0 < mI) := by upar
  have hr : Ev (0 < mR) := by upar
  have hs : Ev (0 < mS) := by upar
  have hf : Ev (0 < mF) := by upar
  have he : Ev (0 < mE) := by upar
  filter_upwards [hw, hi, hr, hs, hf, he] with i w j r s f e ap
  cases ap <;> assumption

theorem stdDeg : Std YY D := by upar

theorem stdApertureArg : Std 1231 apM := by
  have hW : Std 1231 mW := by upar
  have hI : Std 1231 mI := by upar
  have hR : Std 1231 mR := by upar
  have hE : Std 1231 mE := by upar
  have hS : Std 1231 mS := by upar
  have hF : Std 1231 mF := by upar
  unfold apM
  refine Std.mono ?_ le_rfl
  ustd [hW,hI,hR,hE,hS,hF]

theorem stdAp (ap : Hy Aperture) : Std YY (apM ap) := by
  have h : Std YY ap :=
    Std.of_mem_finite (.const Set.univ) (.of_forall Set.finite_univ) (.of_forall (Set.mem_univ _))
  exact (stdApertureArg.mono (by decide)).app h

section Profile

def pearl (D m : ℕ) (s : Moment) (j : ℕ) (side : Bool) (t : Tilt) : Spec1 :=
  fun v => H D side s j t (v ^ m) 1 / j.factorial

def jewel (D m : ℕ) (t : Tilt) (s : Moment) (j : ℕ) : Mask :=
  (pearl D m s j false t, pearl D m s j true t)

variable {D m : ℕ} {s : Moment} {j : ℕ} {side : Bool}

theorem pearl_smooth (hd : Good D) :
    ContDiff ℝ ∞ (uncurry (pearl D m s j side)) := by
  unfold uncurry pearl
  refine ContDiff.div_const ?_ _
  rw [contDiff_iff_contDiffAt]
  intro x
  let g : Tilt × ℝ → Param := fun x => (x.1, x.2 ^ m, 1)
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  change ContDiffAt ℝ ∞ ((fun y : Param => H D side s j y.1 y.2.1 y.2.2) ∘ g) x
  exact (h_smooth hd one_band).comp x hg.contDiffAt

theorem jewel_fit (hd : Good D) (t : Tilt) : Fit (2*m) (jewel D m t s j) := by
  have h (side) : ContDiff ℝ ∞ (uncurry (pearl D m s j side) ∘ (fun v => (t,v))) :=
    (pearl_smooth hd).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨h false, h true, ?_⟩
  intro v hv
  simp only [jewel, pearl]
  rw [h_glue (pow_ne_zero m hv), Nat.mul_comm, pow_mul, ← Complex.ofReal_pow _ m,
    inv_pow v m,
    mul_div_assoc]

theorem jewel_zero (hm : 0 < m) (t : Tilt) :
    (jewel D m t s 0).1 0 = tone D s t := by
  simp [jewel, pearl, zero_pow hm.ne', tone]

theorem smooth_jets {f : Tilt → Spec1} (hf : ContDiff ℝ ∞ (uncurry f)) (k : ℕ) :
    ContDiff ℝ ∞ (uncurry fun t => iteratedDeriv k (f t)) := by
  induction k with
  | zero => simp only [iteratedDeriv_zero]; exact hf
  | succ k ih =>
    let g (x : Tilt × ℝ) := iteratedDeriv k (f x.1)
    have hg : ContDiff ℝ ∞ (uncurry g) := by
      change ContDiff ℝ ∞ (uncurry (fun t => iteratedDeriv k (f t)) ∘
        (fun p : (Tilt × ℝ) × ℝ => (p.1.1,p.2)))
      exact ih.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    simp only [iteratedDeriv_succ]
    exact (hg.fderiv contDiff_snd le_rfl).clm_apply contDiff_const

end Profile

theorem compactEval {E : Type} [NormedAddCommGroup E] [ProperSpace E] {x : Hy E}
    {f : Hy (E → ℂ)} {l : ℕ} (sf : Std l f) (cf : Ev (Continuous f))
    (bx : ‖x‖ ≲[Budget.level l] 1) :
    ‖f x‖ ≲[Budget.level l] 1 := by
  rw [Budget.bound_one] at bx ⊢
  obtain ⟨B,hB,b⟩ := bx
  have bd : Ev (∃ C, ∀ y ∈ Metric.closedBall (0:E) B, ‖f y‖ ≤ C) :=
    cf.mono fun c => (isCompact_closedBall ..).exists_bound_of_continuousOn c.continuousOn
  obtain ⟨C,hC,le⟩ := (Std.ev_exists (k := l) (by ustd [sf,hB])).mp bd
  refine ⟨C,hC,?_⟩
  filter_upwards [le,b] with i le b
  rw [abs_norm]
  exact le _ (by simpa [Metric.mem_closedBall] using b)

local notation "kYY" => Budget.level YY

theorem pearl_bd (side : Bool) {m j : Hy ℕ} {t : Hy Tilt} {s : Hy Moment}
    (hm : Std YY m) (hs : Std YY s) (hj : Std YY j) (ht : ‖t‖ ≲[kYY] 1)
    {k : Hy ℕ} (hk : Std YY k) {v : Hy ℝ} (hv : Ev (|v| ≤ 2)) :
    ‖iteratedDeriv k (pearl D m s j side t) v‖ ≲[kYY] 1 :=
  compactEval (x := (t,v)) (f := uncurry fun z => iteratedDeriv k (pearl D m s j side z))
    (by ustd [stdDeg,hm,hs,hj,hk])
    (safe.mono fun hd => (smooth_jets (pearl_smooth hd.good) _).continuous)
    (by vgrow [ht,hv])

@[instance_reducible] def makePulp : Pulp where
  body := fun ap => jewel D (apM ap)

attribute [local instance] makePulp
open Pulp

theorem body_eq : Ev (∀ ap, body ap = jewel D (apM ap)) :=
  .of_forall (fun _ => rfl)

theorem pulp_center : Ev (∀ ap t s j, (body ap t s j).1 0 = (body .W t s j).1 0) := by
  filter_upwards [m_pos, body_eq] with i hm hb ap t s j
  simp only [hb, jewel, pearl, zero_pow (hm ap).ne', zero_pow (hm .W).ne']

theorem mass_eq : Ev (mass = tone D 0) := by
  filter_upwards [m_pos] with i hm
  exact funext (jewel_zero (hm .W))

theorem lever_eq : Ev (lever = tone D {0}) := by
  filter_upwards [m_pos] with i hm
  exact funext (jewel_zero (hm .W))

theorem seed_ne : Ev (seed ≠ 0) := by
  filter_upwards [mass_eq,safe] with i hm hd
  simpa only [seed,hm] using hd.seed

theorem body_std : Std 1231 body := by
  change Std 1231 (fun ap => jewel D (apM ap))
  exact (show Std 1231 D by upar).map₂ stdApertureArg
    (fun d e ap => jewel d (e ap))

theorem mass_std : Std 1231 mass :=
  body_std.map (fun z t => (z .W t 0 0).1 0)

theorem lever_std : Std 1231 lever :=
  body_std.map (fun z t => (z .W t {0} 0).1 0)

theorem seed_std : Std 1231 seed :=
  mass_std.map (fun z => z 0)

theorem mass_bd {t : Hy Tilt} (ht : ‖t‖ ≲[kYY] 1) : ‖mass t‖ ≲[kYY] 1 := by
  refine compactEval (mass_std.mono (by decide)) ?_ ht
  filter_upwards [safe,mass_eq] with i hd hm
  rw [hm]
  exact (tone_smooth hd.good _).continuous

theorem lever_bd {t : Hy Tilt} (ht : ‖t‖ ≲[kYY] 1) : ‖lever t‖ ≲[kYY] 1 := by
  refine compactEval (lever_std.mono (by decide)) ?_ ht
  filter_upwards [safe,lever_eq] with i hd hm
  rw [hm]
  exact (tone_smooth hd.good _).continuous

theorem pearl_edge [Scale] (side : Bool) (ap : Hy Aperture)
    {t : Hy Tilt} {s : Hy Moment} {j : Hy ℕ}
    (hs : Std YY s) (hj : Std YY j) (ht : ‖t‖ ≲[kYY] 1) :
    Edge 0 (pearl D (apM ap) s j side t) := by
  intro k hk v hv
  simp only [Real.rpow_zero]
  exact (pearl_bd side (stdAp ap) hs hj ht hk hv).mono level_le_sub

@[instance_reducible] def makeShapes : Shapes where
  shape := fun ap => seed⁻¹ • body ap 0 0 0
  ratio := lever (tune D 0) / seed

attribute [local instance] makeShapes

theorem shape_formula [UIdx] (ap : Aperture) : shape ap = seed⁻¹ • body ap 0 0 0 := rfl

theorem ratio_formula [UIdx] : ratio = lever (tune D 0) / seed := rfl

theorem smul_fit (c : ℂ) {k : ℕ} {w : Mask} (f : Fit k w) : Fit k (c • w) := by
  change Fit k ((fun x => c * w.1 x), (fun x => c * w.2 x))
  refine ⟨contDiff_const.mul f.smooth, contDiff_const.mul f.smooth_out, ?_⟩
  intro v hv
  dsimp only
  rw [f.match_eq v hv, mul_left_comm]

theorem makeShapesOK : ShapesOK where
  std_shape := seed_std.map₂ body_std (fun s z ap => s⁻¹ • z ap 0 0 0)
  std_ratio := by
    simp only [ratio_formula]
    refine Std.mono ?_ le_rfl
    ustd [seed_std, lever_std, show Std 1231 D by upar]
  ratio_ne := by
    filter_upwards [safe,lever_eq,seed_ne] with i hd hl hs
    rw [ratio_formula,hl]
    apply div_ne_zero _ hs
    apply hd.lever
    exact (tune_hits hd (by simp only [norm_zero]; exact radius_pos.le)).1
  fits := safe.mono fun hd ap => smul_fit _ (jewel_fit hd.good _)
  inside := by
    filter_upwards [seed_ne,pulp_center] with i hs h ap
    change seed⁻¹ * (body ap 0 0 0).1 0 = 1
    rw [h]
    exact inv_mul_cancel₀ hs
  outside := by
    filter_upwards [seed_ne,m_pos,safe] with i hs hm hd ap
    change seed⁻¹ * pearl D (apM ap) 0 0 true 0 0 ≠ 0
    apply mul_ne_zero (inv_ne_zero hs)
    simpa [pearl, zero_pow (hm ap).ne'] using exterior hd.good 0

section Change

variable [UIdx]

def width (h : ℝ) := h ^ (-0.8*ι)
def turn (ap : Aperture) (t : Tilt) (h u q : ℝ) : Round :=
  ⟨D,t,(u / h ^ apσ ap) ^ apM ap,q,width h⟩

variable {ap : Aperture} {h : ℝ}

theorem focus_dilate (hd : Good D) (hp : 0 < h) :
    (h ^ ι) ^ D = h := by
  rw [← Real.rpow_mul_natCast hp.le, ι, inv_mul_cancel₀ hd.pos.ne', Real.rpow_one]

theorem aperture_dilate (hm : 0 < apM ap) (hp : 0 < h) (u : ℝ) :
    u ^ (2 * apM ap) = ((u / h ^ apσ ap) ^ apM ap)^2 * h ^ (1 - 2 * ι) := by
  have e : apσ ap = (1 - 2 * ι) / (2 * apM ap) := by cases ap <;> rfl
  have g : (h ^ apσ ap) ^ (2 * apM ap) = h ^ (1 - 2 * ι) := by
    rw [← Real.rpow_mul_natCast hp.le, e, Nat.cast_mul, Nat.cast_ofNat,
      div_mul_cancel₀ _ (by positivity)]
  rw [← g, ← pow_mul, Nat.mul_comm, ← mul_pow,
    div_mul_cancel₀ u (by positivity)]

theorem well_dilate (hm : 0 < apM ap) (hd : Good D) (hp : 0 < h)
    (u q : ℝ) (t : Tilt) (y : Plane) :
    q * Pulp.well ap t h u (h ^ ι • y) / h =
      q * (focusBase D y +
        ((turn ap t h u q).r^2 + t.2) * rad2 y + t.1 * y 0) := by
  have g : h ^ (1 - 2 * ι) * (h ^ ι)^2 = h := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, Nat.cast_ofNat,
      mul_comm ι, sub_add_cancel, Real.rpow_one]
  have l : h ^ (1 - ι) * h ^ ι = h := by
    rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  set r := (turn ap t h u q).r
  have w : u ^ (2 * apM ap) = r^2 * h ^ (1 - 2 * ι) := aperture_dilate hm hp u
  rw [div_eq_iff hp.ne', Pulp.well, focus_scale, radius_scale, focus_dilate hd hp, w,
    Pi.smul_apply, smul_eq_mul]
  linear_combination q * (r^2 + t.2) * rad2 y * g + q * t.1 * y 0 * l

theorem cis_dilate (hm : 0 < apM ap) (hd : Good D) (hp : 0 < h)
    (u q : ℝ) (t : Tilt) (y : Plane) :
    Micro.cis (q * Pulp.well ap t h u (h ^ ι • y) / h) =
      Complex.exp (q * lag D false 1 t (turn ap t h u q).r y) := by
  rw [well_dilate hm hd hp, Micro.cis]
  congr 1
  simp [lag,well,a,b]
  ring

theorem spin_dilate (hm : 0 < apM ap) (hd : Good D) (hp : 0 < h)
    (u q : ℝ) (t : Tilt) (s : Moment) (χ : Plane → ℝ) :
    spin χ ap t s h u q =
      ↑(h ^ (ι*s.card)) * path (turn ap t h u q) s χ 0 := by
  have cut : (h ^ (0.2*ι))⁻¹ * h ^ ι = (turn ap t h u q).U⁻¹ := by
    simp only [turn,width,← Real.rpow_neg hp.le,← Real.rpow_add hp]
    congr 1
    ring
  have jac : h ^ (-2*ι) * (h ^ ι)^2 = 1 := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    ring_nf
    exact Real.rpow_zero _
  rw [spin, plane_dilate _ (show h ^ ι ≠ 0 by positivity), ← mul_assoc,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, jac, Complex.ofReal_one, one_mul,
    path, sweep, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [cis_dilate hm hd hp, smul_smul, cut, show Taylor.powMon s = mon s from rfl,
    mon_scale, ← Real.rpow_mul_natCast hp.le, Complex.ofReal_mul,
    show rot (turn ap t h u q).D 0 = 1 by simp [rot]]
  simp only [turn,fly,wave,pow_zero,one_pow,a, Bool.false_eq_true, ↓reduceIte,
    one_smul,one_mul]
  ring

end Change

def poly (a : Round) (s : Moment) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range n, (↑a.q - 1) ^ i * (H a.D false s i a.t a.r 1 / i.factorial)

def ErrorOK (χ : Plane → ℝ) (s : Moment) (B : ℝ) (D n k : ℕ) (C : ℝ) : Prop :=
  ∀ a : Round, a.Ok B → a.D = D →
    ‖path a s χ 0 - poly a s n‖ ≤ C / a.U ^ k + C * |a.q - 1| ^ n

theorem error_ok {χ : Plane → ℝ} (hχ : Probe χ) (one : ∀ᶠ y in 𝓝 0, χ y = 1)
    (s : Moment) (B : ℝ) {D} (hd : Good D) (n k : ℕ) :
    ∃ C, ErrorOK χ s B D n k C := by
  obtain ⟨C,_,e⟩ := path_start s B hχ one k
  obtain ⟨L,_,f⟩ := taylor hd s B n
  refine ⟨max C L, ?_⟩
  rintro a ha rfl
  have hu := ha.pos
  rw [path, show rot a.D 0 = 1 by simp [rot]]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    ((e a ha).trans (div_le_div_of_nonneg_right (le_max_left ..) (by positivity)))
    ((f _ ha.tilt _ _ ha.small).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))))

section Costs

variable [Scale]

theorem q_little (ok : Scale.Ok) {q : Hy ℝ} (hq : q - 1 ≲[sub] hh ^ e) :
    Ev (q ∈ little) := by
  have e1 : hh ^ e ≺[sub] 1 := ok.strict_rpow (by upar) (by upar)
  have : Ev (|q - 1| < 0.25) := by ugrow [e1,hq]
  filter_upwards [this] with i b
  rw [abs_lt] at b
  constructor <;> linarith

theorem unit_w {h : Hy ℝ} (ok : Scale.Ok) (hw : WaveOK h) : Ev (h ≤ 1) := by
  ugrow [hw.size.1,ok.strict]

theorem width_ok {h : Hy ℝ} (ok : Scale.Ok) (hw : WaveOK h) :
    Ev (1 ≤ width h) := by
  have g : Ev (-0.8*ι ≤ 0) := by upar
  filter_upwards [hw.pos,unit_w ok hw,g] with i p u g
  simpa only [width,Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge p u g

theorem sub_width {h : Hy ℝ} (ok : Scale.Ok) (hw : WaveOK h) :
    (width h ^ (2*D))⁻¹ ≲[sub] hh ^ e := by
  have ee : Ev (e ≤ (0.8*ι)*(2*D)) := by upar
  have le : Ev ((width h ^ (2*D))⁻¹ ≤ h ^ e) := by
    filter_upwards [hw.pos,unit_w ok hw,ee] with i p u ee
    rw [width, ← Real.rpow_mul_natCast p.le, ← Real.rpow_neg p.le, neg_mul, neg_mul, neg_neg,
      Nat.cast_mul, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_ge p u ee
  refine (Budget.Bound.of_le ?_ le).trans
    (hw.size.rpow sub_powers (by upar) hw.pos ok.pos).1
  filter_upwards [width_ok ok hw] with i p
  have := zero_lt_one.trans_le p
  positivity

theorem cost_poly {χ : Plane → ℝ} (ap : Hy Aperture)
    {t : Hy Tilt} {s : Hy Moment} {n : Hy ℕ} {h : Hy ℝ} (u : Hy ℝ) {q : Hy ℝ}
    (ok : Scale.Ok) (hχ : Probe χ) (one : ∀ᶠ y in 𝓝 0, χ y = 1)
    (ht : ‖t‖ ≲[kYY] 1) (hs : Std YY s) (hn : Std YY n)
    (hw : WaveOK h) (hq : q - 1 ≲[sub] hh ^ e) :
    ‖path (turn ap t h u q) s χ 0 - poly (turn ap t h u q) s n‖ ≲[sub] hh ^ (e*n) := by
  rw [Budget.bound_one] at ht
  obtain ⟨B,hB,b⟩ := ht
  have ex : Ev (∃ C, ErrorOK χ s B D n (2*D*n) C) :=
    safe.mono fun hd => error_ok hχ one s B hd.good _ _
  obtain ⟨C,hC,hc⟩ := (Std.ev_exists (k := YY) (by ustd [hs,hB,stdDeg,hn])).mp ex
  have le : Ev (‖path (turn ap t h u q) s χ 0 - poly (turn ap t h u q) s n‖ ≤
      C * ((width h ^ (2*D))⁻¹)^n + C * |q - 1| ^ n) := by
    filter_upwards [safe, q_little ok hq, width_ok ok hw, b, hc] with i hd hq hw b hc
    rw [inv_pow, ← pow_mul, ← div_eq_mul_inv]
    exact hc _ ⟨hd.good,(le_abs_self _).trans b,hq,hw⟩ rfl
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) le).trans ?_
  have c := hC.level_bound.mono level_le_sub
  have g : sub.PowClosed n := sub_powers hn
  refine ((c.mul_left ((sub_width ok hw).pow_of_closed g)).add
    (c.mul_left (hq.abs.pow_of_closed g))).trans (.of_ev_eq ?_)
  filter_upwards [ok.pos] with i p
  exact (Real.rpow_mul_natCast p.le _ _).symm

end Costs

theorem makePulpOK : PulpOK where
  std := body_std
  seed_ne := seed_ne
  center := pulp_center
  shape_eq := by
    filter_upwards [seed_ne] with i h ap
    rw [shape_formula,smul_smul,mul_inv_cancel₀ h,one_smul]
  odd := by
    filter_upwards [safe,body_eq] with i hd hb ap t j v
    simp [hb,jewel,pearl,h_odd hd.good]
  mass_bound := mass_bd
  lever_bound := lever_bd
  shell ap _ _ _ _ ht hs hj :=
    ⟨safe.mono fun hd => jewel_fit hd.good _,
      pearl_edge false ap hs hj ht, pearl_edge true ap hs hj ht⟩
  spin_series := by
    intro sc χ ap t s n h u q ok c d one ht hs hn hw hq
    have st : Std YY (ι*s.card) := by ustd [show Std YY ι by upar,hs]
    have f := (hw.size.rpow sub_powers st hw.pos ok.pos).1
    have g := cost_poly ap u ok ⟨c,d⟩ one ht hs hn hw hq
    refine Budget.Bound.trans (.of_ev_eq ?_) ((f.mul g).trans (.of_ev_eq ?_))
    · filter_upwards [m_pos,safe,hw.pos] with i hm hd hp
      rw [spin_dilate (hm ap) hd.good hp, series, ← mul_sub,
        norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hp _)]
      rfl
    · filter_upwards [ok.pos] with i hp
      rw [Real.rpow_add hp,mul_comm]

@[instance_reducible] def makeWind : Wind :=
  ⟨radiusQ, tune D⟩

attribute [local instance] makeWind

theorem pick_hits : Ev (∀ z, ‖z‖ ≤ (radiusQ:ℝ) → tune D z ∈ arena ∧ mass (tune D z) = z) := by
  filter_upwards [safe,mass_eq] with i hd hm z hz
  rw [hm]
  exact tune_hits hd hz

theorem arena_bd {x : Hy Tilt} (hx : Ev (x ∈ arena)) : ‖x‖ ≲[kYY] 1 := by
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans
    (.const ((domainQ:ℝ) + ‖center‖))
  filter_upwards [hx] with i hx
  exact (norm_le_norm_sub_add _ center).trans
    (add_le_add_left (by simpa [arena,Metric.mem_closedBall,dist_eq_norm] using hx) _)

theorem tone_cost (s : Moment) {x y : Hy Tilt} (hx : Ev (x ∈ arena)) (hy : Ev (y ∈ arena)) :
    ‖tone D s x - tone D s y‖ ≲[kYY] ‖x - y‖ := by
  have lip : Ev (∃ C, ∀ a ∈ arena, ∀ b ∈ arena, ‖tone D s a-tone D s b‖ ≤ C * ‖a-b‖) :=
    safe.mono fun hd => tone_lip hd.good _
  obtain ⟨C,hC,h⟩ := (Std.ev_exists (k := YY) (by ustd [stdDeg])).mp lip
  have : Ev (‖tone D s x-tone D s y‖ ≤ C * ‖x-y‖) := by
    filter_upwards [h,hx,hy] with i h hx hy using h x hx y hy
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) this).trans
    (hC.level_bound.mul_left .rfl)

theorem tone_both {x y : Hy Tilt} (hx : Ev (x ∈ arena)) (hy : Ev (y ∈ arena)) :
    ‖tone D 0 x - tone D 0 y‖ ≐[kYY] ‖x - y‖ := by
  refine ⟨tone_cost 0 hx hy, ?_⟩
  have lip : Ev (∃ C, ∀ a ∈ arena, ∀ b ∈ arena, ‖a-b‖ ≤ C * ‖tone D 0 a-tone D 0 b‖) :=
    safe.mono fun hd => hd.inverseLip
  obtain ⟨C,hC,h⟩ := (Std.ev_exists (k := YY) (by ustd [stdDeg])).mp lip
  have : Ev (‖x-y‖ ≤ C * ‖tone D 0 x-tone D 0 y‖) := by
    filter_upwards [h,hx,hy] with i h hx hy using h x hx y hy
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) this).trans
    (hC.level_bound.mul_left .rfl)

theorem picked {z : Hy ℂ} (hz : Ev (‖z‖ ≤ (radiusQ:ℝ))) :
    Ev (tune D z ∈ arena) ∧ Ev (tone D 0 (tune D z) = z) := by
  rw [←ev_and]
  filter_upwards [safe,hz] with i hd hz using tune_hits hd hz

theorem makeWindOK : WindOK where
  disk_pos := radius_pos
  hit := pick_hits.mono fun h z hz => (h z hz).2
  bound hz := arena_bd (picked hz).1
  dark {z} hz := by
    obtain ⟨hx,X⟩ := picked (z := z) hz
    obtain ⟨hy,Y⟩ := picked (z := 0) (.of_forall (by rw [norm_zero]; exact radius_pos.le))
    refine Budget.Bound.trans (.of_ev_eq ?_)
      ((tone_cost {0} hx hy).trans ((tone_both hx hy).2.trans (.of_ev_eq ?_)))
    · filter_upwards [lever_eq,seed_ne] with i hl hs
      rw [ratio_formula,div_mul_cancel₀ _ hs,hl]
      rfl
    · filter_upwards [X,Y] with i X Y
      rw [X,Y,sub_zero]

/-! ## Estimates for computation

To compute the complex contour integral we cut at a radius growing
subpolynomially in inverse wavelength, yet a power at a higher level.
Arithmetic intermediates on the box stay subpolynomial at our working
level YY (which also admits powers, moment order etc.). Meanwhile the
constant in the integral tail estimate of any order standard at the higher
level is controlled there.
-/

open Feas

def spur : Hy ℕ := giant (YY + 1)

theorem spur_std : Std TicketLvl spur := by unfold spur; upar
theorem spur_huge : Huge YY spur := huge_natCast_iff.mpr (not_std_giant (Nat.lt_succ_self YY))

variable [Session]

def fence : Var ℝ := (model.base : ℝ) ^ (spur : ℝ)⁻¹

section
variable [Point]

/-- Subpower budget on the base scale. -/
abbrev thread : Budget := Budget.subpow YY model.base

theorem level_thread : kYY ≤ thread := Budget.level_le_subpow ..

theorem huge : Huge YY model.base := model.huge_base.of_level YY_le_TicketLvl

theorem thread_poly (p : Precision) : thread ≤ (plan p).poly :=
  (huge.subpow_anti p.max).trans (Budget.subpow_le_poly ..)

theorem fence_pos : Ev (0 < fence) := huge.rpow_pos _

theorem fence_base : Ev (fence ^ spur = (model.base : ℝ)) := by
  filter_upwards [huge.pos, spur_huge.pos] with i hp hs
  rw [fence, ← Real.rpow_mul_natCast hp.le, inv_mul_cancel₀ hs.ne', Real.rpow_one]

theorem fence_thread : fence ≲[thread] 1 := by
  rw [Budget.bound_one]
  refine huge.subpow_ok_iff.mpr fun a ha hpos => ?_
  filter_upwards [huge.one_lt,fence_pos,hpos,spur_huge _ (ha.map (·⁻¹))] with i h p hp s
  rw [abs_of_pos p]
  exact Real.rpow_le_rpow_of_exponent_le h.le
    ((inv_lt_comm₀ hp ((inv_pos.mpr hp).trans s)).mp s).le

theorem fence_neglig (p : Precision) {x : Hy ℝ}
    (dec : ∀ n : Hy ℕ, Std TicketLvl n →
      ∃ C : Hy ℝ, Std TicketLvl C ∧ Ev (|x| * fence^n ≤ C)) :
    x ≺[(plan p).poly] 1 := by
  refine (plan p).strict_one.mpr fun m hm => ?_
  obtain ⟨C,hC,h⟩ := dec (spur*(m+1)) (by ustd [spur_std,hm.mono (plan p).early.le])
  filter_upwards [huge.pos,fence_base,h,model.huge_base C hC] with i hp hb h hc
  rw [pow_mul,hb,pow_succ, ← mul_assoc] at h
  have : |x| * (model.base : ℝ)^m < 1 :=
    (mul_lt_mul_iff_of_pos_right hp).mp (by rw [one_mul]; exact h.trans_lt hc)
  rw [inv_eq_one_div]
  exact (le_div_iff₀ (pow_pos hp _)).mpr this.le

open Metric

def nib (D : ℕ) (side : Bool) (s : Moment) (j : ℕ) (x : Param) (R : ℝ) : ℂ :=
  ∫ y : Plane in closedBall 0 R, wave D side s j (rot D 1) x.1 x.2.1 x.2.2 y

def TailFine (D : ℕ) (side : Bool) (s : Moment) (j : ℕ) (B : ℝ) (n : ℕ) (C : ℝ) : Prop :=
  ∀ x ∈ box B, ∀ R, 0 ≤ R →
    ‖H D side s j x.1 x.2.1 x.2.2 - nib D side s j x R‖ * R^n ≤ C

theorem nib_fine (p : Precision) (side : Bool)
    {s : Hy Moment} {j : Hy ℕ} (hs : Std YY s) (hj : Std YY j)
    {B : Hy ℝ} (hB : Std YY B) {x : Hy Param} (hx : Ev (x ∈ box B)) :
    ‖H D side s j x.1 x.2.1 x.2.2 - nib D side s j x fence‖ ≺[(plan p).poly] 1 := by
  refine fence_neglig p fun n hn => ?_
  have st : Std YY (TailFine D side s j B) := by ustd [stdDeg,hs,hj,hB]
  have ex : Ev (∃ C, TailFine D side s j B n C) :=
    safe.mono fun hd => box_tail hd.good side s j B n
  obtain ⟨C,hC,h⟩ := ((st.mono YY_le_TicketLvl).app hn).ev_exists.mp ex
  refine ⟨C,hC,?_⟩
  filter_upwards [fence_pos,h,hx] with i hp h hx
  rw [abs_norm]
  exact h x hx fence hp.le

section Limited

omit [Session] [Point]

theorem bound_ball {E : Type} [SeminormedAddCommGroup E] {x : Hy E}
    (hx : ‖x‖ ≲[kYY] 1) :
    ∃ B : Hy ℝ, Std YY B ∧ Ev (‖x‖ ≤ B) := by
  obtain ⟨B,hB,h⟩ := (Budget.bound_one _).mp hx
  exact ⟨B,hB,h.mono fun h => (le_abs_self _).trans h⟩

theorem in_box {t : Hy Tilt} {r : Hy ℝ}
    (ht : ‖t‖ ≲[kYY] 1) (hr : r ≲[kYY] 1) :
    ∃ B : Hy ℝ, Std YY B ∧ Ev ((t,r,1) ∈ box B) := by
  have g : ‖(t,r,(1:ℝ))‖ ≲[kYY] 1 := by vgrow [ht,hr]
  obtain ⟨B,hB,h⟩ := bound_ball g
  refine ⟨B,hB, h.mono fun h => ⟨by simpa only [mem_closedBall,dist_zero_right], ?_⟩⟩
  change 1 ∈ qRange
  norm_num [qRange]

def test (D : ℕ) (side : Bool) (s : Moment) (j : ℕ) (t : Tilt) (r : ℝ) :=
  wave D side s j (rot D 1) t r 1

theorem test_lip (side : Bool) {s : Hy Moment} {j : Hy ℕ}
    (hs : Std YY s) (hj : Std YY j)
    {t : Hy Tilt} {r : Hy ℝ} (ht : ‖t‖ ≲[kYY] 1) (hr : r ≲[kYY] 1) :
    ∃ C : Hy ℝ, Std YY C ∧ Ev (∀ y y', ‖test D side s j t r y - test D side s j t r y'‖ ≤
      C * ‖y-y'‖) := by
  obtain ⟨B,hB,h⟩ := in_box ht hr
  have ex : Ev (∃ C, ∀ x ∈ box B, ∀ y y',
      ‖wave D side s j (rot D 1) x.1 x.2.1 x.2.2 y -
        wave D side s j (rot D 1) x.1 x.2.1 x.2.2 y'‖ ≤ C * ‖y-y'‖) :=
    safe.mono fun hd => wave_lip hd.good side s j B
  obtain ⟨C,hC,hc⟩ := (Std.ev_exists (k := YY) (by ustd [stdDeg,hs,hj,hB])).mp ex
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hc] with i h hc
  exact hc _ h

theorem exp_lag (side : Bool) {t : Hy Tilt} (ht : ‖t‖ ≲[kYY] 1)
    (r : Hy ℝ) (y : Hy Plane) :
    ‖Complex.exp (lag D side (rot D 1) t r y)‖ ≲[kYY] 1 := by
  obtain ⟨B,hB,h⟩ := bound_ball ht
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans
    ((hB.map fun x => Real.exp (fee x)).level_bound)
  filter_upwards [h,safe] with i h hd
  rw [Complex.norm_exp, Real.exp_le_exp]
  refine (lag_re hd.good (Set.right_mem_Icc.mpr zero_le_one) h y).trans ?_
  rw [one_mul]
  have := attenuation_pos (side := side) hd.good
  exact sub_le_self _ (by positivity)

end Limited

end

/-! ## Contour computation -/

structure Silk (p : Precision) (W : Work)
    {K : Type} [NormedAddCommGroup K] [Coords K] (x : Var K) : Prop where
  cp : Comp (plan p) W x
  bd : ∀ [Point], Active W → ‖x‖ ≲[thread] 1

variable {p : Precision} {W : Work}

namespace Silk
section

variable {K : Type} [NormedField K] [Coords K] {x y : Var K}

theorem mul [CompField K] (h : Silk p W x) (g : Silk p W y) : Silk p W (x * y) :=
  ⟨h.cp.kmul g.cp, fun w => by vgrow [h.bd w,g.bd w]⟩

variable [NormedSpace ℝ K] [CoordSpace K]

theorem add (h : Silk p W x) (g : Silk p W y) : Silk p W (x + y) :=
  ⟨h.cp.add g.cp, fun w => by vgrow [h.bd w,g.bd w]⟩

theorem sub (h : Silk p W x) (g : Silk p W y) : Silk p W (x - y) :=
  ⟨h.cp.sub g.cp, fun w => by vgrow [h.bd w,g.bd w]⟩

variable [ExactMul K]

theorem pow (h : Silk p W x) {n : Hy ℕ} (hn : Std YY n) : Silk p W (x ^ n) := by
  have b [Point] (w : Active W) : ‖x ^ n‖ ≲[thread] 1 :=
    by simpa only [norm_pow,Budget.bound_one] using
      (Budget.subpow_powers ..).pow_ok hn ((Budget.bound_one _).mp (h.bd w))
  exact ⟨h.cp.pow_stage (hn.mono YY_le_TicketLvl) (fun w => (b w).mono (thread_poly _)), b⟩

theorem sq (h : Silk p W x) : Silk p W (x ^ 2) := h.pow (.const 2)

end

variable {r : Var ℝ} {t : Var Tilt} {y : Var Plane}

theorem half (h : Silk p W r) : Silk p W (r / 2) :=
  ⟨h.cp.div_two, fun w => by vgrow [h.bd w]⟩

theorem cz (h : Silk p W r) : Silk p W (r : Var ℂ) :=
  ⟨h.cp.ofReal, fun w => by vgrow [h.bd w]⟩

theorem one : Silk p W (1 : Var ℝ) :=
  ⟨.one, fun _ => by vgrow []⟩

theorem I : Silk p W Complex.I :=
  ⟨.I, fun _ => by vgrow []⟩

theorem at_i (h : Silk p W y) (i : Fin 2) : Silk p W (y i) :=
  ⟨h.cp.app i, fun w => by vgrow [h.bd w]⟩

theorem scale (h : Silk p W r) (g : Silk p W y) : Silk p W (r • y) :=
  ⟨h.cp.smul g.cp, fun w => by vgrow [h.bd w, g.bd w]⟩

theorem rad (h : Silk p W y) : Silk p W (rad2 y) :=
  (h.at_i 0).sq.add (h.at_i 1).sq

theorem focus (h : Silk p W y) : Silk p W (focusBase D y) := by
  have u := h.at_i 0
  have v := h.at_i 1
  exact (((u.pow stdDeg).add (v.pow stdDeg)).add
    ((u.add v).half.pow stdDeg)).add ((u.sub v).half.pow stdDeg)

theorem wet {z : Var ℂ} (hz : Silk p W z) (ht : Silk p W t) (hy : Silk p W y) :
    Silk p W (Coil.well D z t y) := by
  have u : Silk p W t.1 := ⟨ht.cp.fst, fun w => by vgrow [ht.bd w]⟩
  have v : Silk p W t.2 := ⟨ht.cp.snd, fun w => by vgrow [ht.bd w]⟩
  exact ((hz.pow stdDeg).mul hy.focus.cz).add ((hz.mul (u.mul (hy.at_i 0)).cz).add
    (hz.sq.mul (v.mul hy.rad).cz))

omit [Session] in
private theorem mon_pow (s : Moment) (x : Plane) :
    mon s x = x 0 ^ s.count 0 * x 1 ^ s.count 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons i s ih =>
    fin_cases i <;> simp [ih, pow_succ] <;> ring

theorem moment (h : Silk p W y) {s : Hy Moment} (hs : Std YY s) :
    Silk p W (mon s y) := by
  simp only [mon_pow]
  exact ((h.at_i 0).pow (hs.map (·.count 0))).mul ((h.at_i 1).pow (hs.map (·.count 1)))

theorem turn_one : Silk p W (rot D 1) where
  cp := by
    refine ((Comp.real_pi.div_two.mul .one).div
      (.nat_std (stdDeg.mono YY_le_TicketLvl)) (fun _ => ?_)).exp_I
    have : Ev (1 ≤ (D:ℝ)) := safe.mono fun h => by
      exact_mod_cast (show 1 ≤ D from le_trans (by decide) h.good.ge)
    ugrow [this]
  bd _ := by simp only [rot,Complex.norm_exp_ofReal_mul_I]; exact .rfl

end Silk

theorem level_poly (p : Precision) [Point] : kYY ≤ (plan p).poly :=
  level_thread.trans (thread_poly p)

theorem fence_cp : Comp (plan p) W fence := by
  refine Comp.base.rpow ((Comp.nat_std spur_std).inv (fun _ => ?_)) ?_
    (fun _ => (plan p).same_base.2)
    (fun _ => fence_thread.mono (thread_poly _))
  · ugrow [spur_huge.one_lt]
  · exact Here.of fun _ => huge.pos

section
variable (side : Bool) {s : Hy Moment} {j : Hy ℕ} {t : Var Tilt} {r : Var ℝ}

theorem test_cp (hs : Std YY s) (hj : Std YY j)
    (ct : Comp (plan p) W t) (lt : ∀ [Point], Active W → ‖t‖ ≲[kYY] 1)
    (hr : Silk p W r) {y : Var Plane} (hy : Silk p W y) :
    Comp (plan p) W (test D side s j t r y) := by
  have ht : Silk p W t := ⟨ct, fun w => (lt w).mono level_thread⟩
  have ha : Silk p W (a side r) := by cases side; exact .one; exact hr
  have hb : Silk p W (b side r) := by cases side; exact hr; exact .one
  have hz : Silk p W (rot D 1) := .turn_one
  have ay := ha.scale hy
  have hl : Silk p W (lag D side (rot D 1) t r y) :=
    Silk.I.mul ((hz.wet ht ay).add (hz.sq.mul (hb.sq.mul hy.rad).cz))
  have he := hl.cp.exp_complex fun w => (exp_lag side (lt w) r y).mono (level_poly _)
  simp only [test,wave,Complex.ofReal_one,one_mul]
  exact he.kmul ((hl.pow hj).mul (hz.sq.mul
    ((hz.pow (hs.map Multiset.card)).mul (ay.moment hs).cz))).cp

open Metric

def shade (d : ℝ) : Plane := fun _ => d

omit [Session] in
theorem in_shade {d : ℝ} (hd : 0 ≤ d) {y : Plane} :
    y ∈ Set.Icc (-shade d) (shade d) ↔ ‖y‖ ≤ d := by
  rw [pi_norm_le_iff_of_nonneg hd]
  simp only [Real.norm_eq_abs,abs_le,forall_and]
  rfl

theorem h_cp (hs : Std YY s) (hj : Std YY j)
    (ct : Comp (plan p) W t) (lt : ∀ [Point], Active W → ‖t‖ ≲[kYY] 1)
    (cr : Comp (plan p) W r) (lr : ∀ [Point], Active W → r ≲[kYY] 1) :
    Comp (plan p) W (H D side s j t r 1) := by
  have sh : Comp (plan p) W (shade fence) := .pi fun _ => fence_cp
  have le : Here W (-shade fence ≤ shade fence) :=
    .of fun _ => fence_pos.mono fun hp _ => neg_le_self hp.le
  suffices c : Comp (plan p) W (nib D side s j (t,r,1) fence) from c.close fun w => by
    obtain ⟨B,hB,h⟩ := in_box (lt w) (lr w)
    exact nib_fine p side hs hj hB (x := (t,r,1)) h
  refine (sh.neg.integral_box sh le (test D side s j t r) (.of fun _ => ?_)
    (fun w => ?_) ?_).congr (.of fun _ => ?_)
  · exact safe.mono fun hd => (wave_int hd.good one_band).integrableOn
  · intro x _ y _ hxy
    obtain ⟨C,hC,h⟩ := test_lip side hs hj (lt w) (lr w)
    have e := h.mono fun hh => hh x y
    ugrow [hC.level_bound.mono (level_poly p),hxy,e]
  · intro U ref y cy mem
    refine test_cp side hs hj (ct.mono ref) (fun u => lt (ref.1.ev u))
      ⟨cr.mono ref, fun u => ?_⟩ ⟨cy, fun u => ?_⟩
    · ugrow [(lr (ref.1.ev u)).mono level_thread]
    · have e : Ev (‖y‖ ≤ fence) := by
        filter_upwards [mem.ev u,fence_pos] with i m hp using (in_shade hp.le).mp m
      ugrow [fence_thread,e]
  · refine fence_pos.mono fun hp => ?_
    have e : Set.Icc (-shade fence) (shade fence) = closedBall 0 fence := by
      ext; rw [in_shade hp.le, mem_closedBall, dist_zero_right]
    rw [e]
    rfl

theorem tone_cp (hs : Std YY s)
    (ct : Comp (plan p) W t) (lt : ∀ [Point], Active W → ‖t‖ ≲[kYY] 1) :
    Comp (plan p) W (tone D s t) :=
  h_cp false hs (.const 0) ct lt .zero (fun _ => by ugrow [])

theorem pearl_cp {m : Hy ℕ} (hm : Std YY m) (hs : Std YY s) (hj : Std YY j)
    (ct : Comp (plan p) W t) (lt : ∀ [Point], Active W → ‖t‖ ≲[kYY] 1)
    (cr : Comp (plan p) W r) (hr : Here W (|r| ≤ 2)) :
    Comp (plan p) W (pearl D m s j side t r) := by
  have l [Point] (w : Active W) : r ≲[kYY] 1 := by ugrow [hr.ev w]
  have sk : Silk p W r := ⟨cr, fun w => by ugrow [(l w).mono level_thread]⟩
  have ch := h_cp side hs hj ct lt (sk.pow hm).cp (fun w =>
    (Budget.bound_one _).mpr ((Budget.level_powers YY).pow_ok hm ((Budget.bound_one _).mp (l w))))
  have f := (hj.map Nat.factorial).mono YY_le_TicketLvl
  refine ch.div_complex ?_ (fun _ => ?_)
  · exact ((Comp.nat_std f).ofReal).congr (here_all Complex.ofReal_natCast _)
  · have : Ev (1 ≤ ‖(j.factorial : ℂ)‖) := by
      filter_upwards with i
      simpa using (show 1 ≤ j.factorial from j.factorial_pos)
    ugrow [this]

end

omit [Session] in
theorem makePulpExec : PulpExec where
  mask ap _ _ _ _ _ _ ct lt hs hj cr hr :=
    ⟨pearl_cp false (stdAp ap) hs hj ct lt cr hr,
      pearl_cp true (stdAp ap) hs hj ct lt cr hr⟩

/-! ## Inversion on the fixed arena -/

def pad (y : Plane) : Tilt := (y 0, y 1) + center

def offset (t : Tilt) : Plane := ![(t-center).1, (t-center).2]

def ringBox := Set.Icc (-shade domainQ) (shade domainQ)

section
omit [Session]

theorem pad_offset (t : Tilt) : pad (offset t) = t := sub_add_cancel _ center

theorem pair_norm (y : Plane) : ‖y‖ = ‖(y 0, y 1)‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_) ?_
  · fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · have h := (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mp le_rfl
    exact max_le (h 0) (h 1)

theorem pad_sub (u v : Plane) : ‖pad u - pad v‖ = ‖u-v‖ := by
  rw [pad,pad,add_sub_add_right_eq_sub, pair_norm (u-v)]
  rfl

theorem ring_iff (y : Plane) : y ∈ ringBox ↔ pad y ∈ arena := by
  rw [ringBox,in_shade domain_pos.le, arena, Metric.mem_closedBall, dist_eq_norm, pad,
    add_sub_cancel_right, pair_norm]
end

theorem pad_cp {y : Var Plane} (h : Comp (plan p) W y) : Comp (plan p) W (pad y) :=
  ((h.app 0).pair (h.app 1)).add (Comp.real_pi.pair .zero)

theorem tune_cp {z : Var ℂ} (hz : Here W (‖z‖ ≤ (radiusQ:ℝ))) (cz : Comp (plan p) W z) :
    Comp (plan p) W (tune D z) := by
  suffices c : Comp (plan p) W (offset (tune D z)) from (pad_cp c).congr (here_all pad_offset _)
  have d : Comp (plan p) W (shade domainQ) := .pi fun _ => .rat _
  refine d.neg.root_box d (.of fun w => ?_) (fun y => ‖tone D 0 (pad y) - z‖) (fun w y m => ?_) ?_
  · exact (picked (hz.ev w)).1.mono fun h => (ring_iff _).mpr (by rwa [pad_offset])
  · obtain ⟨a,e⟩ := picked (hz.ev w)
    have b : Ev (pad y ∈ arena) := m.mono fun h => (ring_iff _).mp h
    have e' : Ev (‖tone D 0 (pad y) - tone D 0 (tune D z)‖ = ‖tone D 0 (pad y) - z‖) :=
      e.mono fun h => by rw [h]
    simp only [← pad_sub, pad_offset]
    obtain ⟨l,r⟩ := tone_both b a
    constructor
    · intro h; ugrow [h,l.mono (level_poly p),e']
    · intro h; ugrow [h,r.mono (level_poly p),e']
  · intro U ref y cy mem
    exact ((tone_cp (.const 0) (pad_cp cy)
      (fun u => arena_bd ((mem.ev u).mono fun h => (ring_iff _).mp h))).sub
      (cz.mono ref)).norm_complex

omit [Session] in
theorem makeWindExec : WindExec where
  solve := tune_cp

theorem seed_lower (p : Precision) [Point] : 1 ≲[(plan p).poly] ‖seed‖ := by
  refine Budget.Bound.mono ?_ (level_poly p)
  have s : Std YY ‖seed‖⁻¹ := (seed_std.mono (by decide)).map (fun z => ‖z‖⁻¹)
  have ne : Ev (‖seed‖ ≠ 0) := seed_ne.mono fun h => norm_ne_zero_iff.mpr h
  ugrow [s.level_bound, ne]

theorem seed_cp : Comp (plan p) W seed :=
  pearl_cp false (stdAp .W) (.const 0) (.const 0) .zero (fun _ => by vgrow []) .zero
    (here_all by norm_num)

theorem ratio_cp : Comp (plan p) W ratio := by
  have h : Here W (‖(0 : ℂ)‖ ≤ (radiusQ:ℝ)) := here_all by rw [norm_zero]; exact radius_pos.le
  have lt : ∀ [Point], Active W → ‖tune D 0‖ ≲[kYY] 1 :=
    fun w => arena_bd (picked (h.ev w)).1
  have cl : Comp (plan p) W (lever (tune D 0)) :=
    pearl_cp false (stdAp .W) (.const {0}) (.const 0) (tune_cp h .zero) lt .zero
      (here_all by norm_num)
  exact cl.div_complex seed_cp (fun _ => seed_lower p)

omit [Session] in
theorem makeShapesExec : ShapesExec where
  mask ap p W r cr hr := by
    have sh (side) := pearl_cp side (stdAp ap) (.const 0) (.const 0) .zero
      (fun _ => by vgrow []) cr hr
    have c : Comp (plan p) W seed⁻¹ := seed_cp.inv_complex (fun _ => seed_lower p)
    exact ⟨c.kmul (sh false), c.kmul (sh true)⟩
  comp_ratio := ratio_cp

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.Spec.Coil.makePulp
  SmoothBranching.CPU.Spec.Coil.makeShapes
  SmoothBranching.CPU.Spec.Coil.makeShapesOK
  SmoothBranching.CPU.Spec.Coil.makePulpOK
  SmoothBranching.CPU.Spec.Coil.makeWind
  SmoothBranching.CPU.Spec.Coil.makeWindOK
  SmoothBranching.CPU.Spec.Coil.makePulpExec
  SmoothBranching.CPU.Spec.Coil.makeWindExec
  SmoothBranching.CPU.Spec.Coil.makeShapesExec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Coil

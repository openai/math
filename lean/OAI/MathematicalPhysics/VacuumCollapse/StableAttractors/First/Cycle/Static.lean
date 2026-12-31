module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Ready
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Section.Poles
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false

/-!
# Stationary readings near a sphere

Installs the `Studio` interface. After the exact dynamics (`Poles`)
this file just treats perturbations:
* vista/chord control (Console) available;
* reading continuous and secant linearized (adjustment doesn't
  affect this linearization!);
* margins as needed to use `Tuned` conclusions;
* robustness of the Lyapunov test;
* height bound for cap, Swing input for escape.
-/

open scoped Accelerate FastAdditive
open Drive Cyl Filter Topology

open Section

namespace Ready

variable [Cut] {q : ℕ} {a b : ℋ (Canvas q)} {x y : Canvas q} {κ : ℝ}

theorem vista_of (l : Loft q) (ca : Cv a x) (hx : Still x.g) (ha : Ev (Still a.g)) :
    Vista a.g x.g where
  ref := hx
  still := ha
  geo := fun _ n _ c => (canvas_frost l ca _ n _ c).lower
    (by have := Cut.hM; norm_cast; omega)
  hor s := by
    intro n hn m c
    have h := canvas_hor l ca hx.toSteady s
      (t := 0) (t₀ := 0) (by simp) c hn
    have e : CAt 12 (X.cons 0) n := by
      change ContDiffAt ℝ _ (fun z => X.cons 0 z) _; fun_prop
    exact (h.lower (by decide)).comp (f := X.cons 0) (f₀ := X.cons 0) (CvJet.fixed e c)

variable (r : Ready x κ)
include r

theorem vista (ca : Cv a x) : Vista a.g x.g :=
  vista_of r.loft ca r.toStill (ca.ev r.still)

theorem chord {t : ℋ ℝ} (d : CvStep t a b x y) : Chord x.g a.g b.g t y.g :=
  ⟨r.base, r.shape_round, r.vista d.left, r.vista d.right, y.nice r.loft.rich,
    fun _ n _ c => (canvas_frost r.loft d.slope _ n _ c).lower
      (by have := Cut.hM; norm_cast; omega), d.tiny, d.pos.mono fun h => h.ne'⟩

end Ready

namespace Section

/-! ## Reading near a sphere -/

variable {M : Mat 3}

theorem Firm.reg1 (f : Firm M) : CAt 1 shear M := by
  exact (CAt.bil (show CAt 1 (fun x => x) M from contDiffAt_id)
    contDiffAt_const contDiffAt_const).div
    (CAt.bil contDiffAt_id contDiffAt_const contDiffAt_const) f.yy.ne'

theorem Firm.reg2 (f : Firm M) : CAt 1 ratio M := by
  have i : CAt 1 (fun x => x) M := contDiffAt_id
  have v := (contDiffAt_const (c := Z)).sub (f.reg1.smul (contDiffAt_const (c := Y)))
  exact ((i.bil v v).div (i.bil contDiffAt_const contDiffAt_const)
    f.yy.ne').sqrt (div_pos (f.zz _) f.yy).ne'

abbrev Block := Fin 2 → X 2

theorem Firm.reg (f : Firm M) (x : Block) :
    CAt 1 (Function.uncurry adjust) (M, x) := by
  have a := ContDiffAt.comp (M, x) (f := Prod.fst) f.reg1 contDiffAt_fst
  have b := ContDiffAt.comp (M, x) (f := Prod.fst) f.reg2 contDiffAt_fst
  simp only [Function.comp_def] at a b
  unfold CAt Function.uncurry adjust
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · simp; fun_prop
  · apply contDiffAt_pi.mpr
    intro j; fin_cases j <;> simp <;> fun_prop (disch := exact f.ratio_pos.ne')

structure Plain (M : Mat 3) : Prop extends Firm M where
  shear_null : shear M = 0
  ratio_one : ratio M = 1

theorem Plain.adjust_eq (p : Plain M) (x : Block) : adjust M x = x := by
  funext i j
  fin_cases i
  · rfl
  fin_cases j <;> simp [adjust, p.shear_null, p.ratio_one]

theorem adjust_zero (M : Mat 3) : adjust M 0 = 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [adjust]

theorem Plain.deriv (p : Plain M) (D : Mat 3) (y : Block) :
    fderiv ℝ (Function.uncurry adjust) (M, 0) (D, y) = y := by
  have h := (p.reg 0).differentiableAt (by decide)
  rw [fderiv_uncurry h, show adjust M = id from funext p.adjust_eq]
  simp [adjust_zero]

theorem Plain.secant (p : Plain M) {A B : ℋ (Mat 3)} {x z : ℋ Block}
    (ca : Cv A M) (cb : Cv B M) (cx : Cv x 0) (cz : Cv z 0)
    {D : Mat 3} {y : Block} {t : ℋ ℝ}
    (c : Cv (t • (B-A)) D) (d : Cv (t • (z-x)) y) :
    Cv (t • (adjust B z - adjust A x)) y := by
  rw [← p.deriv D y]
  refine cv_secant (f := Function.uncurry adjust) (c := t) ?_
    (ca.prodMk_nhds cx) (cb.prodMk_nhds cz) (c.prodMk_nhds d)
  intro w cw
  refine ⟨?_, cw.post ((p.reg 0).fderiv_right (m := 0) (by decide)).continuousAt⟩
  evt [cw.ev ((p.reg 0).eventually (by decide))] with a
  exact a.differentiableAt (by decide)

variable [Cut] {g : Met}

variable {q : ℕ} {x : Canvas q} {κ : ℝ}

theorem span_plain (r : Ready x κ) {b : Bool} {v : X 3} (hv : v 0 = 0) :
    span x.g .inner (pole b) v = X.cons 0 ((0.25:ℝ) • v) := by
  rw [span_pole r.toStill hv, r.shape_round]
  unfold Drive.round; simp

theorem plain (r : Ready x κ) (b : Bool) : Plain (ribbon x.g b) := by
  have f := firm r.toStill b
  have e : loc x.g .inner = Drive.event .inner Drive.round := by rw [loc, r.shape_round]
  obtain ⟨a, c⟩ := r.base.pole_isotropic .inner b
  have s (w : X 3) (i) (hw : w 0 = 0) (d : X.cons 0 w = axis _ i) :
      span x.g .inner (pole b) w = (0.25:ℝ) • axis _ i := by
    rw [span_plain r hw, ← d, ← X.cons_smul, mul_zero]
  have sy := s Y 2 y0 (by funext i; fin_cases i <;> rfl)
  have sz := s Z 3 z0 (by funext i; fin_cases i <;> rfl)
  have yy : (ribbon x.g b).bil Y Y = (ribbon x.g b).bil Z Z := by
    rw [ribbon_bil _ _ _ y0, ribbon_bil _ _ _ z0, e, sy, sz]
    simp [pole, a]
  have yz : (ribbon x.g b).bil Y Z = 0 := by
    rw [ribbon_bil _ _ _ y0, e, sy, sz]
    simp [pole, c]
  have e : shear (ribbon x.g b) = 0 := by simp [shear, yz]
  refine ⟨f, e, ?_⟩
  simp only [ratio, e, zero_smul, sub_zero, ← yy, div_self f.yy.ne', Real.sqrt_one]

theorem display_sphere (r : Ready x κ) {n : X 3} (hn : n ≠ 0) :
    display .inner x.g n = X.cons κ 0 := by
  rw [display, face, r.inner_rate hn, r.shape_round, turnRound r.base _ hn, smul_zero]

theorem initial_sphere (r : Ready x κ) : initial x.g = fundamental κ := by
  funext b
  have e : display .inner x.g =ᶠ[𝓝 (pole b)] (fun _ => X.cons κ 0) := by
    filter_upwards [eventually_ne_nhds (pole_ne b)] using fun _ => display_sphere r
  have d : fderiv ℝ (display .inner x.g) (stereoPole b) = 0 := by
    rw [e.fderiv_eq, fderiv_const_apply]
  simp [initial, reply, pd, d, display_sphere r (pole_ne b), fundamental]
  rfl

theorem reading_sphere (r : Ready x κ) : reading x.g = fundamental κ := by
  funext b
  simp [reading, initial_sphere r, fundamental, adjust_zero]

omit [Cut] in
theorem reply_cv {W : ℋ Response} {w : Response} (b : Bool)
    (h : CvJet 1 (W .inner) (pole b) (w .inner) (pole b)) :
    Cv (reply W b) (reply w b) := by
  let L := (X.tailL 2).comp (X.tailL 3)
  exact (tendsto_pi_nhds.mp h.val 0).prodMk_nhds
    ((h.val.post L.continuous.continuousAt).prodMk_nhds
      (tendsto_pi_nhds.mpr fun i =>
        ((h.pd i.succ (l := 0) (by decide)).val.post L.continuous.continuousAt)))

theorem reply_delta {A B : Met} (ha : Still A) (hb : Still B) (t : ℝ) (b : Bool) :
    reply (fun s => t • (display s B - display s A)) b =
      t • (initial B b - initial A b) := by
  have da := (display_reg ha .inner (pole_ne b)).differentiableAt (by decide)
  have db := (display_reg hb .inner (pole_ne b)).differentiableAt (by decide)
  simp [initial, reply, pd, fderiv_const_smul (db.sub da), fderiv_sub db da]
  rfl

variable {A B : ℋ Met}

theorem Vista.rib (a : Vista A g) (b : Bool) : Cv (ribbon A b) (ribbon g b) :=
  (a.gram .inner _ (pole_ne b) _ cv_const).val

theorem Vista.notes (a : Vista A g) (b : Bool) : Cv (initial A b) (initial g b) :=
  reply_cv _ ((a.face .inner _ (pole_ne b) _ cv_const).lower (by decide))

theorem Vista.read (a : Vista A g) : Cv (reading A) (reading g) := by
  refine tendsto_pi_nhds.mpr fun b => ?_
  have s := a.notes b
  exact s.fst_nhds.prodMk_nhds (s.snd_nhds.fst_nhds.prodMk_nhds
    (((firm a.ref b).reg _).continuousAt.tendsto.comp
      ((a.rib b).prodMk_nhds s.snd_nhds.snd_nhds)))

theorem cont_read (r : Ready x κ) :
    ∀ᶠ y in 𝓝 x, ContinuousAt (fun z : Canvas q => reading z.g) y := by
  filter_upwards [r.still.eventually_nhds] with y hy
  refine tendsto_of_follows fun z cz => ?_
  exact (Ready.vista_of r.loft cz hy.self_of_nhds (Cv.ev cz hy)).read

theorem Chord.read (r : Ready x κ) {t : ℋ ℝ} {h : Met} (p : Chord x.g A B t h) :
    Cv (t⁻¹ • (reading B - reading A)) (reply (out x.g h)) := by
  refine tendsto_pi_nhds.mpr fun b => ?_
  have n : Cv (t⁻¹ • (initial B b - initial A b)) (reply (out x.g h) b) :=
    (reply_cv (W := fun s => t⁻¹ • (display s B - display s A)) b
      (((p.display_secant .inner).1 _ (pole_ne b) _ cv_const).lower (by decide))).congr_ev
      (by evt [p.a.still, p.b.still] with a b; exact reply_delta a b _ _)
  obtain ⟨q, d⟩ := (p.display_secant .inner).2
  have ca := p.a.notes b
  have cb := p.b.notes b
  rw [initial_sphere r] at ca cb
  exact n.fst_nhds.prodMk_nhds (n.snd_nhds.fst_nhds.prodMk_nhds
    ((plain r b).secant (t := t⁻¹) (p.a.rib b) (p.b.rib b)
      ca.snd_nhds.snd_nhds cb.snd_nhds.snd_nhds
      (d _ (pole_ne b) _ cv_const).val n.snd_nhds.snd_nhds))

theorem north_pm (r : Ready x κ) :
    (northLift x.g).1 = focus ∧ (northLift x.g).2 0 = -1 := by
  let p := (northLift x.g).2
  have neg : p 0 < 0 := by
    have d := (hor r.toStill .inner).lift_sign (by decide)
      (Set.mem_univ 0) (pole_ne true)
    simpa [pole, dot_stereoPole, Side.sign] using! d
  have e (i : Fin 2) : p i.succ = 0 := by
    have h : axis (X 3) i.succ 0 = 0 := by fin_cases i <;> rfl
    have d := taut r.toStill .inner (pole_ne true) (axis (X 3) i.succ)
    rw [span_plain r h] at d
    simpa [dotProduct_smul, show (0.25:ℝ) ≠ 0 by norm_num] using! d
  have w := freq r.toStill .inner (pole_ne true)
  have u := dot_of_mem_shell (show p ∈ shell 3 from w)
  constructor
  · change horPos _ 0 _ = _
    rw [horPos]
    change shape _ _ north • ang north = _
    rw [r.shape_round, pole_ang]
    simp [Drive.round, pole, stereoPole, focus, ← X.cons_smul]
  · change p 0 = -1
    rw [dotProduct, Fin.sum_univ_succ] at u
    simp [e] at u
    nlinarith

theorem poised (r : Ready x κ) : ∀ᶠ y in 𝓝 x, Poised y.g := by
  apply eventually_of_follows
  intro y cy
  have v := r.vista cy
  have cl : Cv (northLift y.g) (northLift x.g) :=
    (HorCmp.lift (k := 29) (canvas_hor r.loft cy r.toSteady .inner)
      ((hor r.toStill .inner).of_le (by decide))
      (t := 0) (t₀ := 0) (by simp) cv_const (pole_ne true)).val
  have s (b : Bool) : Ev (|shear (ribbon y.g b)| < 0.01) :=
    ((v.rib b).post (firm r.toStill b).reg1.continuousAt).abs.eventually
      (gt_mem_nhds (by rw [(plain r b).shear_null]; norm_num))
  have t (b : Bool) : Ev (ratio (ribbon y.g b) < 2) :=
    ((v.rib b).post (firm r.toStill b).reg2.continuousAt).eventually
      (gt_mem_nhds (by rw [(plain r b).ratio_one]; norm_num))
  have a := cl.fst_nhds
  rw [(north_pm r).1] at a
  have b := tendsto_pi_nhds.mp cl.snd_nhds 0
  rw [(north_pm r).2] at b
  evt [v.still, eventually_all.mpr s, eventually_all.mpr t,
    a.eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 0.01)),
    b.eventually (gt_mem_nhds (by norm_num : (-1:ℝ) < -0.9))]
    with still sh rt f n
  exact ⟨still, sh, rt,
    by simpa only [Metric.mem_ball, dist_eq_norm] using f, n⟩

/-! ## Lyapunov test -/

section
omit [Cut]

variable {φ : X 3 → ℝ} {W : ℋ (X 3 → X 3)} {w : X 3 → X 3}
    (reg : COn ⊤ φ (shell 3))
    (hp : ∀ b, fderiv ℝ φ (pole b) = 0)
    (cv : Red.Frost 1 W w)
    (poles : ∀ b, Ev (W (pole b) = 0))
    (ly : ∀ x ∈ shell 3, (1 - x 0 ^ 2) / 2 ≤ fderiv ℝ φ x (w x))
    {X : ℋ (StableAttractors.X 3)} (ax : Ev (Away X))
include reg hp cv poles ax

/-- Error is quadratic at both poles. -/
theorem sq_error (mx : Ev (X ∈ shell 3)) (b : Bool) :
    Cv ((len (X-pole b) ^ 2)⁻¹ * fderiv ℝ φ X (W X - w X)) 0 := by
  obtain ⟨x, m, cx⟩ := exists_cv_mem (isCompact_shell _) mx
  have jet := cv _ (ne_zero_of_mem_shell m) _ cx
  by_cases n : x ≠ pole b
  · have l := cx.post (((reg _ m).fderiv_right (m := 1) (by decide)).continuousAt)
    have p := len_pos.mpr (sub_ne_zero.mpr n)
    simpa using! (((cx.post (f := fun y => len (y - pole b)) (by fun_prop)).pow 2).inv₀
      (pow_ne_zero _ p.ne')).mul
        (Cv.clm_apply l (jet.val.sub (cx.post jet.reg.continuousAt)))
  obtain rfl := not_not.mp n
  obtain ⟨d, _, cd⟩ := exists_cv_mem (isCompact_shell 3)
    (x := ang (X-pole b)) (by evt [ax]; exact ang_mem (sub_ne_zero.mpr (ax b)))
  let t : ℋ ℝ := (len (X-pole b))⁻¹
  replace cd : Cv (t • (X-pole b)) d := cd
  have rf : CAt 1 (fderiv ℝ φ) (pole b) :=
    (reg _ (pole_mem b)).fderiv_right (by decide)
  have cf := CvJet.secant (fun _ => CvJet.fixed rf) cv_const cx cd
  simp only [hp, sub_zero] at cf
  have rw := (cv _ (pole_ne b) _ cv_const).reg
  have a := CvJet.secant (cv _ (pole_ne b)) cv_const cx cd
  have c := CvJet.secant (fun _ => CvJet.fixed rw) cv_const cx cd
  have z := tendsto_nhds_unique ((cv _ (pole_ne b) _ cv_const).val.congr_ev (poles b)) cv_const
  rw [z] at c
  have cw : Cv (t • (W X - w X)) 0 := by
    have q := a.sub c
    rw [sub_self] at q
    refine q.congr' ?_
    evt [poles b] with e
    rw [e, sub_zero, sub_zero, smul_sub]
  have L := Cv.clm_apply cf cw
  rw [map_zero] at L
  refine L.congr' ?_
  evt []
  simp [t, sq]
  ring

include ly
theorem strict_rise (mx : Ev (X ∈ shell 3)) :
    Ev (0 < fderiv ℝ φ X (W X)) := by
  -- Adding the two inverse-square weights gives 1/(1-x₀²).
  have e := sq_error reg hp cv poles ax mx
  have k := (e true).add (e false)
  rw [zero_add] at k
  evt [ax, mx, k.eventually (lt_mem_nhds (by norm_num : (-1/2 : ℝ) < 0))] with a m low
  have p (b : Bool) := len_pos.mpr (sub_ne_zero.mpr (a b))
  have pn := p true
  have ps := p false
  field_simp at low
  simp only [map_sub, pole, len_sub_stereoPole _ m, poleSign_true, poleSign_false] at low
  linarith only [low, ly _ m]

end

/-- Rescaled angular velocity limits (use a degree-zero representative). -/
theorem Chord.winds {h : Met} {μ : ℋ ℝ} (p : Chord g g B μ h) (s : Side) :
    ∃ W : ℋ (X 3 → X 3), Red.Frost 1 W (fun x => (out g h s x).tail) ∧
      Ev (∀ x ∈ shell 3, W x = μ⁻¹ • wind s B x) := by
  refine ⟨_, fun _ n _ c =>
    (((p.display_secant s).1 _ n _ c).lower (by decide)).clm (X.tailL 3), ?_⟩
  evt []
  intro x mx
  have nx := ne_zero_of_mem_shell mx
  have e : (display s g x).tail = 0 := by
    rw [display, face, p.round, turnRound p.base _ nx]; simp
  rw [wind_eq _ nx, len_of_mem_shell mx]
  simp [e]
theorem Chord.ns {h : Met} {μ : ℋ ℝ} {v : ℋ Rates} {south : ℋ ℝ}
    (p : Chord g g B μ h)
    (pos : Ev (0 < μ)) (ly : Lyapunov (out g h))
    (t : Ev (Tuned B μ v south)) :
    Ev (NorthSouth (toPair B .inner) 1 (roof B .inner)
      (Tuned.orb B true) (Tuned.orb B false)) := by
  obtain ⟨φ, ord, reg, hp, low⟩ := ly
  obtain ⟨W, cv, eq⟩ := p.winds .inner
  have poles b : Ev (W (pole b) = 0) := by
    evt [eq, t]
    rw [eq _ (pole_mem b), t.wind_zero, smul_zero]
  have r : Ev (Rise B φ) := by
    refine Ev.forall_imp.mpr fun x m => Ev.imp_iff.mpr fun n => ?_
    evt [eq, pos, strict_rise reg hp cv poles low n m, m] with e a b c
    rw [e _ c, map_smul, smul_eq_mul] at b
    exact pos_of_mul_pos_right b (inv_pos.mpr a).le
  evt [r, t]
  exact t.ns reg r ord

end Section

/-! ## Assembling Studio -/

variable [Cut]

variable {A B : ℋ Met} {g h : Met} {t μ : ℋ ℝ}

theorem roof_shape (w : Still g) (s : Side) (x : X 4) :
    roof g s x = shape g s x.tail := by
  simpa only [X.cons_tail] using shape_time w s (x 0) x.tail

theorem chord_raised (p : Chord g A B t h) (pos : Ev (0 < t))
    (round : Ev (roof A .outer = Passage.sphereH))
    (r : Raises g h) (c : Cv (μ / t) 0) :
    Ev (Raised (toPair B) μ) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨y, m, cy⟩ := exists_cv_mem (isCompact_shell _) (x := x.tail) hx
  have d := (p.height_secant .outer _ (ne_zero_of_mem_shell m) _ cy).val
  evt [p.b.still, round, pos, c.eventually_lt d (r y m)]
    with w e tp z
  change μ / t < t⁻¹ * (shape B .outer x.tail - roof A .outer (X.cons 0 x.tail)) at z
  rw [e, ← div_eq_inv_mul, div_lt_div_iff_of_pos_right tp, ← roof_shape w] at z
  exact (lt_sub_iff_add_lt').mp z

section
omit [Cut]

theorem revertSym {k : ℕ∞} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℋ (X 4 → E)} {g₀ : X 4 → E} {x : ℋ (X 4)} {y : X 4}
    (c : CvJet k g x g₀ y) (ne : Ev (μ ≠ 0)) (eq : Ev (μ⁻¹ • f = g)) :
    ordinary.Sym k f x 1 μ := by
  have a := (Gauge.Sym.const (a := μ) .refl).smul c.sym
  simp only [mul_one] at a
  apply a.congr
  evt [ne, eq]
  rw [← eq]
  exact EventuallyEq.of_eq (smul_inv_smul₀ ne f).symm

theorem pair_sec (B g : Met) (s : Side) (c : ℝ) :
    c • (toPair B s - toPair g s) = toPair (c • (B-g)) s := by
  funext x
  simp [toPair, pullMetric, Mat.sub_pull]
  module

end

theorem swing_error (p : Chord g g B μ h) {x : ℋ (X 4)}
    (hx : Ev (x 0 = 0 ∧ rad x ∈ Set.Icc 0.2 0.3)) :
    ordinary.Sym 2 (toPair B .outer - toPair g .outer) x 1 μ ∧
    ordinary.Sym 3 (roof B .outer - Passage.sphereH) x 1 μ := by
  obtain ⟨c, r⟩ := Ev.and_iff.mp hx
  obtain ⟨z, _, cz⟩ := exists_cv_mem (isCompact_len_le 3 0.3) (x := x.tail)
    (by evt [r]; exact r.2)
  have nz : z ≠ 0 := len_pos.mp
    ((by norm_num : (0:ℝ) < 0.2).trans_le
      (Cv.mem_closed (cz.post (f := len) (by fun_prop)) isClosed_Icc r).1)
  have cx : Cv x (X.cons 0 z) :=
    (cz.post (f := X.cons 0) (by fun_prop)).congr_ev
      (by evt [c]; rw [← c, X.cons_tail])
  refine ⟨revertSym ((pairFrost p.geo cx _).lower (by decide)) p.ne
    (by evt []; exact pair_sec B g .outer _), ?_⟩
  have nz' : (X.cons 0 z).tail ≠ 0 := nz
  have i := (CvJet.id (k := 10) cx).clm (X.tailL 3)
  have c := (p.height_secant .outer _ nz' _ i.val).comp i
  apply revertSym (c.lower (by decide)) p.ne
  evt [p.b.still] with w
  funext y
  simp [roof_shape w, p.round, Drive.round, Passage.sphereH]

theorem swing_limit (p : Chord g g B μ h) {θ : X 3} (m : θ ∈ shell 3)
    (s : Side) :
    Cv (μ⁻¹ • deriv (fun t => track B s 0 t θ) 0) (out g h s θ).tail := by
  have n := ne_zero_of_mem_shell m
  obtain ⟨W, cv, eq⟩ := p.winds s
  refine (cv _ n _ cv_const).val.congr_ev ?_
  evt [p.b.still, eq] with w e
  rw [(track_diff w _ _ n 0).deriv, track_self w _ n, ang_of_mem m, e _ m]

theorem chord_swing (p : Chord g g B μ h) {θ : X 3} {n : ℕ}
    {v : ℋ Rates} {south : ℋ ℝ}
    (pos : Ev (0 < μ))
    (ly : Lyapunov (out g h))
    (sw : Passage.Swing (toPair g) north θ (out g h .outer θ).tail n)
    (t : Ev (Tuned B μ v south)) :
    Ev (TwinPeaks (toPair B) μ v south True n) := by
  have pkg : Passage.SwingInput (toPair g) north θ (out g h .outer θ).tail
      (toPair B) (roof B) (Tuned.orb B true).p μ := by
    refine ⟨pos, p.cv, ?_, ?_, ?_, ?_, ?_, swing_error p, swing_limit p sw.target_shell .outer⟩
    · evt [p.b.still] with w; exact w.toSteady.bi
    · evt [p.b.still] with w; exact fun _ _ => ⟨w.periodic _ _, w.periodic_h _ _⟩
    · evt [t]; exact (t.isOrbit true).sol
    · evt [t]; intro u
      rw [t.dir, lift_time t.toStill]
    · exact fun s => MetCmp.of_le (cmpFrost p.b.geo s) (by decide)
  evt [t, p.ns pos ly t, sw.escape pkg] with w ns e
  exact ⟨_, _, w.settings, fun _ => ⟨ns, e⟩⟩

public theorem Ready.studio {q : ℕ} {x : Canvas q} {κ : ℝ} (r : Ready x κ) :
    Studio x κ reading (out x.g) where
  base := r.base
  output := output r.base
  smooth _ h s _ := out_reg r.base h s
  sphere := r.rims .outer
  ref := reading_sphere r
  cont := cont_read r
  crest := r.crest
  peaks := by
    filter_upwards [poised r] with y w
    intro _ _ _ ht _
    exact ⟨_, _, (w.tuned ht).settings, False.elim⟩
  secant d := (r.chord d).read r
  rise d := chord_raised (r.chord d) d.pos
  seam d ly sw t := chord_swing (r.chord d) d.pos ly sw
    (by evt [d.right.ev (poised r), t] with w ht; exact w.tuned ht)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

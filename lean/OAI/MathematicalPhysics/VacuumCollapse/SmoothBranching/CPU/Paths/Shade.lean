module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.Rig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PathsJourneyAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Wire shades and train costs

Lens apertures on a wire, for the actual junction mismatch.

* Train bonus estimate, one step.
* Outside a train width, the lens samples input still outside the
  width, up to subpower, on the unoperated tail. We tighten the
  transverse aperture if necessary in the presence of defocus.
* Aperture plateau from a narrow-aperture visit.
* Comparison of lens phase jets with those for a common ticket.
* Applying to a message train: accumulating rewards near output labels
  in appropriate tails.
* Exact normalization on the powered schedule.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FilterAll Ultra.Grow Ultra.LocalTools Ultra.UPar

section
open Ultra Param Pass Code
open scoped ContDiff

local notation "ly" => Budget.level YY

abbrev uSize [UIdx] (h : ℝ) := h ^ apertureU

def ySize [UIdx] (h : ℝ) (f : Focus) : ℝ :=
  if f.defocus ≤ h ^ (2 * δ) then h ^ apertureY else h ^ δ

abbrev shade [UIdx] (h : ℝ) (f : Focus) : Clip :=
  aperture (uSize h) (ySize h f)

variable [Scale] [Fact Scale.Ok] {h : Hy ℝ} {f : Hy Focus}

theorem pow_h {x : Hy ℝ} {j : Hy ℕ} (a : Hy ℝ) (s : Std YY j)
    (b : x ≲[sub] hh ^ a) : x ^ j ≲[sub] hh ^ (a*j) := by
  refine (b.pow_of_closed (sub_powers s)).trans (.of_ev_eq ?_)
  exact scaleOk.pos.mono fun p => (Real.rpow_mul_natCast p.le _ _).symm

theorem h_pow {x : Hy ℝ} {j : Hy ℕ} (a : Hy ℝ) (s : Std YY j)
    (b : hh ^ a ≲[sub] x) : hh ^ (a*j) ≲[sub] x ^ j := by
  refine .trans (.of_ev_eq ?_) (b.pow_of_closed (sub_powers s))
  exact scaleOk.pos.mono fun p => Real.rpow_mul_natCast p.le _ _

structure Sized (U : Hy ℝ) : Prop extends Width U where
  small : U ≲[sub] hh ^ apertureY

theorem Sized.tiny {U : Hy ℝ} (s : Sized U) : U ≺[sub] 1 :=
  by ugrow [s.small, scaleOk.strict_rpow (a := apertureY) (by upar) (by upar)]

theorem Sized.fits {U r : Hy ℝ} (s : Sized U) (hr : Radius r) : Ev (2*U ≤ r) := by
  ugrow [s.tiny, hr.pos, hr.same_sub]

omit [Scale] [Fact Scale.Ok] in
theorem y_cases (h : Hy ℝ) (f : Hy Focus) :
    Ev (ySize h f = h ^ apertureY ∧ f.defocus ≤ h ^ (2 * δ)) ∨
    Ev (ySize h f = h ^ δ ∧ h ^ (2 * δ) < f.defocus) := by
  rw [← ev_or]
  exact .of_forall fun {_} => by
    unfold ySize; split
    · exact .inl ⟨rfl,‹_›⟩
    · exact .inr ⟨rfl,not_le.mp ‹_›⟩

namespace Wave

variable (w : Wave h)
include w

theorem width {U a : Hy ℝ} (s : Std YY a) (m : Ev (apertureY ≤ a ∧ a ≤ b0))
    (e : Ev (U = h ^ a)) : Sized U :=
  ⟨⟨filter_all _ => ¡e ▸ Real.rpow_pos_of_pos ¡w.pos _,
    by ugrow [e,w.rpow s scaleOk,scaleOk.rpow_le m.right]⟩,
    by ugrow [e,w.rpow s scaleOk,scaleOk.rpow_le m.left]⟩

theorem u : Sized (uSize h) :=
  w.width (by upar) (by upar) (.of_forall rfl)

theorem y (f : Hy Focus) : Sized (ySize h f) := by
  rcases y_cases h f with e|e <;> exact w.width (by upar) (by upar) e.left

theorem stop {r : Hy ℝ} (rad : Radius r) (f : Hy Focus) :
    Stop r (uSize h) (ySize h f) (shade h f) :=
  .of_aperture rad w.u.toWidth (w.y f).toWidth ((w.u.fits rad).and ((w.y f).fits rad))

theorem supp {z : Hy (V 3)} (hz : Ev (z ∈ tsupport (shade h f))) :
    Ev (|z 0| ≤ 2*uSize h ∧ ‖sp z‖ ≤ 2*ySize h f) :=
  filter_all _ => aperture_supp ¡w.u.pos ¡(w.y f).pos ¡hz

theorem lens (zero : f.defocus ≺[powb] 1) :
    Ev (ySize h f = h ^ apertureY ∧ shade h f = lensMask h) := by
  have d : Ev (f.defocus ≤ h ^ (2 * δ)) := by
    have s : Std YY (2 * δ) := by upar
    ugrow [zero,scaleOk.powb_rpow s,w.rpow s scaleOk,sub_le_powb,w.pos]
  exact d.mono fun d => ⟨ite_eq_left d,by unfold shade ySize; rw [ite_eq_left d]; rfl⟩

theorem plateau {z : Hy (V 3)} (u : z 0 ≲[sub] hh ^ (0.65 * σ0))
    (y : ‖sp z‖ ^ D ≲[sub] hh ^ (0.32 : ℝ))
    (d : f.defocus * ‖sp z‖ ^ 2 ≲[sub] hh ^ (0.32 : ℝ)) :
    Ev (shade h f z = 1) := by
  have p : z 0 ≺[sub] uSize h := by
    have sm : hh ^ (0.65 * σ0) ≺[sub] hh ^ apertureU :=
      (scaleOk.rpow_lt_rpow (by upar) (by upar)).mpr (by upar)
    unfold uSize
    ugrow [u,sm,w.rpow (a := apertureU) (by upar) scaleOk]
  have q : ‖sp z‖ ≺[sub] ySize h f := by
    rcases y_cases h f with e|e
    · intro g
      have h1 : hh ^ apertureY ≲[sub] ‖sp z‖ := by
        ugrow [g,e.left,w.rpow (a := apertureY) (by upar) scaleOk]
      have sm : hh ^ (0.32 : ℝ) ≺[sub] hh ^ (apertureY*D) :=
        (scaleOk.rpow_lt_rpow (by upar) (by upar)).mpr (by upar)
      exact sm ((h_pow _ (by upar) h1).trans y)
    · have sm : hh ^ (0.32 : ℝ) ≺[sub] hh ^ (4*δ) :=
        (scaleOk.rpow_lt_rpow (by upar) (by upar)).mpr (by upar)
      ugrow [d,sm,e.left,e.right,w.rpow (a := 4*δ) (by upar) scaleOk,w.pos]
  have u : Ev (|z 0| ≤ uSize h) := by ugrow [p,w.u.pos]
  have y : Ev (‖sp z‖ ≤ ySize h f) := by ugrow [q,(w.y f).pos]
  exact filter_all _ => aperture_one ¡w.u.pos ¡(w.y f).pos ¡u ¡y

end Wave

variable {z : Hy (V 3)} {r : Hy ℝ} {Ψ : Hy Clip}

def InShade [UIdx] (h : ℝ) (f : Focus) (z : V 3) : Prop :=
  |z 0| ≤ 2*uSize h ∧ ‖sp z‖ ≤ 2*ySize h f

namespace InShade
variable (hz : Ev (InShade h f z)) (w : Wave h)
include hz w

theorem small : ‖z‖ ≲[sub] hh ^ apertureY := by
  have e : Ev (‖z‖ = max |z 0| ‖sp z‖) := .of_forall (split_norm _)
  unfold InShade at hz
  exact .trans (.of_ev_eq e)
    (.max (by ugrow [hz.left,w.u.small]) (by ugrow [hz.right,(w.y f).small]))

theorem tiny : ‖z‖ ≺[sub] 1 := by
  ugrow [small hz w,scaleOk.strict_rpow (a := apertureY) (by upar) (by upar)]

theorem phase (hr : Radius r) (mk : MarkRadius f Ψ r) :
    Ev (ContDiffAt ℝ 1 Ψ z) ∧
    JetAt sub 1 (hh ^ (100*(A : ℝ))) (Ψ - f.poly) z := by
  obtain ⟨t,p,b⟩ := mk
  have l : ‖z‖ ≺[ly] 1 := by ugrow [tiny hz w,level_le_sub]
  have fit : Ev (‖z‖ < t) := filter_all _ => lt_of_le_of_lt ¡(hr.fits l) ¡b
  have x1 := ((p.jets z fit).of_le (show Ev (1 ≤ J) from by upar)).cd
  have x2 := ((p.shape.poly scaleOk l.bound).of_le (show Ev (1 ≤ J) from by upar)).cd
  simp only [Nat.cast_one] at x1 x2
  have e0 := (p.mismatch fit).mono level_le_sub |>.trans (pow_h _ (by upar) (small hz w))
  have e1 := (p.mismatch_deriv fit).mono level_le_sub |>.trans (pow_h _ (by upar) (small hz w))
  let q : Hy ℝ := hh ^ (100*(A : ℝ))
  have b0 : Ψ z - f.poly z ≲[sub] q := e0.trans (scaleOk.rpow_le (by upar))
  have b1 : ‖fderiv ℝ Ψ z - fderiv ℝ f.poly z‖ ≲[sub] q :=
    e1.trans (scaleOk.rpow_le (by upar))
  refine ⟨x1, .of_bound (b0.abs.max b1) ?_⟩
  filter_upwards [x1,x2] with _ x y
  rw [jnorm_succ',jnorm_zero, fderiv_sub (x.differentiableAt (by simp))
    (y.differentiableAt (by simp)),Nat.cast_one]
  exact ⟨x.sub y,le_rfl⟩

omit [Fact Scale.Ok] hz w in
private theorem base_pow (y : Hy (V 2)) :
    focusBase D y ≲[sub] ‖y‖ ^ D := by
  have b (i : Fin 2) : y i ≲[sub] ‖y‖ :=
    .of_abs_le (.of_forall (by intro; rw [abs_norm]; exact norm_le_pi_norm y i))
  have p := sub_powers (show Std YY D from by upar)
  exact (((b 0).pow_of_closed p).add ((b 1).pow_of_closed p)).add
    (.pow_of_closed (by ugrow [b 0,b 1]) p) |>.add (.pow_of_closed (by ugrow [b 0,b 1]) p)

/-- On the tail, at an appreciable label, mismatch is smaller. -/
theorem drift (hr : Radius r) (mk : MarkRadius f Ψ r)
    (quiet : Ev (f.shift = 0 ∧ f.dil = 0))
    (big : hh ^ σE ≲[sub] z 0) :
    Ψ z ≺[sub] z 0 := by
  let y : Hy (V 2) := sp z
  have a := mk.shape
  have rem := (phase hz w hr mk).2.val
  simp only [Pi.sub_apply,Real.norm_eq_abs] at rem
  unfold InShade at hz
  let q : Hy ℝ := hh ^ (2*δ)
  have rem' : Ψ z - f.poly z ≲[sub] q :=
    (show Ψ z - f.poly z ≲[sub] hh ^ (100*(A:ℝ)) from by ugrow [rem]).trans
      (scaleOk.rpow_le (by upar))
  have y1 : ‖y‖ ≲[sub] hh ^ apertureY := by ugrow [hz.right,(w.y f).small]
  have y0 : ‖y‖ ≺[sub] 1 := by ugrow [hz.right,(w.y f).tiny]
  have b (i : Fin 2) : y i ≲[sub] ‖y‖ :=
    .of_abs_le (.of_forall (by intro; rw [abs_norm]; exact norm_le_pi_norm y i))
  have rd : rad2 y ≲[sub] ‖y‖ ^ 2 := by unfold rad2; ugrow [b 0,b 1]
  have base : focusBase D y ≲[sub] q :=
    (base_pow y).trans ((pow_h _ (by upar) y1).trans (scaleOk.rpow_le (by upar)))
  have d : f.defocus * rad2 y ≲[sub] q := by
    unfold q
    have h2 := w.rpow (a := 2*δ) (by upar) scaleOk
    rcases y_cases h f with e|e
    · ugrow [a.defocus_nonneg,e.right,h2,rd,y0]
    · ugrow [hz.right,e.left,h2,w.pos,rd,(a.defocus.bound.mono level_le_sub)]
  have l : f.lin ≲[sub] q := (a.lin.mono level_le_sub).trans (scaleOk.rpow_le (by upar))
  have j : f.quad ≲[sub] q := (a.quad.mono level_le_sub).trans (scaleOk.rpow_le (by upar))
  have zp : (z 0) ^ (2*f.m) ≲[sub] z 0 := by
    have zo : Ev (|z 0| ≤ 1) := by ugrow [hz.left,w.u.tiny]
    refine .of_abs_le ?_
    filter_upwards [zo,a.two_le] with _ h hm
    rw [abs_pow]
    exact pow_le_of_le_one (abs_nonneg _) h (by omega)
  have qz : q ≺[sub] z 0 := by
    have : q ≺[sub] hh ^ σE := (scaleOk.rpow_lt_rpow (by upar) (by upar)).mpr (by upar)
    ugrow [this,big]
  have e : Ev (f.poly z = focusBase D y + (((z 0)^(2*f.m)*rad2 y +
      f.defocus*rad2 y + f.quad*rad2 y) + f.lin*y 0)) := by
    filter_upwards [a.degree,quiet] with _ de eq
    unfold Focus.poly
    dsimp only
    rw [de,eq.1,eq.2,zero_mul,add_zero,add_zero,add_mul,add_mul]
    rfl
  have p : f.poly z ≺[sub] z 0 := by
    ugrow [e,base,d,l,j,b 0,y0,rd,zp,qz]
  ugrow [p,qz,rem']

end InShade

/-! ## Pricing a shade-attenuated step -/

structure Tall (p : Hy ℝ) : Prop where
  std : Std YY p
  pos : Ev (0 ≤ p)
  cap : Ev (p ≤ σE)

abbrev bonus [UIdx] (m : ℕ) (p : ℝ) := 1 - 2*ι - 2*(m:ℝ)*p

abbrev panel [UIdx] (c c' : Crossing) (h : ℝ) (f : Focus)
    (ext : V 3 → V 3) : Screen :=
  Booth.screen c c' ext (shade h f)

/-- A wire junction. -/
structure Stripe (c c' : Hy Crossing) (h k g : Hy ℝ) (f : Hy Focus)
    (ext : Hy (V 3 → V 3)) : Prop where
  wave : Wave h
  high : Ev (0.995 ≤ k)
  δ : Ev (c'.δ = 0)
  tariff : Tariff k g c'
  port : Port c'.src c'.η ext
  patch : ∃ r : Hy ℝ, JointPatch c.dst c'.src c.η r ∧ MarkRadius f (c'.src.diff c.dst) r

namespace Stripe

variable {c c' : Hy Crossing} {k g : Hy ℝ} {ext : Hy (V 3 → V 3)}
  (s : Stripe c c' h k g f ext)
  {p v : Hy ℝ}

local notation "P" => panel c c' h f ext
local notation "Y" => ySize h f

include s

theorem booth :
    ∃ r : Hy ℝ, Booth c c' ext k g r (uSize h) Y (shade h f) ∧
      MarkRadius f (c'.src.diff c.dst) r :=
  let ⟨_,q,m⟩ := s.patch
  ⟨_,⟨q,s.wave.stop q.toRadius f,s.port,s.tariff⟩,m⟩

theorem clip : ClipOK (P).clip := let ⟨_,b,_⟩ := s.booth; b.clip

theorem sf : Surface c'.K Y (P).χ (P).Ψ := let ⟨_,b,_⟩ := s.booth; b.sf

theorem link {A B : Hy ℝ} (cost : A*hh^(-g) ≲[sub] B) : LinkOK c c' P A B :=
  let ⟨_,b,m⟩ := s.booth
  b.link (b.voltage m) cost

theorem voltage (v : Hy ℝ) : Paid c' P k Y v (hh^(-g)) :=
  let ⟨_,b,m⟩ := s.booth; b.voltage m v

theorem tight (cl : CloseLabel k (v+c'.δ) (z 0)) : Mic 0.88 v (z 0) := by
  have h : z 0 - v ≲[sub] hh ^ (0.88:ℝ) := by
    have d : Ev (z 0 - v = z 0 - (v+c'.δ)) := s.δ.mono fun e => by rw [e,add_zero]
    exact .trans (.of_ev_eq d) (Budget.Bound.trans cl (scaleOk.rpow_le (by upar [s.high])))
  unfold Mic
  simp only [Real.norm_eq_abs]
  refine ⟨?_,h.abs⟩
  ugrow [h, scaleOk.strict_rpow (.const 0.88) (by upar),level_le_sub]

private theorem tall_label (sp : Std YY p) (p1 : Ev (p ≤ 0.5)) (big : hh ^ p ≲[sub] |v|)
    (cl : CloseLabel k (v+c'.δ) (z 0)) :
    hh ^ p ≲[sub] z 0 := by
  have sm : hh ^ (0.88:ℝ) ≺[sub] hh ^ p :=
    (scaleOk.rpow_lt_rpow (.const _) sp).mpr (by upar [p1])
  have h := (s.tight cl).2
  simp only [Real.norm_eq_abs] at h
  ugrow [sm,h,big]

theorem back (hp : Tall p) (big : hh ^ p ≲[sub] |v|)
    (quiet : Ev (f.shift = 0 ∧ f.dil = 0))
    (hz : Ev (z ∈ tsupport (P).χ)) (cl : CloseLabel k (v+c'.δ) (z 0)) :
    hh ^ p ≲[sub] |z 0 + (P).Ψ z| := by
  obtain ⟨_,q,m⟩ := s.patch
  have l := s.tall_label hp.std (by upar [hp.cap]) big cl
  have d : (P).Ψ z ≺[sub] z 0 :=
    InShade.drift (s.wave.supp hz) s.wave q.toRadius m quiet ((scaleOk.rpow_le hp.cap).trans l)
  ugrow [d,l]

theorem late (sp : Std YY p) (hp : Ev (0 ≤ p)) (big : hh ^ p ≲[sub] |v|) :
    Paid c' P k Y v (hh ^ (-g + bonus f.m p)) := by
  obtain ⟨_,b,m⟩ := s.booth
  have two : Ev (2 ≤ (f.m:ℝ)) := m.shape.two_le.mono fun e => by exact_mod_cast e
  have xp : Ev (2*p ≤ 2*(f.m:ℝ)*p) := filter_all _ =>
    mul_le_mul_of_nonneg_right (by linarith only [¡two]) ¡hp
  by_cases p1 : Ev (p ≤ 0.5)
  swap
  · have neg : Ev (0.5 < p) := (ev_not.mpr p1).mono fun q => not_le.mp q
    exact (s.voltage _).mono (scaleOk.rpow_le (by unfold bonus; upar [xp,neg]))
  refine b.bonus m (by upar [xp,hp]) ?_
  intro z hz cl
  have l := s.tall_label sp p1 big cl
  have x : hh^p ≲[sub] |z 0| := by ugrow [l]
  constructor
  · have y := h_pow p (m.shape.stdM.map (2 * ·)) x
    refine .trans (.of_ev_eq ?_) (y.trans (.of_le (.of_forall (by intro; positivity)) ?_))
    · exact .of_forall (by intro; push_cast; rw [mul_comm p])
    · exact m.shape.defocus_nonneg.mono fun d => le_add_of_nonneg_left (by positivity)
        |>.trans (le_add_of_nonneg_right d)
  · exact (scaleOk.rpow_le (b := p) (by upar [xp,hp])).trans
      (by ugrow [x,(s.wave.supp hz).left])

theorem train {b : Hy ℝ} (t : TrainBonus f.m v b) :
    Paid c' P k Y v (hh ^ (-g + b)) := by
  unfold TrainBonus at t
  dsimp only at t
  rcases t with e | ⟨_,sp,hp,big,e⟩
  · exact (s.voltage _).mono (.of_ev_eq (e.mono fun e => by rw [e,add_zero]))
  · exact (s.late sp hp big).mono (.of_ev_eq (e.mono fun e => by rw [e]))

theorem test (zero : f.defocus ≺[powb] 1) (spool : SpoolOK c'.image.B)
    {m : Hy Msg} (cm : Ev (ContDiff ℝ 1 (Function.uncurry m)))
    {d b : Hy ℝ} (sd : Std YY d)
    (hm : LensTest h (P).Ψ m v d) (t : TrainBonus f.m v b) :
    Readable ((P).sendOn c' m) v (hh ^ (d-g+b)) := by
  have ap {z : Hy (V 3)} (hz : Ev (z ∈ tsupport (P).χ)) : Ev (InAperture h z) :=
    filter_all _ => by
      have a := ¡(s.wave.supp hz)
      rw [(¡(s.wave.lens zero)).1] at a
      exact a
  obtain ⟨_,sa,feed⟩ := hm
  have l : Light k (P).χ (P).Ψ (v+c'.δ) m (hh ^ d) :=
    ⟨cm,(scaleOk.powb_rpow sd).2,
      fun hz cl => Jet.zero_iff.mp ((feed _ (ap hz)).2 (s.tight cl)),
      fun hz => ⟨_,(scaleOk.powb_rpow sa).1,Jet.zero_iff.mp (feed _ (ap hz)).1⟩⟩
  obtain ⟨_,x,mk,cost⟩ := s.train t
  have e : Readable (refract c'.K c'.δ c'.image.B (P).χ (P).Ψ m) v (hh ^ d * x) :=
    mk.estimate s.tariff.toPitch s.sf l spool
  exact (e.smul c'.D).mono (by ugrow [cost,scaleOk.pos])

end Stripe

/-! ## Comparison to common ticket -/

section

omit [Scale] [Fact Scale.Ok] in
private theorem ratio {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    |t ^ b - 1| ≤ |t - 1| := by
  rcases le_total 1 t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_rpow h hb)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    simpa using Real.rpow_le_rpow_of_exponent_le h hb'
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_one ht.le h hb)),
      abs_of_nonpos (sub_nonpos.mpr h),neg_le_neg_iff]
    simpa using Real.rpow_le_rpow_of_exponent_ge ht h hb'

private theorem wave_ratio {x y b : Hy ℝ} (wx : Wave x) (wy : Wave y)
    (sb : Std YY b) (hb : Ev (0 ≤ b ∧ b ≤ 1)) (gap : x-y ≺[powb] 1) :
    x ^ b - y ^ b ≺[powb] 1 := by
  have r : Ev (|(x ^ b - y ^ b)/ y ^ b| ≤ |(x-y)/y|) := by
    filter_upwards [wx.pos,wy.pos,hb] with _ px py hb
    rw [sub_div,sub_div,div_self py.ne',div_self (Real.rpow_pos_of_pos py _).ne',
      ← Real.div_rpow px.le py.le]
    exact ratio (div_pos px py) hb.1 hb.2
  ugrow [gap,r,wy.pos,wy.same,wy.rpow sb scaleOk,scaleOk.powb_rpow sb,
    scaleOk.powb_rpow (.const 1),scaleOk.pos,level_le_powb,sub_le_powb]

private theorem dial {x y b c d k k' m n : Hy ℝ}
    (wx : Wave x) (wy : Wave y)
    (sb : Std YY b) (hb : Ev (0 ≤ b ∧ b ≤ 1)) (gap : x-y ≺[powb] 1)
    (tilt : m ≲[ly] 1) (err : n ≺[powb] 1)
    (mm : Ev (|c| ≤ m)) (nn : Ev (|c-d| ≤ n))
    (ec : Ev (k = x ^ b * c)) (ed : Ev (k' = y ^ b * d)) :
    k-k' ≺[powb] 1 := by
  have e : Ev (k-k' = (x ^ b - y ^ b)*c + y ^ b*(c-d)) := by
    filter_upwards [ec,ed] with _ ec ed
    rw [ec,ed]; ring
  ugrow [e,wave_ratio wx wy sb hb gap,mm,tilt,level_le_powb,nn,err,
    wy.rpow sb scaleOk,sub_le_powb,scaleOk.powb_rpow sb]

private theorem polynomial {d : Hy ℝ} (sd : Std YY d)
    {g : Hy Focus} (hz : ‖z‖ ≲[sub] 1) (D : Ev (f.D = g.D)) (m : Ev (f.m = g.m))
    (q : f.defocus - g.defocus ≺[powb] 1) (l : f.lin - g.lin ≺[powb] 1)
    (t : f.quad - g.quad ≺[powb] 1) (s : f.shift - g.shift ≺[powb] 1)
    (b : f.dil - g.dil ≺[powb] 1) :
    JetAt sub 1 (hh ^ d) (f.poly - g.poly) z := by
  have i (j : Fin 3) : JetAt sub 1 1 (fun z => z j) z :=
    (JetAt.id hz).map (ContinuousLinearMap.proj j)
  have sq (j : Fin 3) : JetAt sub 1 1 (fun z => z j ^ 2) z := by
    simp only [pow_two]
    exact ((i j).mul (i j) (.const 1)).mono (.of_ev_eq (.of_forall (one_mul _)))
  have rad : JetAt sub 1 1 (fun z => rad2 (sp z)) z := (sq 1).add (sq 2)
  have o : JetAt sub 1 1 (fun _ => (1 : ℝ)) z := .const (.const _)
  have scale {x : Hy ℝ} {a : Hy Clip} (j : JetAt sub 1 1 a z) (h : x ≺[powb] 1) :
      JetAt sub 1 (hh ^ d) (fun z => x * a z) z :=
    (j.const_smul (scaleOk.negl_iff.mp h d sd)).mono (.of_ev_eq (.of_forall (mul_one _)))
  refine ((((scale rad q).add (scale rad t)).add (scale (i 1) l)).add (scale o s)).add
    (scale (i 0) b) |>.congr ?_
  filter_upwards [D,m] with _ D m
  refine .of_forall fun z => ?_
  simp only [Pi.sub_apply, Focus.poly,D,m]
  ring!

variable [Built] [Cal.Device] [Cal.Program] {τ τ' : Hy Trial} {e : Hy Link}

omit [Fact Scale.Ok] in
theorem compare_defocus (a : Trial.Live τ) (cl : Trial.Close τ τ') (he : Ev (e ∈ layout.links)) :
    (τ.focus e).defocus - τ'.Q e.src.bank ≺[powb] 1 := by
  uswap cl.Q e.src.bank
  exact (a.lens he).mono fun e => by rw [e.defocus]

theorem compare_polynomial {d : Hy ℝ} (sd : Std YY d)
    (a : Trial.Live τ) (b : Trial.Live τ') (cl : Trial.Close τ τ')
    (he : Ev (e ∈ layout.links)) (hz : ‖z‖ ≲[sub] 1) :
    JetAt sub 1 (hh ^ d) ((τ.focus e).poly - (τ'.focus e).poly) z := by
  have l := a.lens he
  have r := b.lens he
  have wa : Wave (τ.wave e.src.bank) := ⟨a.wave_pos _,a.wave _⟩
  have wb : Wave (τ'.wave e.src.bank) := ⟨b.wave_pos _,b.wave _⟩
  refine polynomial sd hz (filter_all _ => (¡l).D.trans (¡r).D.symm)
    (filter_all _ => (¡l).m.trans (¡r).m.symm) ?_ ?_ ?_ (cl.shift he) (cl.dil he)
  · uswap compare_defocus a cl he
    exact r.mono fun e => by rw [e.defocus]
  · exact dial wa wb (by upar) (by upar) (cl.wave _) (a.tilt he) (cl.tilt he)
      (.of_forall (norm_fst_le (τ.tilt e))) (.of_forall (norm_fst_le (τ.tilt e-τ'.tilt e)))
      (l.mono Trial.Lens.lin) (r.mono Trial.Lens.lin)
  · exact dial wa wb (by upar) (by upar) (cl.wave _) (a.tilt he) (cl.tilt he)
      (.of_forall (norm_snd_le (τ.tilt e))) (.of_forall (norm_snd_le (τ.tilt e-τ'.tilt e)))
      (l.mono Trial.Lens.quad) (r.mono Trial.Lens.quad)

theorem compare_phase (a : Trial.Live τ) (b : Trial.Live τ') (cl : Trial.Close τ τ')
    (he : Ev (e ∈ layout.links)) (Q : Ev (τ'.Q e.src.bank = 0)) (w : Wave h)
    (hr : Radius r) (mk : MarkRadius (τ.focus e) Ψ r) :
    (τ.focus e).defocus ≺[powb] 1 ∧
    ∀ z : Hy (V 3), Ev (InAperture h z) →
      Ev (ContDiffAt ℝ 1 Ψ z) ∧ Jet 1 0 (100 * (A : ℝ)) (Ψ - (τ'.focus e).poly) z := by
  have defo : (τ.focus e).defocus ≺[powb] 1 := by
    uswap compare_defocus a cl he
    exact Q.mono fun q => by rw [q,sub_zero]
  refine ⟨defo,fun z hz => ?_⟩
  have hz' : Ev (InShade h (τ.focus e) z) := filter_all _ => by
    rw [InShade,(¡(w.lens defo)).1]
    exact ¡hz
  obtain ⟨c,p⟩ := InShade.phase hz' w hr mk
  refine ⟨c,Jet.zero_iff.mpr ?_⟩
  simpa only [Pi.sub_apply,sub_add_sub_cancel] using! p.add
    (compare_polynomial (by upar) a b cl he (InShade.tiny hz' w).bound)

end

end

/-! ## Through a train -/

open scoped Ultra.LocalTactic
open Ultra Param Pass Code
open scoped ContDiff

variable [Built]

section
variable [UIdx]

abbrev tip (p : Route) := layout.len p.wire - 1
abbrev output (p : Route) (i : ℕ) := layout.after volts (layout.node p.wire i)
abbrev tax (p : Route) (i : ℕ) := drop (layout.node p.wire i)
abbrev level (p : Route) (i : ℕ) := output p i - 4*a - 2

abbrev start (p : Route) := layout.tailStart p.wire + 10
abbrev count (p : Route) := layout.count p.wire.dst
abbrev setM (p : Route) := apM (layout.aperture p.wire.dst)
abbrev siteM (p : Route) (i : ℕ) := apM (layout.lens (layout.link p i))

def winnings (p : Route) (d : ℝ) (i : ℕ) : ℝ := (min (i - start p) (count p)) * d

def reward (t : Terminal) (c : ℝ) : ℝ :=
  (layout.count t) * bonus (apM (layout.aperture t)) c

theorem output_zero (p : Route) : output p 0 = aG := rfl

theorem tax_zero (p : Route) : tax p 0 = 0 := sub_self _

theorem output_next (p : Route) (i : ℕ) :
    output p i - tax p (i+1) = output p (i+1) := by
  unfold output tax drop Layout.gain
  rw [layout.after_node,layout.before_node]
  rw [show i + 1 - layout.tailStart p.wire - 1 = i - layout.tailStart p.wire by omega]
  exact sub_sub_cancel _ _

variable {p : Route}

theorem site_tail {i : ℕ} (h : start p ≤ i) :
    ¬ ∃ w, layout.role (layout.link p i) = .operation w := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right ..).trans h)
  rintro ⟨_,e⟩
  rw [layout.role_tail,Layout.roleTail] at e
  split_ifs at e

theorem winnings_zero (d : ℝ) {i : ℕ} (h : i ≤ start p) : winnings p d i = 0 := by
  simp [winnings,Nat.sub_eq_zero_of_le h]

theorem winnings_next {i : ℕ} (h : start p ≤ i) (d : ℝ) :
    winnings p d (i+1) = winnings p d i ∨
      (siteM p i = setM p ∧ winnings p d (i+1) = winnings p d i + d) := by
  rcases le_or_gt (count p) (i-start p) with g|g
  · left; rw [winnings,winnings,min_eq_right (by omega),min_eq_right g]
  · right
    constructor
    · unfold siteM Layout.lens
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right ..).trans h)
      rw [layout.role_tail,Layout.roleTail,ite_eq_left ?_]
      unfold start count at *; omega
    · rw [winnings,winnings,show i+1-start p = i-start p+1 by omega,min_eq_left g,
        min_eq_left g.le,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

end

variable {p : Hy Route} {i : Hy ℕ}

def Road (p : Hy Route) := Ev (p ∈ layout.paths)

theorem tip_iff : Ev (i ≤ tip p) ↔ Ev (i < layout.len p.wire) :=
  ⟨fun h => h.mono fun h => lt_of_le_of_lt h (Nat.sub_lt (layout.len_pos _) (by decide)),
    fun h => h.mono fun h => Nat.le_sub_one_of_lt h⟩

namespace Road
variable (h : Road p)
include h

theorem wire : Ev (p.wire ∈ layout.wires) := Ev.mono h fun m => layout.mem_paths.mp m

theorem node (hi : Ev (i ≤ tip p)) : Ev (layout.node p.wire i ∈ layout.nodes) :=
  filter_all _ => layout.node_mem ¡h.wire ¡(tip_iff.mp hi)

theorem link (hi : Ev (i < tip p)) : Ev (layout.link p i ∈ layout.links) :=
  filter_all _ => layout.link_mem ¡h ¡(tip_iff.mp hi)

variable [BuiltOK]

theorem dst : Ev (p.wire.dst ∈ layout.terms) :=
  filter_all _ => (¡BuiltOK.valid).dst ¡h.wire

theorem src : Ev (p.wire.src ∈ layout.emitters) :=
  filter_all _ => (¡BuiltOK.valid).src ¡h.wire

theorem std : Std YY p :=
  (BuiltOK.std_layout.map (fun l => (l.paths : Set Route))).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) h

theorem end_std : Std YY (tip p) :=
  BuiltOK.std_layout.map₂ h.std fun l p => l.len p.wire - 1

theorem output_std (hi : Ev (i ≤ tip p)) : Std YY (output p i) :=
  voltage_std.map₂ (node_std (h.node hi)) fun t => t.1

theorem level_std (hi : Ev (i ≤ tip p)) : Std YY (level p i) :=
  (h.output_std hi).map₂ (show Std YY a from by upar) fun x a => x-4*a-2

theorem winnings_std (hi : Ev (i ≤ tip p)) {d : Hy ℝ} (sd : Std YY d) :
    Std YY (winnings p d i) := by
  unfold winnings count start
  ustd [BuiltOK.std_layout,h.std,sd,h.end_std.of_le hi]

theorem output_target : Ev (output p (tip p) = volts.target p.wire.dst) :=
  filter_all _ => by
    unfold output tip
    rw [(¡BuiltOK.valid).node_last ¡h.wire]
    exact (¡BuiltOK.valid).after_tip _ ¡h.dst

theorem winnings_full (c : Hy ℝ) :
    Ev (winnings p (bonus (setM p) c) (tip p) = reward p.wire.dst c) := by
  filter_upwards [h.dst,BuiltOK.valid] with _ m v
  rw [winnings,min_eq_right]
  · exact rfl
  · unfold start count tip Circuit.len
    have := v.tail_ge m
    have := v.masks_fit m
    omega

end Road

omit [Built] in
theorem bonus_std {c : Hy ℝ} (a : Hy Aperture) (s : Std YY c) :
    Std YY (bonus (apM a) c) := by
  have sa : Std 0 a :=
    (Std.const Set.univ).of_mem_finite (.of_forall Set.finite_univ) (.of_forall (Set.mem_univ _))
  obtain ⟨a,e⟩ := std_zero_iff.mp sa
  have m : Std YY (apM a) := by cases a <;> upar
  have m' := m.congr (e.mono fun e => congrArg apM e.symm)
  exact ((show Std YY ι by upar).map₂ (m'.map₂ s Prod.mk) fun i z => 1-2*i-2*z.1*z.2)

section
variable [BuiltOK] {t : Hy Terminal}

theorem reward_F (m : Ev (t ∈ layout.terms)) (wr : Ev (t.gate.kind = .write))
    (f : Ev (t.slot ≠ 0)) :
    Ev (0.01 * (S : ℝ) ≤ reward t (0.69 * δ)) := by
  have b : Ev (0.01 * (S : ℝ) ≤ (nF:ℝ) * bonus mF (0.69 * δ)) := by unfold bonus; upar
  filter_upwards [m,wr,f,b,BuiltOK.valid,BuiltOK.nF] with _ m wr f b v n
  rw [reward,v.write m wr,ite_eq_right f,Layout.count,ite_eq_right (not_not.mpr wr),ite_eq_right f,n]
  exact b

theorem reward_E (m : Ev (t ∈ layout.terms)) (wr : Ev (t.gate.kind = .write))
    (f : Ev (t.slot = 0)) {c : Hy ℝ} (cp : Ev (c ≤ σE)) :
    Ev ((σE-c) * S ≤ reward t c) := by
  have cap : Ev ((nE:ℝ) * (2*mE) ≥ S) := by upar
  have id : Ev (1-2*ι = (2*mE)*σE) := by upar
  filter_upwards [m,wr,f,cp,cap,id,BuiltOK.valid,BuiltOK.nE] with _ m wr f cp cap id v n
  rw [reward,v.write m wr,ite_eq_left f,Layout.count,ite_eq_right (not_not.mpr wr),ite_eq_left f,n]
  change _ ≤ (nE:ℝ)*bonus mE c
  rw [bonus,id, ← mul_sub, ← mul_assoc, mul_comm _ (σE-c)]
  exact mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr cp)

private def Liftable (a : Hy Aperture) : Prop :=
  Tall (liftσ a) ∧ Ev (8*(A : ℝ)+2 ≤ nLogic * bonus (apM a) (liftσ a))

omit [Built] [BuiltOK] in
private theorem liftable (a : Aperture) (ha : a ∈ [Aperture.I,.R,.S,.F]) :
    Liftable a := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl <;>
    exact ⟨⟨by upar,by upar,by upar⟩,by unfold bonus; upar⟩

theorem reward_logic (m : Ev (t ∈ layout.terms)) (log : Ev t.gate.Emits) :
    Tall (liftσ (layout.aperture t)) ∧
    Ev (8*(A : ℝ)+2 ≤ reward t (liftσ (layout.aperture t))) := by
  have sa : Std 0 (layout.aperture t) :=
    (Std.const Set.univ).of_mem_finite (.of_forall Set.finite_univ) (.of_forall (Set.mem_univ _))
  obtain ⟨a,e⟩ := std_zero_iff.mp sa
  have ma : Ev (a ∈ [Aperture.I,.R,.S,.F]) :=
    filter_all _ => ¡e ▸ (¡BuiltOK.valid).logic ¡m ¡log
  obtain ⟨⟨s,p,c⟩,b⟩ := liftable a ma.exists.choose_spec
  refine ⟨⟨s.congr (e.mono fun e => by rw [e]),filter_all _ => ¡e ▸ ¡p,
    filter_all _ => ¡e ▸ ¡c⟩, ?_⟩
  filter_upwards [b,e,log,BuiltOK.nLogic] with _ b e h n
  rwa [reward,e,Layout.count,ite_eq_left h,n]

end

/-! ## Wire message estimates -/

structure Rail where
  p : Route
  h : ℝ
  k : ℝ
  via : ℕ → Crossing
  cut : ℕ → ℕ
  foc : ℕ → Focus
  ext : ℕ → V 3 → V 3

variable [Scale]

namespace Rail

variable [UIdx] (R : Rail)

def line : Line := ⟨tip R.p, R.via, R.cut⟩

def panels : Drapes := fun i =>
  panel (R.via i) (R.via (i+1)) R.h (R.foc i) (R.ext (i+1))

def message (i : ℕ) (F : CFld) : Msg :=
  R.line.run R.panels ((R.via 0).burst F) i

abbrev mask := R.line.mask R.panels
abbrev full := R.line.full R.panels

theorem message_zero (F : CFld) : R.message 0 F = (R.via 0).burst F := rfl

theorem message_next (i : ℕ) (F : CFld) :
    R.message (i+1) F = (R.panels i).sendOn (R.via (i+1)) (R.message i F) := rfl

end Rail

/-- Conditions for unnormalized propagation. -/
structure Train (R : Hy Rail) : Prop where
  road : Road R.p
  wave : Wave R.h
  high : Ev (0.995 ≤ R.k)
  spool {i : Hy ℕ} : Ev (i ≤ tip R.p) → SpoolOK (R.via i).image.B
  pitch {i : Hy ℕ} : Ev (i ≤ tip R.p) → Pitch R.k (R.via i).K
  port {i : Hy ℕ} : Ev (i ≤ tip R.p) → Port (R.via i).src (R.via i).η (R.ext i)
  price {i : Hy ℕ} : Ev (i ≤ tip R.p) →
    Ev ((R.via i).δ = 0 ∧
      (R.via i).D = price (i==0) R.h (R.via i).K (layout.node R.p.wire i))
  stripe {i : Hy ℕ} : Ev (i < tip R.p) →
    Stripe (R.via i) (R.via (i+1)) R.h R.k (tax R.p (i+1)) (R.foc i) (R.ext (i+1))
  m {i : Hy ℕ} : Ev (i < tip R.p) → Ev ((R.foc i).m = siteM R.p i)
  tail {i : Hy ℕ} : Ev (i < tip R.p) → Ev (start R.p ≤ i) →
    Ev ((R.foc i).shift = 0 ∧ (R.foc i).dil = 0)

namespace Train

variable [Fact Scale.Ok] {R : Hy Rail} (tr : Train R)
include tr

theorem draped : Draped R.line R.panels := fun hi => (tr.stripe hi).clip

theorem entry : (R.via 0).D * (R.via 0).K ≲[sub] hh ^ level R.p 0 := by
  have hi : Ev (0 ≤ tip R.p) := .of_forall (Nat.zero_le _)
  have pk := tr.pitch hi
  have eq : Ev ((R.via 0).D =
      ((R.via 0).K * R.h) * R.h ^ (-(2*ι)) * (R.via 0).K⁻¹) :=
    (tr.price hi).right.mono fun d => by
      rw [d,Pass.price, show layout.gain volts _ = 0 from tax_zero _,zero_add]
      rfl
  unfold level
  simp only [output_zero]
  have b := scaleOk.rpow_le (a := -R.k+1-2*ι) (b := aG-4*a-2) (by upar [pk.ceiling])
  ugrow [eq,b,scaleOk.pos,tr.wave.rpow (a := -(2*ι)) (by upar) scaleOk,tr.wave.same,
    pk.rate,level_le_sub]

variable [BuiltOK]

theorem fare : Fare R.line R.panels (fun i => hh ^ level R.p i) where
  moderate hi := scaleOk.powb_rpow (tr.road.level_std hi)
  link hi := (tr.stripe hi).link (.of_ev_eq (scaleOk.pos.mono fun p => by
    rw [← Real.rpow_add p]
    unfold level
    rw [← output_next]
    congr 1; ring))

variable {F : Hy CFld} {d : Hy ℝ} (sd : Std YY d) (cf : Ev (Continuous F))
  (bound : ∀ x : Hy (V 4), ‖F x‖ ≲[sub] hh ^ d)
include sd cf bound

theorem clear (hi : Ev (i ≤ tip R.p)) :
    Clear (R.message i F) (hh ^ (d + level R.p i)) := by
  have h0 : Ev (0 ≤ tip R.p) := .of_forall (Nat.zero_le _)
  have p := tr.port h0
  have b := (p.load (gateCut.fits p.toRadius) cf bound).launch (R.via 0) (tr.spool h0)
  exact ((tr.fare.mul (scaleOk.powb_rpow sd)).run tr.road.end_std
    (fun _ => tr.spool) (b.mono (by ugrow [tr.entry])) hi).mono (by ugrow [scaleOk.pos])

variable {c : Hy ℝ} (cp : Tall c)
include cp

private theorem wins (hi : Ev (i ≤ tip R.p)) :
    ∀ v : Hy ℝ, hh^c ≲[sub] |v| →
    Readable (R.message i F) v
      (hh ^ (d + level R.p i + winnings R.p (bonus (setM R.p) c) i)) := by
  let b : Hy ℝ := bonus (setM R.p) c
  let base (i : Hy ℕ) : Hy ℝ := d + level R.p i
  let cost (i : Hy ℕ) : Hy ℝ := base i + winnings R.p b i
  let good (i : Hy ℕ) :=
    ∀ v : Hy ℝ, hh^c ≲[sub] |v| → Readable (R.message i F) v (hh ^ cost i)
  have plain (i : Hy ℕ) (h : Ev (i ≤ tip R.p)) : Clear (R.message i F) (hh ^ base i) :=
    tr.clear sd cf bound h
  have first (i : Hy ℕ) (h : Ev (i ≤ tip R.p)) (early : Ev (i ≤ start R.p)) :
      good i := fun v _ => ((plain i h).at_label v).mono (.of_ev_eq (early.mono fun e => by
        unfold cost; rw [winnings_zero _ e, add_zero]))
  refine through (p := good) ?_ tr.road.end_std (first 0 (.of_forall (Nat.zero_le _))
    (.of_forall (Nat.zero_le _))) ?_ hi
  · unfold good cost base
    show_local
  intro i hi ih
  rcases ev_or.mp (show Ev (i < start R.p ∨ start R.p ≤ i) from .of_forall (lt_or_ge ..))
    with early|late
  · exact first _ hi early
  intro v hv
  let inc : Hy ℝ := winnings R.p b (i+1) - winnings R.p b i
  have earn : TrainBonus (R.foc i).m v inc := by
    rcases ev_or.mp (late.mono fun e => winnings_next e b) with l|l
    · exact .inl (l.mono fun e => sub_eq_zero.mpr e)
    · refine .inr ⟨c,cp.std,cp.pos,hv,?_⟩
      filter_upwards [l,tr.m hi] with _ l m
      dsimp only [inc]
      rw [l.2, add_sub_cancel_left,m,l.1]
  have s := tr.stripe hi
  have h := hi.mono le_of_lt
  have sb : Std YY (base i) := sd.map₂ (tr.road.level_std h) (· + ·)
  have sc : Std YY (cost i) :=
    sb.map₂ (tr.road.winnings_std h (bonus_std _ cp.std)) (· + ·)
  refine ((plain i h).sendOn_local (scaleOk.powb_rpow sb).1
    s.tariff.toPitch (tr.spool hi) s.sf (scaleOk.powb_rpow sc).2 (s.train earn)
    (fun z hz cl => ih _ (s.back cp hv (tr.tail hi late) hz cl))).mono ?_
  refine .of_ev_eq ?_
  filter_upwards [scaleOk.pos] with _ p
  rw [← Real.rpow_add p]
  unfold cost base inc level
  rw [← output_next]
  congr 1; ring

omit cp in
theorem full : Clear (R.full F) (hh ^ (d + (volts.target R.p.wire.dst -4*a-2))) :=
  (tr.clear sd cf bound (.of_forall le_rfl)).mono (.of_ev_eq
    (tr.road.output_target.mono fun e => by unfold level; rw [e]))

theorem earns (v : Hy ℝ) (hv : hh ^ c ≲[sub] |v|) :
    Readable (R.full F) v
      (hh ^ (d + (volts.target R.p.wire.dst -4*a-2) + reward R.p.wire.dst c)) :=
  (tr.wins sd cf bound cp (.of_forall le_rfl) v hv).mono (.of_ev_eq
    (filter_all _ => by unfold level; rw [¡tr.road.output_target,¡(tr.road.winnings_full c)]))

end Train

/-! ## Normalized messages on the powered schedule -/

def Rail.journey [UIdx] (R : Rail) : Journey where
  src := (R.via 0).src
  h := R.h
  cut := gateCut
  spool i := (R.via i).image.B
  phase i := (R.panels i).Ψ

structure Powered (R : Hy Rail) : Prop extends Train R where
  zero {i : Hy ℕ} : Ev (i < tip R.p) → (R.foc i).defocus ≺[powb] 1
  band {i : Hy ℕ} : Ev (i ≤ tip R.p) → Ev ((R.via i).K = R.h⁻¹)

namespace Powered

variable [Fact Scale.Ok] {R : Hy Rail} (on : Powered R)
include on

theorem mask (hi : Ev (i < tip R.p)) : Ev ((R.panels i).χ = lensMask R.h) :=
  (on.wave.lens (on.zero hi)).right

theorem step (hi : Ev (i < tip R.p)) (g : Hy Msg) :
    Ev (R.journey.step i g = R.h ^ tax R.p (i+1) •
      (R.panels i).sendOn (R.via (i+1)) g) := by
  filter_upwards [on.price hi,on.band hi,on.mask hi,on.wave.pos] with _ p k m h
  rw [Screen.sendOn,Crossing.transmit,p.1,p.2,Pass.price,k,m,smul_smul,inv_mul_cancel₀ h.ne',
    one_mul,ite_eq_right (by simp),mul_one,← Real.rpow_add h]
  rw [show tax R.p (i+1) + -(layout.gain volts (layout.node R.p.wire (i+1)) + 2*ι)
      = -2*ι from by unfold tax drop; ring]
  exact Journey.step_apply ..

omit [Fact Scale.Ok] in
theorem first (F : Hy CFld) :
    Ev (R.journey.first F = R.h ^ (-output R.p 0) • R.message 0 F) := by
  have z : Ev (0 ≤ tip R.p) := .of_forall (Nat.zero_le _)
  filter_upwards [on.price z,on.band z,on.wave.pos] with _ p k h
  rw [Rail.message_zero,Crossing.burst,Crossing.launch,output_zero,p.1,p.2,Pass.price,k,
    smul_smul,inv_mul_cancel₀ h.ne',one_mul,ite_eq_left (by simp),inv_inv,
    show layout.gain volts (layout.node R.p.wire 0) = 0 from tax_zero _]
  have id : R.h ^ (-aG) * (R.h ^ (-(0+2*ι)) * R.h) = R.h ^ (-4*a-1) := by
    rw [← Real.rpow_add_one h.ne',← Real.rpow_add h]
    unfold aG; congr 1; ring
  rw [id]
  exact Journey.first_apply ..

variable [BuiltOK]

theorem progress (hi : Ev (i ≤ tip R.p)) (F : Hy CFld) :
    Ev (R.journey.progress i F = R.h ^ (-output R.p i) • R.message i F) := by
  refine through (p := fun i =>
    Ev (R.journey.progress i F = R.h ^ (-output R.p i) • R.message i F)) (by show_local)
    on.road.end_std (by simpa only [Journey.progress_zero] using on.first F) ?_ hi
  intro i hi ih
  filter_upwards [ih,on.step hi (R.message i F),on.wave.pos] with _ ih s h
  rw [Journey.progress_succ,LinearMap.comp_apply,ih, LinearMap.map_smul_of_tower,
    s,Rail.message_next,smul_smul,← Real.rpow_add h,← output_next,
    neg_sub,sub_eq_neg_add]

theorem last (F : Hy CFld) :
    Ev (R.journey.last R.p F = R.h ^ (-volts.target R.p.wire.dst) • R.full F) := by
  filter_upwards [on.progress (.of_forall le_rfl) F,on.road.output_target] with _ p e
  rw [← e]
  exact p

omit [BuiltOK] in
theorem step_smooth (hi : Ev (i < tip R.p)) {g : Hy Msg}
    (cg : Ev (Continuous (Function.uncurry g))) :
    Ev (ContDiff ℝ ∞ (Function.uncurry (R.journey.step i g))) := by
  have sm := (on.stripe hi).sf.refract_smooth (δ := (R.via (i+1)).δ) (on.spool hi) cg
  filter_upwards [on.step hi g,sm] with _ e sm
  rw [e]
  exact (sm.const_smul (R.via (i+1)).D).const_smul (R.h ^ tax R.p (i+1))

omit [BuiltOK] in
theorem load_cpt {F : Hy CFld} (cf : Ev (Continuous F)) :
    Ev (Cpt (readAt (load (R.via 0).src gateCut F))) := by
  have p := on.port (.of_forall (Nat.zero_le _))
  filter_upwards [p.loc,gateCut.fits p.toRadius,cf] with _ loc hr cf
  rw [readAt_load]
  constructor
  · refine continuous_of_tsupport fun z hz =>
      (iris_smooth gateRadius).continuous.continuousAt.smul (cf.continuousAt.comp (loc z ?_).1)
    have hz : ‖z‖ ≤ 2*gateRadius := iris_supp hr.1 (tsupport_smul_subset_left _ _ hz)
    exact hz.trans hr.2
  · refine (isCompact_closedBall 0 (2*gateRadius)).of_isClosed_subset (isClosed_tsupport _) ?_
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    exact iris_supp hr.1 (tsupport_smul_subset_left _ _ hz)

theorem smooth (hi : Ev (i ≤ tip R.p)) {F : Hy CFld} (cf : Ev (Continuous F)) :
    Ev (ContDiff ℝ ∞ (Function.uncurry (R.journey.progress i F))) := by
  refine through (p := fun i => Ev (ContDiff ℝ ∞ (Function.uncurry (R.journey.progress i F))))
    (by show_local) on.road.end_std ?_ ?_ hi
  · obtain ⟨_,_,hr⟩ := (Spin.of_spool (on.spool (.of_forall (Nat.zero_le _)))).round
    filter_upwards [hr,on.load_cpt cf] with _ r c
    rw [Journey.progress_zero, Journey.first_apply]
    exact (r.send_smooth (K := R.h⁻¹) (δ := 0) c).const_smul (R.h ^ (-4*a-1))
  · intro i hi ih
    simpa only [Journey.progress_succ,LinearMap.comp_apply] using
      on.step_smooth hi (ih.mono fun h => h.continuous)

theorem cost (hi : Ev (i ≤ tip R.p)) {F : Hy CFld} (cf : Ev (Continuous F))
    {d : Hy ℝ} (sd : Std YY d)
    (bd : ∀ x : Hy (V 4), ‖F x‖ ≲[sub] hh ^ (4*a+d)) :
    Clear (R.journey.progress i F) (hh ^ (d-2)) := by
  have s : Std YY (4*a+d) := (show Std YY a by upar).map₂ sd fun a d => 4*a+d
  have u := (on.clear s cf bd hi).smul (R.h ^ (-output R.p i))
  have w := on.wave.rpow ((on.road.output_std hi).map (-·)) scaleOk
  have b := u.mono (B := hh ^ (d-2)) (by unfold level; ugrow [w,scaleOk.pos])
  uswap b
  exact (on.progress hi F).mono Eq.symm

theorem tail_cost (log : Ev R.p.wire.dst.gate.Emits)
    {F : Hy CFld} (cf : Ev (Continuous F))
    {d : Hy ℝ} (sd : Std YY d)
    (bd : ∀ x : Hy (V 4), ‖F x‖ ≲[sub] hh ^ (4*a+d)) {v : Hy ℝ}
    (hv : hh ^ (liftσ (layout.aperture R.p.wire.dst)) ≲[sub] |v|) :
    Readable (R.journey.last R.p F) v (hh ^ (d+8*(A:ℝ))) := by
  obtain ⟨cp,win⟩ := reward_logic on.road.dst log
  have s : Std YY (4*a+d) := (show Std YY a by upar).map₂ sd fun a d => 4*a+d
  have u := (on.earns s cf bd cp v hv).smul (R.h ^ (-volts.target R.p.wire.dst))
  have w := on.wave.rpow
    (((show Std YY volts by upar).map₂ on.road.std (fun v p => -v.target p.wire.dst))) scaleOk
  have b := u.mono (B := hh ^ (d+8*(A:ℝ))) (by ugrow [w,scaleOk.rpow_le win,scaleOk.pos])
  uswap b
  exact (on.last F).mono Eq.symm

theorem step_cost (hi : Ev (i < tip R.p)) {m : Hy Msg}
    (cm : Ev (ContDiff ℝ 1 (Function.uncurry m)))
    {d b v : Hy ℝ} (sd : Std YY d)
    (hm : LensTest R.h (R.journey.phase i) m v d)
    (t : TrainBonus (siteM R.p i) v b) :
    Readable (R.journey.step i m) v (hh ^ (d+b)) := by
  have bn : TrainBonus (R.foc i).m v b := by
    uswap t
    exact (on.m hi).mono Eq.symm
  have u := ((on.stripe hi).test (on.zero hi) (on.spool hi) cm sd hm bn).smul
    (R.h ^ tax R.p (i+1))
  have w : R.h ^ tax R.p (i+1) ≐[sub] hh ^ tax R.p (i+1) :=
    on.wave.rpow (drop_std (on.road.node hi)) scaleOk
  have e := u.mono (B := hh ^ (d+b)) (by ugrow [w,scaleOk.pos])
  change Readable (R.h ^ tax R.p (i+1) • (R.panels i).sendOn (R.via (i+1)) m) v (hh ^ (d+b)) at e
  uswap e
  exact (on.step hi m).mono Eq.symm

open Cal
open scoped Matrix.Norms.Elementwise

/-- Collect the powered format estimates; phase and ink comparisons
are supplied at individual lens and passage. -/
theorem journey [Device] [Annual] [Ink] [Ribbons] {n : Hy Fld} {j : Hy ℤ} {y : Hy ℕ}
    (src : Ev ((R.via 0).src = outFace R.p.wire.src j))
    (h : Ev (R.h = cal.h (R.p.wire.src.nextY y)))
    (ink : ∀ i : Hy ℕ, Ev (i ≤ tip R.p) →
      ∀ s : Hy (Multiset Arg), Ev (s.card ≤ inkDepth) →
        ‖(R.via i).image.B.coeff s - Ink.jet (actual (cal.label j)) (layout.span R.p i)
          (inputCycle R.p j y i) (routeReader R.p j y n) s‖ ≲[sub] hh ^ (1.995 * (A : ℝ)))
    (phase : ∀ i : Hy ℕ, Ev (i < tip R.p) →
      ∀ z : Hy (V 3), Ev (InAperture R.h z) →
        Ev (ContDiffAt ℝ 1 (R.panels i).Ψ z) ∧
        Jet 1 0 (100 * (A : ℝ))
          ((R.panels i).Ψ - ((actual (cal.label j)).focus (layout.link R.p i)).poly) z) :
    JourneyOK n j y R.p R.journey where
  src := src
  wave := h
  cut := gateCut.cut
  cut_support a := gateCut.support a
  cut_one a := gateCut.one a
  spool hi := on.spool (tip_iff.mpr hi)
  ink hi _ s := ink _ (tip_iff.mpr hi) _ s
  phase hi _ z := phase _ (tip_iff.mpr hi) _ z
  step_smooth hi _ cm := on.step_smooth (tip_iff.mpr hi) (cm.mono fun h => h.continuous)
  step_cost hi _ cm _ _ sd hm _ bn y :=
    Jet.zero_iff.mpr (on.step_cost (tip_iff.mpr hi) cm sd hm bn y)
  smooth hi _ cf := on.smooth (tip_iff.mpr hi) cf
  cost hi _ cf _ sd bd v y := Jet.zero_iff.mpr ((on.cost (tip_iff.mpr hi) cf sd bd).at_label v y)
  tail log _ cf _ sd bd _ hv y := Jet.zero_iff.mpr (on.tail_cost log cf sd bd hv y)

end Powered

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths

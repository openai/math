module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Tower.Ticket

/-!
# Ideal shaft

Freeze the input to the shaft equation on the pitch-center
generator of the original metric (`Tower.ideal`). Show that
the resulting rotation diagnostics are strict throughout the
range.

* Plane radial Jacobi column `(X,Y)`, from the oscillator.
* Exact solution of the shaft equation.
* Torque algebra: symmetry of the covariant rate pairing,
  identifying the Gram-based score with the torque test
  up to explicit factors.
* Ordinary-real controlled inputs and strictness margins.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Tower

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal throughout; use standing assumptions also for ancillary lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Geod DSL T.Glide
open ZoomCalc.Cart hiding uIcc
open scoped Matrix

-- Faster synthesizer paths

attribute [local instance 1001] AddCommGroup.toAddCommMonoid DivisionSemiring.toSemiring

open Filter Set Meter

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [Zoom]
variable [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [ElemTheory]
variable [SolveTheory] [Geod.Theory] [J.PlaneTheory]

open scoped KArith PairLift

open Feed

variable (c : Tower)

abbrev osc := c.plane.ρ
abbrev bend := c.plane.B
abbrev amp := c.plane.A
abbrev xi := c.plane.ξ

abbrev X := Half.radial c.plane c.hinge
abbrev Y := Half.axial c.plane c.hinge
abbrev K₀ := c.xi c.hinge

abbrev rate1 (f : K → K) (s : K) := difZ f s 1

local notation "D[" f "]" => rate1 f

/-! ## The radial Jacobi column -/

structure Song (f : K → K) : Prop where
  hol (t : K) : HolAt f t
  lift : Lifts f

namespace Song
variable {f g : K → K}

theorem dif (h : Song f) (t) : HasDifZ f t 1 (D[f] t) :=
  (h.hol t).hasDifZ 1

theorem const (u : K) : Song (fun _ => u) :=
  ⟨fun _ => .const u,.const u⟩

theorem add (h : Song f) (k : Song g) : Song (fun t => f t + g t) :=
  ⟨fun t => (h.hol t).add (k.hol t), h.lift.add k.lift⟩

theorem sub (h : Song f) (k : Song g) : Song (fun t => f t - g t) :=
  ⟨fun t => (h.hol t).sub (k.hol t), h.lift.sub k.lift⟩

theorem mul (h : Song f) (k : Song g) : Song (fun t => f t * g t) :=
  ⟨fun t => (h.hol t).mul (k.hol t), h.lift.mul k.lift⟩

theorem div (h : Song f) (k : Song g) (nz : ∀ t, g t ≠ 0) :
    Song (fun t => f t / g t) :=
  ⟨fun t => (h.hol t).div (k.hol t) (nz t), h.lift.div k.lift fun t _ => nz t⟩

theorem sin (h : Song f) : Song (fun t => K.sin (f t)) :=
  ⟨fun t => HolAt.comp ⟨_,hol_sin _⟩ (h.hol t),h.lift.sin⟩

theorem cos (h : Song f) : Song (fun t => K.cos (f t)) :=
  ⟨fun t => HolAt.comp ⟨_,hol_cos _⟩ (h.hol t),h.lift.cos⟩

theorem uni {w} (h : UniformZ w f) : Song f :=
  ⟨fun t => ⟨_, h.hol t⟩,h.lifts⟩

theorem uni_d {w} (h : UniformZ w f) : Song D[f] :=
  let a : Adapted w univ f := ⟨h.lifts,fun t _ => h.hol t⟩
  let d := a.difZ_along (.const 1) ⟨0,fun _ _ _ _ => trivial⟩
  ⟨fun t => ⟨_, d.hol t trivial⟩,d.lifts⟩

end Song

theorem ampSong : Song c.amp := .uni c.valid_plane.A_reg.uniform

theorem xiSong : Song c.xi := .uni c.valid_plane.ξ_reg.uniform

theorem oscSong : Song c.osc := .uni c.valid_plane.ρ_reg.uniform

theorem xiDSong : Song D[c.xi] := .uni_d c.valid_plane.ξ_reg.uniform

theorem oscDSong : Song D[c.osc] := .uni_d c.valid_plane.ρ_reg.uniform

theorem pendSong : Song c.pend := ⟨c.pend_hol,c.pend_lifts⟩

theorem anz (s) : c.amp s ≠ 0 := (c.planeA s).pos.ne'
theorem xnz (s) : c.xi s ≠ 0 := (c.planeξ s).pos.ne'
theorem rnz (s) : c.osc s ≠ 0 := (c.valid_plane.ρ_pos s).ne'

theorem f_eq (s) : c.amp s ^ 2 * c.plane.f s = c.bend s :=
  mul_div_cancel₀ _ (pow_ne_zero _ (c.anz s))

def phase (s : K) := c.plane.ψ s - c.plane.ψ c.hinge

theorem phaseSong : Song c.phase :=
  (Song.uni c.valid_plane.calculus.ψ_uniform).sub (.const _)

theorem Xeq (s) :
    c.X s = c.osc c.hinge * c.osc s * K.sin (c.phase s) := rfl

theorem XSong : Song c.X :=
  ((Song.const (c.osc c.hinge)).mul c.oscSong).mul c.phaseSong.sin

theorem phase_rate (s) : HasDifZ c.phase s 1 (1 / c.osc s ^ 2) := by
  have h := c.valid_plane.calculus
  have d := (Song.uni h.ψ_uniform).dif s
  change HasDifZ _ _ _ (difZ _ _ _) at d
  rw [h.ψ_dif] at d
  exact (d.sub (.const _)).congr_value (sub_zero _)

theorem radial_d :
    D[c.X] = fun s => c.osc c.hinge *
      (D[c.osc] s * K.sin (c.phase s) + K.cos (c.phase s) / c.osc s) := by
  funext s
  refine (((HasDifZ.const (c.osc c.hinge)).mul (c.oscSong.dif s)).mul
    (c.phase_rate s).sin).difZ.trans ?_
  field_simp [c.rnz]
  ring

theorem XDSong : Song D[c.X] := by
  rw [c.radial_d]
  exact (Song.const _).mul ((c.oscDSong.mul c.phaseSong.sin).add
    (c.phaseSong.cos.div c.oscSong c.rnz))

theorem Y_eq (s) : c.Y s = c.xi s * D[c.X] s - D[c.xi] s * c.X s := rfl

theorem YSong : Song c.Y :=
  (c.xiSong.mul c.XDSong).sub (c.xiDSong.mul c.XSong)

variable (s : K)

theorem oscillator :
    HasDifZ D[c.X] s 1 (-(c.plane.k s * c.X s)) := by
  rw [c.radial_d, c.Xeq]
  have r : HasDifZ D[c.osc] s 1 (1 / c.osc s ^ 3 - c.plane.k s * c.osc s) :=
    (c.oscDSong.dif s).congr_value (eq_sub_of_add_eq (c.valid_plane.width s))
  have d := c.phase_rate s
  refine ((HasDifZ.const (c.osc c.hinge)).mul
    ((r.mul d.sin).add (d.cos.div (c.oscSong.dif s) (c.rnz s)))).congr_value ?_
  field_simp [c.rnz]
  ring

theorem Y_deriv : D[c.Y] s = -(c.plane.f s * c.X s) := by
  have i : HasDifZ D[c.xi] s 1 (c.plane.f s - c.plane.k s * c.xi s) :=
    (c.xiDSong.dif s).congr_value (eq_sub_of_add_eq (c.valid_plane.center s))
  exact (((c.xiSong.dif s).mul (c.oscillator s)).sub
    (i.mul (c.XSong.dif s))).difZ.trans (by ring)

theorem Yrate : c.amp s ^ 2 * D[c.Y] s = -(c.bend s * c.X s) := by
  rw [c.Y_deriv,mul_neg,← mul_assoc,c.f_eq]

theorem pendRate : c.amp s ^ 2 * D[c.pend] s = 1 - c.bend s * c.xi s := by
  rw [rate1,c.pend_dif,c.valid_plane.calculus.W_dif,mul_sub,
    mul_div_cancel₀ _ (pow_ne_zero _ (c.anz s)),← mul_assoc,c.f_eq]

theorem Xzero : c.X c.hinge = 0 := by simp [c.Xeq,phase]

theorem Yzero : c.Y c.hinge = c.K₀ := by
  rw [c.Y_eq,c.Xzero,c.radial_d]
  simp [phase,mul_inv_cancel₀ (c.rnz _),K₀]

/-! ## Solution of the shaft equation -/

def stepX (s : K) := c.X s / c.xi s

theorem stepXSong : Song c.stepX :=
  c.XSong.div c.xiSong c.xnz

theorem stepX_xi : c.stepX s * c.xi s = c.X s :=
  div_mul_cancel₀ _ (c.xnz _)

theorem stepX_rate : c.xi s ^ 2 * D[c.stepX] s = c.Y s := by
  unfold rate1 stepX
  rw [((c.XSong.dif s).div (c.xiSong.dif s) (c.xnz s)).difZ,
    mul_div_cancel₀ _ (pow_ne_zero _ (c.xnz s)), c.Y_eq]
  ring

theorem stepX_slide :
    c.amp s ^ 2 * (D[c.Y] s - c.stepX s * D[c.pend] s) = - c.stepX s := by
  rw [mul_sub,mul_left_comm (c.amp s ^ 2) (c.stepX s),
    c.Yrate,c.pendRate, ← c.stepX_xi]
  ring

def stepY (s : K) := c.Y s - c.stepX s * c.pend s

theorem stepYSong : Song c.stepY :=
  c.YSong.sub (c.stepXSong.mul c.pendSong)

theorem stepY_slide :
    c.amp s ^ 2 * (c.pend s * D[c.stepX] s + D[c.stepY] s) = - c.stepX s := by
  have d : D[c.stepY] s = _ := ((c.YSong.dif s).sub ((c.stepXSong.dif s).mul (c.pendSong.dif s))).difZ
  rw [d]
  karith [c.stepX_slide s]

def point (s : K) : Vec2 K :=
  c.K₀⁻¹ • ![c.stepX s,c.stepY s]

theorem point_zero : c.point c.hinge = ![0,1] := by
  simp only [point,stepY,stepX,c.Xzero,c.Yzero,zero_div,zero_mul,sub_zero]
  ext i; fin_cases i
  · exact mul_zero _
  · exact inv_mul_cancel₀ (c.xnz _)

theorem heart_eq :
    c.heart s = !![c.xi s ^ 2 + c.amp s ^ 2 * c.pend s ^ 2, c.amp s ^ 2 * c.pend s;
                   c.amp s ^ 2 * c.pend s, c.amp s ^ 2] := rfl

theorem heart_det : (c.heart s).det = c.xi s ^ 2 * c.amp s ^ 2 := by
  simp [c.heart_eq]
  ring

theorem heart_box : c.R.Box 2 (c.heart s).det := by
  rw [c.heart_det]
  exact (c.planeξ s).sq.mul (c.planeA s).sq

theorem step_ode :
    c.heart s *ᵥ ![D[c.stepX] s,D[c.stepY] s] = ![c.stepY s,-c.stepX s] := by
  have d := c.stepY_slide s
  ext i
  rw [c.heart_eq]
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · rw [show c.stepY s = c.Y s - c.stepX s * c.pend s by rfl]
    karith [c.stepX_rate s,congrArg (c.pend s * ·) d]
  · karith [d]

theorem point_rate : HasDifZ c.point s 1 ((c.ideal s).rhs (c.point s)) := by
  have d : HasDifZ (fun t => ![c.stepX t,c.stepY t]) s 1 ![D[c.stepX] s,D[c.stepY] s] := by
    refine hasDifZ_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact c.stepXSong.dif s
    · exact c.stepYSong.dif s
  refine (d.const_smul c.K₀⁻¹).congr_value ?_
  have eq : ![c.point s 1,-c.point s 0] = c.K₀⁻¹ • ![c.stepY s,-c.stepX s] := by
    ext i; fin_cases i
    · rfl
    · exact (mul_neg ..).symm
  change _ = (c.heart s)⁻¹ *ᵥ _
  rw [eq,Matrix.mulVec_smul,← c.step_ode,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (c.heart_box s).pos.ne'.isUnit,Matrix.one_mulVec]

theorem point_hol : HolAt c.point s := by
  refine (HolAt.const c.K₀⁻¹).smul (holAt_pi_iff.mpr fun i => ?_)
  fin_cases i
  · exact c.stepXSong.hol s
  · exact c.stepYSong.hol s

theorem point_lifts : Lifts c.point := by
  refine (LiftsOn.const c.K₀⁻¹).smul (.pi fun i => ?_)
  fin_cases i
  · exact c.stepXSong.lift
  · exact c.stepYSong.lift

/-! ## Mixed rate -/

abbrev rotor (s : K) := (c.ideal s).form (c.point s)

theorem heart_hol : HolAt c.heart s := by
  have a := (c.ampSong.hol s).pow 2
  have j := c.pendSong.hol s
  refine holAt_pi_iff.mpr fun i => holAt_pi_iff.mpr fun k => ?_
  fin_cases i <;> fin_cases k
  · exact ((c.xiSong.hol s).pow 2).add (a.mul (j.pow 2))
  · exact a.mul j
  · exact a.mul j
  · exact a

theorem rotor_rate : HasDifZ c.rotor s 1 ((c.ideal s).change (c.point s)) := by
  let P (t : K) := Feed.shift (c.point t)
  let V := (c.ideal s).slide (c.point s)
  have d : HasDifZ P s 1 V := by
    refine hasDifZ_pi_iff.mpr fun i => hasDifZ_pi_iff.mpr fun j => ?_
    fin_cases i <;> fin_cases j
    · exact .const 1
    · exact (c.point_rate s).apply 0
    · exact .const 0
    · exact (c.point_rate s).apply 1
  have e : HasDifZ (fun t => (P t)ᵀ) s 1 Vᵀ :=
    hasDifZ_pi_iff.mpr fun i => hasDifZ_pi_iff.mpr fun j => (d.apply j).apply i
  refine (((HasDifZ.const c.tuningᵀ).mul
    ((e.mul ((c.heart_hol s).hasDifZ 1)).mul d)).mul (.const c.tuning)).congr_value ?_
  rw [zero_mul,mul_zero,add_zero,zero_add,add_mul]
  rfl

def flat (s : K) : Mat2 K :=
  !![c.xi s,0;c.amp s * c.pend s,c.amp s]

def leadX (s : K) := c.X s + c.tint * c.xi s
def leadY (s : K) := c.Y s + c.tint * c.pend s
def leadZ (s : K) := c.amp s * c.leadY s
def trailZ (s : K) := c.amp s * c.pend s

def panel (s : K) : Mat2 K :=
  !![c.leadX s,c.xi s;c.leadZ s,c.trailZ s]

theorem flat_gram : c.heart s = (c.flat s)ᵀ * c.flat s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flat,c.heart_eq,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem panel_eq :
    c.panel s = c.flat s * (Feed.shift (c.point s) * c.tuning) := by
  have a : c.point s 0 * c.K₀ = c.stepX s :=
    (mul_comm ..).trans (mul_inv_cancel_left₀ (c.xnz _) _)
  have b : c.point s 1 * c.K₀ = c.stepY s :=
    (mul_comm ..).trans (mul_inv_cancel_left₀ (c.xnz _) _)
  have t : c.tuning = !![c.tint,1;c.K₀,0] := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flat,Feed.shift,t,panel,Matrix.mul_apply,Fin.sum_univ_two,
      leadX,leadZ,trailZ,a,b,stepY,leadY]
  · karith [c.stepX_xi s]
  · ring

theorem rotor_eq : c.rotor s = (c.panel s)ᵀ * c.panel s := by
  change mix c.tuning (mix _ (c.heart s)) = _
  rw [c.panel_eq,c.flat_gram]
  simp only [mix,Matrix.transpose_mul,Matrix.mul_assoc]

theorem rotor₀ :
    c.rotor s 0 0 = c.leadX s * c.leadX s + c.leadZ s * c.leadZ s := by
  rw [c.rotor_eq,Matrix.mul_apply,Fin.sum_univ_two]; rfl

theorem rotor₁ :
    c.rotor s 0 1 = c.leadX s * c.xi s + c.leadZ s * c.trailZ s := by
  rw [c.rotor_eq,Matrix.mul_apply,Fin.sum_univ_two]; rfl

theorem leadXSong : Song c.leadX := c.XSong.add ((Song.const _).mul c.xiSong)
theorem leadYSong : Song c.leadY := c.YSong.add ((Song.const _).mul c.pendSong)
theorem leadZSong : Song c.leadZ := c.ampSong.mul c.leadYSong
theorem trailZSong : Song c.trailZ := c.ampSong.mul c.pendSong

/-- Orientation for covariant derivatives: a positive rate is
counterclockwise in the normal, scaled-Y frame. -/
def turn (s : K) := c.bend s / (2 * c.amp s)
def covX (s : K) := D[c.leadX] s - c.turn s * c.leadZ s
def covZ (s : K) := D[c.leadZ] s + c.turn s * c.leadX s

theorem turn_eq : 2 * c.amp s * c.turn s = c.bend s :=
  mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (c.anz s))

theorem leadX_flux :
    c.xi s * D[c.leadX] s - D[c.xi] s * c.leadX s = c.Y s := by
  have e : D[c.leadX] s = _ :=
    ((c.XSong.dif s).add ((HasDifZ.const c.tint).mul (c.xiSong.dif s))).difZ
  rw [e,leadX,c.Y_eq]
  ring

theorem leadY_rate :
    c.amp s ^ 2 * D[c.leadY] s = c.tint - c.bend s * c.leadX s := by
  have e : D[c.leadY] s = _ :=
    ((c.YSong.dif s).add ((HasDifZ.const c.tint).mul (c.pendSong.dif s))).difZ
  rw [e,leadX]
  karith [c.Yrate s, congrArg (c.tint * ·) (c.pendRate s)]

theorem leadZ_flux :
    D[c.leadZ] s * c.trailZ s - c.leadZ s * D[c.trailZ] s =
      -c.Y s - 2 * c.turn s * (c.leadX s * c.trailZ s - c.leadZ s * c.xi s) := by
  have a : D[c.leadZ] s = _ := ((c.ampSong.dif s).mul (c.leadYSong.dif s)).difZ
  have b : D[c.trailZ] s = _ := ((c.ampSong.dif s).mul (c.pendSong.dif s)).difZ
  rw [a,b,leadZ,trailZ]
  have e : c.leadY s = c.Y s + c.tint * c.pend s := rfl
  karith [congrArg (c.pend s * ·) (c.leadY_rate s),
          congrArg (c.leadY s * ·) (c.pendRate s),
          e, congrArg ((c.leadX s*c.pend s - c.leadY s*c.xi s)* ·) (c.turn_eq s)]

theorem change₀ : (c.ideal s).change (c.point s) 0 0 =
    2 * (c.covX s * c.leadX s + c.covZ s * c.leadZ s) := by
  rw [← (((c.rotor_rate s).apply 0).apply 0).difZ,funext c.rotor₀]
  have a := c.leadXSong.dif s
  have b := c.leadZSong.dif s
  rw [((a.mul a).add (b.mul b)).difZ,covX,covZ]
  ring

theorem change₁ : (c.ideal s).change (c.point s) 0 1 =
    2 * (c.covX s * c.xi s + c.covZ s * c.trailZ s) := by
  rw [← (((c.rotor_rate s).apply 0).apply 1).difZ,funext c.rotor₁,
      (((c.leadXSong.dif s).mul (c.xiSong.dif s)).add
       ((c.leadZSong.dif s).mul (c.trailZSong.dif s))).difZ,covX,covZ]
  karith [c.leadX_flux s,c.leadZ_flux s]

def area2 (s : K) := c.xi s * c.Y s - c.pend s * c.X s

def torque (s : K) :=
  c.leadX s * D[c.leadZ] s - c.leadZ s * D[c.leadX] s +
    c.turn s * (c.leadX s ^ 2 + c.leadZ s ^ 2)

theorem area_eq : c.area2 s = c.stepY s * c.xi s := by
  rw [area2,stepY,← c.stepX_xi]
  ring

theorem panel_det : (c.panel s).det = -(c.amp s * c.area2 s) := by
  simp [panel,leadX,trailZ,leadZ,leadY,area2]
  ring

theorem torque_eq :
    c.torque s = c.leadX s * c.covZ s - c.leadZ s * c.covX s := by
  rw [torque,covX,covZ]
  ring

/-- Identification of the two torque diagnostics. -/
theorem rotor_score :
    (c.ideal s).score (c.point s) = 2 * (c.amp s * c.area2 s) * (-c.torque s) := by
  change Chirp.numerator (c.rotor s) _ = _
  have d : c.amp s * c.area2 s =
      -(c.leadX s * c.trailZ s - c.xi s * c.leadZ s) := by
    simpa [panel] using (neg_eq_iff_eq_neg.mp (c.panel_det s).symm)
  rw [Chirp.numerator,c.rotor₀,c.rotor₁,c.change₀,c.change₁,d,c.torque_eq]
  ring

/-! ## Half and short tests -/

abbrev reach := Fly.range c.h c.m

def Orbit (s : K) := |s - c.hinge| ≤ c.reach

theorem hinge_eq : c.hinge = (c.m.leg false).hinge := rfl

theorem mark_eq : c.d.shiftMark = if c.m = .long then -2/5 else 0 := rfl

private theorem short_test (hs : c.m ≠ .long) (h : c.Orbit s) :
    1/100 ≤ Half.Short.area c.plane c.hinge s ∧
      Half.Short.torque c.plane c.hinge s ≤ -(1/100) := by
  have t := c.echo.short rfl _ c.pole.quiet
  rw [Orbit,c.hinge_eq,reach] at h
  rw [c.hinge_eq]
  revert hs h
  cases c.m
  · exact fun _ => t.1 s
  · exact fun _ => t.2 s
  · intro z; cases z rfl

private theorem short_id (hs : c.m ≠ .long) :
    c.area2 s = Half.Short.area c.plane c.hinge s ∧
      c.torque s = Half.Short.torque c.plane c.hinge s := by
  have a : c.pend s = Half.Short.shift c.plane c.hinge s := by
    rw [pend,c.mark_eq,ite_eq_right hs,zero_add]
    rfl
  have x : c.leadX = c.X := by ext; simp [leadX,tint,hs]
  have z : c.leadZ = Half.Short.z c.plane c.hinge := by
    ext
    rw [leadZ,leadY,tint,ite_eq_right hs,zero_mul,add_zero]
    rfl
  rw [area2,a,torque,x,z]
  exact ⟨rfl,rfl⟩

private theorem long_id (hs : c.m = .long) :
    c.area2 s = Half.area c.plane c.hinge s ∧
      c.torque s = Half.torque c.plane c.hinge s := by
  have a (t) : c.pend t = Half.shift c.plane c.hinge t := by
    rw [pend,c.mark_eq,ite_eq_left hs]
    rfl
  have e (w) : c.tint * w = w / 5 := by rw [tint,ite_eq_left hs];ring
  have x : c.leadX = Half.x c.plane c.hinge := by ext; rw [leadX,e]; rfl
  have z : c.leadZ = Half.z c.plane c.hinge := by ext; rw [leadZ,leadY,e,a]; rfl
  rw [area2,a,torque,x,z]
  exact ⟨rfl,rfl⟩

theorem test (h : c.Orbit s) :
    1/100 ≤ c.area2 s ∧ c.torque s ≤ -(1/100) := by
  by_cases hs : c.m = .long
  · rcases c.long_id s hs with ⟨a,b⟩
    rw [Orbit,c.hinge_eq,reach,hs] at h
    rw [a,b,c.hinge_eq,hs]
    exact (c.echo.half _ c.pole.quiet).1 s h
  · rcases c.short_id s hs with ⟨a,b⟩
    rw [a,b]
    exact c.short_test s hs h

private theorem four : K.pi ≤ 4 := by
  simpa only [K.pi,map_ofNat] using K.real_strictMono.monotone Real.pi_le_four

theorem hinge_bound : |c.hinge| ≤ 4 := by
  rw [c.hinge_eq]
  cases c.m <;> rw [Model.leg,Leg.hinge] <;> pairlift [K.pi_pos,four]

theorem reach_bound : c.reach ≤ 2 := by
  rw [reach]
  cases c.m <;> rw [Fly.range]
  · karith [c.echo.regular.offR.2]
  · karith [c.echo.regular.offL.2]
  · karith [four]

/-! ## Ordinary-real bounds -/

theorem beam {v} (h : |v| ≤ Cap.limit) : c.R.OK 0 v :=
  c.R.ok_abs 0 (h.trans c.cap)

theorem xiR : c.R.Box 0 (c.xi s) := c.planeξ s
theorem ampR : c.R.Box 0 (c.amp s) := c.planeA s
theorem K₀R : c.R.Box 0 c.K₀ := c.xiR c.hinge
theorem oscR : c.R.Box 0 (c.osc s) := c.slimBox (c.plane_bound.ρ s)
theorem xiDR : c.R.OK 0 (D[c.xi] s) := c.beam (c.plane_bound.ξ' s)

theorem XR : c.R.OK 2 (c.X s) :=
  ((c.oscR c.hinge).ok.mul (c.oscR s).ok).mul (c.R.unit_abs (K.abs_sin_le_one _))

theorem XDR : c.R.OK 3 (D[c.X] s) := by
  rw [c.radial_d]
  dsimp only
  rw [div_eq_mul_inv]
  have o : c.R.OK 0 (D[c.osc] s) := c.beam (c.plane_bound.ρ' s)
  exact (c.oscR c.hinge).ok.mul ((o.mul (c.R.unit_abs (K.abs_sin_le_one _))).add
    ((c.R.unit_abs (K.abs_cos_le_one _)).mul (c.oscR s).inv.ok))

theorem YR : c.R.OK 5 (c.Y s) :=
  ((c.xiR s).ok.mul (c.XDR s)).sub ((c.xiDR s).mul (c.XR s))

theorem stepXR : c.R.OK 3 (c.stepX s) := by
  rw [stepX,div_eq_mul_inv]
  exact (c.XR s).mul (c.xiR s).inv.ok

theorem tuningR : c.R.OK 0 c.tuning := by
  refine .matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact c.tint_ok
  · exact c.R.one
  · exact c.K₀R.ok
  · exact c.R.ok_zero

theorem centR : c.R.Box 0 (1/100) := c.R.box_const _

namespace Orbit

variable {c s} (h : c.Orbit s)
include h

theorem bound : |s| ≤ 8 :=
  by unfold Orbit at h; pairlift [h,c.hinge_bound,c.reach_bound]

theorem pendR : c.R.OK 2 (c.pend s) :=
  (c.mark.add (c.beam (c.plane_bound.W h.bound))).sub
    (c.beam (c.plane_bound.W (c.hinge_bound.trans (by norm_num))))

theorem heartR :
    c.R.Jet 0 s s 1 1 50 c.heart c.heart := by
  have a : c.R.Jet 0 s s 1 1 0 c.amp c.amp :=
    ⟨c.ampSong.hol _, c.ampSong.hol _, (c.ampR s).ok.self, (c.beam (c.plane_bound.A' s)).self⟩
  have x : c.R.Jet 0 s s 1 1 0 c.xi c.xi :=
    ⟨c.xiSong.hol _, c.xiSong.hol _, (c.xiR s).ok.self, (c.xiDR s).self⟩
  have j : c.R.Jet 0 s s 1 1 2 c.pend c.pend := by
    refine ⟨c.pendSong.hol _,c.pendSong.hol _,h.pendR.self,?_⟩
    rw [c.pend_dif]
    exact (c.beam (c.plane_bound.W' s)).self.up
  refine .matrix fun i k => ?_
  fin_cases i <;> fin_cases k
  · exact (x.sq.add (a.sq.mul j.sq)).up
  · exact (a.sq.mul j).up
  · exact (a.sq.mul j).up
  · exact a.sq.up

theorem stepYR : c.R.OK 6 (c.stepY s) :=
  (c.YR s).sub ((c.stepXR s).mul h.pendR)

theorem pointR : c.R.OK 50 (c.point s) := by
  have v : c.R.OK 6 ![c.stepX s,c.stepY s] :=
    .pi (by intro i;fin_cases i;exact (c.stepXR s).up; exact h.stepYR)
  exact (c.K₀R.inv.ok.smul v).up

theorem light : Light c.R 50 (c.ideal s) :=
  ⟨h.heartR.val.lft.pair (h.heartR.der.lft.pair c.tuningR),
    (c.heart_box s).up⟩

theorem areaR : c.R.Box 7 (c.area2 s) := by
  have a : c.R.OK 7 (c.area2 s) := by
    rw [c.area_eq]; exact h.stepYR.mul (c.xiR s).ok
  exact c.centR.trap a (c.test s h).1

theorem ratioR : c.R.Box 9 (c.point s 1) := by
  have b := h.areaR.div (c.xiR s)
  rw [c.area_eq, mul_div_cancel_right₀ _ (c.xnz _)] at b
  exact c.K₀R.inv.mul b

theorem detR : c.R.Box 9 (c.rotor s).det := by
  rw [c.rotor_eq, Matrix.det_mul,Matrix.det_transpose,c.panel_det,neg_mul_neg,← sq]
  exact ((c.ampR s).mul h.areaR).sq

theorem formR : c.R.OK 70 (c.rotor s) :=
  (h.light.same h.pointR).form.lft

theorem firstR : c.R.Box 100 (c.rotor s 0 0) := by
  have nn : 0 ≤ c.rotor s 0 0 := by
    rw [c.rotor₀]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have e : c.rotor s 1 0 = c.rotor s 0 1 := by
    rw [c.rotor_eq]
    exact (Matrix.isSymm_transpose_mul_self _).apply _ _
  have b : c.R.Box 70 (c.R 70) :=
    ⟨(one_div_le_one_div_of_le zero_lt_one (c.R.large 70)).trans
        ((one_div_one (G := K)).trans_le (c.R.large 70)),le_rfl⟩
  have ineq : (c.rotor s).det / c.R 70 ≤ c.rotor s 0 0 := by
    rw [div_le_iff₀ b.pos, Matrix.det_fin_two,e]
    exact (sub_le_self _ (mul_self_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h.formR.entry 1 1).ab) nn)
  exact ((h.detR.div b).trap (h.formR.entry 0 0) ineq).up

theorem spinR : c.R.Box 500 ((c.ideal s).score (c.point s)) := by
  have z := (c.R.box_const 2).mul ((c.ampR s).mul h.areaR)
  refine ((z.mul c.centR).trap (h.light.same h.pointR).score.lft ?_).up
  rw [c.rotor_score]
  exact mul_le_mul_of_nonneg_left (by karith [(c.test s h).2]) z.pos.le

theorem strict : Seal c.R 500 (c.ideal s) (c.point s) :=
  ⟨h.light.up,h.pointR.up,h.ratioR.up,h.detR.up,h.firstR.up,h.spinR⟩

end Orbit

/-! ## The ideal ticket -/

def frozen (t : K) : Ticket :=
  ⟨t,fun u => c.ideal (c.angle (t*u)), fun u => c.point (c.angle (t*u))⟩

variable {t : K}

theorem frozen_run (ht : |t| ≤ c.reach) : c.Runs (c.frozen t) := by
  constructor
  · exact c.R.const t (ht.trans (c.reach_bound.trans (by norm_num)))
  · change c.point (c.hinge + t * 0) = _
    rw [mul_zero,add_zero,c.point_zero]
  · exact c.point_lifts.comp ((LiftsOn.const _).add ((LiftsOn.const t).mul .id))
      (mapsTo_univ ..)
  · intro u _
    have d : HasDifZ (fun v => c.angle (t*v)) u 1 t :=
      ((HasDifZ.const _).add ((HasDifZ.const t).mul .id)).congr_value (by ring)
    refine (d.comp (c.point_hol _)).congr_value ?_
    have a := c.point_hol (c.angle (t*u))
    have p := a.difZ_dir_smul t (1 : K)
    rw [smul_eq_mul,mul_one,(c.point_rate _).difZ] at p
    exact p

theorem frozen_win (ht : |t| ≤ c.reach) : c.Wins 500 (c.frozen t) := by
  intro u hu
  have h : c.Orbit (c.angle (t*u)) := by
    rw [Orbit,angle,add_sub_cancel_left,abs_mul,abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans ht
  exact h.strict

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Tower

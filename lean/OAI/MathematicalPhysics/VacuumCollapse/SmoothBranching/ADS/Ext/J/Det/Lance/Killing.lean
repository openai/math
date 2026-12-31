module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder.PolySolver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldSleeve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMALedger

/-!
# A Killing field moving oscillator levels

An isometry direction of the plane metric realizes a simultaneous
oscillator ladder identity on the cubic action. We construct a
complex Killing field from an elementary solution of the
transverse Jacobi equation. Its action lowers a level on positive
charge waves and raises on negative charge ones; the auxiliary
components follow automatically by the light gauge reconstruction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Mode Mode.Ladder
open scoped Matrix ComplexConjugate

variable [Zoom]

def turnPhase (p : Plane) (t : K) := KC.phase (p.ψ t)

def R (p : Plane) (t : K) := turnPhase p t * p.ρ t

def V (p : Plane) (t : K) := turnPhase p t * (difZ p.ρ t 1 + KC.I / p.ρ t)

def T (p : Plane) (t : K) := V p t * p.ξ t - R p t * difZ p.ξ t 1

/-- Complex Killing field with twist Φ. -/
def Z (p : Plane) : Wind :=
  fun X => ![T p (X 3), -(V p (X 3) * X 2), R p (X 3), 0]

namespace Killing

variable [Request] [Design] [Forecast]
variable (g : Setup) [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory]

variable [ElemTheory] (t : K)

omit [TransferTheory] [FilterTheory] in
theorem dPhase : HasDifZ (turnPhase g.p) t 1 (turnPhase g.p t * KC.I / (g.p.ρ t) ^ 2) := by
  have h := (g.calculus.ψ_uniform.holAt t).hasDifZ 1
  rw [g.calculus.ψ_dif] at h
  unfold turnPhase
  simpa [div_eq_mul_inv] using h.phase

omit [TransferTheory] [FilterTheory] in
theorem dR : HasDifZ (R g.p) t 1 (V g.p t) := by
  have h := (g.hp.ρ_pos t).ne'
  refine dv ((dPhase g t).mul (ofK_dv ((g.seedρ.wide.holAt t).hasDifZ 1))) ?_
  unfold V
  field_simp
  ring

theorem dV : HasDifZ (V g.p) t 1 (-R g.p t * g.p.k t) := by
  have h := (g.hp.ρ_pos t).ne'
  have a := ofK_dv ((g.seedρ.wide.holAt t).hasDifZ 1)
  have b := (g.seedρ'.wide.holAt t).hasDifZ 1
  rw [eq_sub_of_add_eq (g.hp.width t)] at b
  refine dv ((dPhase g t).mul ((ofK_dv b).add
    ((HasDifZ.const KC.I).div a (by simpa)))) ?_
  unfold R
  push_cast
  have hc : (g.p.ρ t : KC) ≠ 0 := by simpa
  field_simp
  linear_combination turnPhase g.p t * KC.I_sq

theorem dT : HasDifZ (T g.p) t 1 (-R g.p t * g.p.f t) := by
  have a := ofK_dv ((g.seedξ.wide.holAt t).hasDifZ 1)
  have b := (g.seedξ'.wide.holAt t).hasDifZ 1
  rw [eq_sub_of_add_eq (g.hp.center t)] at b
  refine dv (((dV g t).mul a).sub ((dR g t).mul (ofK_dv b))) ?_
  push_cast
  ring

section
variable [IntegrationTheory]

omit [TransferTheory] [FilterTheory] in
theorem threadR : Thread g g.p.Φ 0 (R g.p) := by
  have u : Thread g g.p.Φ 0 (turnPhase g.p) := by
    rw [show turnPhase g.p = spinWave g.p 0 1 by funext; simp [spinWave, phase, turnPhase]]
    simpa [phaseTwist] using g.spinWave (j := 0) .zero 1
  exact u.mul0 g.seedρ.thread

theorem threadV : Thread g g.p.Φ 1 (V g.p) :=
  (threadR g).dif.cong fun _ => (dR g _).difZ

theorem threadT : Thread g g.p.Φ 1 (T g.p) :=
  ((threadV g).mul0 g.seedξ.thread).sub
    (((threadR g).mono (by decide)).mul0 g.seedξ'.thread)

theorem reg : Reg (Z g.p) := by
  apply Reg.pi
  intro i
  fin_cases i
  · exact angle_reg (threadT g).reg
  · exact ((angle_reg (threadV g).reg).mul (Reg.ofK (Reg.id.apply 2))).neg
  · exact angle_reg (threadR g).reg
  · exact .const 0

theorem flo : Flo (mute g.p.Φ) (Z g.p) := by
  apply Flo.pi
  intro i
  fin_cases i
  · exact (threadT g).flo
  · intro X y u k hk
    have h := (threadV g).flo X y u k hk
    change -(V _ _ * _) = _ • -(V _ _ * _)
    beta_reduce at h; rw [h]
    simp [shift4, mul_assoc]
  · exact (threadR g).flo
  · exact .zero

end

variable (X : K4)

omit [Request] [Design] [Forecast] [PlaneTheory] [ArcTheory]
  [TransferTheory] [FilterTheory] [ElemTheory] in
theorem angle_deriv {f : K → KC} {a} (h : HasDifZ f (X 3) 1 a) (i : Fin 4) :
    HasDifZ (fun Y : K4 => f (Y 3)) X (Pi.single i 1) (if 3 = i then a else 0) := by
  split
  · subst i; exact h.congr_line (.of_forall fun _ => by simp)
  · exact (HasDifZ.const (x := X) (v := Pi.single i 1) (f (X 3))).congr_line
      (.of_forall fun _ => by simp [*])

theorem deriv (i : Fin 4) :
    EE.Spot.dv (Z g.p) X i =
    ![if 3 = i then -R g.p (X 3) * g.p.f (X 3) else 0,
      -((if 3 = i then -R g.p (X 3) * g.p.k (X 3) else 0) * X 2 +
          V g.p (X 3)* ((Pi.single i 1 : K4) 2)),
      if 3 = i then V g.p (X 3) else 0,
      0] := by
  funext j
  fin_cases j
  · exact (angle_deriv X (dT g _) i).difZ
  · exact ((angle_deriv X (dV g _) i).mul (ofK_dv (HasDifZ.id.apply 2))).neg.difZ
  · exact (angle_deriv X (dR g _) i).difZ
  · exact difZ_const _ _ _

theorem horizontal : Horizontal (Z g.p) := by
  intro j X
  change EE.Spot.dv (Z g.p) X 1 j = _
  rw [deriv g]
  fin_cases j <;> simp

theorem deriv_screen {i} (hi : i ≠ 3) {j} (hj : j ≠ 1) :
    EE.Spot.dv (Z g.p) X i j = 0 := by
  rw [deriv g]
  fin_cases j <;> simp_all [Ne.symm hi]

end Killing

/-- Derivatives of metric coefficients other than in the angle. -/
theorem metric_deriv (p : Plane) (X : K4) (k : Fin 4) (hk : 3 ≠ k) :
    let x' := (Pi.single k 1 : K4) 2
    let y := p.B (X 3) * x'
    EE.Spot.dm p.rest.gc X k =
      (!![(0 : K), 0, 0, y; 0, 0, 0, 0; 0, 0, 0, 0;
        y, 0, 0, p.C (X 3) * (x' * X 2 + X 2 * x')]).map KC.ofK := by
  dsimp only
  ext i j : 1
  rw [Matrix.map_apply]
  refine (ofK_dv (f := fun Y => p.metric Y i j) (x := X) (v := Pi.single k 1) ?_).difZ
  have a (f : K → K) : HasDifZ (fun Y : K4 => f (Y 3)) X (Pi.single k 1) 0 :=
    (HasDifZ.const (x := X) (v := Pi.single k 1) (f (X 3))).congr_line
      (.of_forall fun _ => by simp [hk])
  have x := (HasDifZ.id (x := X) (v := Pi.single k 1)).apply 2
  have b := (a p.B).mul x
  have c := (a p.C).mul (x.mul x)
  fin_cases i <;> fin_cases j <;> simp [Plane.metric, sq] <;> try exact .const _
  · exact a (fun t => p.A t * p.A t)
  · simpa using b
  · simpa using b
  · simpa using c

variable [Request] [Design] [Forecast] [PlaneTheory] [ArcTheory] [TransferTheory]
  [FilterTheory] [ElemTheory]

theorem Killing.kills (g : Setup) : EE.Spot.lieCov (Z g.p) g.p.rest.gc = 0 := by
  funext X
  have ha : (g.p.A (X 3) : KC) ≠ 0 := by simpa using (g.hp.A_pos _).ne'
  have m : g.p.rest.gc X = (g.p.metric X).map KC.ofK := rfl
  apply Matrix.ext
  simp only [EE.Spot.lieCov, EE.lieCov, Matrix.of_apply, Fin.sum_univ_four,
    metric_deriv _ _ 0 (by decide), metric_deriv _ _ 1 (by decide),
    metric_deriv _ _ 2 (by decide), Killing.deriv g, m, Plane.metric]
  apply Plane.byFour <;> apply Plane.byFour <;>
    simp [Plane.getFour, Z, Plane.f, Plane.k]
  all_goals field_simp; ring

end

section
open ZoomCalc Mode Mode.Ladder
open scoped Matrix ComplexConjugate

variable [Zoom]

/-- A wave satisfying the plane equation. -/
structure OnShell (p : Plane) (l : Label) (u : MF) : Prop where
  prof : Profile l u
  light : Light u
  eqn : keepOff 1 (p.rest.L u) = 0

namespace OnShell

variable {p : Plane} {l : Label} {u v : MF}

theorem wear (h : OnShell p l u) : Wear l u := ⟨h.prof.reg, h.prof.flo, h.light.sym⟩

theorem ext (laws : p.LightLaws l) (hu : OnShell p l u) (hv : OnShell p l v)
    (e : ∀ X i j, i ≠ 3 → j ≠ 3 → u X i j = v X i j) :
    u = v := by
  have ce (σ : K) : p.component σ u = p.component σ v := by
    funext X
    unfold Plane.component EE.pair
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : i = 3
    · simp [hi, Plane.circ, Plane.pol]
    by_cases hj : j = 3
    · simp [hj, Plane.circ, Plane.pol]
    rw [e X i j hi hj]
  have r {u} (h : OnShell p l u) :=
    (laws.recover .zero .zero h.prof h.light (r := 0) (v := 0) (by
      rw [add_zero, h.eqn]; funext X; simp [Plane.toneDen])).1
  exact (r hu).trans (by rw [ce, ce]; exact (r hv).symm)

variable [ProfileTheory]

theorem zero (valid : p.rest.Valid) : OnShell p l 0 :=
  ⟨.zero, .zero, by rw [valid.field.L_zero, keepOff_zero]⟩

theorem smul (valid : p.rest.Valid) (h : OnShell p l u) (b : KC) :
    OnShell p l (b • u) :=
  ⟨h.prof.const_smul _, h.light.const_smul _, by
    rw [valid.field.L_smul h.prof.reg, keepOff_smul, h.eqn, smul_zero]⟩

theorem kill [GaugeTheory] (valid : p.rest.Valid)
    {z : Wind} (hz : Reg z) {m} (fz : Flo m z) (horizontal : Horizontal z)
    (kills : EE.Spot.lieCov z p.rest.gc = 0) (h : OnShell p l u) :
    OnShell p (m + l) (EE.Spot.lieCov z u) := by
  have rules := GaugeTheory.lie hz
  have w := rules.wear fz h.wear
  refine ⟨⟨w.reg, ?_, w.flo⟩, rules.light horizontal h.prof.reg h.light, ?_⟩
  · refine h.prof.short.jet4.mono fun X e => ?_
    have u0 (i j) : u X i j = 0 := congrFun e (.v i j)
    have dm (k i j) : EE.Spot.dm u X k i j = 0 := congrFun e (.d k i j)
    simp [EE.Spot.lieCov, EE.lieCov, u0, dm]
    rfl
  · have e := (GaugeTheory.gauge valid hz).first 0 (zero_mul _) h.prof.reg h.light.sym
    simp only [Lie, zero_smul, add_zero, kills, valid.field.D2_zero] at e
    rw [e]
    exact rules.null horizontal (valid.field.reg_L h.prof.reg) h.eqn

end OnShell

def W (p : Plane) (r : Reed) := p.wave (p.baseNote r)
def ℒ (p : Plane) (r : Reed) := (p.baseNote r).lab
def level (r : Reed) (h : K) : Reed := (r.1, r.spin, h)

theorem shell [LightTheory] {p : Plane} {w} (hp : p.Valid w)
    {r : Reed} (hr : r.Valid) (ne : r.q ≠ 0) : OnShell p (ℒ p r) (W p r) := by
  have h := (LightTheory.spectral hp).wave (n := p.baseNote r) ne hr
  have e : p.Λ (p.baseNote r) = 0 := sub_self _
  refine ⟨h.wave_profile, h.wave_light, ?_⟩
  rw [W, h.density, e, mul_zero, zero_smul]

theorem screen (p : Plane) (r : Reed) (X : K4) {i j} (hi : i ≠ 3) (hj : j ≠ 3) :
    W p r X i j = p.basis (p.baseNote r) X * Plane.circ r.spin (p.A (X 3)) i j := by
  have u {i : Fin 4} (h : i ≠ 3) : ![0, 0, 0, (1 : KC)] i = 0 := by fin_cases i <;> simp_all
  simp [W, Plane.wave, Plane.extend, EE.sym, u hi, u hj]
  exact .inl rfl

theorem level_lab (p : Plane) (r : Reed) (h : K) :
    ℒ p (level r h) = mute (|r.q| / r.q * p.Φ * (r.level - h)) + ℒ p r := by
  refine Prod.ext ((zero_add r.1).symm) ?_
  change -(p.c * r.B ^ 2 / r.q + r.spin * p.Ω + |r.q| / r.q * p.Φ * (h + 1 / 2)) = _ + p.baseKey r
  rw [Plane.baseKey]
  simp only [mute]
  ring

theorem phase_mute (p : Plane) (ne : p.Φ ≠ 0) (l : Label) (σ : K) (X : K4) :
    p.phase (mute p.Φ + l) σ X = p.ψ (X 3) + p.phase l σ X := by
  simp only [Plane.phase, Plane.tune, mute, Label.pitch, Label.q, Label.b, Label.ell, Prod.fst_add,
    Prod.snd_add, zero_add, Plane.θ]
  rw [add_assoc p.Φ, add_assoc p.Φ, add_mul, mul_div_cancel₀ _ ne]
  ring

namespace Killing

variable [Request] [Design] [Forecast] {g : Setup} (r : Row g) (X : K4)

abbrev pick := level r.r (r.height 1)

theorem lab : ℒ g.p (pick r) = mute g.p.Φ + ℒ g.p r.r := by
  rw [pick, level_lab]
  have h : r.r.level - r.height 1 = g.ε := by simp [Row.height, Row.l]
  rw [h]
  have a : |r.r.q| / r.r.q * g.p.Φ * g.ε = g.p.Φ := by
    rw [r.sign, mul_div_cancel_right₀ _ r.ne, mul_right_comm, ← sq, g.sign.sq, one_mul]
  rw [a]

variable [PlaneTheory]

theorem basis :
    turnPhase g.p (X 3) * g.p.basis (r.shifted 1) X = g.p.basis (g.p.baseNote (pick r)) X := by
  let y := Hermite.scaled r.q (r.height 1) (r.normal X) / K.sqrt (g.p.A (X 3) * g.p.ρ (X 3))
  change _ * (y • KC.phase (g.p.phase (ℒ g.p r.r) r.r.spin X)) =
    y • KC.phase (g.p.phase (ℒ g.p (pick r)) r.r.spin X)
  rw [lab, phase_mute g.p g.bounds.Φ.ne, KC.phase_add, turnPhase, KC.smul_def, KC.smul_def]
  ring

def push (f : K4 → KC) :=
  T g.p (X 3) * (KC.I * r.r.B * f X) - V g.p (X 3) * X 2 * (KC.I * r.q * f X)
    + R g.p (X 3) * Cal.D 2 f X

omit [PlaneTheory] in
theorem push_eq (f : K4 → KC) :
    push r X f = turnPhase g.p (X 3) * r.q * r.ladder 1 f X := by
  unfold push Row.ladder Row.kick Row.tilt drift Row.normal Row.y T V R
  push_cast
  have a : (g.p.ρ (X 3) : KC) ≠ 0 := by simpa using (g.hp.ρ_pos _).ne'
  have b := r.cne
  field_simp
  ring_nf
  rw [KC.I_sq]
  ring

variable [LightTheory] [ArcTheory] [ElemTheory]

abbrev factor : K := r.q * r.weight 1

theorem scalar :
    push r X (g.p.basis r.note) = factor r * g.p.basis (g.p.baseNote (pick r)) X := by
  have a : along 0 1 r.desk = 1 := ite_eq_left (by decide)
  rw [push_eq, ← r.wavelet_zero, r.ladder_wavelet _ (.inl rfl), zero_add, a, KC.ofK_one, one_mul,
    r.wavelet_eq, Pi.smul_apply, KC.smul_def, ← basis, factor, KC.ofK_mul]
  ring

variable [TransferTheory] [FilterTheory]

theorem screen_action {i j} (hi : i ≠ 3) (hj : j ≠ 3) :
    EE.Spot.lieCov (Z g.p) (W g.p r.r) X i j = factor r * W g.p (pick r) X i j := by
  have w := shell g.hp (r := r.r) r.valid r.ne
  let u := W g.p r.r
  let f := g.p.basis r.note
  let c := Plane.circ r.r.spin (g.p.A (X 3)) i j
  have s : u X i j = f X * c := screen _ _ _ hi hj
  have d : EE.Spot.dm u X 2 i j = Cal.D 2 f X * c := by
    have h := r.profile_wavelet 0
    rw [r.wavelet_zero] at h
    have h := ((h.reg.holAt X).hasDifZ (Pi.single 2 1)).mul (HasDifZ.const c)
    rw [mul_zero, add_zero] at h
    refine (h.congr_line (g := fun X => W g.p r.r X i j) (.of_forall fun t => ?_)).difZ
    rw [screen _ _ _ hi hj]
    simp only [Pi.add_apply, Pi.smul_apply]
    simp [c]
  have y : EE.Spot.dm u X 0 i j = KC.I * r.r.B * u X i j := (w.prof.flo.entry i j).D_Y X
  have a : EE.Spot.dm u X 1 i j = KC.I * r.q * u X i j := (w.prof.flo.entry i j).D_U X
  calc
    _ = ∑ k, Z g.p X k * EE.Spot.dm u X k i j := by
      rw [EE.Spot.lieCov, EE.lieCov, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases e : k = 1
      · rw [e, w.light.row, w.light.col, mul_zero, mul_zero, add_zero, add_zero]
      · rw [deriv_screen g X hi e, deriv_screen g X hj e, zero_mul, zero_mul, add_zero, add_zero]
    _ = push r X f * c := by
      rw [Fin.sum_univ_four, y, a, d, s]
      simp only [Z, Plane.getFour, push]; ring
    _ = _ := by rw [screen _ _ _ hi hj, scalar r X, mul_assoc]; rfl

variable [IntegrationTheory] [GaugeTheory] [ProfileTheory]

theorem action :
    EE.Spot.lieCov (Z g.p) (W g.p r.r) = (factor r : KC) • W g.p (pick r) := by
  have w := shell g.hp (r := r.r) r.valid r.ne
  have v := w.kill g.geometry.valid (reg g) (flo g) (horizontal g) (kills g)
  rw [← lab] at v
  have laws : g.p.LightLaws (ℒ g.p (pick r)) := (LightTheory.plane g.hp).light r.ne
  refine OnShell.ext laws v ?_ (fun X _ _ => screen_action r X)
  by_cases h : r.weight 1 = 0
  · rw [factor, h, mul_zero, KC.ofK_zero, zero_smul]
    exact .zero g.geometry.valid
  · exact (shell g.hp (r := pick r) ⟨r.valid.spin, r.height_int 1, r.height_nonneg h⟩ r.ne).smul
      g.geometry.valid _

end Killing

variable [Request] [Design] [Forecast]

theorem Killing.factor_eq {g : Setup} (r : Row g) :
    factor r = g.ε * K.sqrt (|r.q| * (2 * r.l + 1 - g.ε)) := by
  have e := r.weight_out (m := 0) (.inl rfl) (by decide)
  rw [zero_add, r.weight_zero, one_mul, Row.factor, r.radicand_eq, r.height_zero,
    Int.cast_one, mul_one] at e
  have a (z : K) : |r.q| * z = |r.q| ^ 2 * (z / |r.q|) := by
    have := r.ne
    field_simp
  rw [factor, e, a, K.sqrt_mul (by positivity), K.sqrt_sq (abs_nonneg _), ← mul_assoc, r.sign_abs]

variable [PlaneTheory] [LightTheory] [ProfileTheory] [GaugeTheory]
  [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable {s : Stage} (hs : s.Valid) {r : Reed}
include hs

theorem lower (hr : s.TestReed r) (hq : 0 < r.q) :
    EE.Spot.lieCov (Z s.toPlane) (W s.toPlane r) =
      (K.sqrt (r.q * (2 * r.level)) : KC) • W s.toPlane (level r (r.level - 1)) := by
  let g : Setup := ⟨s, hs, 1, r.spin, .one, hr.valid.spin, False⟩
  let a : Row g := ⟨r, hr, rfl, (abs_of_pos hq).trans (one_mul _).symm⟩
  have e := Killing.action a
  rw [Killing.factor_eq, Killing.pick, Row.height, Int.cast_one, mul_one] at e
  simpa only [a, g, Row.q, add_sub_cancel_right, abs_of_pos hq, one_mul] using e

theorem raise (hr : s.TestReed r) (hq : r.q < 0) :
    EE.Spot.lieCov (Z s.toPlane) (W s.toPlane r) =
      (-(K.sqrt ((-r.q) * (2 * (r.level + 1)))) : KC) • W s.toPlane (level r (r.level + 1)) := by
  let g : Setup := ⟨s, hs, -1, r.spin, .inr rfl, hr.valid.spin, False⟩
  let a : Row g := ⟨r, hr, rfl, (abs_of_neg hq).trans (neg_one_mul _).symm⟩
  have e := Killing.action a
  rw [Killing.factor_eq, Killing.pick, Row.height, Int.cast_one, mul_one] at e
  rw [show 2 * (r.level + 1) = 2 * r.level + 1 + 1 by ring]
  simpa only [a, g, Row.q, sub_neg_eq_add, abs_of_neg hq, neg_one_mul, KC.ofK_neg] using e

end

/-! ## Ward recurrence -/

section

open ZoomCalc Mode Mode.Ladder
open scoped Matrix ComplexConjugate

variable [Zoom]

section

variable [ProfileTheory] {G : Rest} (valid : G.Valid)
include valid

theorem trio_first {c : KC} {u : MF} (hu : Reg (c • u)) (v w : MF) :
    G.trio (c • u) v w = c * G.trio u v w := by
  unfold Rest.trio
  by_cases hc : c = 0
  · rw [hc, zero_smul, valid.field.D2_zero, couple_zero_right, zero_mul]
  have h := hu.const_smul c⁻¹
  rw [inv_smul_smul₀ hc] at h
  rw [valid.field.D2_smul h, couple_smul_right]

theorem trio_second {c : KC} {v : MF} (hv : Reg (c • v)) (u w : MF) :
    G.trio u (c • v) w = c * G.trio u v w := by
  unfold Rest.trio
  rw [valid.field.D2_comm, valid.field.D2_comm u v]
  exact trio_first valid hv u w

theorem trio_scale {u v} (hu : Reg u) (hv : Reg v) (w : MF) (a b c : KC) :
    G.trio (a • u) (b • v) (c • w) = a * b * c * G.trio u v w := by
  rw [trio_first valid (hu.const_smul a), trio_second valid (hv.const_smul b)]
  unfold Rest.trio
  rw [couple_smul_left]
  ring

end

variable [ProfileTheory] [GaugeTheory] [IntegrationTheory] [GenericTheory]

theorem ward {p : Plane} (valid : p.rest.Valid)
    {z : Wind} (hz : Reg z) {m} (fz : Flo m z) (kills : EE.Spot.lieCov z p.rest.gc = 0)
    {l l' n u v w} (hu : OnShell p l u) (hv : OnShell p l' v) (hw : OnShell p n w)
    (balance : n + (l + l') + m = 0)
    {a b c : KC} {u' v' w' : MF}
    (eu : EE.Spot.lieCov z u = a • u')
    (ev : EE.Spot.lieCov z v = b • v')
    (ew : EE.Spot.lieCov z w = c • w') :
    a * p.rest.trio u' v w + b * p.rest.trio u v' w + c * p.rest.trio u v w' = 0 := by
  have k := (GaugeTheory.gauge valid hz).killing kills hu.prof.reg hv.prof.reg
    hu.light.sym hv.light.sym
  have d : Profile (l + l') (p.rest.D2 u v) :=
    ⟨valid.field.reg_D2 hu.prof.reg hv.prof.reg, valid.field.short_D2 hu.prof.reg hu.prof.short v,
     valid.field.flo_D2 hu.prof.reg hv.prof.reg hu.prof.flo hv.prof.flo⟩
  have r := GaugeTheory.lie hz
  rw [← trio_first valid (show Reg (a • u') by rw [← eu]; exact (r.wear fz hu.wear).reg),
    ← trio_second valid (show Reg (b • v') by rw [← ev]; exact (r.wear fz hv.wear).reg)]
  unfold Rest.trio
  rw [← couple_smul_left, ← ew, ← eu, ← ev, ← couple_add_right, k, add_comm]
  have e := congrArg pave (r.dual hw.prof.reg d.reg)
  unfold divProduct at e
  rw [pave_sum] at e
  unfold couple
  rw [← pave_add]
  refine e.trans (Finset.sum_eq_zero (fun i _ => ?_))
  have h := (hw.prof.eePair d).mul_flo (fz.apply i) (hz.apply i)
  rw [balance] at h
  exact h.pave_D i

variable [Request] [Design] [Forecast] [PlaneTheory] [LightTheory]
  [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]

theorem step {s : Stage} (hs : s.Valid) {u v w : Reed}
    (hu : s.TestReed u) (hv : s.TestReed v) (hw : s.TestReed w)
    (qu : u.q < 0) (qv : 0 < v.q) (qw : 0 < w.q) :
    let p := s.toPlane
    let C := fun r t a => p.rest.trio (W p r) (W p t) (W p a)
    ℒ p w + (ℒ p u + ℒ p v) + mute p.Φ = 0 →
      -(K.sqrt ((-u.q) * (2 * (u.level + 1))) : KC) * C (level u (u.level + 1)) v w +
      (K.sqrt (v.q * (2 * v.level)) : KC) * C u (level v (v.level - 1)) w +
      (K.sqrt (w.q * (2 * w.level)) : KC) * C u v (level w (w.level - 1)) = 0 := by
  let g : Setup := ⟨s, hs, 1, 1, .one, .one, False⟩
  exact fun bal => ward g.geometry.valid (Killing.reg g) (Killing.flo g) (Killing.kills g)
    (shell g.hp (r := u) hu.valid qu.ne)
    (shell g.hp (r := v) hv.valid qv.ne')
    (shell g.hp (r := w) hw.valid qw.ne')
    bal (raise hs hu qu) (lower hs hv qv) (lower hs hw qw)

end

open ZoomCalc

open Set

variable [Zoom] {A R : Type} [Reps A R] {s : Set A}

/-! ## Liftability of the cubic action -/

theorem lift_coeff {f : A → Invoice.Base KC} (hf : LiftsOn f s)
    {d c : ℕ} {x : Invoice.Base KC → KC} (hx : Invoice.Coeff d c x) :
    LiftsOn (fun a => x (f a)) s := by
  induction hx with
  | atom i => exact hf.apply i
  | mono _ _ h => exact h
  | add _ _ h k => exact h.add k
  | neg _ h => exact h.neg
  | mul _ _ h k => exact h.mul k
  | _ => exact .const _

theorem lift_jet [TransferTheory] [FilterTheory] {f : A → MF}
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ univ))
    {r : ℝ} (hu : ∀ a ∈ s, UniformZ r (f a)) :
    LiftsOn (fun z : A × K4 => jet4 (f z.1) z.2) (s ×ˢ univ) := by
  have h {n : ℕ} (v : Fin n → K4) (i j : Fin 4) :
      LiftsOn (fun z : A × K4 => iterZ n (fun X => f z.1 X i j) z.2 v) (s ×ˢ univ) :=
    LiftsOn.iterZ_family (r := r) (f := fun z X => f z.1 X i j)
      ((hf.entry i j).comp (.pair (.fst (.fst .id)) (.snd .id)) (fun _ e => ⟨e.1.1, trivial⟩))
      (fun z e => ((hu z.1 e.1).entry i j).hol _) (.snd .id) (.const _)
  apply LiftsOn.pi
  intro k
  cases k with
  | v i j => exact hf.entry i j
  | d x i j => exact h ![Pi.single x 1] i j
  | dd x y i j => exact h ![Pi.single x 1, Pi.single y 1] i j

theorem lift_D2 [ProfileTheory] {G : Rest} (hG : G.Valid)
    {u v : A → MF}
    (hu : LiftsOn (fun z : A × K4 => jet4 (u z.1) z.2) (s ×ˢ univ))
    (hv : LiftsOn (fun z : A × K4 => jet4 (v z.1) z.2) (s ×ˢ univ)) :
    LiftsOn (fun z : A × K4 => G.D2 (u z.1) (v z.1) z.2) (s ×ˢ univ) := by
  have hb : LiftsOn (fun z : A × K4 => G.base z.2) (s ×ˢ univ) :=
    .pi (fun i => LiftsOn.id.snd.post (hG.field.reg_base i).lifts)
  apply LiftsOn.matrix
  intro i j
  simp only [G.expand_D2]
  exact LiftsOn.sum fun a _ => LiftsOn.sum fun b _ =>
    ((lift_coeff hb (Invoice.kernel_B a b i j).recipe).mul (hu.apply a)).mul (hv.apply b)

variable [IntegrationTheory] [GenericTheory]

theorem lift_pave {f : A → K4 → KC}
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ univ))
    {r : ℝ} (hs : ∀ a ∈ s, ∀ X, f a X ≠ 0 → Price r (X 2)) :
    LiftsOn (fun a => pave (f a)) s := by
  unfold pave
  apply LiftsOn.integralZ_finite
  refine LiftsOn.integralZ (f := fun z : A × K => fun x => f z.1 (section4 x (2 * K.pi * z.2))) ?_ ?_
  · exact hf.comp (.pair (.fst (.fst .id))
      (liftsOn_section (.snd .id) (.mul (.const _) (.snd (.fst .id)))))
      (fun _ h => ⟨h.1.1, trivial⟩)
  · obtain ⟨p, hp⟩ := exists_lt r
    refine ⟨_, (boxZ (-(mon p)) (mon p)).compact_set, subset_univ _, fun z hz _ _ e => ?_⟩
    rw [boxZ_set_k, uIcc_of_le (neg_le_self (mon_pos _).le)]
    exact abs_le.mp (price_mon_all_iff.mp (hs _ hz.1 _ e) p hp).le

theorem lift_trio [ProfileTheory] {G : Rest} (hG : G.Valid)
    {u v w : A → MF}
    (hu : LiftsOn (fun z : A × K4 => jet4 (u z.1) z.2) (s ×ˢ univ))
    (hv : LiftsOn (fun z : A × K4 => jet4 (v z.1) z.2) (s ×ˢ univ))
    (hw : LiftsOn (Function.uncurry w) (s ×ˢ univ))
    {r : ℝ} (hs : ∀ a ∈ s, ∀ X, w a X ≠ 0 → Price r (X 2)) :
    LiftsOn (fun a => G.trio (u a) (v a) (w a)) s := by
  unfold Rest.trio couple
  apply lift_pave (r := r)
  · have h := lift_D2 hG hu hv
    unfold Function.uncurry EE.pair
    exact LiftsOn.sum fun i _ => LiftsOn.sum fun j _ =>
      (hw.entry i j).mul (h.entry i j)
  · exact fun a ha X e => hs a ha X (fun hz => e (by rw [hz]; simp [EE.pair]))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance.Ground.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder.PolyAngle

/-!
# Constant coupling via a null shear

At zero daughter charge our daughter is a shear. The interaction
then reads the parent dispersion slope against the mean of the shear
coefficient. This mean has appreciable real part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Mode Mode.Ladder
open scoped Matrix ComplexConjugate

open Ground

namespace Shear
open scoped DPrice

variable [Zoom] (p : Plane)

def F (t : K) : KC := (2 : KC)⁻¹ * prim p.ground t

def wind : Wind := fun X => ![0, F p (X 3), 0, 0]

def M := mean p.ground

def wobble (t : K) := F p t - M p / 2 * t

variable [PlaneTheory] [IntegrationTheory]

section
variable {p} {w} (hp : p.Valid w)
include hp

theorem regF : Reg (F p) :=
  (Reg.const _).mul (.of_uniform (uniform_prim (PlaneTheory.calculus hp).ground_uniform))

theorem reg_wobble : Reg (wobble p) :=
  (regF hp).sub ((Reg.const _).mul Reg.id.ofK)

theorem reg : Reg (wind p) := by
  apply Reg.pi
  intro i
  fin_cases i <;> try exact .const 0
  exact angle_reg (regF hp)

theorem periodic (t j : K) (hj : IntK j) : wobble p (t + turn * j) = wobble p t := by
  have c := PlaneTheory.calculus hp
  have h := c.ground_uniform.lifts
  have step (t : K) : p.ground (t + turn) = KC.wave 0 * p.ground t := by
    simpa using c.ground_periodic t 1 .one
  rw [twist_all (reg_wobble hp).lifts (δ := 0) _ t j hj, zero_mul, KC.wave_zero, one_mul]
  intro t
  unfold wobble F M
  rw [prim_step h step, prim_turn h, KC.wave_zero, KC.ofK_add]; ring

theorem dF (t : K) : HasDifZ (F p) t 1 (p.ground t / 2) := by
  have d : HasDifZ (prim p.ground) t 1 (p.ground t) :=
    hasDifZ_primitive (PlaneTheory.calculus hp).ground_uniform.lifts (Set.subset_univ _) .univ
  exact dv ((HasDifZ.const (2 : KC)⁻¹).mul d) (by ring)

theorem deriv (X : K4) (i : Fin 4) :
    EE.Spot.dv (wind p) X i = ![0, if 3 = i then p.ground (X 3) / 2 else 0, 0, 0] := by
  funext j
  fin_cases j <;> try exact difZ_const ..
  exact (Killing.angle_deriv X (dF hp _) i).difZ

theorem horizontal : Horizontal (wind p) := by
  intro j X
  change EE.Spot.dv (wind p) X 1 j = 0
  rw [deriv hp]
  fin_cases j <;> simp

theorem metric : EE.Spot.lieCov (wind p) p.rest.gc = hum p := by
  funext X
  have m : p.rest.gc X = (p.metric X).map KC.ofK := rfl
  have d : EE.Spot.dm p.rest.gc X 1 = 0 := by
    rw [metric_deriv _ _ 1 (by decide)]
    simp
    apply Matrix.ext; apply Plane.byFour <;> apply Plane.byFour <;> exact KC.ofK_zero
  have r (j) : p.rest.gc X 1 j = e j := by fin_cases j <;> simp [m, Plane.metric, e]
  have c (i) : p.rest.gc X i 1 = e i := by fin_cases i <;> simp [m, Plane.metric, e]
  have s (i : Fin 4) : (if 3 = i then p.ground (X 3) / 2 else 0) =
      p.ground (X 3) / 2 * e i := by fin_cases i <;> simp [e]
  apply Matrix.ext
  intro i j
  simp only [EE.Spot.lieCov, EE.lieCov, Matrix.of_apply, Fin.sum_univ_four, d,
    Matrix.zero_apply, deriv hp, hum, r, c, s]
  simp [wind]
  ring

theorem action [ElemTheory] {l u} (hu : OnShell p l u) (q : l.q = (-1)) :
    EE.Spot.lieCov (wind p) u = fun X => (-(KC.I * F p (X 3))) • u X := by
  ext X i j : 2
  have d : EE.Spot.dm u X 1 i j = KC.I * l.q * u X i j :=
    (hu.prof.flo.entry i j).D_U X
  simp [EE.Spot.lieCov, EE.lieCov, Fin.sum_univ_four, deriv hp, d, q, hu.light.row, hu.light.col]
  simp [wind]
  ring

omit [IntegrationTheory] in
theorem reg_hum : Reg (hum p) := by
  have g := angle_reg (Reg.of_uniform (PlaneTheory.calculus hp).ground_uniform)
  exact Reg.matrix fun i j => (g.mul (.const (e i))).mul (.const (e j))

def rippleCoef (p : Plane) (X : K4) := -(KC.I * wobble p (X 3))

def ripple (p : Plane) (u : MF) : MF := fun X => rippleCoef p X • u X

theorem ripple_prof {l u} (hu : OnShell p l u) : Profile l (ripple p u) := by
  have r : Reg (rippleCoef p) := ((Reg.const KC.I).mul (angle_reg (reg_wobble hp))).neg
  have f : Flo 0 (rippleCoef p) := by
    intro X y v k hk
    simp [rippleCoef, shift4]
    rw [periodic hp _ _ hk]
    simp [ph, Label.b, Label.q, Label.ell]
  exact ⟨r.smul hu.prof.reg, hu.prof.short.mono (fun _ h => by rw [ripple, h, smul_zero]),
    zero_add l ▸ f.smul hu.prof.flo⟩

variable [ProfileTheory]

theorem ripple_zero {l u} (hu : OnShell p l u) :
    listen u (p.rest.L (ripple p u)) = 0 := by
  have hr : Light (ripple p u) := hu.light.smul _
  rw [(PlaneTheory.geometry hp).valid.field.listen_L hu.prof (ripple_prof hp hu) hu.light.sym hr.sym,
    ← hr.listen_keepOff_left, hu.eqn, listen_zero_left]

theorem interaction [GaugeTheory] {l u} (hu : OnShell p l u) :
    p.rest.trio u (hum p) (bar u) =
      -listen u (p.rest.L (EE.Spot.lieCov (wind p) u)) := by
  have v := (PlaneTheory.geometry hp).valid
  have h := (GaugeTheory.gauge v (reg hp)).first 0 (zero_mul _) hu.prof.reg hu.light.sym
  simp only [Lie, zero_smul, add_zero, metric hp] at h
  rw [Rest.trio, v.field.D2_comm, ← listen]
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm, ← listen_add_right, h, ← hu.light.listen_keepOff_right,
    (GaugeTheory.lie (reg hp)).null (horizontal hp) (v.field.reg_L hu.prof.reg) hu.eqn, listen_zero_right]

end

variable [ElemTheory] [ProfileTheory] [GaugeTheory] [Request] [Design] [Forecast] {s : Stage}

def sweep (s : Stage) (u : MF) : MF := fun X => (KC.I * s.ideal.t X) • u X

omit [ElemTheory] [PlaneTheory] [ProfileTheory] [GaugeTheory] [IntegrationTheory] in
theorem ideal_t (X : K4) : s.ideal.t X = s.τ * X 3 := by
  rw [Frame.t, show s.ideal.α = 0 from rfl, zero_mul, zero_mul, zero_add]; rfl

omit [ElemTheory] [PlaneTheory] [ProfileTheory] [GaugeTheory] [IntegrationTheory] in
theorem sweep_reg {u : MF} (h : Reg u) : Reg (sweep s u) := by
  unfold sweep
  simp only [ideal_t]
  exact ((Reg.const KC.I).mul ((Reg.const _).mul (Reg.id.apply 3)).ofK).smul h

variable (hs : s.Valid)
include hs

theorem listen_interaction {l u} (hu : OnShell s.toPlane l u) (q : l.q = (-1)) :
    s.rest.trio u (hum s.toPlane) (bar u) =
      M s.toPlane / (2 * s.τ) * listen u (s.rest.L (sweep s u)) := by
  let p := s.toPlane
  have hp : s.toPlane.Valid _ := hs.frame.plane
  have v := (PlaneTheory.geometry hp).valid
  let c := -(M p / (2 * s.τ))
  have dec : EE.Spot.lieCov (wind p) u =
      ripple p u + c • sweep s u := by
    rw [action hp hu q]
    funext X
    rw [Pi.add_apply, ripple, rippleCoef, Pi.smul_apply, sweep, ideal_t, smul_smul, ← add_smul]
    congr 1
    have n : (s.τ : KC) ≠ 0 := by simpa using (show s.τ ≠ 0 from hs.frame.drift.τ_pos.ne')
    simp only [wobble, c, p, KC.ofK_mul]
    field_simp; ring
  have r := sweep_reg (s := s) hu.prof.reg
  rw [interaction hp hu, dec, v.field.L_add (ripple_prof hp hu).reg (r.const_smul c),
    v.field.L_smul r, listen_add_right, ripple_zero hp hu, zero_add, listen_smul_right]
  rw [show c = -(M s.toPlane / (2 * s.τ)) from rfl, neg_mul, neg_neg]

omit hs [ElemTheory] [PlaneTheory] [ProfileTheory] [GaugeTheory] [IntegrationTheory] in
theorem sweep_null {u : MF} (h : keepOff 1 u = 0) : keepOff 1 (sweep s u) = 0 := by
  funext X
  let c := KC.I * s.ideal.t X
  change keepOff 1 (c • u) X = _
  rw [keepOff_smul, h, smul_zero]

variable [ModeTheory] [LightTheory]

theorem ideal_interaction {r : Reed} (hr : s.TestReed r) (q : r.q = (-1)) :
    let u := s.ideal.X (s.baseNote r)
    s.rest.trio u (hum s.toPlane) (bar u) = -(M s.toPlane / (2 * s.τ)) := by
  intro u
  have v : s.rest.Valid := (PlaneTheory.geometry hs.frame.plane).valid
  have hu : OnShell s.toPlane (ℒ s.toPlane r) u := by
    rw [show u = _ from StageWave.X hs hr]
    exact OnShell.smul v (Resonance.onShell hs hr) _
  have speed : listen u (s.rest.L (sweep s u) - sweep s (s.rest.L u)) =
      (s.ideal.d' (s.baseNote r) : KC) := (StageWave.play hs hr).speed
  have e : listen u (sweep s (s.rest.L u)) = 0 := by
    rw [← hu.light.listen_keepOff_right, sweep_null hu.eqn, listen_zero_right]
  rw [listen_sub_right, e, sub_zero, ← (StageWave.ideal hs hr).center,
    ((ModeTheory.ensemble hs).ideal.calibration hr).deriv, q] at speed
  rw [listen_interaction hs hu q, speed]
  simp

theorem wave_interaction {r : Reed} (hr : s.TestReed r) (q : r.q = (-1)) :
    let u := W s.toPlane r
    s.rest.trio u (hum s.toPlane) (bar u) = -M s.toPlane := by
  intro u
  have v : s.rest.Valid := (PlaneTheory.geometry hs.frame.plane).valid
  have g : Reg (hum s.toPlane) := reg_hum hs.frame.plane
  have h := ideal_interaction hs hr q
  dsimp only at h
  rw [StageWave.X hs hr, bar_smul, KC.conj_ofK, ← one_smul KC (hum s.toPlane),
    trio_scale v (Resonance.onShell hs hr).prof.reg g, mul_one, ← sq] at h
  have pos : 0 < s.τ := hs.frame.drift.τ_pos
  have a : amp s r.q ^ 2 = (2 * s.τ)⁻¹ := by
    rw [amp, q, mul_neg_one, neg_mul, abs_neg, abs_of_pos (by positivity), inv_pow, K.sq_sqrt (by positivity)]
  apply mul_left_cancel₀ (pow_ne_zero 2 (StageWave.amp_ne hs hr))
  rw [h, ← KC.ofK_pow, a]
  push_cast
  ring

omit hs [ElemTheory] [PlaneTheory] [ProfileTheory] [GaugeTheory] [IntegrationTheory]
  [ModeTheory] [LightTheory] in
theorem unit_test {σ : K} (hσ : σ = 1 ∨ σ = -1) :
    s.TestReed (index σ 1 0) := by
  refine ⟨⟨hσ, .zero, le_rfl⟩, ⟨?_, ?_, ?_⟩, .zero, ?_⟩
  · change Price _ ((1 : K) ^ 2)
    rw [one_pow]
    exact Price.one.mono (by eprice [s.weight_pos])
  · change Low _ ((1 : K) ^ 2)
    rw [one_pow]
    dprice []
  · change Price _ ((1 : K) * 0 / 1 ^ 2)
    rw [mul_zero, zero_div]
    exact .zero
  · rw [Plane.Λ_baseNote]
    exact .zero

theorem G_interaction {σ : K} (hσ : σ = 1 ∨ σ = -1) :
    s.rest.trio (bar (G s.toPlane σ 1 0)) (hum s.toPlane) (G s.toPlane σ 1 0) =
      -(k 1 : KC) ^ 2 * M s.toPlane := by
  have h := unit_test (s := s) hσ
  have u := StageWave.opp hs h
  have q : (index σ 1 0).opp.q = (-1) := by change -(1 ^ 2) = _; ring
  have hp : s.toPlane.Valid _ := hs.frame.plane
  have v := (PlaneTheory.geometry hp).valid
  have w := StageWave.W_opp hs h
  rw [wave σ 0 hp zero_lt_one, bar_smul, KC.conj_ofK, ← w, ← one_smul KC (hum s.toPlane),
    trio_scale v (Resonance.onShell hs u).prof.reg (reg_hum hp),
    ← show bar _ = _ from (congrArg bar w).trans (bar_bar _),
    wave_interaction hs u q]
  ring

end Shear

namespace Ground

variable [Zoom]

variable [IntegrationTheory] [GenericTheory]

theorem volume_lower {f : K → K} (hf : Lifts f) (nn : ∀ x, 0 ≤ f x)
    (support : ∀ x, f x ≠ 0 → Price 0 x)
    (a : K) (low : ∀ x ∈ Set.Icc (0 : K) 1, a ≤ f x) :
    a ≤ integralZ volumeZ f := by
  let r := mon (-1)
  have r1 : 1 ≤ r := by simpa using (mon_strictAnti (show (-1 : ℝ) < 0 by norm_num)).le
  have r0 : 0 ≤ r := zero_le_one.trans r1
  have e : integralZ volumeZ f = integralZ (boxZ (-r) r) f := by
    have h := neg_le_self r0
    refine volumeZ_eq_boxZ hf (fun _ => h) (fun x n => ?_)
    rw [boxZ_set_k, Set.uIcc_of_le h]
    exact abs_le.mp (price_mon_all_iff.mp (support x n) (-1) (by norm_num)).le
  have pos {u v : K} (h : u ≤ v) : 0 ≤ integralZ (boxZ u v) f := by
    have : (boxZ u v).Pos := boxZ_pos_of_le (fun _ => h)
    exact integralZ_nonneg (hf.mono (Set.subset_univ _)).integrableZ (fun x _ => nn x)
  rw [e, ← boxZ_add_k (b := 0) (hf.mono (Set.subset_univ _)),
    ← boxZ_add_k (a := 0) (b := 1) (hf.mono (Set.subset_univ _))]
  apply le_add_of_nonneg_of_le (pos (neg_nonpos.mpr r0))
  apply le_add_of_le_of_nonneg _ (pos r1)
  have le : a ≤ integralZ unitZ f := by
    calc
      _ = integralZ (unitZ : MeasureZ K) (fun _ => a) := by rw [integralZ_const, unitZ_mass, one_smul]
      _ ≤ _ := integralZ_mono ((LiftsOn.const a).integrableZ)
        (hf.mono (Set.subset_univ _)).integrableZ (unitZ_set_k.symm ▸ low)
  exact le

theorem hermite_limited [LightTheory] : Limited (Hermite.H 0 0) := by
  have h := LightTheory.hermite
  have g := (h.regular .zero le_rfl le_rfl .zero).lifts
  have n := h.zero_pos.le
  let r := K.exp (-1)
  have sh : Shadows r (Real.exp (-1)) := Shadows.one.neg.exp
  have pr := sh.pos (Real.exp_pos _)
  have e : (Hermite.H 0 0 * r) ^ 2 ≤ 1 := by
    rw [← ite_eq_left (show (0 : K) = 0 from rfl) (t := 1) (e := (0 : K)),
      ← h.orthonormal .zero le_rfl .zero le_rfl]
    apply volume_lower (g.mul g) (fun x => mul_self_nonneg _)
    · exact fun _ q => by simpa using h.short .zero le_rfl le_rfl .zero (left_ne_zero_of_mul q)
    · intro x hx
      have u : Hermite.H 0 0 * r ≤ Hermite.H 0 x := by
        conv_rhs => rw [h.ground x]
        refine mul_le_mul_of_nonneg_left (K.exp_le_exp (.of_nonpos ?_) ?_) n
        · apply neg_nonpos.mpr; positivity
        · nlinarith [hx.1, hx.2]
      rw [sq]
      exact mul_self_le_mul_self (mul_nonneg n pr.le) u
  have le : Hermite.H 0 0 * r ≤ 1 := by nlinarith
  exact (Shadows.one.div sh (Real.exp_ne_zero _)).limited.of_le n ((le_div_iff₀ pr).mpr le)

def R (p : K) := K.sqrt (1 + p ^ 2)

def parent (z : Plane) (σ : K) := G z σ 1 0
def sister (z : Plane) (σ B p : K) := G z σ (R p) (p * B)
def child (z : Plane) (B p : K) := G z (-1) p (R p * B)

/-- Real part of the model interaction. -/
def D (z : Plane) (σ B p : K) :=
  (z.rest.trio (bar (sister z σ B p)) (child z B p) (parent z σ)).re

variable [ElemTheory] [ProfileTheory] [GaugeTheory] [Request] [Design] [Forecast]
  [ModeTheory] [LightTheory] [PlaneTheory] {s : Stage}

theorem D_zero (hs : s.Valid) {σ B : K} (hσ : σ = 1 ∨ σ = -1)
    (sq : B ^ 2 = s.κ / (-s.c)) : ¬ Shadows (D s.toPlane σ B 0) 0 := by
  intro sh
  have hp : s.toPlane.Valid _ := hs.frame.plane
  rw [D, sister, parent, child, show R 0 = 1 by simp [R], zero_mul, one_mul, limit _ B sq,
    Shear.G_interaction hs hσ, ← KC.ofK_pow, ← KC.ofK_neg, KC.mul_re,
    KC.ofK_im, zero_mul, sub_zero, KC.ofK_re, k, scale, one_pow, mul_one, K.sqrt_one, one_mul] at sh
  have m : Shadows (Shear.M s.toPlane).re 0 := by
    obtain ⟨_, b⟩ := hermite_limited
    have h := (sh.neg.mul ((b.div (Shadows.ofNat 2) (by norm_num)).pow 2))
    rw [neg_zero, zero_mul] at h
    convert h using 1
    have := LightTheory.hermite.zero_pos
    field_simp
  have e : (prim s.ground turn).re = integralZ (boxZ 0 turn) (fun t => (s.ground t).re) :=
    map_integralZ _ _ KC.reₗ
  rw [prim_turn (PlaneTheory.calculus hp).ground_uniform.lifts, KC.mul_re, KC.ofK_re,
    KC.ofK_im, zero_mul, sub_zero] at e
  obtain ⟨t, a, b⟩ := (PlaneTheory.bounds hp).mean
  rw [← e] at a
  exact b (a.uniq (by simpa only [mul_zero] using! Plane.shadows_two_pi.mul m))

end Ground

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance

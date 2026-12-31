module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Ang.Angle
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Modal.Split
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Ang.Probes
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.S3.CommonEmptyPeterSine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ancient angular rigidity

Proof of `rigidity` via the scalar modal theorem `Modal.rigidity`.

* `Angle` states the angular charge properties and handles differentiation and
  regularity on the frame cover.
* `Angle.Spectral` provides spin-weighted projection to scalar potentials,
  with completeness.
* `Angle.Probes` lifts scalar probes to the joint fields, and identifies
  the constant/dipole probes.
* Here, show compatibility with the Cartesian-facing angular equations
  and with gauges. It suffices to provide a candidate global gauge
  realizing scalar gauges on all high probes. Reconstruct such a gauge
  using two recursive steps and a lowering operation via sine propagation.
  For the four low probes we appeal to charges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Ang

set_option autoImplicit false

noncomputable section

open SmoothBranching

open SmoothBranching.ADS
open scoped ContDiff

/-!
## Reduction to the scalar systems

Projecting a regular field gives the scalar equations and bounds.
Conversely, for a proposed regular gauge field, it suffices to check
that every probe gives a scalar primitive with reality.
-/

section

variable [Strip]

def readA (m : Label) : A Y →ₗ[ℝ] A Modal.CScalar where
  toFun := A.spinMap (fun s => readout m s)
  map_add' a b := funext fun i => funext fun k =>
    map_add (readout m _) (a i k) (b i k)
  map_smul' c a := funext fun i => funext fun k =>
    map_smul (readout m _) c (a i k)

def readZ (m : Label) : Z Y → Z Modal.CScalar :=
  Z.spinMap (fun s => readout m s)

variable {a : A Y}

lemma Good.nice (h : Good a) (i : Dir) (k : Slot) :
    Nice 6 (i.spin + k.spin) (a i k) :=
  ⟨h.reg i k, h.spin i k⟩

lemma Good.nice1 (h : Good a) (i : Dir) (k : Slot) :
    Nice 1 (i.spin + k.spin) (a i k) :=
  (h.nice i k).of_le (by decide)

lemma Good.read_curl (h : Good a) (m : Label) :
    (scalarOps m.ℓ).curl (readA m a) =
      W.spinMap (fun s => readout m s) (ops.curl a) :=
  ops.curl_spinMap (scalarOps m.ℓ) (readout m) a
    (fun _ _ => readout_x ..) (fun i j k => (h.nice1 j k).readout_diff m i)

theorem Good.solution (h : Good a) (m : Label) :
    Modal.Solution m.ℓ (readA m a) where
  mode i k := (h.nice1 i k).readout_zero m
  reg i k := (test_functional m _).regular
    ((h.reg i k).of_le (by decide)) (by decide)
  eqn := by
    rw [h.read_curl]
    exact h.weyl.spinMap (readout m)

lemma Good.curl_nice (h : Good a) (b : Bi) (k : Slot) :
    Nice 1 (b.spin + k.spin) (ops.curl a b k) :=
  ops.curl_mem (niceSub 1) a h.nice1 (fun i k => (h.nice1 i k).x)
    (fun i j k => Nice.diff (k := 1) ((h.nice j k).of_le (by decide)) i le_rfl (by decide))
    b k

theorem Good.estimates (h : Good a) (he : Estimates a) (m : Label) :
    Modal.Estimates m.ℓ (readA m a) where
  pb k := (test_functional m _).bdd (h.nice1 .p k).reg (he.bdd .p k)
  qb k := (test_functional m _).bdd (h.nice1 .q k).reg (he.bdd .q k)
  far := by
    obtain ⟨δ, hd, hw⟩ := he.far
    rw [h.read_curl]
    exact ⟨δ, hd, (test_functional m _).far (h.curl_nice .dp Bi.dp).reg hw⟩

omit [Strip] in
lemma mirror_dir (i : Dir) : i.mirror.spin = -i.spin := by
  cases i <;> rfl

omit [Strip] in
lemma mirror_slot (k : Slot) : k.mirror.spin = -k.spin := by
  cases k with
  | vec i => exact mirror_dir i
  | rot b => cases b <;> rfl

lemma read_sign (m : Label) (s : ℤ) (k : Slot) (f : Y) :
    readout m s (k.sign f) = k.sign (readout m s f) := by
  cases k with
  | vec _ => rfl
  | rot b => cases b <;> first | rfl | exact map_neg _ _

lemma Nice.sign {s : ℤ} {f : Y} (h : Nice 1 s f) (k : Slot) :
    Nice 1 s (k.sign f) := by
  have hn : Nice 1 s (-f) := (niceSub 1 s).neg_mem h
  cases k with
  | vec _ => exact h
  | rot b => cases b <;> first | exact h | exact hn

theorem Good.read_real (h : Good a) (m : Label) :
    A.mirror (readA m a) = star (readA m a) := by
  funext i k
  have hr : k.sign (a i.mirror k.mirror) = star (a i k) :=
    congrFun (congrFun h.real i) k
  change k.sign (readout m (i.mirror.spin + k.mirror.spin) (a i.mirror k.mirror)) =
    star (readout m (i.spin + k.spin) (a i k))
  rw [← read_sign, mirror_dir, mirror_slot, ← neg_add, hr,
    (h.nice1 i k).readout_star]

def Solves (a : A Y) (m : Label) (z : Z Modal.CScalar) : Prop :=
  Z.mirror z = star z ∧ Modal.Primitive m.ℓ (readA m a) z

theorem gauge_of_probes (h : Good a) {z : Z Y}
    (hz : ∀ k : Slot, Nice 2 k.spin (z k))
    (hp : ∀ m, Probe m → Solves a m (readZ m z)) : Gauged a z := by
  have h1 (k : Slot) : Nice 1 k.spin (z k) := (hz k).of_le (by decide)
  refine ⟨fun k => (hz k).reg, fun k => (hz k).spin, ?_, ?_⟩
  · funext k
    change k.sign (z k.mirror) = star (z k)
    have n := (h1 k.mirror).sign k
    rw [mirror_slot] at n
    apply n.ext ((h1 k).conj le_rfl)
    intro m hm
    rw [(h1 k).readout_star, read_sign, ← mirror_slot]
    exact congrFun (hp m hm).1 k
  · have eqm (m : Label) (hm : Probe m) : readA m a = readA m (ops.gauge z) :=
      (hp m hm).2.eqn.symm.trans
        (ops.gauge_spinMap (scalarOps m.ℓ) (readout m) z (fun _ => readout_x ..)
          (fun i k => (h1 k).readout_diff m i))
    funext i k
    exact (h.nice1 i k).ext
      (ops.gauge_mem (niceSub 1) z h1 (fun k => (h1 k).x)
        (fun i k => Nice.diff (k := 1) (hz k) i le_rfl (by decide)) i k)
      (fun m hm => congrFun (congrFun (eqm m hm) i) k)

omit [Strip] in
lemma slot_bound (k : Slot) : k.spin.natAbs ≤ 1 := by
  cases k with
  | vec i => cases i <;> decide
  | rot b => cases b <;> decide

/-- Reconstruction reduces to constructing regular gauge representatives
on the high probes. Low probes can then be filled in arbitrarily. -/
theorem gauge_of_high (h : Good a)
    (hp : ∀ m, Probe m → ∃ z, Solves a m z) (z : Z Y)
    (hz : ∀ k : Slot, Nice 2 k.spin (z k))
    (hhi : ∀ m, High m → Solves a m (readZ m z)) :
    ∃ z', Gauged a z' := by
  choose w hw using fun i => hp (low i) (probe_low i)
  have lift k := (hz k).patch (slot_bound k) (fun i => w i k)
    (fun i => (hw i).2.reg k) (fun i => (hw i).2.mode k)
  choose z' hn hlo hhi' using lift
  refine ⟨z', gauge_of_probes h hn (fun m hm => ?_)⟩
  rcases hm with hm|⟨i,rfl⟩
  · rw [show readZ m z' = readZ m z from funext fun k => hhi' k m hm]
    exact hhi m hm
  · rw [show readZ (low i) z' = w i from funext fun k => hlo k i]
    exact hw i

end

/-!
## Four real angular charges

Assemble the four low charges by composition with reads.
They are sphere bounded and conserved by the scalar theorem.
Vanishing allows us to invoke gauge reconstruction (passed here
as a hypothesis, discharged below).
-/

section

lemma upper {ι : Type} [Finite ι] (f : ι → ℝ) :
    ∃ C ≥ (0:ℝ), ∀ i, f i ≤ C := by
  obtain ⟨C, h⟩ := (Set.finite_range f).bddAbove
  exact ⟨max C 0, le_max_right .., fun i =>
    (h (Set.mem_range_self i)).trans (le_max_left ..)⟩

variable [Strip]

def collect (obs : Label → A Modal.CScalar →ₗ[ℝ] Scalar) :
    A Y →ₗ[ℝ] Base → V 4 where
  toFun a b i := obs (low i) (readA (low i) a) b
  map_add' a a' := by
    funext b i
    rw [map_add, map_add]
    rfl
  map_smul' c a := by
    funext b i
    rw [map_smul, map_smul]
    rfl

lemma readA_bound :
    ∃ C ≥ (0:ℝ), ∀ (a : A Y), (∀ i k, Continuous (a i k)) →
      ∀ (c : Base), ∀ M ≥ (0:ℝ), (∀ i k q, ‖a i k (c,q)‖ ≤ M) →
        ∀ j i k, ‖readA (low j) a i k c‖ ≤ C*M := by
  choose B _ hb using fun j s => (test_functional (low j) s).bound
  obtain ⟨C,hC,hu⟩ := upper (fun t : Fin 4 × Dir × Slot =>
    B t.1 (t.2.1.spin + t.2.2.spin))
  refine ⟨C,hC,fun a ha c M hM h j i k => ?_⟩
  have hc : Continuous (sky (a i k) c) :=
    (ha i k).comp (continuous_const.prodMk continuous_id')
  exact (hb j (i.spin+k.spin) _ hc M (h i k)).trans
    (mul_le_mul_of_nonneg_right (hu (j,i,k)) hM)

theorem exists_charge
    (repair : ∀ a : A Y, Good a → (∀ m, Probe m → ∃ z, Solves a m z) → ∃ z, Gauged a z) :
    ∃ obs, IsCharge obs := by
  choose obs high_zero bound main using fun m : Label => Modal.rigidity m.ℓ
  have red {a} (ha : Good a) (m) :=
    main m (readA m a) (ha.read_real m) (ha.solution m)
  refine ⟨collect obs, ?_, ?_, ?_⟩
  · intro ξ
    obtain ⟨C, hC, h⟩ := readA_bound
    choose B hb using fun i => bound (low i) ξ
    obtain ⟨D, hD, hd⟩ := upper B
    refine ⟨D*C, mul_nonneg hD hC, fun a ha c hc M hM hw => ?_⟩
    rw [mul_assoc]
    have pos := mul_nonneg hC hM
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hD pos)).mpr fun i => ?_
    exact (hb i _ c hc (C*M) (h a ha c M hM hw i)).trans
      (mul_le_mul_of_nonneg_right (hd i) pos)
  · intro a ha c c'
    exact funext fun i => (red ha (low i)).1 c c'
  · intro a ha he hz
    apply repair a ha
    intro m hm
    apply (red ha m).2 (ha.estimates he m)
    rcases hm with h|⟨i,rfl⟩
    · rw [high_zero m h]; rfl
    · exact funext fun c => congrFun (congrFun hz c) i

end

/-!
## Ability to lower on high frequencies

An angular right inversion step, stated entirely in terms of
the probes we need to match in reconstruction. No assertion on
low modes. Only the first two levels are needed since gauge slots
have weight −1, 0, 1.
-/

section

/-- Move from spin s+1 down to s matching scalar probes on all high
modes (where the forward coefficient is one). -/
def CanLower [Strip] : Prop :=
  ∀ (k : ℕ∞ω), 2 ≤ k → k ≤ ∞ →
  ∀ (s : ℤ), 0 ≤ s → s ≤ 1 → ∀ (g : Y), Nice (k+1) (s+1) g →
  ∃ f, Nice k s f ∧ ∀ m, High m → readout m s f = readout m (s+1) g

end

/-!
## High angular gauge reconstruction

For each slot we use its *outer* angular gauge equation: the p
equation for nonnegative spins, q for negative. Thus the derivative
coefficient on high probes is one. Lowering gives a recursion for
the gauge representative; the connection terms depend only on
slots of strictly larger absolute spin. So iterating twice, using
the existence of a scalar gauge on each probe to check the result,
suffices.
-/

section

def side (s : ℤ) : Dir := if 0 ≤ s then .p else .q
def bump (s : ℤ) : ℤ := (side s).spin + s

lemma bump_gt (s) : s.natAbs < (bump s).natAbs := by
  unfold bump side
  split <;> simp only [Dir.spin] <;> omega

variable [Strip]

lemma side_high (s : ℤ) (hs : s.natAbs ≤ 1) (m : Label) (hm : High m)
    (f : Modal.CScalar) :
    (scalarOps (K := ℂ) m.ℓ).diff (side s) s f = f := by
  unfold High at hm
  unfold side
  split
  · change raiseCoeff m.ℓ s • f = f
    rw [raiseCoeff_pos (by omega) (by omega), one_smul]
  · change raiseCoeff m.ℓ (-s) • f = f
    rw [raiseCoeff_pos (by omega) (by omega), one_smul]

lemma back (lower : CanLower) {k : ℕ∞ω} (hk : 2 ≤ k) (hk' : k ≤ ∞)
    {s : ℤ} (hs : s.natAbs ≤ 1) {g : Y} (ng : Nice (k+1) (bump s) g) :
    ∃ f, Nice k s f ∧ ∀ m, High m → readout m s f = readout m (bump s) g := by
  by_cases h : 0 ≤ s
  · have e : bump s = s+1 := by rw [bump, side, ite_eq_left h, Dir.spin, add_comm]
    rw [e] at ng ⊢
    exact lower k hk hk' s h (by omega) g ng
  · have e : -bump s = -s+1 := by rw [bump, side, ite_eq_right h, Dir.spin]; omega
    have hk1 : 1 ≤ k := (by decide : (1:ℕ∞ω) ≤ 2).trans hk
    have ng' := ng.conj le_add_self
    rw [e] at ng'
    obtain ⟨f,nf,hf⟩ := lower k hk hk' (-s) (by omega) (by omega) (star g) ng'
    have nf' := nf.conj hk1
    rw [neg_neg] at nf'
    refine ⟨star f, nf', fun m hm => ?_⟩
    apply star_injective
    rw [← (nf'.of_le hk1).readout_star, ← (ng.of_le le_add_self).readout_star, e, star_star]
    exact hf m hm

def Progress (a : A Y) (z z' : Z Y) : Prop :=
  ∀ (m : Label), High m → ∀ w, Solves a m w →
    ∀ k : Slot, (∀ l : Slot, l.spin = bump k.spin → readZ m z l = w l) →
      readZ m z' k = w k

variable {a : A Y}

theorem advance (lower : CanLower) (h : Good a)
    {n : ℕ∞ω} (hn : 2 ≤ n) (hn' : n+1 ≤ 6)
    (z : Z Y) (hz : ∀ k : Slot, Nice (n+1) k.spin (z k)) :
    ∃ z' : Z Y, (∀ k : Slot, Nice n k.spin (z' k)) ∧ Progress a z z' := by
  let g (k : Slot) := a (side k.spin) k - ops.conn (side k.spin) z k
  have ng (k : Slot) : Nice (n+1) (bump k.spin) (g k) :=
    ((h.nice _ _).of_le hn').sub
      (ops.conn_mem (niceSub (n+1) (bump k.spin)) (side k.spin) z k
        (fun l e => by change l.spin = bump k.spin at e; rw [← e]; exact hz l)
        (fun l e => by change l.spin = bump k.spin at e; rw [← e]; exact (hz l).x))
  have le : n ≤ ∞ := (le_self_add.trans hn').trans (by decide)
  choose z' hz' read using fun k => back lower hn le (slot_bound k) (ng k)
  refine ⟨z',hz',fun m hm w hw k he => ?_⟩
  let i := side k.spin
  have read_slot (l : Slot) (e : l.spin = bump k.spin) :
      readout m (bump k.spin) (z l) = w l := by
    rw [← e]
    exact he l e
  have c := ops.conn_map (scalarOps m.ℓ) (readout m (bump k.spin)) i z w k
    read_slot (fun l e => by rw [readout_x, read_slot l e])
  refine (read k m hm).trans ?_
  change readout m (bump k.spin) (a i k - ops.conn i z k) = w k
  rw [map_sub, c]
  change readA m a i k - _ = _
  rw [← hw.2.eqn, Ops.gauge, add_sub_cancel_right]
  exact side_high _ (slot_bound k) m hm (w k)

theorem reconstruct (lower : CanLower) (h : Good a)
    (hp : ∀ m, Probe m → ∃ z, Solves a m z) :
    ∃ z, Gauged a z := by
  obtain ⟨z₁,n₁,h₁⟩ := advance lower h (n := 3) (by decide) (by decide) 0
    (fun _ => Nice.zero)
  obtain ⟨z₂,n₂,h₂⟩ := advance lower h (n := 2) le_rfl (by decide) z₁ n₁
  refine gauge_of_high h hp z₂ n₂ (fun m hm => ?_)
  obtain ⟨w,hw⟩ := hp m (Or.inl hm)
  have e : readZ m z₂ = w := by
    funext k
    apply h₂ m hm w hw k
    intro l el
    apply h₁ m hm w hw l
    intro j ej
    have hl := bump_gt k.spin
    have hj := bump_gt l.spin
    have hb := slot_bound j
    omega
  rw [e]
  exact hw

end

/-!
## High step inversion via the spherical sine propagator

A scalar spectral multiplier inverts the step on high modes.
On S³ harmonic degree n, SB's sine propagator carries multiplier
sin((n+1)t)/(n+1). Integrating this against t cos(bt) gives the
required inverse (take b=1 or 3). We don't care about the resonant
low mode. Joint Cᵏ regularity is preserved by the averaging.
Thus no elliptic estimates or summation with derivative losses are
needed. Composing with a bare eth gives the required lowering.
-/

section
open scoped SmoothBranching.KArith

open Set MeasureTheory
open scoped Real

abbrev interval := Icc (0:ℝ) (2*π)

def weight (b t : ℝ) : ℝ :=
  4 / π * t * Real.cos (b*t)

def multiplier (b a : ℝ) : ℝ :=
  ∫ t in interval, weight b t * (Real.sin (a*t) / a)

def moment (c : ℝ) := ∫ t in interval, t * Real.sin (c*t)

lemma moment_eq (m : ℤ) (hm : (m:ℝ) ≠ 0) :
    m * moment m = -(2*π) := by
  let c : ℝ := m
  let f := fun t => Real.sin (c*t) - c*t * Real.cos (c*t)
  have d (t : ℝ) : HasDerivAt f (c^2 * (t * Real.sin (c*t))) t := by
    have u : HasDerivAt (fun t => c*t) c t := by
      simpa using (hasDerivAt_id' t).const_mul c
    have h := u.sin.sub (u.mul u.cos)
    convert h using 1; first | rfl | karith
  have fs : f (2*π) - f 0 = c * -(2*π) := by
    have e : Real.sin ((m:ℝ) * (2*π)) = 0 := by
      simpa using Real.sin_add_int_mul_two_pi 0 m
    simp only [f,c,e,Real.cos_int_mul_two_pi,mul_zero,Real.sin_zero]
    karith
  apply mul_left_cancel₀ hm
  rw [← mul_assoc, ← sq, moment, ← integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => d t) ?_).trans fs
  apply Continuous.intervalIntegrable
  exact continuous_const.mul (continuous_id'.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id')))

lemma phase_eq (b a : ℝ) (ha : a ≠ 0) :
    π * a * multiplier b a =
      2 * (moment (a+b) + moment (a-b)) := by
  have int (c : ℝ) : IntegrableOn (fun t => t * Real.sin (c*t)) interval :=
    (continuous_id'.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id'))).integrableOn_Icc
  rw [moment, moment, multiplier, ← integral_add (int _) (int _),
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  dsimp only [weight]
  rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]
  field_simp
  karith

lemma multiplier_step (s : ℤ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ℓ : ℕ) (hl : 2 ≤ ℓ) :
    multiplier (2*s+1) (↑(2*ℓ : ℕ) + 1) * step ℓ s = 1 := by
  let x : ℤ := ↑(2*ℓ : ℕ) + 1
  let y : ℤ := 2*s+1
  have xy : y < x := by dsimp only [x,y]; omega
  have hy : 0 < y := by dsimp only [y]; omega
  have hx : (x:ℝ) ≠ 0 := by exact_mod_cast (hy.trans xy).ne'
  have plus := moment_eq (x+y) (by exact_mod_cast (by omega : x+y ≠ 0))
  have minus := moment_eq (x-y) (by exact_mod_cast (by omega : x-y ≠ 0))
  rw [Int.cast_add] at plus
  rw [Int.cast_sub] at minus
  have step_xy : step ℓ s = -((x:ℝ)+y) * ((x:ℝ)-y) / 8 := by
    dsimp only [x,y, step]; push_cast; karith
  have ex : (x:ℝ) = ↑(2*ℓ : ℕ) + 1 := by dsimp only [x]; simp
  have ey : (y:ℝ) = 2*s+1 := by dsimp only [y]; simp
  rw [← ex, ← ey, step_xy]
  apply mul_left_cancel₀ (mul_ne_zero Real.pi_ne_zero hx)
  rw [← mul_assoc, phase_eq _ _ hx]
  karith [plus * ((x:ℝ)-y), minus * ((x:ℝ)+y)]

attribute [local instance] Measure.Subtype.measureSpace in
lemma project_interval {f : ℝ → Sky}
    (hf : Continuous (Function.uncurry f)) (n : ℕ) (q : S3) :
    S3.project n (fun q => ∫ t in interval, f t q) q =
      ∫ t in interval, S3.project n (f t) q := by
  let g := fun t : interval => f t
  have hg : Continuous (Function.uncurry g) :=
    hf.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hs : MeasurableSet interval := measurableSet_Icc
  let : IsFiniteMeasure (volume : Measure interval) :=
    ⟨by rw [Measure.Subtype.volume_univ hs.nullMeasurableSet]; exact isCompact_Icc.measure_lt_top⟩
  have e := S3.project_integral (μ := (volume : Measure interval)) hg n q
  have eq : (fun q => ∫ t, g t q) = (fun q => ∫ t in interval, f t q) :=
    funext fun q => integral_subtype hs (fun t => f t q)
  rw [eq] at e
  exact e.trans (integral_subtype hs (fun t => S3.project n (f t) q))

variable [Strip] {k : ℕ∞ω} {g : Y}

def wave (b : ℝ) (g : Y) (p : Point) (t : ℝ) : ℂ :=
  weight b t • S3.sine t (sky g p.1) p.2

def inverse (b : ℝ) (g : Y) (p : Point) : ℂ :=
  ∫ t in interval, wave b g p t

lemma cm_wave (hk : k ≤ ∞) (hg : Ck k g) (b : ℝ) :
    Cm (space ×ᵐ line) k (Function.uncurry (wave b g)) := by
  have fst : Cd (space ×ᵐ line) space k Prod.fst := cd_fst reg
  have snd : Cd (space ×ᵐ line) line k Prod.snd := cd_snd reg_line
  have sin := (S3.cm_sine_param (M := baseMfd) hk base_reg hg).comp
    ((fst_cd.comp fst).prodMk (snd.prodMk (snd_cd.comp fst)))
  have ht := snd.cm
  have cos := ((cm_const (y := b)).mul ht).postcomp Real.contDiff_cos
  have hw := ((cm_const (y := (4 / π))).mul ht).mul cos
  exact hw.smul sin

lemma cm_inverse (hk : k ≤ ∞) (hg : Ck k g) (b : ℝ) :
    Ck k (inverse b g) :=
  fun _ => cmAt_setIntegral_compact (M := space) (N := line)
    (f := wave b g) hk isCompact_Icc (fun _ _ => cm_wave hk hg b _)

lemma proj_inverse (hg : Ck 1 g) (b : ℝ) (c : Base) (n : ℕ) :
    proj n (sky (inverse b g) c) =
      (multiplier b (n+1) : ℂ) • proj n (sky g c) := by
  have hk : (1:ℕ∞ω) ≤ ∞ := by decide
  rw [proj_eq ((cm_inverse hk hg b).sky c).continuous, proj_eq (hg.sky c).continuous]
  let f (t : ℝ) : Sky := weight b t • S3.sine t (sky g c)
  have hf : Continuous (Function.uncurry f) :=
    (cm_wave hk hg b).continuous.comp (f := fun p : ℝ × S3 => ((c,p.2),p.1))
      ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
  funext q
  refine (project_interval hf n q).trans ?_
  have eq (t : ℝ) : S3.project n (f t) =
      (weight b t * (Real.sin ((n+1)*t) / (n+1))) • S3.project n (sky g c) := by
    dsimp only [f]
    rw [S3.project_smul, S3.sine_project (hg.sky c).continuous, smul_smul]
  simp only [eq, Pi.smul_apply]
  rw [integral_smul_const]
  exact Complex.real_smul

omit [Strip] in
lemma multiplier_spin {f g : Sky} {s : ℤ}
    (hf : Cm S3 1 f) (hg : Cm S3 1 g)
    (hw : Weight s g) (he : ∀ q, g (-q) = g q)
    (m : ℕ → ℂ) (hp : ∀ n, proj n f = m n • proj n g) :
    Weight s f ∧ ∀ q, f (-q) = f q := by
  constructor
  · have hz : Continuous (ez f) := by
      rw [ez, LinearMap.smul_apply, qgrad_eq _ hf]
      exact continuous_const.smul (S3.continuous_Qderiv hf _)
    have c : Continuous ((-Complex.I * s) • f) := continuous_const.smul hf.continuous
    apply proj_ext hz c
    intro n
    rw [map_smul, proj_ez hf, hp, map_smul, ← proj_ez hg, hw, map_smul, smul_comm]
  · suffices e : (fun q => f (-q)) = f from congrFun e
    apply proj_ext _ hf.continuous
    · intro n
      have e := proj_neg_arg hg.continuous n
      rw [funext he] at e
      rw [proj_neg_arg hf.continuous, hp]
      exact funext fun q => congrArg (m n • ·) (congrFun e.symm q)
    · exact hf.continuous.comp (S3.cd_neg (k := 0)).continuous

lemma nice_inverse {s : ℤ} (hg : Nice k s g)
    (hk : 1 ≤ k) (hk' : k ≤ ∞) (b : ℝ) : Nice k s (inverse b g) := by
  have hf := cm_inverse hk' hg.reg b
  have g₁ := hg.reg.of_le hk
  have aux c := multiplier_spin (Ck.sky (hf.of_le hk) c) (Ck.sky g₁ c)
    (hg.spin.weight c) (hg.spin.even c) (fun n => multiplier b (n+1))
    (proj_inverse g₁ b c)
  exact ⟨hf, spin_of_weight (fun c => (aux c).1) (fun c => (aux c).2)⟩

lemma read_inverse (hg : Ck 1 g) (b : ℝ) (m : Label) (s : ℤ) :
    readout m s (inverse b g) =
      multiplier b (↑(2*m.ℓ : ℕ) + 1) • readout m s g := by
  funext c
  rw [Pi.smul_apply, readout_apply, readout_apply, coeff,
    LinearMap.comp_apply, proj_inverse hg, map_smul, Complex.real_smul]
  rfl

theorem canLower : CanLower := by
  intro k hk hk' s hs hs' g hg
  let g' := ops.diff .q (s+1) g
  have lk : 1 ≤ k := (by decide : (1:ℕ∞ω) ≤ 2).trans hk
  have e : Dir.q.spin+(s+1) = s := by rw [Dir.spin]; omega
  have hg' : Nice k s g' := by
    have h := hg.diff .q lk hk'
    rw [e] at h
    exact h
  refine ⟨inverse (2*s+1) g', nice_inverse hg' lk hk' _, fun m hm => ?_⟩
  have h := (hg.of_le le_add_self).readout_diff m .q
  rw [e] at h
  change readout m s g' = raiseCoeff m.ℓ (-(s+1)) • readout m (s+1) g at h
  rw [read_inverse (hg'.reg.of_le lk), h, smul_smul, raiseCoeff_neg (by omega),
    step_sym, multiplier_step s hs hs' _ hm, one_smul]

end

/-- Four conserved charges; solutions with zero charges are pure gauge. -/
public theorem rigidity [Strip] : ∃ obs, IsCharge obs :=
  exists_charge fun _ => reconstruct canLower

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Ang

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveCircleMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI

/-!
# The longitude multiplier

Reflecting proof, ADS hcell. The Dirichlet-to-Neumann operator on
the circle. We use it for estimates of the singular stress integral,
and for the effective-longitude Hessian. This module sets up its
elementary properties on smooth periodic functions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

structure Edge (f : K → K) : Prop where
  smooth : SmoothZ f Set.univ
  periodic : PeriodicAngle f

def hat (f : K → K) : K → KC := modeZ (fun x => (f x : KC))

def slope (f : K → K) (x : K) : K := difZ f x 1

def response (f : K → K) : K → KC :=
  synthAngle (fun k => |k| • hat f k)

/-- Multiplier by the absolute value of frequency. -/
def drum (f : K → K) (x : K) : K := (response f x).re

/-- Stress bracket. -/
def beat (f g : K → K) : K := ∫ᶻ x, f x * drum g x ∂circleZ

namespace Edge

variable {f g : K → K}

theorem lifts (h : Edge f) : Lifts f := h.smooth.liftsOn
theorem const (c : K) : Edge (fun _ => c) := ⟨.const _, .const _⟩
theorem add (h : Edge f) (k : Edge g) : Edge (f + g) :=
  ⟨h.smooth.add k.smooth, h.periodic.add k.periodic⟩
theorem sub (h : Edge f) (k : Edge g) : Edge (f - g) :=
  ⟨h.smooth.sub k.smooth, h.periodic.sub k.periodic⟩
theorem mul (h : Edge f) (k : Edge g) : Edge (f * g) :=
  ⟨h.smooth.smul k.smooth, h.periodic.mul k.periodic⟩
theorem smul (c : K) (h : Edge f) : Edge (c • f) := (const c).mul h

theorem has [ArcTheory] (h : Edge f) (x : K) : HasDifZ f x 1 (slope f x) := by
  obtain ⟨p,hp⟩ := h.smooth
  exact HolAt.hasDifZ ⟨p, hp.hol x trivial⟩ 1

theorem deriv [KCartDiff] [ArcTheory] (h : Edge f) : Edge (slope f) := by
  refine ⟨h.smooth.difZ_self (.const _), ?_⟩
  intro x k hk
  have eqn (t : K) : f (x + 2*K.pi*k + t • (1 : K)) = f (x + t • (1 : K)) := by
    rw [add_right_comm, h.periodic _ hk]
  have : HasDifZ f (x + 2*K.pi*k) 1 (slope f x) := by
    simpa only [HasDifZ, eqn, h.periodic x hk] using h.has x
  exact this.difZ

theorem periodic_coe (h : Edge f) : PeriodicAngle (fun x => (f x : KC)) :=
  h.periodic.post _

variable [IntegrationTheory] [FourierTheory]

theorem grid (h : Edge f) : GridSupportZ (hat f) := by
  obtain ⟨p,hp⟩ := h.smooth
  exact gridSupportZ_modeZ (q := p) h.lifts.ofK h.periodic_coe
    (fun x _ ha hm => (hp.hol x trivial ha hm).ofK)

theorem lift_hat (h : Edge f) : Lifts (hat f) := lifts_modeZ h.lifts.ofK

theorem ext (h : Edge f) (k : Edge g)
    (e : ∀ i, IntK i → hat f i = hat g i) : f = g :=
  funext fun x => KC.ofK_injective (congrFun
    (modeZ_inj h.lifts.ofK h.periodic_coe k.lifts.ofK k.periodic_coe e) x)

theorem hat_slope [KCartDiff] [ArcTheory] (h : Edge f) {k} (hk : IntK k) :
    hat (slope f) k = (KC.I * (k:KC)) * hat f k :=
  modeZ_of_hasDifZ h.lifts.ofK h.periodic_coe h.deriv.lifts.ofK
    (fun x => (h.has x).linear (Algebra.linearMap K KC)) hk

end Edge

variable {f g : K → K}

private theorem mode_conj (f : K → KC) (k) :
    modeZ (fun x => conj (f x)) k = conj (modeZ f (-k)) := by
  let L : KC →ₗ[K] KC :=
    ⟨⟨conj, fun _ _ => map_add ..⟩, fun a z => by
      change conj (a • z) = _
      rw [KC.smul_def, map_mul, KC.conj_ofK]
      exact (KC.smul_def ..).symm⟩
  change _ = L (modeZ f (-k))
  rw [modeZ, modeZ, map_integralZ]
  apply integralZ_congr
  intro x _
  change _ * conj (f x) = conj (_ * f x)
  rw [map_mul, KC.conj_phase, neg_mul, neg_neg]

theorem conj_hat (f : K → K) (k) : conj (hat f (-k)) = hat f k := by
  rw [hat, ← mode_conj]
  simp only [KC.conj_ofK]

theorem hat_add (f g : K → K) (k) : hat (f+g) k = hat f k + hat g k := by
  simp only [hat, Pi.add_apply, KC.ofK_add]
  exact modeZ_add ..

theorem hat_sub (f g : K → K) (k) : hat (f-g) k = hat f k - hat g k := by
  simp only [hat, Pi.sub_apply, KC.ofK_sub]
  exact modeZ_sub ..

theorem hat_smul (c : K) (f : K → K) (k) : hat (c • f) k = c • hat f k := by
  simp only [hat, Pi.smul_apply, smul_eq_mul, KC.ofK_mul, KC.smul_def]
  exact modeZ_smul ..

variable [IntegrationTheory] [FourierTheory]

namespace Edge

private theorem response_ok (h : Edge f) :
    Lifts (response f) ∧ PeriodicAngle (response f) ∧
      ∀ k, IntK k → modeZ (response f) k = |k| • hat f k := by
  have l : LiftsOn (fun k => |k| • hat f k) gridZ.set :=
    (LiftsOn.id.abs.smul h.lift_hat).restrict _
  have g : GridSupportZ (fun k => |k| • hat f k) := by
    obtain ⟨p,hp⟩ := h.grid
    exact ⟨p, fun k hk hn => hp k hk (fun e => hn (by simp only [e, smul_zero]))⟩
  exact ⟨lifts_synthAngle l g, periodicAngle_synthAngle _, fun _ => modeZ_synthAngle l g⟩

theorem response_real (h : Edge f) : (fun x => (drum f x : KC)) = response f := by
  obtain ⟨hl,hp,he⟩ := h.response_ok
  have hh := modeZ_inj hl.conj (hp.post conj) hl hp (fun k hk => by
    rw [mode_conj, he k hk, he _ hk.neg, abs_neg, KC.smul_def, KC.smul_def, map_mul, conj_hat,
      KC.conj_ofK])
  funext x
  apply KC.ext
  · exact KC.ofK_re _
  rw [KC.ofK_im]
  have := congrArg KC.im (congrFun hh x)
  exact (neg_eq_self.mp (by simpa using this)).symm

theorem hat_drum (h : Edge f) {k} (hk : IntK k) :
    hat (drum f) k = |k| • hat f k := by
  rw [hat, h.response_real]
  exact h.response_ok.2.2 k hk

theorem thrum (h : Edge f) : Edge (drum f) := by
  obtain ⟨hl,hp,he⟩ := h.response_ok
  obtain ⟨p,hp'⟩ := h.grid
  have hg : ∀ x, Hol (response f) (disc (-p) x) := by
    apply (hol_iff_modeZ hl hp).mpr
    intro k hk hn
    rw [neg_neg]
    apply hp' k (cartInt_k.mpr hk)
    intro e
    apply hn
    rw [he k hk, e, smul_zero]
  exact ⟨⟨-p, hl.re.restrict _, fun x _ _ ha hm => (hg x ha hm).re⟩, hp.post KC.re⟩

theorem parseval (h : Edge f) (k : Edge g) :
    ∫ᶻ x, f x * g x ∂circleZ = ∫ᶻ i, (conj (hat f i) * hat g i).re ∂gridZ := by
  simpa only [hat, KC.conj_ofK, ← KC.ofK_mul, KC.ofK_re] using
    parseval_modeZ_re h.lifts.ofK h.periodic_coe k.lifts.ofK k.periodic_coe h.grid

theorem beat_eq (h : Edge f) (k : Edge g) :
    beat f g = ∫ᶻ i, |i| * (conj (hat f i) * hat g i).re ∂gridZ := by
  rw [beat, h.parseval k.thrum]
  exact integralZ_congr fun i hi => by
    rw [k.hat_drum (cartInt_k.mp hi), mul_smul_comm, KC.smul_re]

theorem beat_comm (h : Edge f) (k : Edge g) : beat f g = beat g f := by
  rw [h.beat_eq k, k.beat_eq h]
  exact integralZ_congr fun i _ => by
    rw [← KC.conj_re, map_mul, starRingEnd_self_apply, mul_comm (hat f i)]

theorem integrable_hat (h : Edge f) {w : K → K} (l : Lifts w)
    (hw : ∀ i, hat f i = 0 → w i = 0) : IntegrableZ w gridZ := by
  obtain ⟨p,hp⟩ := h.grid
  exact (l.restrict _).integrable_gridZ
    ⟨p, fun i hi hn => hp i hi (fun e => hn (hw i e))⟩

theorem beat_nonneg [GenericTheory] (h : Edge f) : 0 ≤ beat f f := by
  rw [h.beat_eq h]
  apply integralZ_nonneg
  · have := LiftsOn.id.abs.mul (h.lift_hat.conj.mul h.lift_hat).re
    exact h.integrable_hat this (by intro i e; simp [e])
  · intro i _
    rw [mul_comm (conj _), KC.mul_conj, KC.ofK_re]
    exact mul_nonneg (abs_nonneg _) (KC.normSq_nonneg _)

variable [ArcTheory] [KCartDiff]

theorem slope_drum (h : Edge f) : slope (drum f) = drum (slope f) := by
  apply h.thrum.deriv.ext h.deriv.thrum
  intro i hi
  rw [h.thrum.hat_slope hi, h.hat_drum hi, h.deriv.hat_drum hi, h.hat_slope hi, mul_smul_comm]

theorem slope_slope_add (h : Edge f) : slope (slope f) + drum (drum f) = 0 := by
  refine (h.deriv.deriv.add h.thrum.thrum).ext (const _) ?_
  intro i hi
  rw [hat_add, h.deriv.hat_slope hi, h.hat_slope hi,
      h.thrum.hat_drum hi, h.hat_drum hi, smul_smul, abs_mul_abs_self, KC.smul_def]
  have : hat 0 i = 0 := by simp [hat, modeZ]
  rw [this]
  push_cast
  linear_combination ((i:KC)^2 * hat f i) * KC.I_sq

omit [FourierTheory] in
theorem parts (h : Edge f) (k : Edge g) :
    ∫ᶻ x, slope f x * g x ∂circleZ = - ∫ᶻ x, f x * slope g x ∂circleZ := by
  rw [eq_neg_iff_add_eq_zero, ← integralZ_add]
  exact circleZ_dif (h.mul k).periodic (h.mul k).lifts
    (((h.deriv.mul k).add (h.mul k.deriv)).lifts)
    (fun x => (h.has x).smul (k.has x))

theorem dirichlet (h : Edge f) (k : Edge g) :
    ∫ᶻ x, drum f x * drum g x ∂circleZ =
      ∫ᶻ x, slope f x * slope g x ∂circleZ := by
  refine (h.thrum.beat_comm k).trans ?_
  rw [← neg_eq_iff_eq_neg.mpr (h.deriv.parts k), beat,
    eq_neg_of_add_eq_zero_right h.slope_slope_add]
  simp only [Pi.neg_apply, mul_comm (g _), neg_mul, integralZ_neg]

theorem energy (h : Edge f) :
    ∫ᶻ x, (drum f x)^2 ∂circleZ = ∫ᶻ x, (slope f x)^2 ∂circleZ := by
  simpa only [sq] using h.dirichlet h

end Edge

theorem drum_const (c : K) : drum (fun _ => c) = 0 := by
  refine (Edge.const c).thrum.ext (Edge.const _) (fun i hi => ?_)
  rw [(Edge.const c).hat_drum hi]
  by_cases hn : i = 0
  · simp [hat, hn]
  · simp only [hat, Pi.zero_apply, modeZ_const_of_ne hi hn, smul_zero]

section
omit [IntegrationTheory] [FourierTheory]

theorem drum_add (f g : K → K) : drum (f + g) = drum f + drum g := by
  funext x
  simp only [drum, response, synthAngle_apply, hat_add, smul_add, integralZ_add, Pi.add_apply,
    KC.add_re]

theorem drum_sub (f g : K → K) : drum (f - g) = drum f - drum g := by
  rw [← add_left_inj (drum g), ← drum_add, sub_add_cancel, sub_add_cancel]

theorem drum_smul (c : K) (f : K → K) : drum (c • f) = c • drum f := by
  funext x
  simp only [drum, response, synthAngle_apply, hat_smul, Pi.smul_apply]
  simp_rw [smul_comm _ c]
  rw [integralZ_smul, KC.smul_re, smul_eq_mul]

def drumLinear : (K → K) →ₗ[K] (K → K) := ⟨⟨drum, drum_add⟩, drum_smul⟩

def beatLinear : (K → K) →ₗ[K] (K → K) →ₗ[K] K where
  toFun f := {
    toFun := beat f
    map_add' := by
      intro g h
      simp only [beat, drum_add, Pi.add_apply, mul_add, integralZ_add]
    map_smul' := by
      intro c g
      simp only [beat, drum_smul, Pi.smul_apply, mul_smul_comm, integralZ_smul,
        RingHom.id_apply]
  }
  map_add' f g := LinearMap.ext fun h => by
    change beat (f + g) h = beat f h + beat g h
    simp only [beat, Pi.add_apply, add_mul, integralZ_add]
  map_smul' c f := LinearMap.ext fun h => by
    change beat (c • f) h = c • beat f h
    simp only [beat, Pi.smul_apply, smul_mul_assoc, integralZ_smul]

end

theorem arc_drum {f : K → K → K} (hf : ∀ t ∈ delta, Edge (f t))
    (h : ∀ x, Arc fun t => f t x) (x : K) :
    Arc (fun t => drum (f t) x) := by
  have hm := (arc_iff_modeZ (fun t ht => (hf t ht).lifts.ofK)
    (fun t ht => (hf t ht).periodic_coe)).mp (fun x => (h x).ofK)
  have hd := (arc_iff_modeZ (fun t ht => (hf t ht).thrum.lifts.ofK)
    (fun t ht => (hf t ht).thrum.periodic_coe)).mpr
    (fun k hk => ((Arc.const _).smul (hm k hk)).congr
      (fun _ ht => ((hf _ ht).hat_drum hk).symm)) x
  simpa using hd.re

theorem arc_beat [GenericTheory] {f g : K → K → K}
    (hf : ∀ t ∈ delta, Edge (f t)) (hg : ∀ t ∈ delta, Edge (g t))
    (h : ∀ x, Arc fun t => f t x) (k : ∀ x, Arc fun t => g t x) :
    Arc fun t => beat (f t) (g t) :=
  arc_integralZ_finite (fun x _ => (h x).mul (arc_drum hg k x))
    (fun t ht => ((hf t ht).lifts.mul (hg t ht).thrum.lifts).restrict _)

theorem has_drum_arc [ArcTheory] {f : K → K → K} {g : K → K}
    (hf : ∀ t ∈ delta, Edge (f t)) (h : ∀ x, Arc fun t => f t x) (hg : Edge g)
    (d : ∀ x, HasDifZ (fun t => f t x) 0 1 (g x)) (x) :
    HasDifZ (fun t => drum (f t) x) 0 1 (drum g x) := by
  let v (t y : K) := shiftZ (fun s => f s y) t
  have vz : v 0 = g := by funext y; simp [v, shiftZ, (d y).difZ]
  have ve (t) (ht : t ≠ 0) : v t = t⁻¹ • (f t - f 0) := by
    funext y
    simp [v, shiftZ, slopeZ_of_ne _ _ _ ht]
  have vw (t) (ht : t ∈ delta) : Edge (v t) := by
    by_cases e : t = 0
    · exact e.symm ▸ (vz.symm ▸ hg : Edge (v 0))
    · rw [ve _ e]
      exact ((hf _ ht).sub (hf _ zero_mem_delta)).smul _
  have a := arc_drum vw (fun y => (h y).shift) x
  have eqn : (fun t => drum (f t) x) =
      (fun t => drum (f 0) x + t * drum (v t) x) := by
    funext t
    by_cases ht : t = 0
    · simp [ht]
    rw [ve _ ht, drum_smul, drum_sub]
    simp [mul_inv_cancel_left₀ ht]
  rw [eqn]
  simpa [vz] using (HasDifZ.const (drum (f 0) x)).add
    (HasDifZ.id.mul (a.hasDifZ zero_mem_delta 1))

theorem has_drum [ArcTheory] {f : K → K → K} {g : K → K} {p : ℝ} {y : K}
    (hf : ∀ z ∈ disc p y, Edge (f z))
    (h : ∀ x, Hol (fun t => f t x) (disc p y))
    (hg : Edge g)
    (d : ∀ x, HasDifZ (fun t => f t x) y 1 (g x)) (x) :
    HasDifZ (fun t => drum (f t) x) y 1 (drum g x) := by
  have ha : HolAt (fun t => drum (f t) x) y :=
    ⟨p, fun _ hw hw' => arc_drum (fun _ ht => hf _ (hw' ht))
      (fun z => h z hw hw') x⟩
  let c := mon p
  let u (t : K) := y + t • (c • (1:K))
  have hc : ExactPrice p c := .mon _
  have hu : Arc u := (Arc.const y).add (Arc.id.mul (.const _))
  have hm : Set.MapsTo u delta (disc p y) := by
    intro t ht
    change High p (u t - y)
    simpa [u] using (show High 0 t from ht).mul_price hc.price
  have a z := h z hu hm
  have df z : HasDifZ (fun t => f (u t) z) 0 1 (c • g z) := by
    rw [← (d z).difZ, ← HolAt.difZ_dir_smul ⟨_,h z⟩, ← difZ_line]
    exact (a z).hasDifZ zero_mem_delta 1
  have e := (has_drum_arc (fun _ ht => hf _ (hm ht)) a (hg.smul c) df x).difZ
  have e' := (difZ_line (f := fun t => drum (f t) x)
    (x := y) (v := c • (1:K))).symm.trans e
  rw [ha.difZ_dir_smul, drum_smul, Pi.smul_apply] at e'
  rw [← smul_right_injective K hc.ne_zero e']
  exact ha.hasDifZ _

theorem lifts_drum {A R : Type} [Reps A R] {f : A → K → K} {p : ℝ}
    (l : Lifts (Function.uncurry f))
    (hf : ∀ y, PeriodicAngle (f y)) (h : ∀ y x, Hol (f y) (disc p x)) :
    Lifts (Function.uncurry fun y => drum (f y)) := by
  apply LiftsOn.re
  apply liftsOn_synthAngle _ _ LiftsOn.id.snd
  · apply LiftsOn.smul LiftsOn.id.snd.abs
    exact liftsOn_modeZ
      ((LiftsOn.id.fst.fst.fst.pair LiftsOn.id.snd).post l.ofK)
      LiftsOn.id.snd
  · refine ⟨-p, fun a _ k hk hn => ?_⟩
    apply (hol_iff_modeZ (((LiftsOn.const a.1).pair .id).post l.ofK)
      ((hf _).post _)).mp _ k hk
    · intro e
      apply hn
      exact smul_eq_zero_of_right _ e
    · exact fun x _ hw hw' => (h _ x hw hw').ofK

/-! ## Longitude L² norm -/

section
omit [FourierTheory]

def span (f : K → K) : K := K.sqrt (∫ᶻ x, (f x)^2 ∂circleZ)

section
omit [IntegrationTheory]

theorem span_nonneg (f : K → K) : 0 ≤ span f := K.sqrt_nonneg _

theorem span_const (a : K) : span (fun _ => a) = |a| := by
  rw [span, circleZ_const, K.sqrt_sq_eq_abs]

theorem span_zero : span 0 = 0 := (span_const 0).trans (abs_zero)

theorem span_smul (a : K) (f : K → K) : span (a • f) = |a| * span f := by
  unfold span
  have e :
      (∫ᶻ x, ((a • f) x)^2 ∂circleZ) = a^2 * (∫ᶻ x, (f x)^2 ∂circleZ) :=
    (integralZ_congr (fun x _ => mul_pow a (f x) 2)).trans
      (integralZ_smul circleZ (a^2) (fun x => (f x)^2))
  rw [e, K.sqrt_mul (sq_nonneg _), K.sqrt_sq_eq_abs]

theorem span_neg (f : K → K) : span (-f) = span f := by
  simpa using span_smul (-1) f

end

variable [GenericTheory]

theorem span_sq (h : Lifts f) : span f ^ 2 = ∫ᶻ x, (f x)^2 ∂circleZ :=
  K.sq_sqrt (integralZ_nonneg ((h.pow 2).restrict _).integrableZ (fun _ _ => sq_nonneg _))

theorem cs (h : Lifts f) (k : Lifts g) :
    |∫ᶻ x, f x * g x ∂circleZ| ≤ span f * span g := by
  apply le_of_sq_le_sq _ (mul_nonneg (span_nonneg _) (span_nonneg _))
  rw [sq_abs, mul_pow, span_sq h, span_sq k]
  exact integralZ_mul_sq_le (h.restrict _).integrableZ (k.restrict _).integrableZ

theorem span_of_test (h : Lifts f) {m : K} (hn : 0 ≤ m)
    (k : (∫ᶻ x, f x * f x ∂circleZ) ≤ span f * m) :
    span f ≤ m := by
  rcases (span_nonneg f).eq_or_lt with e|e
  · exact e ▸ hn
  apply le_of_mul_le_mul_left _ e
  simpa only [← sq, ← span_sq h] using k

theorem span_add (h : Lifts f) (k : Lifts g) : span (f+g) ≤ span f + span g := by
  have l : Lifts (f+g) := h.add k
  apply span_of_test l (add_nonneg (span_nonneg _) (span_nonneg _))
  conv_lhs =>
    arg 2
    ext
    rw [Pi.add_apply, mul_add]
  rw [integralZ_add, mul_add]
  exact add_le_add ((le_abs_self _).trans (cs l h)) ((le_abs_self _).trans (cs l k))

theorem span_sub (h : Lifts f) (k : Lifts g) : span (f-g) ≤ span f + span g := by
  rw [sub_eq_add_neg, ← span_neg g]
  exact span_add h k.neg

theorem span_mono (h : Lifts f) (k : Lifts g) (l : ∀ x, |f x| ≤ |g x|) :
    span f ≤ span g := by
  apply le_of_sq_le_sq _ (span_nonneg _)
  rw [span_sq h, span_sq k]
  exact integralZ_mono ((h.pow 2).restrict _).integrableZ ((k.pow 2).restrict _).integrableZ
    (fun x _ => sq_le_sq.mpr (l x))

theorem span_le (h : Lifts f) {a} (k : ∀ x, |f x| ≤ a) : span f ≤ a := by
  rw [← abs_of_nonneg ((abs_nonneg _).trans (k 0)), ← span_const]
  exact span_mono h (.const _) (fun x => (k x).trans (le_abs_self _))

theorem span_mul (h : Lifts f) (k : Lifts g) {a} (l : ∀ x, |f x| ≤ a) :
    span (f*g) ≤ a * span g := by
  rw [← abs_of_nonneg ((abs_nonneg _).trans (l 0)), ← span_smul]
  refine span_mono (f := f*g) (g := a • g) (h.mul k) ((LiftsOn.const a).smul k) ?_
  intro x
  rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right ((l x).trans (le_abs_self _)) (abs_nonneg _)

theorem liftsOn_span {A R : Type} [Reps A R] {f : A → K → K} {s}
    (l : LiftsOn (Function.uncurry f) (s ×ˢ circleZ.set)) :
    LiftsOn (fun x => span (f x)) s :=
  ((l.pow 2).integralZ_finite).sqrt

theorem span_integral {A R : Type} [Reps A R] {μ : MeasureZ A} [μ.Finite] [μ.Pos]
    {f : A → K → K} (l : Lifts (Function.uncurry f)) :
    span (fun x => ∫ᶻ y, f y x ∂μ) ≤ ∫ᶻ y, span (f y) ∂μ := by
  let g := fun x => ∫ᶻ y, f y x ∂μ
  have lf (y) : Lifts (f y) := ((LiftsOn.const y).pair .id).post l
  have lg : Lifts g := LiftsOn.integralZ_finite ((LiftsOn.id.snd.pair LiftsOn.id.fst).post l)
  have ls : LiftsOn (fun y => span (f y)) μ.set := liftsOn_span (l.restrict _)
  refine span_of_test lg (integralZ_nonneg ls.integrableZ (fun y _ => span_nonneg _)) ?_
  calc
    _ = ∫ᶻ x, ∫ᶻ y, g x * f y x ∂μ ∂circleZ :=
      integralZ_congr fun x _ => (integralZ_smul _ (g x) _).symm
    _ = ∫ᶻ y, ∫ᶻ x, g x * f y x ∂circleZ ∂μ := integralZ_swap_finite
        ((LiftsOn.id.fst.post lg).mul ((LiftsOn.id.snd.pair LiftsOn.id.fst).post l))
    _ ≤ ∫ᶻ y, span g * span (f y) ∂μ := integralZ_mono
        (LiftsOn.integralZ_finite ((LiftsOn.id.snd.post lg).mul (l.restrict _))).integrableZ
        ((LiftsOn.const _).mul ls).integrableZ
        (fun y _ => (le_abs_self _).trans (cs lg (lf y)))
    _ = _ := integralZ_smul _ (span g) _

end

variable [GenericTheory]
variable [KCartDiff] [ArcTheory]

omit [GenericTheory] in
theorem Edge.span_drum (h : Edge f) : span (drum f) = span (slope f) := by
  rw [span, span, h.energy]

theorem beat_le (h : Edge f) (k : Edge g) :
    |beat f g| ≤ span f * span (slope g) :=
  (k.span_drum ▸ cs h.lifts k.thrum.lifts : |beat f g| ≤ _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens

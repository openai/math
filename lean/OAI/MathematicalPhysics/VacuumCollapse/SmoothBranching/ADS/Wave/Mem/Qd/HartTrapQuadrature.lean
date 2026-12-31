module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapQuad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Wt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveAngle

/-!
# Covariance of quadratures

Dilation and oscillator rotation; Wigner pushforward. We also
record variation estimates for the quadratures.

Includes a packet-valued version of the holomorphic calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

open scoped ZoomCalc.KGrow ZoomCalc.ZMove ZoomCalc.ZMove.Side
open Ultra Set Filter
open scoped FastAdd
set_option linter.unusedSectionVars false

variable [Zoom] [ModeTheory] [RotateTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
  [ArcTheory] [RenderIntegrationTheory] [ElemTheory] [FourierTheory] [PhaseTheory]

/-! ### Sprays -/

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Holomorphic family of soft states, as a germ on a disc. -/
structure Spray (f : A → Y → KC) (x : A) : Prop where
  hol : HolAt f x
  band : ∃ p, ∀ᶠ a in nhdsZ x, Band p (f a)

theorem dot {f : K → Y → KC} (h : Arc f) (s : ∀ t ∈ delta, SoftZ (f t)) :
    HasDifZ f 0 1 (fun y => difZ (fun t => f t y) 0 1) := by
  obtain ⟨p, hp⟩ := arc_uniform_price (fun y => h.apply y)
    (fun t ht => (s t ht).exists_price) (show (0:ℝ)<1 by norm_num)
  intro a
  refine ⟨max 1 (a - (p-1-1)), fun t ht tn y => ?_⟩
  let g := fun t => f t y
  have hs := (h.apply y).price_shift_of_bound zero_lt_one (fun t ht => hp t ht y)
  have hh := (h.apply y).shift.price_shift_of_bound zero_lt_one hs t (ht.mono (le_max_left ..))
  change Price _ ((t⁻¹ • (g _ - g 0)) - difZ g 0 1)
  rw [← slopeZ_of_ne _ _ _ tn, ← slopeZ_zero]
  rw [← smul_shiftZ (shiftZ g)]
  exact ((ht.mono (le_max_right ..)).smul hh).mono (sub_add_cancel _ _).ge

namespace Spray
variable {f : A → Y → KC} {x : A}

theorem const {u : Y → KC} (h : SoftZ u) : Spray (fun _ => u) x :=
  let ⟨_, hu⟩ := h
  ⟨by exact ⟨0, fun _ _ _ => .const _⟩, _, Eventually.of_forall fun _ => hu⟩

theorem arc {g : K → Y → KC} {t} (h : Arc g) (s : ∀ t ∈ delta, SoftZ (g t))
    (ht : t ∈ delta) : Spray g t :=
  let ⟨_, hp⟩ := arc_common_band h s
  have hol : Hol g delta := fun _ ha d y => (h.apply y).comp ha d
  ⟨hol.atZ (WideZ.delta.near ht), _, mem_nhdsZ.mpr ((WideZ.delta.near ht).mono hp)⟩

theorem soft (h : Spray f x) : SoftZ (f x) :=
  let ⟨_, h⟩ := h.band
  (of_eventually_nhdsZ h).softZ

theorem test (h : Spray f x) (v : A) :
    ∀ᶠ c : K in puncturedZ 0, c ≠ 0 ∧ Arc (fun t => f (x + t • c • v)) ∧
      ∀ t ∈ delta, SoftZ (f (x + t • c • v)) := by
  obtain ⟨r, H⟩ := h.hol
  obtain ⟨_, hb⟩ := h.band
  obtain ⟨s, S⟩ := mem_nhdsZ.mp hb
  obtain ⟨p, P⟩ := exists_price v
  have hhigh : ∀ᶠ c : K in puncturedZ 0, High (max r s - p) (c-0) :=
    (eventually_high_nhdsZ _).filter_mono puncturedZ_le
  filter_upwards [hhigh, eventually_ne_puncturedZ] with c hc hn
  rw [sub_zero] at hc
  have hcv := hc.price.smul P
  rw [sub_add_cancel] at hcv
  exact ⟨hn, H.line (hcv.mono (le_max_left ..)),
    fun t ht => (S (mapsTo_line_disc _ (hcv.mono (le_max_right ..)) ht)).softZ⟩

theorem jet (h : Spray f x) (v) :
    HasDifZ f x v (difZ f x v) ∧ SoftZ (difZ f x v) := by
  obtain ⟨c, n, a, s⟩ := (h.test v).exists
  have d := (hasDifZ_line_iff.mp (dot a s)).dir_smul c⁻¹
  rw [inv_smul_smul₀ n] at d
  rw [d.difZ]
  exact ⟨d, (softZ_difZ_arc a s zero_mem_delta 1).const_smul c⁻¹⟩

theorem der (h : Spray f x) (v) : HasDifZ f x v (difZ f x v) := (h.jet v).1

theorem check (h : Spray f x) {v} {u : Y → KC}
    (e : ∀ y, HasDifZ (fun a => f a y) x v (u y)) : HasDifZ f x v u := by
  rw [show u = difZ f x v from funext fun y => (e y).uniq ((h.der v).apply y)]
  exact h.der _

variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  {g : C → A} {z : C}

theorem comp (h : Spray f (g z)) (hg : HolAt g z) : Spray (fun a => f (g a)) z :=
  let ⟨_, hb⟩ := h.band
  ⟨h.hol.comp hg, _, hg.contAtZ.tendsto.eventually hb⟩

theorem follow (h : Spray f (g z)) (hg : HolAt g z) {v b u}
    (dg : HasDifZ g z v b) (df : HasDifZ f (g z) b u) :
    HasDifZ (fun a => f (g a)) z v u :=
  (h.comp hg).check fun y => (df.apply y).difZ ▸ dg.comp (h.hol.apply y)

theorem kip {g : A → Y → KC} {u w : Y → KC}
    (h : Spray f x) (k : Spray g x) {v}
    (df : HasDifZ f x v u) (dg : HasDifZ g x v w) :
    HasDifZ (fun t => kip2 (f t) (g t)) x v (kip2 u (g x) + kip2 (f x) w) := by
  obtain ⟨c, ⟨n, a, s⟩, _, b, t⟩ := ((h.test v).and (k.test v)).exists
  have d := hasDifZ_kip2_arc a b (fun x hx => (s x hx).integrableZ)
    (fun x hx => (t x hx).integrableZ) zero_mem_delta 1
  rw [(dot a s).uniq (hasDifZ_line_iff.mpr (df.dir_smul c)),
    (dot b t).uniq (hasDifZ_line_iff.mpr (dg.dir_smul c)),
    kip2_real_left, kip2_real_right, ← smul_add, zero_smul, add_zero] at d
  have e := (hasDifZ_line_iff (f := fun t => kip2 (f t) (g t))).mp d
  simpa only [inv_smul_smul₀ n] using e.dir_smul c⁻¹

/-- Factor out the simple zero of a spray. -/
theorem split {f : K → Y → KC} {x} (h : Spray f x) :
    ∃ g, Spray g x ∧ ∀ t, f t = f x + (t-x) • g t := by
  obtain ⟨c, n, a, s⟩ := (h.test 1).exists
  simp only [smul_eq_mul, mul_one] at a s
  let F t := f (x + t * c)
  let G t := c⁻¹ • (fun y => shiftZ (fun t => F t y) t)
  have b : Arc G := fun y => Arc.smul (.const _) (a.apply y).shift
  have k t (ht : t ∈ delta) : SoftZ (G t) := by
    refine SoftZ.const_smul ?_ c⁻¹
    rcases eq_or_ne t 0 with rfl|nt
    · simp only [shiftZ, slopeZ_zero]
      exact softZ_difZ_arc a s zero_mem_delta 1
    simp only [shiftZ, slopeZ_of_ne _ _ _ nt, smul_eq_mul, mul_one, zero_add]
    exact ((s t ht).sub (s _ zero_mem_delta)).const_smul _
  have r : HolAt (fun t => (t-x) * c⁻¹) x := (HolAt.id.sub (.const _)).mul (.const _)
  refine ⟨_, (arc b k (by simp)).comp r, fun t => ?_⟩
  funext y
  simp only [G, F, Pi.add_apply, Pi.smul_apply, ← mul_smul, smul_shiftZ, inv_mul_cancel_right₀ n,
    add_sub_cancel, zero_mul, add_zero]

/-- Differentiation in one state slot. -/
theorem vary (L : K → (Y → KC) →ₗ[K] (Y → KC))
    {f : K → Y → KC} {x v} {u w : Y → KC}
    (m : ∀ {g}, Spray g x → Spray (fun t => L t (g t)) x)
    (h : Spray f x) (df : HasDifZ f x v u) (dw : HasDifZ (fun t => L t (f x)) x v w) :
    HasDifZ (fun t => L t (f t)) x v (L x u + w) := by
  obtain ⟨g, k, e⟩ := h.split
  have ds : HasDifZ (fun t => t-x) x v v := by
    simpa only [sub_zero] using (HasDifZ.id (x := x) (v := v)).sub (.const x)
  have eu : u = v • g x := by
    funext y
    have d := (HasDifZ.const (f x y)).add (ds.smul ((k.der v).apply y))
    rw [zero_add, sub_self, zero_smul, add_zero] at d
    exact (df.apply y).uniq (d.congr (Eventually.of_forall fun t => congrFun (e t).symm y))
  rw [eu, map_smul, add_comm]
  refine (m h).check fun y => ?_
  have d := (dw.apply y).add (ds.smul (((m k).der v).apply y))
  rw [sub_self, zero_smul, add_zero] at d
  exact d.congr (Eventually.of_forall fun t => by beta_reduce; rw [e t, map_add, map_smul]; rfl)

theorem bands (h : Spray f x) :
    ∀ᶠ p in atTop, ∀ᶠ y in nhdsZ x, Band p (f y) :=
  let ⟨p, hp⟩ := h.band
  (eventually_ge_atTop p).mono fun _ ge => hp.mono fun _ hy => hy.mono ge ge

end Spray

/-! ### Rotations -/

variable {u v : Y → KC} {p q : ℝ}

theorem r0 (h : SoftZ u) : qRot 0 u = u := by
  rw [qRot, neg_zero, show phaseRot 0 = _ from funext phaseRot_zero]
  exact h.kRotate_id

theorem radd (h : SoftZ u) (x y) : qRot (x + y) u = qRot x (qRot y u) := by
  rw [qRot, neg_add]
  exact h.kRotate_phaseRot_add ..

theorem rpi (h : SoftZ u) : qRot K.pi u = fun y => u (-y) := by
  have e : phaseRot (A := Y) (-K.pi) = phaseRot K.pi := by funext; simp [phaseRot]
  rw [qRot, e, h.kRotate_phaseRot_pi]

theorem rper (u) : PeriodicAngle (fun θ => qRot θ u) := by
  intro θ k hk
  unfold qRot phaseRot
  simp only [K.sin_neg, K.cos_neg, PeriodicAngle.sin θ hk, PeriodicAngle.cos θ hk]

theorem rsoft (h : SoftZ u) (x) : SoftZ (qRot x u) := h.kRotate (kUnitary_phaseRot _)

theorem rb (h : Band p u) (hp : 0 ≤ p) (x) : Band p (qRot x u) :=
  h.kRotate hp (kUnitary_phaseRot _)

theorem rtame (h : LowTame u) (x) : LowTame (qRot x u) := by
  rw [Wt.tame] at h ⊢
  exact ⟨rsoft h.1 x, fun j => by rw [Wt.sob_rot h.1]; exact h.2 j⟩

theorem knrot (h : SoftZ u) (x) : knorm2 (qRot x u) = knorm2 u :=
  h.knorm2_kRotate (kUnitary_phaseRot _)

theorem iprot (h : SoftZ u) (k : SoftZ v) (x) :
    kip2 (qRot x u) (qRot x v) = kip2 u v :=
  h.kip2_kRotate k (kUnitary_phaseRot _)

theorem rneg (h : SoftZ u) (x) : qRot (-x) (qRot x u) = u := by
  rw [← radd h, neg_add_cancel, r0 h]

theorem rneg' (h : SoftZ u) (x) : qRot x (qRot (-x) u) = u := by
  rw [← radd h, add_neg_cancel, r0 h]

theorem iprot_right (h : SoftZ u) (k : SoftZ v) (x) :
    kip2 u (qRot x v) = kip2 (qRot (-x) u) v := by
  rw [←iprot h (rsoft k x) (-x), rneg k]

theorem rc (h : SoftZ u) (x m) :
    kCoeff 1 (qRot x u) m = KC.phase (-x * kDeg m) * kCoeff 1 u m :=
  kCoeff_kRotate unitary_one h _ _

theorem rconj (h : SoftZ u) (x) :
    qRot x (fun y => conj (u y)) = fun y => conj (qRot (-x) u y) :=
  kCoeff_ext unitary_one (rsoft h.conj x) (rsoft h _).conj fun m _ => by
    rw [rc h.conj, Wt.conj_coeff, Wt.conj_coeff, rc h, map_mul, KC.conj_phase, neg_neg, neg_mul]

theorem rorth (h : SoftZ u) {e} (he : KOrth e) (x) :
    qRot x (fun y => u (e y)) = fun y => qRot x u (e y) := by
  have m := he.invFun.kUnitary
  have n := kUnitary_phaseRot (A := Y) (-x)
  rw [Wt.orth_as_rot h he, Wt.orth_as_rot (rsoft h x) he,
    qRot, qRot, ←h.kRotate_comp n m, ←h.kRotate_comp m n]
  exact congrArg (fun e => kRotate e u) (funext (m.phaseRot _))

theorem num_rot (h : SoftZ u) (x) :
    kNumber (qRot x u) = qRot x (kNumber u) :=
  (h.kRotate_kNumber (kUnitary_phaseRot _)).symm

theorem annrot (h : SoftZ u) (x i) :
    kAnnih 1 i (qRot x u) = KC.phase (-x) • qRot x (kAnnih 1 i u) :=
  have s := softZ_kAnnih 1 i h
  kCoeff_ext unitary_one (softZ_kAnnih 1 i (rsoft h x)) ((rsoft s x).const_smul (KC.phase _))
    fun m _ => by
      rw [kCoeff_smul, Pi.smul_apply, smul_eq_mul, rc s, kCoeff_kAnnih unitary_one _ h,
        kCoeff_kAnnih unitary_one _ (rsoft h x), rc h, kDeg_add, kDeg_single,
        ←mul_assoc, ←KC.phase_add, mul_smul_comm]
      congr 3
      ring

theorem crrot (h : SoftZ u) (x i) :
    kCreate 1 i (qRot x u) = KC.phase x • qRot x (kCreate 1 i u) :=
  have s := softZ_kCreate 1 i h
  kCoeff_ext unitary_one (softZ_kCreate 1 i (rsoft h x)) ((rsoft s x).const_smul (KC.phase _))
    fun m _ => by
      rw [kCoeff_smul, Pi.smul_apply, smul_eq_mul, rc s, kCoeff_kCreate unitary_one _ h,
        kCoeff_kCreate unitary_one _ (rsoft h x), rc h, kDeg_sub, kDeg_single,
        ←mul_assoc, ←KC.phase_add, mul_smul_comm]
      congr 3
      ring

variable {α R : Type} [Reps α R]

theorem rlift {s : Set α} {θ : α → K} {u : α → Y → KC}
    (l : LiftsOn θ s) (h : LiftsOn (Function.uncurry u) (s ×ˢ Set.univ))
    (b : ∀ t ∈ s, Band p (u t)) :
    LiftsOn (Function.uncurry (fun t => qRot (θ t) (u t))) (s ×ˢ Set.univ) := by
  refine liftsOn_kRotate (M := fun x => phaseRot (-θ x)) ?_ h b
  unfold phaseRot Function.uncurry
  zmove [l]
  zside

theorem rint {μ : MeasureZ α} [μ.Finite] {f : α → Y → KC}
    (l : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ))
    (b : ∀ t ∈ μ.set, Band p (f t)) (θ) :
    qRot θ (fun y => ∫ᶻ t, f t y ∂μ) = fun y => ∫ᶻ t, qRot θ (f t) y ∂μ :=
  have ho : PacketOp (qRot θ) := (kUnitary_phaseRot (-θ)).packetOp_kRotate
  ho.integralZ b l (.of_compact μ.compact_set _ _)
    (fun t ht => rb ((b t ht).mono (le_max_left ..) (le_max_left ..)) (le_max_right ..) _)
    (rlift (.const θ) l b)

theorem rarc {θ : K → K} {u : K → Y → KC} (a : Arc θ) (h : Arc u)
    (b : ∀ t ∈ delta, Band p (u t)) (hp : 0 ≤ p)
    (c : ∀ t ∈ delta, High (2 * p) (θ t - θ 0)) :
    Arc (fun t => qRot (θ t) (u t)) :=
  arc_kRotate_phaseRot a.neg h hp b fun t ht => by
    rw [neg_sub_neg]
    exact (c t ht).sub_symm.price

/- Germ versions of our arc hypotheses are easy to arrange. To prove
holomorphicity at a point it helps to request increasingly small test arcs. -/

def micros (x : A) : Filter (K → A) :=
  ⨅ p, 𝓟 {g | Arc g ∧ MapsTo g delta (disc p x)}

theorem test {x : A} {P : (K → A) → Prop} :
    (∀ᶠ g in micros x, P g) ↔ ∃ p, ∀ g, Arc g → MapsTo g delta (disc p x) → P g := by
  unfold micros
  rw [(Filter.hasBasis_iInf_principal _).eventually_iff]
  · simp only [mem_ofPred_eq, true_and, and_imp]
  · exact fun p q => ⟨max p q, fun _ h => ⟨h.1, h.2.mono_right (disc_anti (le_max_left ..))⟩,
      fun _ h => ⟨h.1, h.2.mono_right (disc_anti (le_max_right ..))⟩⟩

variable {x : A}

theorem germ {C : Type} [Arcs C] {f : A → C} :
    HolAt f x ↔ ∀ᶠ g in micros x, Arc (fun t => f (g t)) :=
  test.symm

theorem samples {P : A → Prop} (h : ∀ᶠ a in nhdsZ x, P a) :
    ∀ᶠ g in micros x, ∀ t ∈ delta, P (g t) :=
  let ⟨_, s⟩ := mem_nhdsZ.mp h
  test.mpr ⟨_, fun _ _ d _ ht => s (d ht)⟩

theorem change_small {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    {f : A → C} (h : HolAt f x) (p) :
    ∀ᶠ g in micros x, ∀ t ∈ delta, High p (f (g t)-f (g 0)) := by
  filter_upwards [samples (h.contAtZ.tendsto.eventually (eventually_high_nhdsZ p))] with g e
  intro t ht
  simpa only [sub_sub_sub_cancel_right] using (e t ht).sub (e _ zero_mem_delta)

theorem Spray.rot {f : A → Y → KC} {θ : A → K}
    (h : Spray f x) (r : HolAt θ x) : Spray (fun t => qRot (θ t) (f t)) x := by
  obtain ⟨p, b, hp⟩ := (h.bands.and (eventually_ge_atTop 0)).exists
  refine ⟨germ.mpr ?_, p, b.mono fun _ ht => rb ht hp _⟩
  filter_upwards [germ.mp r, germ.mp h.hol, samples b, change_small r (2 * p)] with g a c d e
  exact rarc a c d hp e

theorem rder (h : SoftZ u) (θ) :
    HasDifZ (fun t => qRot t u) θ 1 (qRot θ (qRotGen u)) := by
  refine ((Spray.const h).rot .id).check fun y => ?_
  have e := (HasDifZ.id (x := θ) (v := 1)).neg.comp (h.holAt_kRotate_phaseRot y _)
  rw [(h.hasDifZ_kRotate_phaseRot _ _ _).difZ, neg_smul, one_smul] at e
  rw [qRotGen, qRot_smul, ← num_rot h, Pi.smul_apply, smul_eq_mul, neg_mul]
  exact e

theorem rchain {f : K → Y → KC} {θ : K → K} {x c a}
    (h : Spray f x) (r : HolAt θ x) (df : HasDifZ f x c u) (dr : HasDifZ θ x c a) :
    HasDifZ (fun t => qRot (θ t) (f t)) x c (qRot (θ x) (u + a • qRotGen (f x))) := by
  rw [qRot_add_state, qRot_smulK]
  refine Spray.vary (fun t => (qRotLinear (θ t)).restrictScalars K) (fun s => s.rot r) h df ?_
  refine ((Spray.const h.soft).rot .id).follow r dr ?_
  simpa only [smul_eq_mul, mul_one] using (rder h.soft (θ x)).dir_smul a

theorem rgen_b (h : Band p u) : Band p (qRotGen u) := h.kNumber.const_smul (-KC.I)

theorem rgen (h : SoftZ u) : SoftZ (qRotGen u) := h.kNumber.const_smul (-KC.I)

theorem num_le (h : SoftZ u) (j) : sob j (kNumber u) ≤ sob (j + 2) u := by
  apply Wt.dom (Wt.soft h.kNumber j) (Wt.soft h (j + 2))
  intro m hm
  have w : Wt.W 2 m = 1 + kDeg m :=
    K.sq_sqrt (zero_le_one.trans (Wt.d_one hm))
  rw [Wt.cabs h.kNumber, Wt.cabs h, kCoeff_kNumber unitary_one h, Wt.abs_smulK,
    abs_of_nonneg hm.deg_nonneg, Wt.wadd, w, mul_comm (1 + _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (KC.abs_nonneg _)) (Wt.wn ..)

theorem sob_rgen (h : SoftZ u) (j) : sob j (qRotGen u) ≤ sob (j + 2) u := by
  rw [qRotGen, Wt.sob_scale, KC.abs_neg, KC.abs_I, one_mul]
  exact num_le h j

theorem rsub (h : SoftZ u) (s t j) :
    sob j (qRot s u - qRot t u) ≤ |s-t| * sob (j + 2) u := by
  obtain ⟨p, b, hp⟩ := (h.bands.and (eventually_ge_atTop 0)).exists
  have l {v : Y → KC} (b : Band p v) :=
    rlift (.id (U := uIcc t s)) (u := fun _ => v) (by unfold Function.uncurry; zmove [b.lifts]; zside) (fun _ _ => b)
  obtain ⟨_, _, e⟩ := Wt.mean
    (fun y => (l b).comp (.pair .id (.const y)) (fun _ hx => ⟨hx, trivial⟩))
    (l (rgen_b b)) (fun _ _ => rb (rgen_b b) hp _)
    (fun _ _ y => (rder h _).apply y) j
  rw [Wt.sob_rot (rgen h)] at e
  exact e.trans (mul_le_mul_of_nonneg_left (sob_rgen h j) (abs_nonneg _))

/-! ### Dilations -/

variable {s : K} {a b : ℝ}

theorem dlift {s : α → K} {u : α → Y → KC} {S : Set α}
    (l : LiftsOn s S) (h : LiftsOn (Function.uncurry u) (S ×ˢ Set.univ))
    (n : ∀ x ∈ S, s x ≠ 0) :
    LiftsOn (Function.uncurry (fun t => qDil (s t) (u t))) (S ×ˢ Set.univ) := by
  unfold qDil Function.uncurry
  zmove [l.inv n, h] <;> zside

theorem pull_pb (h : PhaseBand p q u) (n : s ≠ 0)
    (lo : Price a s⁻¹) (hi : Price b s) :
    PhaseBand (p-b) (q-a) (fun y => u (s⁻¹ • y)) := by
  refine ⟨?_, fun y hy => ?_, fun x g a m => ?_⟩
  · zmove [h.lifts]
    zside
  · have e := hi.smul (h.support _ hy)
    rwa [smul_inv_smul₀ n, ←sub_eq_add_neg, ←neg_sub] at e
  · refine h.hol (s⁻¹ • x) (.smul (.const _) a) (fun t ht => mem_disc.mpr ?_)
    rw [←smul_sub]
    simpa only [add_sub_cancel] using lo.smul_high (mem_disc.mp (m ht))

theorem dpb (h : PhaseBand p q u) (e : ExactPrice a s) :
    PhaseBand (p-a) (q + a) (qDil s u) := by
  have r := pull_pb h e.low.ne_zero e.low.inv e.price
  rw [sub_neg_eq_add] at r
  exact r.const_smul s⁻¹

theorem db (h : Band p u) (hi : Price (-a) s) (lo : Low a s) :
    Band (p + a) (qDil s u) := by
  have r := pull_pb h lo.ne_zero lo.inv hi
  rw [sub_neg_eq_add] at r
  exact r.const_smul s⁻¹

theorem dprice (h : Price b u) (lo : Low a s) : Price (b-a) (qDil s u) := by
  rw [sub_eq_add_neg, add_comm]
  exact fun _ => lo.inv.smul (h _)

theorem dzero (u : Y → KC) : qDil 0 u = 0 := by funext; simp [qDil]

theorem dsoft (h : SoftZ u) (s) : SoftZ (qDil s u) := by
  rcases eq_or_ne s 0 with rfl|n
  · rw [dzero]; exact .zero
  obtain ⟨_, e⟩ := exists_exact n
  obtain ⟨_, h⟩ := h
  exact (dpb h e).softZ

theorem scale {C U : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    [Reps C U] [AddCommGroup U] [Module ℝ U] [RepsCart C U]
    {f : Y → C} (h : IntegrableZ f volumeZ) (n : s ≠ 0) :
    (∫ᶻ y, s ^ 2 • f (s • y)) = ∫ᶻ y, f y := by
  simpa [card_index_pi_k, integralZ_smul] using volumeZ_scale h n

theorem kc_conj_smul (a : K) (z : KC) : conj (a • z) = a • conj z := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def]
  exact congrArg (· * conj z) (KC.conj_ofK a)

theorem dpair (u v : Y → KC) (s y) :
    conj (qDil s v y) * qDil s u y =
      s⁻¹ ^ 2 • (conj (v (s⁻¹ • y)) * u (s⁻¹ • y)) := by
  rw [qDil, qDil, kc_conj_smul, smul_mul_assoc, mul_smul_comm, smul_smul, sq]

theorem ipd (h : SoftZ u) (k : SoftZ v) (n : s ≠ 0) :
    kip2 (qDil s u) (qDil s v) = kip2 u v := by
  simp only [kip2_kc, dpair]
  exact scale (h.conj.mul k).integrableZ (inv_ne_zero n)

theorem knd (h : SoftZ u) (n : s ≠ 0) : knorm2 (qDil s u) = knorm2 u := by
  rw [knorm2, knorm2, ←kip2_re, ←kip2_re, ipd h h n]

/-- A relative high-price bound can equivalently be given
in terms of the exact price of the central value. -/
theorem relative_iff {x y : K} (e : ExactPrice a y) :
    High b (x / y - 1) ↔ High (a + b) (x - y) := by
  rw [div_sub_one e.low.ne_zero]
  constructor
  · intro h; simpa [mul_div_cancel₀ _ e.low.ne_zero] using e.price.mul_high h
  · intro h
    rw [div_eq_mul_inv, mul_comm]
    simpa only [neg_add_cancel_left] using e.low.inv.mul_high h

structure Slack (a b : ℝ) (s : K → K) : Prop where
  arc : Arc s
  exact : ∀ t ∈ delta, ExactPrice a (s t)
  change : ∀ t ∈ delta, High (a + b) (s t - s 0)

theorem slack {s : K → K} (h : Arc s) (hb : 0 ≤ b)
    (c : ∀ t ∈ delta, High b (s t / s 0 - 1)) : ∃ a, Slack a b s := by
  have n : s 0 ≠ 0 := by
    intro e
    have x := (c _ zero_mem_delta).mono hb
    rw [e, zero_div, zero_sub] at x
    exact ExactPrice.one.low.neg x
  obtain ⟨a, e⟩ := exists_exact n
  simp only [relative_iff e] at c
  refine ⟨a, h, fun t ht => ?_, c⟩
  simpa only [add_sub_cancel] using e.add ((c t ht).mono (by linarith))

theorem Slack.inv {s : K → K} (h : Slack a b s) :
    Slack (-a) b (fun t => (s t)⁻¹) := by
  have z := h.exact _ zero_mem_delta
  refine ⟨h.arc.inv (fun t ht => (h.exact t ht).price) z.low,
    fun t ht => (h.exact t ht).inv, fun t ht => ?_⟩
  have e := h.exact t ht
  rw [inv_sub_inv e.low.ne_zero z.low.ne_zero, div_eq_mul_inv]
  exact ((h.change t ht).sub_symm.mul_price (e.mul z).low.inv).mono (by linarith)

theorem Slack.darc {u : K → Y → KC} {s : K → K} (h : Slack a (p + q) s)
    (r : Arc u) (f : ∀ t ∈ delta, PhaseBand p q (u t)) :
    Arc (fun t => qDil (s t) (u t)) := by
  intro y
  unfold qDil
  refine h.inv.arc.smul ?_
  by_cases b : Price (a - p) y
  · refine arc_diag (fun t z => u t ((s z)⁻¹ • y)) (fun t ht => ?_) (fun _ _ => r.apply _)
    refine (f t ht).hol ((s 0)⁻¹ • y) (h.inv.arc.smul (.const _)) (fun z hz => mem_disc.mpr ?_)
    rw [← sub_smul]
    exact ((h.inv.change z hz).smul_price b).mono (by linarith)
  refine (Arc.const 0).congr fun t ht => Eq.symm (by_contra fun n => b ?_)
  have e := h.exact t ht
  simpa only [smul_inv_smul₀ e.low.ne_zero, sub_eq_add_neg] using e.price.smul ((f t ht).support _ n)

theorem Slack.mono {s : K → K} (h : Slack a b s) (l : p ≤ b) :
    Slack a p s :=
  ⟨h.arc, h.exact, fun t ht => (h.change t ht).mono (by linarith)⟩

theorem local_exact {s : A → K} (h : HolAt s x) (e : ExactPrice a (s x)) :
    ∀ᶠ t in nhdsZ x, ExactPrice a (s t) := by
  filter_upwards [h.contAtZ.tendsto.eventually (eventually_high_nhdsZ a)] with t g
  simpa only [add_sub_cancel] using e.add g

theorem local_slack {s : A → K} (h : HolAt s x) (e : ExactPrice a (s x)) (b) :
    ∀ᶠ g in micros x, Slack a b (fun t => s (g t)) := by
  filter_upwards [germ.mp h, samples (local_exact h e), change_small h (a + b)] with g hab hex hch
  exact ⟨hab, hex, hch⟩

theorem Spray.dil {f : A → Y → KC} {s : A → K} (h : Spray f x) (r : HolAt s x)
    (n : s x ≠ 0) : Spray (fun t => qDil (s t) (f t)) x := by
  obtain ⟨p, b⟩ := h.band
  obtain ⟨a, e⟩ := exists_exact n
  refine ⟨germ.mpr ?_, max (p-a) (p + a), ?_⟩
  · filter_upwards [germ.mp h.hol, samples b, local_slack r e (p + p)] with g c d k
    exact k.darc c d
  · filter_upwards [b, local_exact r e] with t d c
    exact (dpb d c).mono (le_max_left ..) (le_max_right ..)

theorem dder (h : SoftZ u) (n : s ≠ 0) :
    HasDifZ (fun t => qDil t u) s s (qDil s (qDilGen u)) := by
  refine ((Spray.const h).dil .id n).check fun y => ?_
  have a := (HasDifZ.id (x := s) (v := s)).inv n
  rw [show -s/s ^ 2 = -s⁻¹ by field_simp] at a
  have b := a.smul ((a.smul (.const y)).comp (h.holAt _))
  rw [smul_zero, add_zero, neg_smul _ y, (h.holAt _).difZ_dir_neg] at b
  rw [qDil, qDilGen, neg_add, smul_add, smul_neg, ←neg_smul]
  exact b

theorem dder' (h : SoftZ u) (n : s ≠ 0) (c) :
    HasDifZ (fun t => qDil t u) s c ((c/s) • qDil s (qDilGen u)) := by
  simpa only [smul_eq_mul, div_mul_cancel₀ _ n] using (dder h n).dir_smul (c/s)

theorem dchain {f : K → Y → KC} {s : K → K} {x c a}
    (h : Spray f x) (r : HolAt s x) (n : s x ≠ 0)
    (df : HasDifZ f x c u) (dr : HasDifZ s x c a) :
    HasDifZ (fun t => qDil (s t) (f t)) x c
      (qDil (s x) (u + (a/s x) • qDilGen (f x))) := by
  rw [qDil_add_state, qDil_smulK]
  exact Spray.vary (fun t => (qDilLinear (s t)).restrictScalars K) (fun k => k.dil r n) h df
    (((Spray.const h.soft).dil .id n).follow r dr (dder' h.soft n a))

theorem dder_one (h : SoftZ u) :
    HasDifZ (fun t => qDil t u) 1 1 (qDilGen u) := by
  simpa only [qDil_one] using dder h one_ne_zero

theorem dgen_ip (h : SoftZ u) (k : SoftZ v) :
    kip2 (qDilGen u) v = -kip2 u (qDilGen v) := by
  have d := ((Spray.const h).dil .id one_ne_zero).kip
    ((Spray.const k).dil .id one_ne_zero) (dder_one h) (dder_one k)
  rw [qDil_one, qDil_one] at d
  exact eq_neg_of_add_eq_zero_left ((d.congr
    ((local_exact HolAt.id ExactPrice.one).mono fun _ e => ipd h k e.low.ne_zero)).uniq (.const _))

open Wt

theorem dgen_eq (h : SoftZ u) :
    qDilGen u = -(u + ∑ i, X i (diff (yAxis i) u)) := by
  funext y
  rw [qDilGen, Pi.neg_apply, Pi.add_apply, Finset.sum_apply, ←Polar.dif_resolve (h.holAt y)]
  rfl

theorem dgen_band (h : PhaseBand p q u) : PhaseBand p q (qDilGen u) := by
  rw [dgen_eq h.softZ, Fin.sum_univ_two]
  have k i : PhaseBand p q (X i (diff (yAxis i) u)) :=
    (h.difZ _).smul_of_right (by zmove) (by intro; zmove)
  exact (h.add ((k 0).add (k 1))).neg

theorem dgen (h : SoftZ u) : SoftZ (qDilGen u) :=
  let ⟨_, e⟩ := h
  (dgen_band e).softZ

theorem dgen_packet : PacketOp qDilGen where
  soft := dgen
  tester {y} k := ⟨-qDilGen y, (dgen k).neg, fun h => by rw [kip2_neg_left, dgen_ip k h, neg_neg]⟩

/-- Change from the uncurried to the displayed form of a lift hypothesis. -/
theorem display {f : α → Y → KC} {S : Set α}
    (h : LiftsOn (Function.uncurry f) (S ×ˢ univ)) :
    LiftsOn (fun z : α × Y => f z.1 z.2) (S ×ˢ univ) := h

theorem dgen_lift {u : α → Y → KC} {S : Set α}
    (l : LiftsOn (Function.uncurry u) (S ×ˢ univ))
    (b : ∀ t ∈ S, Band p (u t)) :
    LiftsOn (Function.uncurry (fun t => qDilGen (u t))) (S ×ˢ univ) := by
  have live i : LiftsOn (fun z : α × Y => X i (diff (yAxis i) (u z.1)) z.2) (S ×ˢ univ) := by
    simp_rw [show ∀ v, diff (yAxis i) v = K.sqrt 2 • kAnnih 1 i v - X i v from
      fun v => by rw [ann_plus, add_sub_cancel_left]]
    simp only [X, Pi.smul_apply, Pi.sub_apply]
    exact LiftsOn.smul (by zmove) (((LiftsOn.const (K.sqrt 2)).smul (display (liftsOn_kAnnih 1 i l b))).sub
      (.smul (by zmove) (display l)))
  refine ((display l).add ((live 0).add (live 1))).neg.congr fun z hz => ?_
  rw [Function.uncurry, dgen_eq (b _ hz.1).softZ, Fin.sum_univ_two]; rfl

theorem dgenB (h : SoftZ u) (j) : sob j (qDilGen u) ≲ₖ sob (j + 2) u := by
  rw [dgen_eq h, Fin.sum_univ_two, sob_neg]
  have k i := softX (softDiff h (yAxis i)) i
  have e i := (xB (B := Budget.base) (softDiff h (yAxis i)) j i).trans (diffB h (j + 1) i)
  exact addB h ((k 0).add (k 1)) (monoB h (by omega)) (addB (k 0) (k 1) (e 0) (e 1))

theorem xdil (u : Y → KC) (n : s ≠ 0) (i) :
    X i (qDil s u) = s • qDil s (X i u) := by
  funext y
  rw [X, qDil, Pi.smul_apply, qDil, X, Pi.smul_apply, smul_inv_smul₀ n, smul_eq_mul,
    mul_smul, smul_comm]

theorem diffdil (h : SoftZ u) (s v) :
    diff v (qDil s u) = s⁻¹ • qDil s (diff v u) := by
  funext y
  have e := (((HasDifZ.id (x := y) (v := v)).const_smul s⁻¹).comp (h.holAt _)).const_smul s⁻¹
  rw [(h.holAt _).difZ_dir_smul] at e
  exact e.difZ

theorem dilB (h : SoftZ u) (s j) :
    sob j (qDil s u) ≲ₖ (|s| + |s|⁻¹) ^ j * sob j u := by
  rcases eq_or_ne s 0 with rfl|n
  · rw [dzero, sob_zero_state]
    exact .zero
  let r := |s| + |s|⁻¹
  have a : s ≲ₖ r := by unfold r; kgrow []
  have b : s⁻¹ ≲ₖ r := by unfold r; kgrow []
  change _ ≲ₖ r ^ j * _
  have c : (1:K) ≲ₖ r := by kgrow [a, b, n]
  induction j generalizing u with
  | zero =>
    rw [zero_order (dsoft h s), knd h n, pow_zero, one_mul, zero_order h]
  | succ j ih =>
    refine physB (dsoft h s) ?_ (fun i => ?_) (fun i => ?_)
    · rw [knd h n]
      simpa using (c.pow (j + 1)).mul (lowB h (j + 1))
    · rw [xdil _ n, sob_scaleK]
      rw [pow_succ', mul_assoc]
      exact a.abs.mul ((ih (softX h i)).trans ((KBound.refl _).mul (xB h j i)))
    · rw [diffdil h, sob_scaleK]
      rw [pow_succ', mul_assoc]
      exact b.abs.mul ((ih (softDiff h (yAxis i))).trans ((KBound.refl _).mul (diffB h j i)))

theorem dtame (h : LowTame u) (hs : s ≐ₖ[haze] 1) : LowTame (qDil s u) := by
  rw [tame] at h ⊢
  refine ⟨dsoft h.1 s, fun j => (dilB h.1 s j).up.trans ?_⟩
  have r : |s| + |s|⁻¹ ≲ₖ[haze] 1 := by kgrow [hs]
  simpa using (r.pow j).mul (h.2 j)

theorem dsub (h : SoftZ u) (hs : |s-1| ≤ 1/2) (j) :
    sob j (qDil s u - u) ≲ₖ |s-1| * sob (j + 2) u := by
  let S := uIcc 1 s
  have e t (ht : t ∈ S) : t ≐ₖ 1 := by
    have a : (1:K)/2 ≤ t ∧ t ≤ 2 := by
      rw [abs_le] at hs
      rcases mem_uIcc.mp ht with h'|h' <;> constructor <;> linarith
    kgrow [a.1, a.2]
  have n t (ht : t ∈ S) : t ≠ 0 := by kgrow [e t ht]
  have l {v} (k : SoftZ v) :=
    dlift (.id (U := S)) (u := fun _ => v) (by unfold Function.uncurry; zmove [k.lifts]; zside) n
  let d t := (1/t) • qDil t (qDilGen u)
  have ld : LiftsOn (Function.uncurry d) (S ×ˢ univ) := by
    change LiftsOn (fun z : K × Y => (1/z.1) • qDil z.1 (qDilGen u) z.2) _
    exact LiftsOn.smul (.div (.const _) (by zmove) (fun _ hz => n _ hz.1))
      (display (l (dgen h)))
  obtain ⟨p, b⟩ := dgen h
  have bd t (ht : t ∈ S) : Band p (d t) := by
    have et : ExactPrice 0 t := by kgrow [e t ht]
    have k := dpb b et
    rw [sub_zero, add_zero] at k
    exact k.const_smul (1/t)
  obtain ⟨t, ht, hj⟩ := Wt.mean (u := fun t => qDil t u)
    (fun y => (l h).comp (.pair .id (.const y)) (fun _ hz => ⟨hz, trivial⟩)) ld bd
    (fun t ht y => (dder' h (n _ (uIoo_subset_uIcc_self ht)) 1).apply y) j
  rw [qDil_one] at hj
  have z : sob j (d t) ≲ₖ sob (j + 2) u := by
    refine Wt.constB ((dilB (dgen h) t j).trans ?_) (by kgrow [e t ht])
    have r : |t| + |t|⁻¹ ≲ₖ 1 := by kgrow [e t ht]
    simpa using (r.pow j).mul (dgenB h j)
  exact (KBound.of_le (sob_nonneg ..) hj).trans ((KBound.refl _).mul z)

theorem symd (n : s ≠ 0) : KSympl (fun z : Y × Y => (s⁻¹ • z.1, s • z.2)) := by
  intro x y
  simp only [psPair, pairZ_smul_left, pairZ_smul_right, inv_mul_cancel_left₀ n,
    mul_inv_cancel_left₀ n]

theorem dwig (h : SoftZ u) (k : SoftZ v) (n : s ≠ 0) (y ξ) :
    kwig (qDil s u) (qDil s v) (y, ξ) = kwig u v (s⁻¹ • y, s • ξ) := by
  refine ((dsoft h s).kwig_sympl (dsoft k s) h k (symd n) (fun z => ?_) (y, ξ)).symm
  rw [kwin, kwin, ←ipd (k.weylShift _) h n]
  congr 1
  funext q
  simp only [qDil, weylShift, pairZ_smul_left]
  rw [←smul_sub, smul_comm (1/2 : K), ←smul_sub, pairZ_smul_right, mul_inv_cancel_left₀ n]
  exact smul_comm ..

/-! ### Quadratures -/

/-- The state exhibiting the quadrature density. In polar variables this
is dilation after rotation; use matrix rotation so no angle branch needed. -/
@[expose] def qMat (z : K × K) : Y × Y → Y × Y :=
  (fun w =>
    ((z.1 / knorm z) • w.1 + (z.2 / knorm z) • w.2,
     -((z.2 / knorm z) • w.1) + (z.1 / knorm z) • w.2))

@[expose] def qMix (z : K × K) := kRotate (qMat z)

@[expose] def scan (z : K × K) (u : Y → KC) : Y → KC :=
  qDil (knorm z) (qMix z u)

@[expose] def rz (s θ : K) : K × K := (s * K.cos θ, s * K.sin θ)

theorem rz_sq (s θ) : knorm (rz s θ) ^ 2 = s ^ 2 := by
  simp only [rz, knorm_sq, pairZ_prod, pairZ_k]
  linear_combination s ^ 2 * K.sin_sq_add_cos_sq θ

theorem rz_rad (hs : 0 < s) (θ) : knorm (rz s θ) = s :=
  (sq_eq_sq₀ (knorm_nonneg _) hs.le).mp (rz_sq ..)

theorem rz_mat (hs : 0 < s) (θ) : qMat (rz s θ) = phaseRot (-θ) := by
  funext w
  rw [qMat, rz_rad hs]
  simp only [rz, mul_div_cancel_left₀ _ hs.ne', phaseRot, K.sin_neg, K.cos_neg, neg_smul,
    sub_neg_eq_add]

theorem rz_mix (hs : 0 < s) (θ u) : qMix (rz s θ) u = qRot θ u := by
  rw [qMix, rz_mat hs, qRot]

variable {z : K × K}

theorem coords (n : z ≠ 0) : ∃ s θ, 0 < s ∧ z = rz s θ := by
  obtain ⟨θ, _, e⟩ := KC.exists_phase_Ico (.mk z.1 z.2)
  have r := congrArg KC.re e
  have i := congrArg KC.im e
  simp at r i
  have eq := (Prod.ext r.symm i.symm : z = rz _ θ)
  refine ⟨_, _, ?_, eq⟩
  refine (KC.abs_nonneg _).lt_of_ne (fun e => n ?_)
  rw [←e] at eq
  simp only [rz, zero_mul] at eq
  exact eq

theorem scan_rz (hs : 0 < s) (θ u) :
    scan (rz s θ) u = qDil s (qRot θ u) := by
  rw [scan, rz_mix hs, rz_rad hs]

@[expose] def pipe (s θ : K) (z : Y × Y) : Y × Y := phaseRot θ (s⁻¹ • z.1, s • z.2)

theorem pipe_sym (n : s ≠ 0) (θ) : KSympl (pipe s θ) :=
  (kSympl_phaseRot θ).comp (symd n)

theorem pipe_wig (h : SoftZ u) (k : SoftZ v) (n : s ≠ 0) (θ y ξ) :
    kwig (qDil s (qRot θ u)) (qDil s (qRot θ v)) (y, ξ) =
      kwig u v (pipe s θ (y, ξ)) := by
  rw [dwig (rsoft h _) (rsoft k _) n,
    ←h.kwig_kRotate k (kUnitary_phaseRot (-θ)) (pipe s θ (y, ξ)), pipe,
    ←phaseRot_add, neg_add_cancel, phaseRot_zero]
  rfl

theorem rz_dens (h : SoftZ u) (k : SoftZ v) (n : s ≠ 0) (θ y) :
    qDens (s * K.cos θ) (s * K.sin θ) u v y =
      conj (qDil s (qRot θ v) y) * qDil s (qRot θ u) y := by
  rw [←kip_kc, ←(dsoft (rsoft h _) _).marginal_kwig (dsoft (rsoft k _) _)]
  unfold qDens
  have e : (s * K.cos θ) ^ 2 + (s * K.sin θ) ^ 2 = s ^ 2 := by
    linear_combination s ^ 2 * K.sin_sq_add_cos_sq θ
  rw [e]
  refine integralZ_congr' fun ξ _ => ?_
  rw [pipe_wig h k n, pipe, phaseRot]
  have c (a : K) : s * a * (s ^ 2)⁻¹ = a * s⁻¹ := by field_simp
  simp only [c, ←mul_smul]
  rw [mul_comm s (K.sin _), mul_comm s (K.cos _)]

theorem image_dens (h : SoftZ u) (k : SoftZ v) (n : z ≠ 0) :
    qDens z.1 z.2 u v = fun y => conj (scan z v y) * scan z u y := by
  obtain ⟨s, θ, pos, rfl⟩ := coords n
  rw [scan_rz pos, scan_rz pos]
  exact funext (rz_dens h k pos.ne' θ)

theorem qmat (n : z ≠ 0) : KUnitary (qMat z) := by
  obtain ⟨s, θ, pos, rfl⟩ := coords n
  rw [rz_mat pos]
  exact kUnitary_phaseRot _

theorem ms (h : SoftZ u) (n : z ≠ 0) : SoftZ (qMix z u) := h.kRotate (qmat n)
theorem ss (h : SoftZ u) (n : z ≠ 0) : SoftZ (scan z u) := dsoft (ms h n) _

theorem ds (h : SoftZ u) (k : SoftZ v) (n : z ≠ 0) : SoftZ (qDens z.1 z.2 u v) :=
  (image_dens h k n).symm ▸ (ss k n).conj.mul (ss h n)

theorem mass (h : SoftZ u) (k : SoftZ v) (n : z ≠ 0) :
    (∫ᶻ y, qDens z.1 z.2 u v y) = kip2 v u := by
  rw [image_dens h k n, ←kip2_kc, scan, scan, ipd (ms k n) (ms h n) (knorm_pos.mpr n).ne']
  exact k.kip2_kRotate h (qmat n)

theorem skn (h : SoftZ u) (n : z ≠ 0) : knorm2 (scan z u) = knorm2 u := by
  rw [scan, knd (ms h n) (knorm_pos.mpr n).ne']
  exact h.knorm2_kRotate (qmat n)

variable [LinChangeTheory]

theorem symint {m} (hm : KSympl m) {f : Y × Y → KC} (hf : IntegrableZ f volumeZ) :
    (∫ᶻ z, f (m z)) = ∫ᶻ z, f z :=
  volumeZ_comp_sympl (e := hm.equiv) hf hm

theorem snap (n : s ≠ 0) (θ : K) (w : Y × Y) :
    (s * K.cos θ) • (pipe s θ w).1 + (s * K.sin θ) • (pipe s θ w).2 = w.1 := by
  have e : phaseRot (-θ) (pipe s θ w) = (s⁻¹ • w.1, s • w.2) := by
    rw [pipe, ←phaseRot_add, neg_add_cancel, phaseRot_zero]
  have a := congrArg Prod.fst e
  simp only [phaseRot, K.sin_neg, K.cos_neg, neg_smul, sub_neg_eq_add] at a
  rw [mul_smul, mul_smul, ←smul_add, a, smul_inv_smul₀ n]

theorem source_int {f : Y → KC} (h : SoftZ u) (k : SoftZ v) (l : Lifts f) (a b : K) :
    IntegrableZ (fun w : Y × Y => f (a • w.1 + b • w.2) * kwig u v w) volumeZ :=
  (h.kwig k).integrableZ.mul_left (by zmove [l]; zside)

theorem density {f : Y → KC} (h : SoftZ u) (k : SoftZ v) (l : Lifts f) (n : z ≠ 0) :
    (∫ᶻ y, f y * qDens z.1 z.2 u v y) =
      ∫ᶻ w, f (z.1 • w.1 + z.2 • w.2) * kwig u v w := by
  rw [image_dens h k n]
  have m := ss h n
  have r := ss k n
  have i : IntegrableZ (fun w => f w.1 * kwig (scan z u) (scan z v) w) volumeZ :=
    (m.kwig r).integrableZ.mul_left (by zmove [l]; zside)
  refine Eq.trans (Eq.trans ?_ (volumeZ_prod i).symm) ?_
  · refine integralZ_congr' fun y _ => ?_
    dsimp only
    rw [←kip_kc, ←m.marginal_kwig r]
    exact (integralZ_csmul ..).symm
  obtain ⟨s, θ, p, rfl⟩ := coords n
  rw [←symint (pipe_sym p.ne' θ) (source_int h k l (rz s θ).1 (rz s θ).2)]
  exact integralZ_congr' fun ⟨y, ξ⟩ _ => by
    rw [scan_rz p, scan_rz p, pipe_wig h k p.ne', rz]
    dsimp only
    rw [snap p.ne']

theorem ext_density {u v u' v' : Y → KC} {z z' : K × K}
    (h : SoftZ u) (k : SoftZ v) (n : z ≠ 0)
    (h' : SoftZ u') (k' : SoftZ v') (n' : z' ≠ 0)
    (e : ∀ f : Y → KC, Lifts f →
      (∫ᶻ w, f (z.1 • w.1 + z.2 • w.2) * kwig u v w) =
      ∫ᶻ w, f (z'.1 • w.1 + z'.2 • w.2) * kwig u' v' w) :
    qDens z.1 z.2 u v = qDens z'.1 z'.2 u' v' := by
  refine (ds h k n).kip2_ext (ds h' k' n') (fun f hf => ?_)
  have l := hf.conj.lifts
  rw [kip2_kc, kip2_kc, density h k l n, density h' k' l n']
  exact e _ l

theorem dens_dil {a b : K} (h : SoftZ u) (k : SoftZ v) (n : (a, b) ≠ 0) (hs : s ≠ 0) :
    qDens a b (qDil s u) (qDil s v) = qDens (a * s) (b/s) u v := by
  have nr : (a * s, b/s) ≠ 0 := by simpa [Prod.ext_iff, hs] using n
  have h' := dsoft h s
  have k' := dsoft k s
  refine ext_density (z := (a, b)) (z' := (a * s, b/s)) h' k' n h k nr (fun f l => ?_)
  refine Eq.trans ?_ (symint (symd hs) (source_int h k l (a * s) (b/s)))
  refine integralZ_congr' fun z _ => ?_
  have e1 : a • z.1 = (a * s) • s⁻¹ • z.1 := by rw [mul_smul, smul_inv_smul₀ hs]
  have e2 : b • z.2 = (b/s) • s • z.2 := by rw [←mul_smul, div_mul_cancel₀ _ hs]
  exact congrArg₂ _ (congrArg f (congrArg₂ (· + ·) e1 e2)) (dwig h k hs z.1 z.2)

theorem dens_conj (h : SoftZ u) (k : SoftZ v) (n : z ≠ 0) (y) :
    conj (qDens z.1 z.2 u v y) = qDens z.1 z.2 v u y := by
  rw [image_dens h k n, image_dens k h n, map_mul, starRingEnd_self_apply, mul_comm]

theorem dens_neg (h : SoftZ u) (k : SoftZ v) (n : z ≠ 0) (y) :
    qDens (-z.1) (-z.2) u v y = qDens z.1 z.2 u v (-y) := by
  obtain ⟨s, θ, p, rfl⟩ := coords n
  simp only [rz, ←neg_mul, rz_dens h k p.ne', rz_dens h k (neg_ne_zero.mpr p.ne')]
  rw [dpair, dpair, inv_neg, neg_smul, smul_neg, neg_sq]

theorem soft_orth (h : SoftZ u) {e} (he : KOrth e) : SoftZ (fun y => u (e y)) := by
  rw [orth_as_rot h he]
  exact h.kRotate he.invFun.kUnitary

theorem dens_orth (h : SoftZ u) (k : SoftZ v) (n : z ≠ 0) {e} (he : KOrth e) :
    qDens z.1 z.2 (fun y => u (e y)) (fun y => v (e y)) = fun y => qDens z.1 z.2 u v (e y) := by
  obtain ⟨s, θ, p, rfl⟩ := coords n
  funext y
  simp only [rz, rz_dens h k p.ne', rz_dens (soft_orth h he) (soft_orth k he) p.ne',
    rorth h he, rorth k he, qDil, he.linear.map_smul]

theorem mb (h : Band p u) (hp : 0 ≤ p) (n : z ≠ 0) : Band p (qMix z u) :=
  h.kRotate hp (qmat n)

theorem iprice (h : Band p u) (r : Price q u) : Price (q-p) (knorm2 u) := by
  have g := h.price_knorm2 r
  rw [card_index_pi_k, Nat.card_fin, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero] at g
  exact g

theorem oprice (h : Band p u) (r : Price q (knorm2 u)) : Price (q-p) u := by
  have g := h.price_of_price_knorm2 r
  rw [card_index_pi_k, Nat.card_fin, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero] at g
  exact g

theorem sprice (h : Band p u) (hp : 0 ≤ p) (lo : Low q z) (r : Price a u) :
    Price (a - p-p-q) (scan z u) := by
  refine dprice (oprice (mb h hp lo.ne_zero) ?_) (low_knorm_iff.mpr lo)
  rw [qMix, h.softZ.knorm2_kRotate (qmat lo.ne_zero)]
  exact iprice h r

theorem dens_price (h : Band p u) (k : Band p v) (hp : 0 ≤ p)
    (lo : Low q z) (r : Price a u) (s : Price b v) :
    Price (a + b-4 * p-2 * q) (qDens z.1 z.2 u v) := by
  rw [image_dens h.softZ k.softZ lo.ne_zero]
  exact fun y => (((sprice k hp lo s) y).conj.mul ((sprice h hp lo r) y)).mono (by linarith)

theorem dens_phase (h : Band p u) (k : Band p v) (hp : 0 ≤ p) (ez : ExactPrice q z) :
    PhaseBand (p-q) (p + q) (qDens z.1 z.2 u v) := by
  have e : ExactPrice q (knorm z) := ⟨price_knorm_iff.mpr ez.price, low_knorm_iff.mpr ez.low⟩
  have n := ez.low.ne_zero
  rw [image_dens h.softZ k.softZ n]
  exact (dpb (mb k hp n) e).conj.mul (dpb (mb h hp n) e)

theorem scan_band (h : Band p u) (hp : 0 ≤ p) (hi : Price (-q) z) (lo : Low q z) :
    Band (p + q) (scan z u) :=
  db (mb h hp lo.ne_zero) (price_knorm_iff.mpr hi) (low_knorm_iff.mpr lo)

theorem dens_band (h : Band p u) (k : Band p v) (hp : 0 ≤ p)
    (hi : Price (-q) z) (lo : Low q z) :
    Band (p + q) (qDens z.1 z.2 u v) := by
  rw [image_dens h.softZ k.softZ lo.ne_zero]
  exact (scan_band k hp hi lo).conj.mul (scan_band h hp hi lo)

section

variable {S : Set α} {z : α → K × K} {u v : α → Y → KC}

theorem mix_lift (g : LiftsOn z S) (l : LiftsOn (Function.uncurry u) (S ×ˢ univ))
    (b : ∀ t ∈ S, Band p (u t)) (n : ∀ t ∈ S, z t ≠ 0) :
    LiftsOn (Function.uncurry (fun t => qMix (z t) (u t))) (S ×ˢ univ) := by
  refine liftsOn_kRotate (M := fun t => qMat (z t)) ?_ l b
  unfold qMat Function.uncurry
  zmove [g, g.knorm]
  · zside
  · exact fun _ hx => (knorm_pos.mpr (n _ hx.1)).ne'

theorem scan_lift (g : LiftsOn z S) (l : LiftsOn (Function.uncurry u) (S ×ˢ univ))
    (b : ∀ t ∈ S, Band p (u t)) (n : ∀ t ∈ S, z t ≠ 0) :
    LiftsOn (Function.uncurry (fun t => scan (z t) (u t))) (S ×ˢ univ) :=
  dlift g.knorm (mix_lift g l b n) (fun t ht => (knorm_pos.mpr (n t ht)).ne')

theorem dens_lift (g : LiftsOn z S) (l : LiftsOn (Function.uncurry u) (S ×ˢ univ))
    (m : LiftsOn (Function.uncurry v) (S ×ˢ univ))
    (a : ∀ t ∈ S, Band p (u t)) (b : ∀ t ∈ S, Band p (v t)) (n : ∀ t ∈ S, z t ≠ 0) :
    LiftsOn (fun w : α × Y => qDens (z w.1).1 (z w.1).2 (u w.1) (v w.1) w.2)
      (S ×ˢ univ) :=
  ((scan_lift g m b n).conj.mul (scan_lift g l a n)).congr fun w hw =>
    congrFun (image_dens (a _ hw.1).softZ (b _ hw.1).softZ (n _ hw.1)).symm w.2

end

theorem ndist (x y : A) : |knorm x - knorm y| ≤ knorm (x - y) := by
  have e := knorm_add_le y (x - y)
  have f := knorm_add_le x (-(x - y))
  rw [add_sub_cancel] at e
  rw [knorm_neg, neg_sub, add_sub_cancel] at f
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem nexact {x : A} (e : ExactPrice q x) : ExactPrice q (knorm x) :=
  ⟨price_knorm_iff.mpr e.price, low_knorm_iff.mpr e.low⟩

theorem radius_slack {z : K → A} (g : Arc z) (hp : 0 ≤ p) (e : ExactPrice q (z 0))
    (c : ∀ t ∈ delta, High (q + p) (z t-z 0)) :
    Slack q p (fun t => knorm (z t)) := by
  have ex t (ht : t ∈ delta) : ExactPrice q (knorm (z t)) := nexact (by
    simpa using e.add ((c t ht).mono (by linarith)))
  refine ⟨(g.bilinear g pairZLinear).sqrt (p := ((2:ℕ):ℝ) * q) ?_ ?_, ex, fun t ht =>
    (high_knorm_iff.mpr (c t ht)).of_abs_le ((ndist _ _).trans (le_abs_self _))⟩
  · change Low _ (pairZ _ _)
    exact knorm_sq (z 0) ▸ ((nexact e).pow 2).low
  · have k t ht : Price (((2:ℕ):ℝ) * q) (pairZ (z t) (z t)) :=
      knorm_sq (z t) ▸ (ex t ht).price.pow 2
    exact fun t ht => (k t ht).sub (k _ zero_mem_delta)

theorem mat_close (x y : K × K) (e : Price q y) (d : High (q + p) (x - y))
    (mx : Price (-q) (knorm x)⁻¹) (dm : High (-q + p) ((knorm x)⁻¹-(knorm y)⁻¹))
    (w : Y × Y) (h : Price 0 w) :
    Price p (qMat x w-qMat y w) := by
  have quot (a b : K) (hb : Price q b) (hd : Price (q + p) (a - b)) :
      Price p (a / knorm x - b / knorm y) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_add_sub_cancel (a * _) (b * (knorm x)⁻¹),
      ←sub_mul, ←mul_sub]
    exact ((hd.mul mx).mono (by linarith)).add ((hb.mul dm.price).mono (by linarith))
  have f := quot _ _ e.fst d.price.fst
  have g := quot _ _ e.snd d.price.snd
  have gneg (a b : Y) : -a - -b = -(a - b) := by rw [neg_sub_neg, neg_sub]
  unfold qMat
  rw [Prod.mk_sub_mk, add_sub_add_comm, add_sub_add_comm (-(_ • _)), gneg,
    ←sub_smul, ←sub_smul, ←sub_smul, ←sub_smul]
  simpa only [add_zero] using ((f.smul h.fst).add (g.smul h.snd)).pair
    ((g.smul h.fst).neg.add (f.smul h.snd))

theorem scan_arc {z : K → K × K} {u : K → Y → KC} (g : Arc z) (r : Arc u)
    (b : ∀ t ∈ delta, Band p (u t)) (hp : 0 ≤ p) (e : ExactPrice q (z 0))
    (c : ∀ t ∈ delta, High (q + 2 * p) (z t-z 0)) :
    Arc (fun t => scan (z t) (u t)) := by
  have s := radius_slack g (by linarith) e c
  have n t ht : z t ≠ 0 := (low_knorm_iff.mp (s.exact t ht).low).ne_zero
  have m : Arc (fun t => qMat (z t)) := by
    intro w
    simp only [qMat, div_eq_mul_inv]
    zmove [g, s.inv.arc]
  have a := arc_kRotate m r hp b (fun t ht => qmat (n t ht)) (fun t ht =>
    mat_close _ _ e.price (c t ht) (s.inv.exact t ht).price (s.inv.change t ht))
  rw [two_mul] at s
  exact s.darc a (fun t ht => mb (b t ht) hp (n t ht))

@[expose] def flipC : KC →ₗ[K] KC where
  toFun := conj
  map_add' := map_add conj
  map_smul' := kc_conj_smul

theorem conj_arc {f : K → KC} (h : Arc f) : Arc (fun t => conj (f t)) :=
  h.linear flipC

theorem dens_arc {z : K → K × K} {u v : K → Y → KC} (g : Arc z)
    (hu : Arc u) (hv : Arc v)
    (bu : ∀ t ∈ delta, Band p (u t)) (bv : ∀ t ∈ delta, Band p (v t))
    (hp : 0 ≤ p) (lo : Low q (z 0))
    (c : ∀ t ∈ delta, High (2 * p + q) (z t-z 0)) :
    Arc (fun t => qDens (z t).1 (z t).2 (u t) (v t)) := by
  obtain ⟨r, e⟩ := exists_exact lo.ne_zero
  have l : r ≤ q := le_of_not_gt fun h => lo (e.price.high h)
  have d t ht := (c t ht).mono (show r + 2 * p ≤ _ by linarith)
  intro y
  refine ((conj_arc ((scan_arc g hv bv hp e d).apply y)).mul ((scan_arc g hu bu hp e d).apply y)).congr
    fun t ht => ?_
  have a := lo.add ((c t ht).mono (by linarith))
  rw [add_sub_cancel] at a
  exact congrFun (image_dens (bu t ht).softZ (bv t ht).softZ a.ne_zero).symm y

theorem sspray (h : SoftZ u) (n : z ≠ 0) : Spray (fun z => scan z u) z := by
  obtain ⟨p, b, hp⟩ := (h.bands.and (eventually_ge_atTop 0)).exists
  obtain ⟨q, e⟩ := exists_exact n
  have near : ∀ᶠ t in nhdsZ z, ExactPrice q t := by
    filter_upwards [eventually_high_nhdsZ q] with t ht
    simpa using e.add ht
  refine ⟨germ.mpr ?_, p+|q|, near.mono fun _ a => scan_band b hp (a.price.mono (neg_abs_le _))
    (a.low.mono (le_abs_self _))⟩

  filter_upwards [samples near, germ.mp (HolAt.id (x := z)), change_small HolAt.id (q + 2 * p)]
    with g a k l
  exact scan_arc k (.const _) (fun _ _ => b) hp (a _ zero_mem_delta) l

theorem Spray.cross {f g : A → Y → KC} (h : Spray f x) (k : Spray g x) :
    Spray (fun t y => conj (g t y) * f t y) x := by
  obtain ⟨p, a, b⟩ := (h.bands.and k.bands).exists
  refine ⟨germ.mpr ?_, p, (a.and b).mono fun _ e => e.2.conj.mul e.1⟩
  filter_upwards [germ.mp h.hol, germ.mp k.hol] with _ hf hg
  exact fun y => (conj_arc (hg.apply y)).mul (hf.apply y)

theorem nz {x : A} (n : x ≠ 0) : ∀ᶠ y in nhdsZ x, y ≠ 0 := by
  obtain ⟨q, e⟩ := exists_exact n
  filter_upwards [eventually_high_nhdsZ q] with y hy
  simpa using (e.low.add hy).ne_zero

theorem dens_der (h : SoftZ u) (k : SoftZ v) (n : z ≠ 0) (d) :
    HasDifZ (fun z => qDens z.1 z.2 u v) z d (fun y =>
      conj (difZ (fun z => scan z v) z d y) * scan z u y +
      conj (scan z v y) * difZ (fun z => scan z u) z d y) := by
  have a := sspray h n
  have b := sspray k n
  refine ((a.cross b).check (fun y => ?_)).congr
    ((nz n).mono fun _ m => (image_dens h k m).symm)
  exact (((b.der d).apply y).linear flipC).mul ((a.der d).apply y)

theorem posNear (p : 0 < s) : ∀ᶠ x in nhdsZ s, 0 < x := by
  obtain ⟨q, e⟩ := exists_exact p.ne'
  filter_upwards [eventually_high_nhdsZ q] with x hx
  have b := hx.abs_lt e.low
  rw [abs_of_pos p, abs_lt] at b
  linarith

theorem scan_path {f g : K → K} {x D B} (h : SoftZ u) (r : HolAt f x)
    (a : HolAt g x) (p : 0 < f x)
    (df : HasDifZ f x 1 D) (dg : HasDifZ g x 1 B) :
    difZ (fun z => scan z u) (rz (f x) (g x))
      (D * (g x).cos + f x * (-(g x).sin * B), D * (g x).sin + f x * ((g x).cos * B))
    = qDil (f x) (B • qRot (g x) (qRotGen u) + (D/f x) • qDilGen (qRot (g x) u)) := by
  have ds : HasDifZ (fun t => rz (f t) (g t)) x 1 _ :=
    (df.mul dg.cos).pair (df.mul dg.sin)
  have n : rz (f x) (g x) ≠ 0 := knorm_pos.mp (by rw [rz_rad p];exact p)
  have k := sspray h n
  have b := rchain (.const h) a (.const _) dg
  rw [zero_add, qRot_smulK] at b
  have c := dchain ((Spray.const h).rot a) r p.ne' b df
  funext y
  have z := ds.comp (k.hol.apply y)
  rw [((k.der _).apply y).difZ] at z
  refine (z.congr ?_).uniq (c.apply y)
  exact (r.contAtZ.tendsto.eventually (posNear p)).mono fun t ht => congrFun (scan_rz ht (g t) u) y

theorem scan_formula (h : SoftZ u) (p : 0 < s) (θ) (d : K × K) :
    ∃ a b, |a| ≤ knorm d / s ∧ |b| ≤ knorm d / s ∧
      difZ (fun z => scan z u) (rz s θ) d =
        qDil s (b • qRot θ (qRotGen u) + a • qDilGen (qRot θ u)) := by
  let v := (θ.cos, θ.sin)
  let w := (-θ.sin, θ.cos)
  have nv : knorm v = 1 := by
    simpa only [rz, one_mul] using rz_rad (s := 1) zero_lt_one θ
  have nw : knorm w = 1 := by
    rw [←sq_eq_sq₀ (knorm_nonneg _) zero_le_one]
    simpa only [w, knorm_sq, pairZ_prod, pairZ_k, neg_sq, one_pow, ←sq] using K.sin_sq_add_cos_sq θ
  have bound (x) (n : knorm x = 1) : |pairZ d x / s| ≤ knorm d / s := by
    rw [abs_div, abs_of_pos p]
    exact div_le_div_of_nonneg_right (by simpa [n] using abs_pairZ_le d x) p.le
  let D := pairZ d v
  let B := pairZ d w / s
  refine ⟨D/s, B, bound _ nv, bound _ nw, ?_⟩
  have l (x y) : HolAt (fun t : K => x + t * y) 0 := .add (.const _) (.mul .id (.const _))
  have dl (x y) : HasDifZ (fun t : K => x + t * y) 0 1 y := by
    simpa using (HasDifZ.const x).add ((HasDifZ.id (x := 0) (v := 1)).mul (.const y))
  have e := scan_path h (l s D) (l θ B) (by simpa using p) (dl _ _) (dl _ _)
  rw [zero_mul, add_zero, zero_mul, add_zero] at e

  refine Eq.trans (congrArg (difZ _ _) ?_) e
  have t (x : K) : s * (x * B) = x * pairZ d w := by
    rw [mul_left_comm]
    unfold B
    rw [mul_div_cancel₀ _ p.ne']
  rw [t, t]
  symm
  simp only [D, v, w, pairZ_prod, pairZ_k, Prod.ext_iff]
  constructor
  · linear_combination d.1 * K.sin_sq_add_cos_sq θ
  · linear_combination d.2 * K.sin_sq_add_cos_sq θ

theorem soft_add (h : SoftZ u) (k : SoftZ v) : SoftZ (u + v) := h.add k
theorem soft_scale (h : SoftZ u) (c : K) : SoftZ (c • u) := h.const_smul c

theorem scan_est (h : SoftZ u) (n : z ≠ 0) (d : K × K) :
    knorm2 (difZ (fun z => scan z u) z d) ≲ₖ (knorm d / knorm z) * sob 2 u := by
  obtain ⟨s, θ, p, rfl⟩ := coords n
  obtain ⟨a, b, ha, hb, e⟩ := scan_formula h p θ d
  have hh := soft_scale (rsoft (rgen h) θ) b
  have k := soft_scale (dgen (rsoft h θ)) a
  rw [e, knd (soft_add hh k) p.ne', rz_rad p, ←zero_order (soft_add hh k)]
  refine addB hh k (scaleB (.of_abs_le (hb.trans (le_abs_self _))) ?_)
    (scaleB (.of_abs_le (ha.trans (le_abs_self _))) ?_)
  · rw [sob_rot (rgen h)]
    exact .of_le (sob_nonneg ..) (sob_rgen h 0)
  · simpa only [sob_rot h] using dgenB (rsoft h θ) 0

theorem spray_mean {f g : K → Y → KC}
    (l : LiftsOn (Function.uncurry f) (Icc 0 1 ×ˢ univ))
    (h : ∀ t ∈ Icc 0 1, Spray f t)
    (d : ∀ t ∈ Icc 0 1, HasDifZ f t 1 (g t)) :
    ∃ t ∈ Icc 0 1, knorm2 (f 1-f 0) ≤ knorm2 (g t) := by
  let v := f 1-f 0
  have s : SoftZ v := (h _ (right_mem_Icc.mpr zero_le_one)).soft.sub
    (h _ (left_mem_Icc.mpr zero_le_one)).soft
  have lift : LiftsOn (fun t => (kip2 v (f t)).re) (Icc 0 1) := by
    obtain ⟨p, b⟩ := s
    exact (liftsOn_kip2 (f := fun _ => v) (by unfold Function.uncurry; zmove [b.lifts]; zside) l
      (fun _ _ _ n _ => b.support _ n)).re
  obtain ⟨t, ht, e⟩ := mean_valueZ (f' := fun t => (kip2 v (g t)).re) zero_lt_one lift (by
    intro t ht
    have k := Ioo_subset_Icc_self ht
    have b := (Spray.const s).kip (h t k) (.const _) (d t k)
    rw [kip2_zero_left, zero_add] at b
    exact b.linear KC.reₗ)
  have k := Ioo_subset_Icc_self ht
  have sg : SoftZ (g t) := (d t k).difZ ▸ ((h _ k).jet 1).2
  rw [← KC.sub_re, ←kip2_sub_right, kip2_re, sub_zero, mul_one] at e
  refine ⟨_, k, show knorm2 v ≤ _ from ?_⟩
  by_contra! lt
  apply (mul_lt_mul_of_pos_left lt ((knorm2_nonneg _).trans_lt lt)).not_ge
  rw [←sq, s.integrableZ.knorm2_sq]
  exact e.le.trans ((le_abs_self _).trans ((KC.abs_re_le_abs _).trans
    (s.integrableZ.kip2_abs_le sg.integrableZ)))

theorem scan_near (h : SoftZ u) {w : K × K} (n : z ≠ 0)
    (c : knorm (z-w) ≤ knorm z / 2) :
    knorm2 (scan z u - scan w u) ≲ₖ (knorm (z-w)/knorm z) * sob 2 u := by
  let r (t : K) := w + t • (z-w)
  have pos := knorm_pos.mpr n
  have lo t (ht : t ∈ Icc 0 1) : knorm z / 2 ≤ knorm (r t) := by
    have e : z - r t = (1-t) • (z-w) := by rw [sub_smul, one_smul, sub_sub]
    have b := le_of_abs_le (ndist z (r t))
    rw [e, knorm_smulK, abs_of_nonneg (sub_nonneg.mpr ht.2)] at b
    nlinarith [ht.1, knorm_nonneg (z-w)]
  have nz t ht : r t ≠ 0 := knorm_pos.mp ((half_pos pos).trans_le (lo t ht))
  have j t : HolAt r t := .add (.const _) (.smul .id (.const _))
  obtain ⟨p, b⟩ := h
  have l := scan_lift (z := r) (u := fun _ => u) (by unfold r; zmove)
    (by unfold Function.uncurry; zmove [b.lifts]; zside) (fun _ _ => b) nz

  have s t ht := sspray b.softZ (nz t ht)
  have dr t : HasDifZ r t 1 (z-w) := by
    simpa using (HasDifZ.const w).add ((HasDifZ.id (x := t) (v := 1)).smul (.const (z-w)))
  obtain ⟨t, ht, g⟩ := spray_mean (g := fun t => difZ (fun z => scan z u) (r t) (z-w))
    l (fun t ht => (s t ht).comp (j t))
    (fun t ht => (s t ht).follow (j t) (dr t) ((s t ht).der _))
  rw [show r 0=w by simp [r], show r 1=z by simp [r]] at g
  refine ((KBound.of_le (knorm2_nonneg _) g).trans (scan_est b.softZ (nz t ht) (z-w))).trans ?_
  kgrow [lo t ht, pos]

theorem scan_sub (h : SoftZ u) {w} (n : z ≠ 0) (m : w ≠ 0) :
    knorm2 (scan z u - scan w u) ≲ₖ (knorm (z-w)/knorm z) * sob 2 u := by
  rcases le_total (knorm (z-w)) (knorm z / 2) with c|c
  · exact scan_near h n c
  have r := (ss h n).integrableZ.knorm2_add_le (ss h m).integrableZ.neg
  change knorm2 (scan z u + -scan w u) ≤ _ + knorm2 (-scan w u) at r
  rw [knorm2_neg, skn h n, skn h m] at r
  rw [sub_eq_add_neg]
  refine (KBound.of_le (knorm2_nonneg _) r).trans ?_
  kgrow [knorm_pos.mpr n, c, low h 2, knorm2_nonneg u]

@[expose] def L1 (u : Y → KC) : K := ∫ᶻ y, (u y).abs

theorem CS (h : IntegrableZ u volumeZ) (k : IntegrableZ v volumeZ) :
    (∫ᶻ y, (u y).abs * (v y).abs) ≤ knorm2 u * knorm2 v := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (knorm2_nonneg _) (knorm2_nonneg _))
  rw [mul_pow, ←energy_mass h, ←energy_mass k]
  exact integralZ_mul_sq_le (int_abs h) (int_abs k)

theorem l1_pos (h : SoftZ u) : 0 ≤ L1 u :=
  volumeZ_nonneg (int_abs h.integrableZ) fun _ => KC.abs_nonneg _

theorem l1_cross (h : SoftZ u) (k : SoftZ v) :
    L1 (fun y => conj (v y) * u y) ≤ knorm2 u * knorm2 v := by
  rw [L1, mul_comm]
  simp only [KC.abs_mul, KC.abs_conj]
  exact CS k.integrableZ h.integrableZ

theorem l1_add (h : SoftZ u) (k : SoftZ v) :
    L1 (u + v) ≤ L1 u + L1 v := by
  rw [L1, L1, L1, ←integralZ_add]
  exact integralZ_mono (int_abs (h.add k).integrableZ)
    ((int_abs h.integrableZ).add (int_abs k.integrableZ)) fun _ _ => KC.abs_add_le ..

theorem dens_L1 (h : SoftZ u) (k : SoftZ v) (n : z ≠ 0) :
    L1 (qDens z.1 z.2 u v) ≤ knorm2 u * knorm2 v := by
  rw [image_dens h k n, ←skn h n, ←skn k n]
  exact l1_cross (ss h n) (ss k n)

theorem l1_diff {a b : Y → KC} (h : SoftZ u) (k : SoftZ v) (l : SoftZ a) (m : SoftZ b) :
    L1 ((fun y => conj (v y) * u y)-(fun y => conj (b y) * a y)) ≤
      knorm2 (u-a) * knorm2 v + knorm2 a * knorm2 (v-b) := by
  have e : (fun y => conj (v y) * u y)-(fun y => conj (b y) * a y) =
      (fun y => conj (v y) * (u y - a y)) + (fun y => conj (v y-b y) * a y) := ?_
  rw [e]
  exact (l1_add (k.conj.mul (h.sub l)) ((k.sub m).conj.mul l)).trans
    (_root_.add_le_add (l1_cross (h.sub l) k) (l1_cross l (k.sub m)))
  funext y
  rw [Pi.sub_apply, Pi.add_apply, mul_sub, map_sub, sub_mul, sub_add_sub_cancel]

theorem dens_sub (h : SoftZ u) (k : SoftZ v) {w} (n : z ≠ 0) (m : w ≠ 0) :
    L1 (qDens z.1 z.2 u v - qDens w.1 w.2 u v) ≲ₖ
      (knorm (z-w)/knorm z) * (sob 2 u * knorm2 v + knorm2 u * sob 2 v) := by
  have s : SoftZ (qDens z.1 z.2 u v - qDens w.1 w.2 u v) := (ds h k n).sub (ds h k m)
  rw [image_dens h k n, image_dens h k m] at s ⊢
  refine (KBound.of_le (l1_pos s) (l1_diff (ss h n) (ss k n) (ss h m) (ss k m))).trans ?_
  rw [skn k n, skn h m]
  kgrow [scan_sub h n m, scan_sub k n m, sob_nonneg 2 u, sob_nonneg 2 v,
    knorm2_nonneg u, knorm2_nonneg v]

theorem t_soft (h : LowTame u) : SoftZ u := (tame.mp h).1

theorem t_plus (h : LowTame u) (k : LowTame v) : LowTame (u + v) := by
  rw [tame] at *
  exact ⟨h.1.add k.1, fun j => addB h.1 k.1 (h.2 j) (k.2 j)⟩

theorem t_scale (h : LowTame u) (k : s ≲ₖ[haze] 1) : LowTame (s • u) := by
  rw [tame] at h ⊢
  exact ⟨h.1.const_smul s, fun j => constB (h.2 j) k⟩

theorem t_rotGen (h : LowTame u) : LowTame (qRotGen u) := by
  rw [tame] at *
  exact ⟨rgen h.1, fun j =>
    (KBound.of_le (sob_nonneg ..) (sob_rgen h.1 j)).trans (h.2 (j + 2))⟩

theorem t_dilGen (h : LowTame u) : LowTame (qDilGen u) := by
  rw [tame] at *
  exact ⟨dgen h.1, fun j => (dgenB h.1 j).up.trans (h.2 (j + 2))⟩

theorem t_conj (h : LowTame u) : LowTame (fun y => conj (u y)) := by
  rw [tame] at *
  exact ⟨h.1.conj, fun j => by rw [Wt.sob_conj h.1]; exact h.2 j⟩

theorem t_mul (h : LowTame u) (k : LowTame v) : LowTame (u * v) := by
  rw [tame] at *
  refine ⟨h.1.mul k.1, fun j =>
    (multiply h.1 k.1 le_rfl (Nat.le_add_right _ 4) (by omega)).up.trans ?_⟩
  simpa using (h.2 j).mul (k.2 (j + 4))

theorem hazy_ne (e : knorm z ≐ₖ[haze] 1) : z ≠ 0 := knorm_pos.mp
  ((knorm_nonneg _).lt_of_ne' (by kgrow [e]))

theorem t_scan (h : LowTame u) (e : knorm z ≐ₖ[haze] 1) : LowTame (scan z u) := by
  obtain ⟨s, θ, p, rfl⟩ := coords (hazy_ne e)
  rw [rz_rad p] at e
  rw [scan_rz p]
  exact dtame (rtame h θ) e

theorem t_sder (h : LowTame u) (e : knorm z ≐ₖ[haze] 1) {d} (b : knorm d ≲ₖ[haze] 1) :
    LowTame (difZ (fun z => scan z u) z d) := by
  obtain ⟨s, θ, p, rfl⟩ := coords (hazy_ne e)
  rw [rz_rad p] at e
  obtain ⟨a, c, ha, hc, g⟩ := scan_formula (t_soft h) p θ d
  rw [g]
  exact dtame (t_plus
    (t_scale (rtame (t_rotGen h) θ) (by kgrow [e, hc, b]))
    (t_scale (t_dilGen (rtame h θ)) (by kgrow [e, ha, b]))) e

theorem t_dens (h : LowTame u) (k : LowTame v) (e : knorm z ≐ₖ[haze] 1) :
    LowTame (qDens z.1 z.2 u v) := by
  rw [image_dens (t_soft h) (t_soft k) (hazy_ne e)]
  exact t_mul (t_conj (t_scan k e)) (t_scan h e)

theorem t_dder (h : LowTame u) (k : LowTame v)
    (e : knorm z ≐ₖ[haze] 1) {d} (b : knorm d ≲ₖ[haze] 1) :
    LowTame (difZ (fun z => qDens z.1 z.2 u v) z d) := by
  rw [(dens_der (t_soft h) (t_soft k) (hazy_ne e) d).difZ]
  exact t_plus (t_mul (t_conj (t_sder k e b)) (t_scan h e))
    (t_mul (t_conj (t_scan k e)) (t_sder h e b))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd

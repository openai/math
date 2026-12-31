module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Specs
import OAI.MathematicalPhysics.NewtonianGravity.RecedesOps
import OAI.MathematicalPhysics.NewtonianGravity.MainBasic
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Radial
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.Extra
import OAI.MathematicalPhysics.NewtonianGravity.FiberMap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Removing the total-mass normalization

In §1 we are free to choose units. Here we make explicit that all three
theorems formulated in `Main.Specs` (in full, including rates) apply
equally without normalizing total mass, assuming the normalized statements:

* `Thresholds.anyMass` (Theorem 1.1)
* `Support.anyMass` (Theorem A)
* `Realization.anyMass`, `StrongRealization.anyMass` (Theorem B)

We keep the convention that the gravitational constant is one (thus a
mass `m i` corresponds to `G` times the mass if other units would have
gravitational constant `G`; the same factor then applies to energy and
angular momentum values).

Multiply all masses by `a³`, lengths by `a`, leave time unchanged. The
lifetime, statistics and prescriptions then need no change; both energy
and angular momentum scale by `a^5`. For `StrongRealization` we allow
an arbitrarily small loss when transferring the `Recedes` exponent.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open MeasureTheory Set Filter Asymptotics Topology

section

variable {n d : ℕ} {m m' : Mass (Fin n)} {a : ℝ}

/-- The unit change. -/
public structure UnitChange (m m' : Mass (Fin n)) (a : ℝ) : Prop where
  pos : 0 < a
  mass : m.Pos
  eq : ∀ i, m' i = a ^ 3 * m i

namespace UnitChange

variable (h : UnitChange m m' a)

include h

public lemma mass' : m'.Pos :=
  fun i => (mul_pos (pow_pos h.pos _) (h.mass i)).trans_eq (h.eq i).symm

public lemma total : m'.total = a ^ 3 * m.total := by
  simp only [Mass.total, Mass.weight, h.eq, Finset.mul_sum]

public lemma inverse : UnitChange m' m a⁻¹ where
  pos := inv_pos.mpr h.pos
  mass := h.mass'
  eq i := by rw [h.eq, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ h.pos.ne')]

/-! ### The equation of motion -/

public lemma regular (z : Phase (Fin n) d) : a • z ∈ ordinary ↔ z ∈ ordinary :=
  smul_regularConfig h.pos.ne'

private lemma accel (q : Config (Fin n) d) : m'.accel (a • q) = a • m.accel q := by
  have hr : m'.accel q = a ^ 3 • m.accel q := by
    funext i
    simp only [Pi.smul_apply, Mass.accel, h.eq, Finset.smul_sum, mul_smul]
  rw [m'.accel_smul h.pos.le, hr, smul_smul, pow_succ a 2,
    inv_mul_cancel_left₀ (pow_ne_zero _ h.pos.ne')]

private lemma scale : (m.vf d).Scale (m'.vf d) 1 (a • 1) where
  dom _ hz := (h.regular _).mpr hz
  vec z _ := by
    rw [one_smul]
    exact Prod.ext rfl (h.accel _)

variable (s : Side) (z : Phase (Fin n) d)

public lemma equations :
    (m'.vf d).times (a • z) = (m.vf d).times z ∧
      ∀ t, (m'.vf d).flow t (a • z) = a • (m.vf d).flow t z :=
  h.scale.conjugate_one h.inverse.scale (inv_smul_smul₀ h.pos.ne' z)

public lemma life : (m'.vf d).life s (a • z) = (m.vf d).life s z := by
  rw [VF.life_eq, VF.life_eq, (h.equations z).1]

public lemma endFilter : (m'.vf d).endFilter s (a • z) = (m.vf d).endFilter s z := by
  rw [VF.endFilter, h.life]

public lemma endScale : m'.endScale s (a • z) = m.endScale s z := by
  funext t
  rw [Mass.endScale, h.life]; rfl

public lemma endDiam : m'.endDiam s (a • z) = fun t => a * m.endDiam s z t := by
  funext t
  rw [Mass.endDiam, Mass.endDiam, (h.equations z).2, Prod.smul_fst, diameter_smul,
    abs_of_pos h.pos]

public lemma normal : m'.Normal s (a • z) ↔ m.Normal s z := by
  unfold Mass.Normal
  simp only [h.regular, h.life, (h.equations z).2, Prod.smul_fst, smul_comm _ a]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨v, hv⟩
    exact ⟨_, (hv.const_smul a⁻¹).congr fun _ => inv_smul_smul₀ h.pos.ne' _⟩
  · rintro ⟨v, hv⟩
    exact ⟨_, hv.const_smul a⟩

public lemma super : m'.Super s (a • z) ↔ m.Super s z := by
  simp only [Mass.Super, h.regular, h.life, (h.equations z).2, Prod.smul_fst, diameter_smul,
    abs_of_pos h.pos, mul_div_assoc, tendsto_const_mul_atTop_of_pos h.pos]

public lemma explosive : m'.Explosive s (a • z) ↔ m.Explosive s z := by
  simp only [Mass.Explosive, h.regular, h.life, h.endFilter, (h.equations z).2, Prod.smul_fst,
    diameter_smul, abs_of_pos h.pos, tendsto_const_mul_atTop_of_pos h.pos]

public lemma classified : m'.Classified s (a • z) ↔ m.Classified s z :=
  or_congr (h.normal s z) (or_congr (h.super s z) (h.explosive s z))

/-! ### Growth laws -/

omit h in
private lemma log_shift (ha : 0 < a) {l : Filter ℝ} (D : ℝ → ℝ) {X : ℝ → ℝ}
    (hx : Tendsto X l atTop) :
    Tendsto (fun t => Real.log (a * D t) / X t - Real.log (D t) / X t) l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := ‖Real.log a‖) |>.div_atTop hx)
  refine (hx.eventually (eventually_gt_atTop 0)).mono fun t ht => ?_
  rw [← sub_div, norm_div, Real.norm_of_nonneg ht.le]
  gcongr
  by_cases hd : D t = 0
  · rw [hd, mul_zero, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [Real.log_mul ha.ne' hd, add_sub_cancel_right]

omit h in
private lemma lim_le {l : Filter ℝ} [l.NeBot] {u v : ℝ → ℝ}
    (hs : Tendsto (v - u) l (𝓝 0)) :
    liminf (fun t => (u t : EReal)) l ≤ liminf (fun t => (v t : EReal)) l ∧
      limsup (fun t => (u t : EReal)) l ≤ limsup (fun t => (v t : EReal)) l := by
  have e := (EReal.tendsto_coe.mpr hs).liminf_eq
  rw [EReal.coe_zero] at e
  have eq : (fun t => (v t : EReal)) =
      (fun t => (u t : EReal)) + (fun t => ((v - u) t : EReal)) := by
    funext t
    rw [Pi.add_apply, ← EReal.coe_add, Pi.sub_apply, add_sub_cancel]
  rw [eq]
  constructor
  · exact le_trans (by rw [e, add_zero]) EReal.le_liminf_add
  · exact le_trans (by rw [e, add_zero]) EReal.le_limsup_add

public lemma powers :
    m'.lowerPower s (a • z) = m.lowerPower s z ∧ m'.upperPower s (a • z) = m.upperPower s z := by
  simp only [Mass.lowerPower, Mass.upperPower, h.endFilter]
  have hs : Tendsto (m'.power s (a • z) - m.power s z) ((m.vf d).endFilter s z) (𝓝 0) := by
    unfold Mass.power
    rw [h.endDiam, h.endScale]
    exact log_shift h.pos _ (Real.tendsto_log_atTop.comp (m.endScale_tendsto s z))
  have hs' : Tendsto (m.power s z - m'.power s (a • z)) ((m.vf d).endFilter s z) (𝓝 0) := by
    rw [← neg_sub, ← neg_zero (G := ℝ)]
    exact hs.neg
  obtain ⟨l, u⟩ := lim_le hs
  obtain ⟨l', u'⟩ := lim_le hs'
  exact ⟨l'.antisymm l, u'.antisymm u⟩

private lemma outcome : m'.outcome s (a • z) = m.outcome s z := by
  classical
  simp only [Mass.outcome, h.super, h.explosive, (h.powers s z).1, (h.powers s z).2,
    Mass.lifeParam, h.life]

public lemma outcomePair : m'.outcomePair (a • z) = m.outcomePair z :=
  Prod.ext (h.outcome _ z) (h.outcome _ z)

omit h in
private lemma loglog_shift (ha : 0 < a) {l : Filter ℝ} {D X : ℝ → ℝ}
    (hd : Tendsto D l atTop) (hx : Tendsto X l atTop) :
    Tendsto (fun t => Real.log (Real.log (a * D t)) / X t -
      Real.log (Real.log (D t)) / X t) l (𝓝 0) := by
  have hr := ((tendsto_const_nhds (x := Real.log a)).div_atTop
    (Real.tendsto_log_atTop.comp hd)).add_const 1
  rw [zero_add, Function.comp_def] at hr
  refine ((hr.log one_ne_zero).div_atTop hx).congr' ?_
  have hd' := hd.const_mul_atTop ha
  filter_upwards [hd.eventually (eventually_gt_atTop 1), hd'.eventually (eventually_gt_atTop 1)]
    with t ht ht'
  rw [← sub_div, ← Real.log_div (Real.log_pos ht').ne' (Real.log_pos ht).ne',
    Real.log_mul ha.ne' (zero_lt_one.trans ht).ne', add_div, div_self (Real.log_pos ht).ne']

omit h in
private lemma pos_limit {l : Filter ℝ} {f g : ℝ → ℝ}
    (hx : Tendsto (fun t => f t - g t) l (𝓝 0)) :
    (∃ c, 0 < c ∧ Tendsto f l (𝓝 c)) ↔ ∃ c, 0 < c ∧ Tendsto g l (𝓝 c) := by
  refine exists_congr fun c => and_congr_right fun _ => ⟨fun hf => ?_, fun hg => ?_⟩
  · simpa only [sub_sub_cancel, sub_zero] using hf.sub hx
  · simpa only [sub_add_cancel, zero_add] using hx.add hg

private lemma law {l : Law} {J P} (hl : l.Valid n J P)
    (hd : Tendsto (m.endDiam s z) ((m.vf d).endFilter s z) atTop) :
    l.Holds m' s (a • z) ↔ l.Holds m s z := by
  simp only [Law.Holds, h.endDiam, h.endScale, h.endFilter, (h.powers s z).1, (h.powers s z).2]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  have hx := m.endScale_tendsto s z
  cases l with
  | finite => exact imp_congr_right fun _ => isTheta_const_mul_left h.pos.ne'
  | unbounded => exact Iff.rfl
  | stretched =>
    exact pos_limit (log_shift h.pos _ ((tendsto_rpow_atTop hl.2.1).comp hx))
  | exp =>
    exact exists_congr fun _ => and_congr Iff.rfl (isTheta_const_mul_left h.pos.ne')
  | doubleExp => exact pos_limit (loglog_shift h.pos hd hx)

private lemma holds {p : Prescription} (hp : p.Valid n d) :
    p.Holds m' s (a • z) ↔ p.Holds m s z := by
  cases p with
  | normal => exact h.normal s z
  | explosive =>
    rw [Prescription.Holds, Prescription.Holds, h.explosive, h.life]
    exact and_congr_right fun hz => and_congr (h.law s z hp.1 hz.2.2) Iff.rfl
  | super l =>
    rw [Prescription.Holds, Prescription.Holds, h.super]
    exact and_congr_right fun hz => h.law s z (show l.Valid _ _ _ from hp)
      (Mass.Anomalous.tendsto_diameter (.inl hz))

/-! ### Integrals -/

private lemma J : m'.J (a • z) = a ^ 5 • m.J z := by
  rw [m'.J_apply, m.J_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul,
    smul_apply, smul_smul, h.eq]
  congr 1
  ring

private lemma H : m'.H (a • z) = a ^ 5 * m.H z := by
  have hu : m'.U z.1 = a ^ 6 * m.U z.1 := by
    simp only [Mass.U, ← mul_div_assoc, Finset.mul_sum]
    refine congrArg (· / 2) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [h.eq, h.eq]
    congr 1
    ring
  have hk : m'.K z.2 = a ^ 3 * m.K z.2 := by
    simp only [Mass.K, Mass.inertia, Mass.pairing_apply, h.eq, ← mul_div_assoc, Finset.mul_sum,
      mul_assoc]
  rw [Mass.H, Mass.H, Prod.smul_snd, Prod.smul_fst, m'.K_smul, m'.U_smul, hk, hu,
    abs_of_pos h.pos, ← mul_assoc, pow_succ' a 5, mul_assoc (a := a),
    inv_mul_cancel_left₀ h.pos.ne', ← pow_add, mul_sub]

public lemma cm (q : Config (Fin n) d) : m'.cm q = m.cm q := by
  rw [Mass.center_apply, Mass.center_apply, ← Mass.total, h.total, mul_inv_rev]
  simp only [h.eq, mul_smul, ← Finset.smul_sum, inv_smul_smul₀ (pow_ne_zero _ h.pos.ne')]

private lemma com : m'.com (a • z) = (a * √(a ^ 3)) • m.com z := by
  rw [map_smul]
  have e : m'.cm (d := d) = m.cm := ContinuousLinearMap.ext h.cm
  simp only [Mass.com, smul_apply, h.total,
    Real.sqrt_mul (pow_nonneg h.pos.le 3), e, mul_smul]

section
omit h

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma smul_bijective (ha : a ≠ 0) : Function.Bijective (fun x : X => a • x) :=
  ⟨(show Function.LeftInverse (a⁻¹ • ·) _ from inv_smul_smul₀ ha).injective,
    fun x => ⟨_, smul_inv_smul₀ ha x⟩⟩

private def Affine (f : Z → X) (x : X) (g : Z → Y) (y : Y) (L : X →L[ℝ] Y) : Prop :=
  Function.Bijective L ∧ ∀ z, g z - y = L (f z - x)

private lemma affine_smul {f g : Z → X} (x : X) (ha : a ≠ 0) (e : ∀ z, g z = a • f z) :
    Affine f x g (a • x) (a • 1) :=
  ⟨smul_bijective ha, fun z => by rw [e, ← smul_sub]; rfl⟩

private lemma Affine.prod {f g : Z → X} {k l : Z → Y} {u v : X} {x y : Y}
    {F : X →L[ℝ] X} {K : Y →L[ℝ] Y} (hf : Affine f u g v F) (hk : Affine k x l y K) :
    Affine (fun z => (f z, k z)) (u, x) (fun z => (g z, l z)) (v, y) (F.prodMap K) :=
  ⟨hf.1.prodMap hk.1, fun z => Prod.ext (hf.2 z) (hk.2 z)⟩

end

/-- Transform prescribed values under a unit change. -/
@[expose] public def level (a : ℝ) : Level d → Level d
  | .lab => .lab
  | .labEnergy e => .labEnergy (a ^ 5 * e)
  | .labJoint e j => .labJoint (a ^ 5 * e) (a ^ 5 • j)
  | .centered => .centered
  | .energy e => .energy (a ^ 5 * e)
  | .joint e j => .joint (a ^ 5 * e) (a ^ 5 • j)

variable (l : Level d)

private def transverse (a : ℝ) (l : Level d) : l.Target →L[ℝ] (level a l).Target :=
  let c : V d × V d →L[ℝ] V d × V d := (a * √(a ^ 3)) • 1
  let e : ℝ →L[ℝ] ℝ := a ^ 5 • 1
  let j : Biv d →L[ℝ] Biv d := a ^ 5 • 1
  match l with
  | .lab => ContinuousLinearMap.id ℝ _
  | .labEnergy _ => e
  | .labJoint .. => e.prodMap j
  | .centered => c
  | .energy _ => c.prodMap e
  | .joint .. => c.prodMap (e.prodMap j)

private lemma affine :
    Affine (m.integrals l) l.value
      (fun z => m'.integrals (level a l) (a • z)) (level a l).value (transverse a l) := by
  have ha := h.pos
  have hc := affine_smul 0 (by positivity) (h.com (d := d))
  rw [smul_zero] at hc
  have he e := affine_smul e (by positivity) (h.H (d := d))
  have hj j := affine_smul j (by positivity) (h.J (d := d))
  cases l with
  | lab => exact ⟨Function.bijective_id, fun _ => rfl⟩
  | labEnergy e => exact he e
  | labJoint e j => exact (he e).prod (hj j)
  | centered => exact hc
  | energy e => exact hc.prod (he e)
  | joint e j => exact hc.prod ((he e).prod (hj j))

/-! ### Volume -/

set_option synthInstance.maxSize 512

public lemma locus : a • z ∈ m'.locus (level a l) ↔ z ∈ m.locus l := by
  obtain ⟨bL, e⟩ := h.affine l
  let g : Phase (Fin n) d →L[ℝ] Phase (Fin n) d := a • 1
  refine and_congr (mem_regFiber_iff (g := g) g.contDiff.contDiffAt ?_
    (jac_pos.mpr bL) (.of_forall e)) (h.regular z)
  rw [g.fderiv]
  exact jac_pos.mpr (smul_bijective h.pos.ne')

public lemma admissible (hl : m.Admissible l) : m'.Admissible (level a l) := by
  cases l with
  | joint e j =>
    rcases hl with hn | ⟨hj, z, hz⟩
    · exact .inl hn
    · exact .inr ⟨smul_ne_zero (pow_ne_zero _ h.pos.ne') hj, _, (h.locus z _).mpr hz⟩
  | _ => trivial

private def factor (m m' : Mass (Fin n)) (a : ℝ) (l : Level d) : ℝ :=
  let g : Phase (Fin n) d →L[ℝ] Phase (Fin n) d := a • 1
  (m.scaling d).toReal / ((m'.scaling d).toReal * (jac g / jac (transverse a l)))

private lemma vol_eq :
    0 < factor m m' a l ∧ ∀ u,
      m.vol l ((a • ·) ⁻¹' u) = ENNReal.ofReal (factor m m' a l) * m'.vol (level a l) u := by
  obtain ⟨bL, e⟩ := h.affine l
  let g : Phase (Fin n) d →L[ℝ] Phase (Fin n) d := a • 1
  have hl := jac_pos.mpr bL
  have bg : Function.Bijective g := smul_bijective h.pos.ne'
  have hr := div_pos (jac_pos.mpr bg) hl
  have hc := carries_fiberVol_smul isOpen_ordinary g.contDiff.contDiffOn bg.injective.injOn hr
    (fun x _ => by rw [g.fderiv, div_mul_cancel₀ _ hl.ne']) hl
    (f' := m'.integrals (level a l)) (fun z _ => e z)
  have him : g '' ordinary = ordinary :=
    (congrArg (g '' ·) (Set.ext h.regular).symm).trans
      (image_preimage_eq ordinary bg.surjective)
  have hm := ENNReal.toReal_pos (h.mass.scaling_pos d).ne' (m.scaling_lt_top d).ne
  have hm' := ENNReal.toReal_pos (h.mass'.scaling_pos d).ne' (m'.scaling_lt_top d).ne
  have hp : 0 < factor m m' a l := div_pos hm (mul_pos hm' hr)
  have hq : factor m m' a l * ((m'.scaling d).toReal * (jac g / jac (transverse a l))) =
      (m.scaling d).toReal := div_mul_cancel₀ _ (mul_pos hm' hr).ne'
  replace hq := congrArg ENNReal.ofReal hq
  rw [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_mul hm'.le,
    ENNReal.ofReal_toReal (m.scaling_lt_top d).ne,
    ENNReal.ofReal_toReal (m'.scaling_lt_top d).ne] at hq
  refine ⟨hp, fun u => ?_⟩
  have hv := hc.measure_preimage u
  rw [him, inter_comm ordinary, inter_comm ordinary, Measure.smul_apply, smul_eq_mul] at hv
  change m.vol l (g ⁻¹' u) = _
  rw [Mass.vol_apply, Mass.vol_apply, ← hv, ← hq, mul_assoc, mul_assoc]

/-- Joint volume change factor uniform in the prescribed values. -/
public lemma joint (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : ℝ) (J : Biv d) u, m.vol (.joint E J) ((a • ·) ⁻¹' u) =
      ENNReal.ofReal C * m'.vol (.joint (a ^ 5 * E) (a ^ 5 • J)) u :=
  ⟨_, (h.vol_eq (.joint (d := d) 0 0)).1, fun E J => (h.vol_eq (.joint E J)).2⟩

private lemma volume (u : Set (Phase (Fin n) d)) :
    (m'.vol (level a l) u = 0 ↔ m.vol l ((a • ·) ⁻¹' u) = 0) ∧
    (m'.vol (level a l) u = ⊤ ↔ m.vol l ((a • ·) ⁻¹' u) = ⊤) := by
  obtain ⟨hr, e⟩ := h.vol_eq l
  rw [e]
  simp only [mul_eq_zero, ENNReal.mul_eq_top,
    (ENNReal.ofReal_pos.mpr hr).ne', ENNReal.ofReal_ne_top, ne_eq,
    not_false_eq_true, false_or, false_and, true_and, or_false, iff_self]

public lemma ae {p : Phase (Fin n) d → Prop} (hp : ∀ᵐ z ∂m'.vol (level a l), p z) :
    ∀ᵐ z ∂m.vol l, p (a • z) :=
  (h.volume l _).1.mp hp

public lemma positive {u : Set (Phase (Fin n) d)} (hu : 0 < m'.vol (level a l) u) :
    0 < m.vol l ((a • ·) ⁻¹' u) :=
  pos_iff_ne_zero.mpr ((h.volume l _).1.not.mp hu.ne')

/-! ### Transfer of results -/

private lemma exclusions (he : ExclusionsAt m' (level a l)) : ExclusionsAt m l where
  ae_classified := by simpa only [h.classified] using h.ae l he.ae_classified
  ae_allowed := by simpa only [h.outcomePair] using h.ae l he.ae_allowed
  ae_complete hn := by simpa only [h.life] using h.ae l (he.ae_complete hn)
  ae_normal hn := by simpa only [h.normal] using h.ae l (he.ae_normal hn)

private lemma thresholds (ht : ThresholdsAt m' (level a l)) : ThresholdsAt m l where
  toExclusionsAt := h.exclusions l ht.toExclusionsAt
  pos_explosive hn s b c hb hbc := by
    simpa only [preimage_ofPred_eq, h.explosive, h.life] using
      h.positive l (ht.pos_explosive hn s b c hb hbc)
  pos_super hn := by simpa only [preimage_ofPred_eq, h.super] using h.positive l (ht.pos_super hn)
  pos_normal := by simpa only [preimage_ofPred_eq, h.normal] using h.positive l ht.pos_normal

private lemma support (hs : SupportAt m' (level a l)) : SupportAt m l where
  toExclusionsAt := h.exclusions l hs.toExclusionsAt
  support_eq μ hμ hμ' := by
    let g := fun z : Phase (Fin n) d => a • z
    have hg : Measurable g := (continuous_id'.const_smul a).measurable
    have e : m'.outcomePair ∘ g = m.outcomePair := funext h.outcomePair
    rw [← e, ← Measure.map_map m'.measurable_outcomePair hg]
    apply hs.support_eq
    · refine .mk fun u hu hv => ?_
      rw [Measure.map_apply hg hu]
      exact hμ ((h.volume l _).1.mp hv)
    · refine .mk fun u hu hv => ?_
      rw [Measure.map_apply hg hu] at hv
      exact (h.volume l _).1.mpr (hμ' hv)

private lemma realization (hr : RealizationAt m' (level a l)) : RealizationAt m l := by
  intro p q hp hq
  have hv := (h.volume l _).2.mp (hr p q hp hq)
  simpa only [preimage_ofPred_eq, h.holds _ _ hp, h.holds _ _ hq] using hv

private lemma succeeds {p : Prescription} (hp : p.Valid n d) {ε ε' : ℝ} {ij}
    (hε : ε < ε') (hz : p.Succeeds m' s ε ij (a • z)) : p.Succeeds m s ε' ij z := by
  refine ⟨(h.holds s z hp).mp hz.1, fun hne => ?_⟩
  have ha : m'.Anomalous s (a • z) :=
    match p with
    | .normal => (hne rfl).elim
    | .super _ => .inl hz.1.1
    | .explosive .. => .inr hz.1.1
  refine (hz.2 hne).scale ha.tendsto_diameter h.inverse.pos hε h.inverse.cm
    (u := id) ?_ (.of_forall fun t => ?_)
  · rw [h.endFilter]
    exact map_id
  · rw [(h.equations z).2, Prod.smul_fst, inv_smul_smul₀ h.pos.ne', id]

private lemma strong (hr : StrongRealizationAt m' (level a l)) : StrongRealizationAt m l := by
  intro ε hε p q hp hq
  obtain ⟨δ, hp', hδ⟩ := exists_between hε.1
  have hv := (h.volume l _).2.mp (hr δ ⟨hp', hδ.trans hε.2⟩ p q hp hq)
  refine top_unique (hv.ge.trans (measure_mono ?_))
  rintro z ⟨ij, hzp, hzq⟩
  exact ⟨ij, h.succeeds _ z hp hδ hzp, h.succeeds _ z hq hδ hzq⟩

end UnitChange

public lemma UnitChange.normalize (hn : 2 ≤ n) (hm : m.Pos) :
    ∃ m' a, UnitChange m m' a ∧ m'.total = 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (lt_of_lt_of_le (by decide) hn)
  have hp := hm.total_pos
  let a := m.total⁻¹ ^ ((3 : ℕ) : ℝ)⁻¹
  have h : UnitChange m (a ^ 3 • m) a :=
    ⟨Real.rpow_pos_of_pos (inv_pos.mpr hp) _, hm, fun _ => rfl⟩
  refine ⟨_, _, h, ?_⟩
  have e : a ^ 3 = m.total⁻¹ := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  rw [h.total, e, inv_mul_cancel₀ hp.ne']

end

public section

variable {n d : ℕ} {m : Mass (Fin n)} {l : Level d}

theorem Exclusions.anyMass (he : Exclusions) (hn : 2 ≤ n) (hd : d = 2 ∨ d = 3)
    (hm : m.Pos) (hl : m.Admissible l) : ExclusionsAt m l := by
  obtain ⟨m', a, h, hone⟩ := UnitChange.normalize hn hm
  exact h.exclusions l (he hn hd h.mass' hone (h.admissible l hl))

theorem Thresholds.anyMass (ht : Thresholds) (hn : 2 ≤ n) (hd : d = 2 ∨ d = 3)
    (hm : m.Pos) (hl : m.Admissible l) : ThresholdsAt m l := by
  obtain ⟨m', a, h, hone⟩ := UnitChange.normalize hn hm
  exact h.thresholds l (ht hn hd h.mass' hone (h.admissible l hl))

theorem Support.anyMass (hs : Support) (hn : 2 ≤ n) (hd : d = 2 ∨ d = 3)
    (hm : m.Pos) (hl : m.Admissible l) : SupportAt m l := by
  obtain ⟨m', a, h, hone⟩ := UnitChange.normalize hn hm
  exact h.support l (hs hn hd h.mass' hone (h.admissible l hl))

theorem Realization.anyMass (hr : Realization) (l : Level d)
    (hn : 3 ≤ n) (hd : d = 2 ∨ d = 3) (hm : m.Pos) : RealizationAt m l := by
  obtain ⟨m', a, h, hone⟩ := UnitChange.normalize (by omega) hm
  exact h.realization l (hr _ hn hd h.mass' hone)

theorem StrongRealization.anyMass (hr : StrongRealization) (l : Level d)
    (hn : 3 ≤ n) (hd : d = 2 ∨ d = 3) (hm : m.Pos) : StrongRealizationAt m l := by
  obtain ⟨m', a, h, hone⟩ := UnitChange.normalize (by omega) hm
  exact h.strong l (hr _ hn hd h.mass' hone)

end
end OAI.MathematicalPhysics.NewtonianGravity.One

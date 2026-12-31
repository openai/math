module

public import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Carries
import OAI.MathematicalPhysics.NewtonianGravity.FiberMap
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.Mass.NBody
import OAI.MathematicalPhysics.NewtonianGravity.Orthogonal

/-!
# Invariance and scaling laws for level volumes

Paper I §2.2. We use how transformations (including flow) act on center
variables, energy and angular momentum as a whole, deducing what happens
for the constraint map for any of the levels. Then the Jacobian rule for
conditional volumes applies. See:

* `Mass.Pos.flow_mem_locus`, `Mass.Pos.carries_flow`. For positive masses,
  on every level the flow preserves the regular locus (even at critical
  values of the integrals) and its conditional volume.
* `m.transform_reverse`, `m.transform_rotate`, `m.transform_relabel`,
  `m.transform_similarity`. `LevelTransform` bundles how the regular locus
  and conditional volume transform; in particular add `.vol_image` for how
  volumes scale. Includes volume exponents of (2:scale).
* `Mass.Pos.life_null` for absolute continuity of the finite part of the
  lifetime law.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter MeasureTheory
open scoped ENNReal FastNormed FastBox FastVolume

/-! ## Changing trunk data -/

namespace Level

variable {d : ℕ}

/-- Update the prescribed values. -/
def changeValues (l : Level d) (P : ℝ → ℝ) (Q : Biv d → Biv d) : Level d :=
  match l with
  | labEnergy E => labEnergy (P E)
  | labJoint E J => labJoint (P E) (Q J)
  | energy E => energy (P E)
  | joint E J => joint (P E) (Q J)
  | l => l

lemma changeValues_id (l : Level d) : l.changeValues id id = l := by cases l <;> rfl

/-- Multiply the factors present among center, energy, angular momentum. -/
def fieldProd (l : Level d) (c p q : ℝ) : ℝ :=
  match l with
  | lab => 1
  | labEnergy _ => p
  | labJoint .. => p * q
  | centered => c
  | energy _ => c * p
  | joint .. => c * (p * q)

lemma fieldProd_one (l : Level d) : l.fieldProd 1 1 1 = 1 := by
  cases l <;> simp only [fieldProd, mul_one]

variable (C : V d × V d →L[ℝ] V d × V d) (P : ℝ →L[ℝ] ℝ) (Q : Biv d →L[ℝ] Biv d)
  {l l' : Level d}

/-- How a block map on center variables, energy and angular momentum
induces a map of constraint spaces, and what the Jacobian is. -/
lemma lift_proj (hl : l' = l.changeValues P Q) :
    ∃ A : l.Target →L[ℝ] l'.Target,
      jac A = l.fieldProd (jac C) (jac P) (jac Q) ∧ A l.value = l'.value ∧
      ∀ c p q, A (l.proj (c, p, q)) = l'.proj (C c, P p, Q q) := by
  subst l'
  cases l
  · exact ⟨.id ℝ _, jac_id, rfl, fun _ _ _ => rfl⟩
  · exact ⟨P, rfl, rfl, fun _ _ _ => rfl⟩
  · exact ⟨P.prodMap Q, jac_prodMap .., rfl, fun _ _ _ => rfl⟩
  · exact ⟨C, rfl, map_zero C, fun _ _ _ => rfl⟩
  · exact ⟨C.prodMap P, jac_prodMap .., Prod.ext (map_zero C) rfl, fun _ _ _ => rfl⟩
  · exact ⟨C.prodMap (P.prodMap Q),
      (jac_prodMap ..).trans (congrArg _ (jac_prodMap P Q)),
      Prod.ext (map_zero C) rfl, fun _ _ _ => rfl⟩

lemma lift_integrals {ι κ : Type} [Fintype ι] [Fintype κ]
    (m : Mass ι) (m' : Mass κ) (hl : l' = l.changeValues P Q) :
    ∃ A : l.Target →L[ℝ] l'.Target,
      jac A = l.fieldProd (jac C) (jac P) (jac Q) ∧
      ∀ z z', m'.com z' = C (m.com z) → m'.H z' = P (m.H z) → m'.J z' = Q (m.J z) →
        m'.integrals l' z' - l'.value = A (m.integrals l z - l.value) := by
  obtain ⟨A, hA, hv, hp⟩ := lift_proj C P Q hl
  refine ⟨A, hA, fun z z' hc he hj => ?_⟩
  rw [map_sub, hv]
  change l'.proj (m'.com z', m'.H z', m'.J z') - _ = _
  rw [hc, he, hj, ← hp]
  rfl

end Level

public section

/-! ## Flow invariance -/

namespace Mass

section
variable {ι : Type} [Fintype ι] (m : Mass ι) {d : ℕ} (l : Level d)

/-- The flow acts on the prescribed quantities by a volume-preserving affine map
fixing the chosen level (allowing center drift). -/
lemma integrals_drift (t : ℝ) :
    ∃ A : l.Target →L[ℝ] l.Target, jac A = 1 ∧ ∀ z ∈ (m.vf d).source t,
      m.integrals l ((m.vf d).flow t z) - l.value = A (m.integrals l z - l.value) := by
  let p := ContinuousLinearMap.fst ℝ (V d) (V d)
  let q := ContinuousLinearMap.snd ℝ (V d) (V d)
  let C := (p + t • q).prod q
  have hc : jac C = 1 := by
    rw [jac_upper_triangular rfl C (.id ℝ _) (.id ℝ _) _ (fun _ => rfl),
      jac_id, mul_one]
    intro x
    change x + t • (0 : V d) = x
    rw [smul_zero, add_zero]
  obtain ⟨A, hA, hp⟩ := Level.lift_integrals C (.id ℝ _) (.id ℝ _) m m
    l.changeValues_id.symm
  rw [hc, jac_id, jac_id, Level.fieldProd_one] at hA
  exact ⟨A, hA, fun z hz => hp z _ (m.com_flow hz) (m.H_flow ..) (m.J_flow ..)⟩

end

namespace Pos

variable {ι : Type} [Fintype ι] {m : Mass ι} (hm : m.Pos) {d : ℕ} (l : Level d)
include hm

lemma jac_flow {z : Phase ι d} {t : ℝ} (ht : t ∈ (m.vf d).times z) :
    jac (fderiv ℝ ((m.vf d).flow t) z) = 1 := by
  rw [jac_eq_abs_det, hm.det_flow ht, abs_one]

lemma flow_mem_locus (t : ℝ) {z : Phase ι d} :
    (m.vf d).flow t z ∈ m.locus l ↔ z ∈ m.locus l := by
  by_cases ht : t ∈ (m.vf d).times z
  · unfold locus
    obtain ⟨A, hA, ha⟩ := m.integrals_drift l t
    rw [mem_inter_iff, mem_inter_iff,
      and_iff_left (m.flow_ordinary ht), and_iff_left (show z ∈ ordinary from (m.vf d).mem_dom ht)]
    exact mem_regFiber_iff ((m.vf d).contDiffAt_flow_const (m.vf d).contDiff ht)
      (by rw [hm.jac_flow ht]; exact one_pos) (hA.symm ▸ one_pos)
      (eventually_of_mem (((m.vf d).isOpen_source t).mem_nhds ht) (fun x => ha x))
  rw [VF.flow_of_notMem _ ht]

lemma carries_flow (t : ℝ) :
    Carries (m.vol l) (m.vol l) ((m.vf d).flow t) ((m.vf d).source t) := by
  obtain ⟨A, hA, ha⟩ := m.integrals_drift l t
  have hi := carries_fiberVol_of_jac_eq ((m.vf d).isOpen_source t)
    ((m.vf d).contDiffOn_flow_const (m.vf d).contDiff t) ((m.vf d).bijOn_flow t).injOn
    (fun z hz => by rw [hA, hm.jac_flow hz]) (hA.symm ▸ one_pos) ha
  exact (hi.restrict_measures fun z hz =>
    iff_of_true (m.flow_ordinary hz) ((m.vf d).mem_dom hz)).smul _

end Pos
end Mass

section Symmetries

/-! ## Symmetries -/

variable {d : ℕ}

namespace Level

variable (l : Level d) {N : ℕ}

/-- Scaling exponent on level volume. In particular, a centered joint level
has exponent `d * (N - 1) + 2 - bivDim d`. -/
@[expose] def volExponent (N : ℕ) : ℤ :=
  match l with
  | lab => (d : ℤ) * N
  | labEnergy _ => (d : ℤ) * N + 2
  | labJoint .. => (d : ℤ) * N + 2 - bivDim d
  | centered => (d : ℤ) * ((N : ℤ) - 1)
  | energy _ => (d : ℤ) * ((N : ℤ) - 1) + 2
  | joint .. => (d : ℤ) * ((N : ℤ) - 1) + 2 - bivDim d

@[simp] lemma reverse_reverse : l.reverse.reverse = l := by
  cases l <;> simp [reverse]

lemma rotate_rotate (R S : V d →L[ℝ] V d) :
    (l.rotate R).rotate S = l.rotate (S * R) := by
  cases l <;> simp [rotate, wedgeMap_mul]

@[simp] lemma rotate_one : l.rotate 1 = l := by
  cases l <;> simp [rotate]

lemma scale_scale (a b : ℝ) : (l.scale a).scale b = l.scale (b * a) := by
  cases l <;> simp only [scale, smul_smul, mul_pow, div_div, mul_comm]

@[simp] lemma scale_one : l.scale 1 = l := by
  cases l <;> simp [scale]

variable {l}

private lemma volExponent_identity (l : Level d) (N : ℕ) {a : ℝ} (ha : 0 < a) :
    a ^ (d * N) = a ^ l.volExponent N * l.fieldProd (a ^ d) (a ^ 2)⁻¹ (a ^ bivDim d) := by
  rw [← zpow_natCast, Int.natCast_mul, ← zpow_natCast a d, ← zpow_natCast a (bivDim d),
    ← zpow_natCast a 2, ← zpow_neg]
  cases l
  · exact (mul_one _).symm
  all_goals
    simp only [fieldProd, volExponent, ← zpow_add₀ ha.ne']
    congr 1
    push_cast
    ring

lemma Valid.reverse (h : l.Valid N) : l.reverse.Valid N := by
  cases l <;> exact h

lemma Valid.rotate (h : l.Valid N) (R : V d →L[ℝ] V d) : (l.rotate R).Valid N := by
  cases l <;> exact h

lemma Valid.scale (h : l.Valid N) (a : ℝ) : (l.scale a).Valid N := by
  cases l <;> exact h

end Level

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A linear change of phase coordinates. The factor `a` is the
multiplier for conditional volume. -/
structure LevelTransform (m : Mass ι) (l : Level d) (m' : Mass κ) (l' : Level d)
    (L : Phase ι d →L[ℝ] Phase κ d) (a : ℝ) : Prop where
  pos : 0 < a
  bijective : Function.Bijective L
  mem_locus {z : Phase ι d} : L z ∈ m'.locus l' ↔ z ∈ m.locus l
  carries_vol : Carries (ENNReal.ofReal a • m.vol l) (m'.vol l') L univ

namespace LevelTransform

variable {m : Mass ι} {m' : Mass κ} {l l' : Level d}
  {L : Phase ι d →L[ℝ] Phase κ d} {a : ℝ}

section

variable (h : LevelTransform m l m' l' L a)
include h

lemma vol_image (s : Set (Phase ι d)) :
    m'.vol l' (L '' s) = ENNReal.ofReal a * m.vol l s :=
  h.carries_vol.measure_image_of_subset (subset_univ s)

lemma vol_image_null (s : Set (Phase ι d)) :
    m'.vol l' (L '' s) = 0 ↔ m.vol l s = 0 := by
  rw [h.vol_image, mul_eq_zero, or_iff_right (ENNReal.ofReal_pos.mpr h.pos).ne']

lemma vol_preimage_null (s : Set (Phase κ d)) :
    m.vol l (L ⁻¹' s) = 0 ↔ m'.vol l' s = 0 := by
  rw [← h.vol_image_null, image_preimage_eq s h.bijective.surjective]

lemma ae_vol_iff {p : Phase κ d → Prop} :
    (∀ᵐ z ∂m'.vol l', p z) ↔ ∀ᵐ z ∂m.vol l, p (L z) :=
  (h.vol_preimage_null {z | ¬p z}).symm

end

lemma vol_image_one (h : LevelTransform m l m' l' L 1) (s : Set (Phase ι d)) :
    m'.vol l' (L '' s) = m.vol l s := by
  rw [h.vol_image, ENNReal.ofReal_one, one_mul]

lemma vol_preimage_one (h : LevelTransform m l m' l' L 1) (s : Set (Phase κ d)) :
    m.vol l (L ⁻¹' s) = m'.vol l' s := by
  rw [← h.vol_image_one, image_preimage_eq s h.bijective.surjective]

end LevelTransform

private lemma transform_of_trunk {m : Mass ι} {m' : Mass κ} {l l' : Level d}
    {L : Phase ι d →L[ℝ] Phase κ d} {a : ℝ}
    (C : V d × V d →L[ℝ] V d × V d) (P : ℝ →L[ℝ] ℝ) (Q : Biv d →L[ℝ] Biv d)
    (hl : l' = l.changeValues P Q)
    (ha : 0 < a)
    (ho : ∀ z, L z ∈ ordinary ↔ z ∈ ordinary)
    (hs : m.scaling d = m'.scaling d)
    (hc : ∀ z, m'.com (L z) = C (m.com z))
    (hp : ∀ z, m'.H (L z) = P (m.H z))
    (hq : ∀ z, m'.J (L z) = Q (m.J z))
    (hj : 0 < jac L ∧ jac L = a * l.fieldProd (jac C) (jac P) (jac Q)) :
    LevelTransform m l m' l' L a := by
  obtain ⟨A, hA, h⟩ := Level.lift_integrals C P Q m m' hl
  rw [← hA] at hj
  have hpA := (mul_pos_iff_of_pos_left ha).mp (hj.1.trans_eq hj.2)
  have hb := jac_pos.mp hj.1
  have haff (z) := h z (L z) (hc z) (hp z) (hq z)
  refine ⟨ha, hb, fun {z} => ?_, ?_⟩
  · exact and_congr (mem_regFiber_iff L.contDiff.contDiffAt
      (by rw [ContinuousLinearMap.fderiv]; exact hj.1) hpA (.of_forall haff)) (ho z)
  · have hi := carries_fiberVol_smul isOpen_univ L.contDiff.contDiffOn hb.injective.injOn ha
      (fun z _ => by rw [ContinuousLinearMap.fderiv]; exact hj.2) hpA (fun z _ => haff z)
    rw [Mass.vol, Mass.vol, smul_comm, ← Measure.restrict_smul, hs]
    exact (hi.restrict_measures fun z _ => ho z).smul _

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma jac_eq_one_of_norm_end {L : E →L[ℝ] E} (h : ∀ x, ‖L x‖ = ‖x‖) : jac L = 1 := by
  apply jac_eq_one_of_norm _ h rfl
  apply LinearMap.surjective_of_injective (f := L.toLinearMap)
  change Function.Injective L
  refine fun x y hxy => sub_eq_zero.mp (norm_eq_zero.mp ?_)
  rw [← h, map_sub, hxy, sub_self, norm_zero]

private lemma jac_neg_id : jac (-ContinuousLinearMap.id ℝ E) = 1 :=
  jac_eq_one_of_norm_end fun x => norm_neg x

private lemma jac_similarity_pair [BorelSpace E] {a : ℝ} (ha : 0 < a) :
    jac ((a ^ 2 • ContinuousLinearMap.id ℝ E).prodMap
      (a⁻¹ • ContinuousLinearMap.id ℝ E)) = a ^ Module.finrank ℝ E := by
  rw [jac_prodMap, jac_smul, jac_smul, jac_id, mul_one, mul_one, ← mul_pow,
    abs_of_pos (pow_pos ha 2), abs_of_pos (inv_pos.mpr ha),
    pow_two, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]

end

lemma jac_reversePhase : jac (reversePhase (ι := ι) (d := d)) = 1 := by
  apply jac_eq_one_of_norm_end
  intro z
  rw [Prod.norm_def, Prod.norm_def z, reversePhase_fst, reversePhase_snd, norm_neg]

lemma jac_relabelPhase (e : ι ≃ κ) : jac (relabelPhase (d := d) e) = 1 := by
  refine jac_eq_one_of_norm (fun z => ⟨_, relabelPhase_apply_symm_apply e z⟩)
    (norm_relabelPhase e) ?_
  have hv (i : Type) [Fintype i] :
      volume (Metric.ball (0 : Config i d) 1) =
        volume (Metric.ball (0 : V d) 1) ^ Fintype.card i := by
    refine (Measure.pi_ball (fun _ => volume) _ one_pos).trans ?_
    simp
  rw [volume_ball_prod, volume_ball_prod, hv, hv, Fintype.card_congr e]

private lemma finrank_V : Module.finrank ℝ (V d) = d := by simp [V]

lemma jac_similarity {a : ℝ} (ha : 0 < a) :
    jac (similarity (ι := ι) (d := d) a) = a ^ (d * Fintype.card ι) := by
  refine (jac_similarity_pair ha).trans (congrArg (fun n : ℕ => a ^ n) ?_)
  rw [Module.finrank_pi_fintype, mul_comm]
  change ∑ _ : ι, Module.finrank ℝ (V d) = _
  rw [finrank_V]
  simp

namespace Mass

variable (m : Mass ι) (l : Level d)

lemma transform_reverse : LevelTransform m l m l.reverse reversePhase 1 := by
  let C := (ContinuousLinearMap.id ℝ (V d)).prodMap (-ContinuousLinearMap.id ℝ (V d))
  refine transform_of_trunk C (.id ..) (-ContinuousLinearMap.id ..) (by cases l <;> rfl)
    one_pos (fun _ => reversePhase_mem)
    rfl m.com_reversePhase m.H_reversePhase m.J_reversePhase ?_
  unfold C
  rw [jac_reversePhase, jac_prodMap, jac_id, jac_neg_id, mul_one, jac_id, jac_neg_id,
    Level.fieldProd_one, mul_one]
  exact ⟨one_pos, rfl⟩

lemma transform_rotate {R : V d →L[ℝ] V d} (hR : ∀ x, ‖R x‖ = ‖x‖) :
    LevelTransform m l m (l.rotate R) (rotatePhase R) 1 := by
  refine transform_of_trunk (R.prodMap R) (.id ..) (wedgeMap R) (by cases l <;> rfl)
    one_pos (fun _ => rotatePhase_mem hR) rfl (m.com_rotatePhase R)
    (m.H_rotatePhase hR) (m.J_rotatePhase R) ?_
  rw [jac_eq_one_of_norm_end (norm_rotatePhase hR), jac_prodMap,
    jac_eq_one_of_norm_end hR, mul_one, jac_id, jac_eq_one_of_norm_end (IsOrth.norm_wedgeMap hR),
    Level.fieldProd_one, mul_one]
  exact ⟨one_pos, rfl⟩

lemma transform_relabel (e : ι ≃ κ) :
    LevelTransform m l (m.relabel e) l (relabelPhase e) 1 := by
  refine transform_of_trunk (.id ..) (.id ..) (.id ..) l.changeValues_id.symm
    one_pos (fun _ => relabelPhase_mem e)
    ?_ (m.com_relabelPhase e) (m.H_relabelPhase e) (m.J_relabelPhase e) ?_
  · exact congrArg ENNReal.ofReal (e.symm.prod_comp (fun i => m i ^ d)).symm
  · simp [jac_relabelPhase, Level.fieldProd_one]

lemma transform_similarity {a : ℝ} (ha : 0 < a) :
    LevelTransform m l m (l.scale a) (similarity a)
      (a ^ l.volExponent (Fintype.card ι)) := by
  let C := (a ^ 2 • ContinuousLinearMap.id ℝ (V d)).prodMap
    (a⁻¹ • ContinuousLinearMap.id ℝ (V d))
  let P := (a ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let Q := a • ContinuousLinearMap.id ℝ (Biv d)
  have hl : l.scale a = l.changeValues P Q := by
    have hp : ⇑P = fun x => x / a ^ 2 := funext fun x =>
      (mul_comm _ x).trans (div_eq_mul_inv ..).symm
    rw [hp]
    cases l <;> rfl
  refine transform_of_trunk C P Q hl (zpow_pos ha _) (fun _ => similarity_mem ha) rfl
    (m.com_similarity a) (m.H_similarity a) (m.J_similarity a) ?_
  have hp : jac P = (a ^ 2)⁻¹ := by
    unfold P
    rw [jac_smul, jac_id, mul_one, abs_of_pos (by positivity), Module.finrank_self, pow_one]
  have hq : jac Q = a ^ bivDim d := by
    unfold Q
    rw [jac_smul, jac_id, mul_one, abs_of_pos ha]
    exact congrArg _ finrank_V
  unfold C
  rw [jac_similarity ha, jac_similarity_pair ha, finrank_V, hp, hq]
  exact ⟨pow_pos ha _, l.volExponent_identity _ ha⟩

end Mass

end Symmetries

/-! ## Lifetime for invariant measures

Along any orbit a finite lifetime varies linearly with time (with unit
speed). Hence a null set of finite lifetimes occurs for a null set of
times on every orbit, and we apply Fubini.
-/

namespace VF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {X : VF E}

/-- If a measurable event occurs for zero time along a.e. orbit,
it is null under an invariant measure. -/
theorem null_of_orbit_null {μ : Measure E} [SFinite μ]
    (h : ∀ t, Carries μ μ (X.flow t) (X.source t))
    {s : Set E} (hs : MeasurableSet s) (hd : s ⊆ X.dom)
    (ht : ∀ᵐ x ∂μ, volume {t ∈ X.times x | X.flow t x ∈ s} = 0) :
    μ s = 0 := by
  have hm := X.isOpen_domain.measurableSet.inter (hs.preimage X.measurable_flow)
  have hpre : (volume.prod μ) (X.domain ∩ Function.uncurry X.flow ⁻¹' s) = 0 := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hm]
    exact Measure.measure_prod_null_of_ae_null (measurable_swap hm) ht
  have good : ∀ᵐ t ∂volume, μ (X.source (-t) ∩ s) = 0 := by
    filter_upwards [Measure.measure_ae_null_of_prod_null hpre] with t ht'
    rw [← (X.bijOn_flow t).image_eq, ← (h t).measure_preimage]
    exact ht'
  -- A sequence of such times tending to 0 covers all of s.
  obtain ⟨t, hg, ht⟩ := mem_closure_iff_seq_limit.mp (Measure.dense_of_ae good 0)
  change ∀ n, μ (X.source (-t n) ∩ s) = 0 at hg
  refine measure_mono_null ?_ (measure_iUnion_null hg)
  intro x hx
  obtain ⟨n, hn⟩ := (ht.neg.eventually ((X.isOpen_times x).mem_nhds
    (by rw [neg_zero]; exact X.zero_mem_times.mpr (hd hx)))).exists
  exact mem_iUnion.mpr ⟨n, hn, hx⟩

private theorem time_volume (a : Side) (c : ℝ) (s : Set ℝ) :
    volume ((fun t => c - a.time t) ⁻¹' s) = volume s := by
  cases a
  · have neg (I : Set ℝ) : volume (Neg.neg ⁻¹' I) = volume I := by
      simpa using volume.addHaar_preimage_smul (show (-1 : ℝ) ≠ 0 by simp) I
    exact (neg ((c + ·) ⁻¹' s)).trans (measure_preimage_add volume c s)
  · simp only [Side.time, sub_neg_eq_add]
    exact measure_preimage_add volume c s

/-- The finite part of either lifetime law is absolutely continuous (the statement
is restricted to launches in the domain). Works for any s-finite invariant volume. -/
theorem measure_life_null {μ : Measure E} [SFinite μ]
    (h : ∀ t, Carries μ μ (X.flow t) (X.source t))
    {s : Set ℝ} (hs : volume s = 0) (a : Side) :
    μ {x ∈ X.dom | X.life a x ≠ ⊤ ∧ (X.life a x).toReal ∈ s} = 0 := by
  obtain ⟨u, hsu, hm, hu⟩ := exists_measurable_superset_of_null hs
  have hl := X.measurable_life a
  have hm' : MeasurableSet {x ∈ X.dom | X.life a x ≠ ⊤ ∧ (X.life a x).toReal ∈ u} :=
    X.isOpen.measurableSet.inter
      (((measurableSet_singleton _).preimage hl).compl.inter
        (hm.preimage (ENNReal.measurable_toReal.comp hl)))
  refine measure_mono_null ?_
    (null_of_orbit_null h hm' inter_subset_left (.of_forall fun x => ?_))
  · exact fun _ hx => ⟨hx.1, hx.2.1, hsu hx.2.2⟩
  · refine measure_mono_null ?_ ((time_volume a (X.life a x).toReal u).trans hu)
    rintro t ⟨ht, -, hn, ht'⟩
    rwa [X.toReal_life_flow ((X.life_flow_eq_top a ht).not.mp hn) ht] at ht'

end VF

namespace Mass.Pos

variable {ι : Type} [Fintype ι] {m : Mass ι} (hm : m.Pos) {d : ℕ} (l : Level d)
include hm

/-- The finite part of the lifetime law is absolutely continuous. -/
lemma life_null {s : Set ℝ} (hs : volume s = 0) (a : Side) :
    m.vol l {z | (m.vf d).life a z ≠ ⊤ ∧ ((m.vf d).life a z).toReal ∈ s} = 0 := by
  rw [← m.vol_restrict_locus l, Measure.restrict_apply' (m.measurableSet_locus l)]
  refine measure_mono_null ?_ (VF.measure_life_null (hm.carries_flow l) hs a)
  exact fun _ hz => ⟨hz.2.2, hz.1⟩

end Mass.Pos

end

end OAI.MathematicalPhysics.NewtonianGravity

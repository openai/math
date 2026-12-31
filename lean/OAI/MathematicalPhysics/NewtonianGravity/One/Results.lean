module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Specs
public import OAI.MathematicalPhysics.NewtonianGravity.Index
public import OAI.MathematicalPhysics.NewtonianGravity.VolumeSpec
import OAI.MathematicalPhysics.NewtonianGravity.MainBasic
import OAI.MathematicalPhysics.NewtonianGravity.RecedesOps
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.LevelInvariance
import OAI.MathematicalPhysics.NewtonianGravity.Transfer
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Final deductions of Theorem 1.1 and Theorems A, B

Paper I, final deductions and escape corollaries including ZA and the examples.
Here we assume interfaces for the preliminary volume results, the upper bounds
and the construction; see the root module for the complete assemblies.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One
open Set MeasureTheory
open scoped Topology

variable {n d : ℕ} {m : Mass (Fin n)} {l : Level d}

/-! ### Deductions from realization and exclusions -/

private def PositiveAt (m : Mass (Fin n)) (l : Level d) : Prop :=
  ∀ p q : Prescription, p.Valid n d → q.Valid n d →
    0 < m.vol l {z | p.Holds m .past z ∧ q.Holds m .future z}

private theorem positive (hvol : EndsVolume) (hreal : Realization) (hn : 2 ≤ n)
    (hd : d = 2 ∨ d = 3) (hm : m.Pos) (ht : m.total = 1) (hl : m.Admissible l) :
    PositiveAt m l := by
  intro p q hp hq
  by_cases h : 3 ≤ n
  · rw [hreal l h hd hm ht p q hp hq]
    exact ENNReal.zero_lt_top
  -- For binary systems both prescriptions must be normal.
  have only_normal (p : Prescription) (hp : p.Valid n d) : p = .normal :=
    by_contra fun h' => h (Nat.le_trans (by decide) (hp.five_le h'))
  rw [only_normal _ hp, only_normal _ hq]
  exact (hvol (by rwa [Fintype.card_fin]) hd hm hl).pos_normal.trans_le
    (measure_mono fun _ hz => ⟨hz _, hz _⟩)

private theorem supportAt (hneg : ExclusionsAt m l) (hpos : PositiveAt m l) :
    SupportAt m l where
  toExclusionsAt := hneg
  support_eq μ hμ hμ' := by
    have := Outcome.borelSpace
    have hm := m.measurable_outcomePair.aemeasurable (μ := μ)
    apply Subset.antisymm
    · have hc : IsClosed (allowed n d ×ˢ allowed n d) := isClosed_allowed.prod isClosed_allowed
      exact Measure.support_subset_of_isClosed hc
        ((ae_map_iff hm hc.measurableSet).mpr (hμ.ae_le hneg.ae_allowed))
    · rintro ⟨o, o'⟩ ⟨ho, ho'⟩
      refine (Measure.mem_support_iff_forall _).mpr fun U hU => ?_
      obtain ⟨_, hv, _, hw, hsub⟩ := mem_nhds_prod_iff.mp hU
      obtain ⟨p, hp, hpv⟩ := exists_prescription ho hv
      obtain ⟨q, hq, hqw⟩ := exists_prescription ho' hw
      have h : 0 < m.vol l (m.outcomePair ⁻¹' U) :=
        (hpos _ _ hp hq).trans_le (measure_mono fun _ hz =>
          hsub ⟨hpv hz.1.outcome_mem, hqw hz.2.outcome_mem⟩)
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr fun h0 => h.ne' (hμ' h0)) (Measure.le_map_apply hm _)

public theorem support_of (hvol : EndsVolume) (hneg : Exclusions) (hreal : Realization) :
    Support :=
  fun hn hd hm ht hl =>
    supportAt (hneg hn hd hm ht hl) (positive hvol hreal hn hd hm ht hl)

private theorem PositiveAt.both (hpos : PositiveAt m l) (p : Prescription) (hp : p.Valid n d) :
    0 < m.vol l {z | ∀ s, p.Holds m s z} :=
  (hpos _ _ hp hp).trans_le (measure_mono fun _ hz s => match s with
    | .past => hz.1
    | .future => hz.2)

private theorem thresholdsAt (hneg : ExclusionsAt m l) (hpos : PositiveAt m l) :
    ThresholdsAt m l where
  toExclusionsAt := hneg
  pos_normal := hpos.both .normal trivial
  pos_super hn := by
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show (1 : ℝ) < 6 / 5 by norm_num)
    have h : (q : ℝ) ∈ superInterior n d := by
      rw [superInterior, ite_eq_right hn.not_gt]
      split
      · exact ⟨hq, hq'⟩
      · exact hq
    have ha : IsAlgebraic ℚ (q : ℝ) := isAlgebraic_algebraMap q
    exact (hpos.both (.super (.finite q q)) ⟨h, h, le_rfl, Or.inl ⟨ha, ha⟩⟩).trans_le
      (measure_mono fun _ hz s => (hz s).1)
  pos_explosive hn s a b ha hab :=
    (hpos.both (.explosive (.stretched 1) (Ioo a b))
      ⟨⟨hn, zero_lt_one, isAlgebraic_one⟩, fun _ hx => ha.trans_lt hx.1,
        measurableSet_Ioo, isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr hab)⟩).trans_le
      (measure_mono fun _ hz => ⟨(hz s).1, (hz s).2.2⟩)

public theorem thresholds_of (hvol : EndsVolume) (hneg : Exclusions) (hreal : Realization) :
    Thresholds :=
  fun hn hd hm ht hl =>
    thresholdsAt (hneg hn hd hm ht hl) (positive hvol hreal hn hd hm ht hl)

/-! ### Realization -/

variable {s : Side} {ε : ℝ} {z : Phase (Fin n) d} {p : Prescription}
variable {ij : ShrinkingPair (Fin n)}

public theorem Prescription.Valid.measurableSet_succeeds (hp : p.Valid n d)
    (hm : m.Pos) (hε : ε < 1) (s : Side) (ij : ShrinkingPair (Fin n)) :
    MeasurableSet {z : Phase (Fin n) d | p.Succeeds m s ε ij z} :=
  (hp.measurableSet_holds m s).inter
    (.imp (.const _) (measurableSet_recedes hm s hε ij))

private theorem unreverse (h : p.Succeeds m s ε ij (reversePhase z)) :
    p.Succeeds m s.flip ε ij z := by
  refine ⟨((m.sameEnd_reversePhase _ z).holds p).mp h.1, fun hp => ?_⟩
  rw [← reversePhase_reversePhase z]
  apply Recedes.reverse
  cases s <;> exact h.2 hp

private theorem boost (hm : m.Pos) (w : V d × V d) :
    p.Succeeds m s ε ij (galilean w z) ↔ p.Succeeds m s ε ij z := by
  refine and_congr ((m.sameEnd_galilean _ z w).holds p) (imp_congr_right fun _ => ?_)
  refine ⟨fun h => ?_, fun h => h.galilean hm _⟩
  have h' := h.galilean hm (-w)
  rwa [galilean_galilean, neg_add_cancel, galilean_zero] at h'

private theorem joint_realization (hvol : EndsVolume) (ha : AnomalousStrong)
    (hn : 3 ≤ n) (hd : d = 2 ∨ d = 3) (hm : m.Pos) (ht : m.total = 1) (e : ℝ) (j : Biv d) :
    StrongRealizationAt m (.joint e j) := by
  intro ε hε p q hp hq
  by_cases h : p = .normal
  · by_cases h' : q = .normal
    · -- Normal both ways, by §2.
      subst p q
      have := Fin.nontrivial_iff_two_le.mpr (Nat.le_trans (by decide) hn)
      obtain ⟨a, b, hab⟩ := exists_pair_ne (Fin n)
      have hcard : 3 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
      have hends := hvol (Nat.le_trans (by decide) hcard) hd hm
        (m.admissible_of_three_le (.joint e j) hcard)
      refine top_unique ((hends.infinite_normal hcard).symm.trans_le (measure_mono ?_))
      exact fun _ hz => ⟨⟨(a,b), hab⟩, ⟨hz _, fun h => (h rfl).elim⟩,
        hz _, fun h => (h rfl).elim⟩
    · -- Time reversal exchanges ends and flips the sign of angular momentum.
      have hv := ha ε hε e (-j) (hq.five_le h') hd hm ht q p hq hp h'
      have he := (m.transform_reverse (.joint e j)).vol_preimage_one
        {z | ∃ ij, q.Succeeds m .past ε ij z ∧ p.Succeeds m .future ε ij z}
      refine top_unique ((he.trans hv).symm.trans_le (measure_mono ?_))
      rintro z ⟨ij, hq', hp'⟩
      exact ⟨ij, unreverse hp', unreverse hq'⟩
  · exact ha ε hε e j (hp.five_le h) hd hm ht p q hp hq h

public theorem strongRealization_of (hvol : EndsVolume) (ha : AnomalousStrong) :
    StrongRealization := by
  intro n d m l hn hd hm ht ε hε p q hp hq
  have := Fin.nontrivial_iff_two_le.mpr (Nat.le_trans (by decide) hn)
  apply hm.vol_eq_top hd
  · rw [ofPred_exists]
    exact .iUnion fun ij =>
      (hp.measurableSet_succeeds hm hε.2 _ ij).inter (hq.measurableSet_succeeds hm hε.2 _ ij)
  · intro w z _
    exact exists_congr fun _ => and_congr (boost hm w) (boost hm w)
  · exact fun e j => joint_realization hvol ha hn hd hm ht e j ε hε p q hp hq

public theorem StrongRealization.realization (h : StrongRealization) : Realization := by
  intro n d m l hn hd hm ht p q hp hq
  obtain ⟨ε, hε⟩ := nonempty_Ioo.mpr (zero_lt_one' ℝ)
  refine top_unique ((h l hn hd hm ht ε hε p q hp hq).symm.trans_le (measure_mono ?_))
  rintro z ⟨_, hp', hq'⟩
  exact ⟨hp'.1, hq'.1⟩

end OAI.MathematicalPhysics.NewtonianGravity.One

/-!
### Corollaries on escape

* At anomalous ends of the realization theorem we can in fact have every body escaping,
  even in laboratory coordinates, as well as coming within o(diameter) of a fixed
  (centered) line and having a persistent pair shrink.
* This also gives the theorem on two ends in ZA (the conclusions there about growth
  and geometry; we need not use constant schedules) and the two examples in §1.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Filter Set MeasureTheory
open scoped Topology

variable {n d : ℕ} {m : Mass (Fin n)} {s : Side} {ε δ : ℝ}
    {ij : ShrinkingPair (Fin n)} {z : Phase (Fin n) d}

@[expose] public def AllEscape (m : Mass (Fin n)) (s : Side) (z : Phase (Fin n) d) : Prop :=
  ∀ i, Tendsto (fun t => ‖((m.vf d).flow (s.time t) z).1 i‖)
    ((m.vf d).endFilter s z) atTop

private lemma escape_of (hz : z ∈ ordinary) (h : Recedes m s δ ij z)
    (hd : ∀ a b : ℝ, ∀ᶠ t in (m.vf d).endFilter s z, a + t * b ≤ m.endDiam s z t ^ (1 - δ)) :
    AllEscape m s z := by
  intro i
  refine tendsto_atTop.mpr fun r => ?_
  filter_upwards [h.far, hd (r + ‖m.cm z.1‖) ‖m.cm z.2‖, (m.vf d).eventually_time_mem_times s hz]
    with t hf ht ht'

  have hl := ht.trans (hf i)
  rw [m.cm_flow_fst ht'.2] at hl
  have he : ‖s.time t‖ = t := by cases s <;> simp [abs_of_pos ht'.1]
  est [hl, he]

private lemma escape_explosive (h : Recedes m s δ ij z) (he : m.Explosive s z) (hδ : δ < 1) :
    AllEscape m s z := by
  refine escape_of he.1 h fun a b => ?_
  have hd : Tendsto (m.endDiam s z) ((m.vf d).endFilter s z) atTop := he.2.2
  let T := ((m.vf d).life s z).toReal
  have ht : Tendsto id ((m.vf d).endFilter s z) (𝓝 T) := by
    rw [VF.endFilter, endFilter, ite_eq_right he.2.1]
    exact tendsto_id.mono_left nhdsWithin_le_nhds
  exact (tendsto_order.1 ((ht.mul_const b).const_add a) |>.2 _ (lt_add_one _)).and
    (((tendsto_rpow_atTop (sub_pos.mpr hδ)).comp hd).eventually (eventually_ge_atTop (a + T*b + 1))) |>.mono
      fun t ht => ht.1.le.trans ht.2

private lemma escape_super (h : Recedes m s δ ij z) (hs : m.Super s z) (hδ : δ < 1)
    (hp : (((1 - δ)⁻¹ : ℝ) : EReal) < m.lowerPower s z) :
    AllEscape m s z := by
  have hpos := sub_pos.mpr hδ
  have hd := Mass.tendsto_of_lt_lowerPower (inv_pos.mpr hpos).le hp
  refine escape_of hs.1 h fun a b => ?_
  rw [VF.endFilter, endFilter, ite_eq_left hs.2.1] at hd ⊢
  filter_upwards [((tendsto_rpow_atTop hpos).comp hd).eventually (eventually_ge_atTop (1 + b)),
    eventually_ge_atTop a, eventually_gt_atTop 0] with t ht ha ht₀
  rw [Function.comp_apply, Mass.endScale, ite_eq_left hs.2.1,
      Real.div_rpow (m.endDiam_nonneg ..) (Real.rpow_nonneg ht₀.le _),
      ← Real.rpow_mul ht₀.le, inv_mul_cancel₀ hpos.ne', Real.rpow_one, le_div_iff₀ ht₀] at ht
  exact le_trans (by est [ha]) ht

private lemma weaken (h : Recedes m s δ ij z) (hd : δ ≤ ε)
    (hD : ∀ᶠ t in (m.vf d).endFilter s z, 1 ≤ m.endDiam s z t) :
    Recedes m s ε ij z := by
  refine ⟨?_, h.pair, h.line, h.visits⟩
  filter_upwards [h.far, hD] with t hf ht i
  exact (Real.rpow_le_rpow_of_exponent_le ht (sub_le_sub_left hd _)).trans (hf i)

private lemma super_lower {l : Law} (h : l.Valid n (superInterior n d) True) : 1 < l.lower := by
  have hmem (a) (ha : a ∈ superInterior n d) : 1 < a := by
    unfold superInterior at ha
    split at ha
    · exact False.elim ha
    split at ha
    · exact ha.1
    · exact ha
  cases l with
  | finite => exact EReal.coe_lt_coe_iff.mpr (hmem _ h.1)
  | unbounded => exact EReal.coe_lt_coe_iff.mpr (hmem _ h.2.1)
  | _ => exact EReal.coe_lt_top _

private lemma enhance {p : Prescription} (hp : p.Valid n d) (m : Mass (Fin n)) (s : Side)
    (ε : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝 0, δ < 1 → δ ≤ ε →
      ∀ ij, ∀ z : Phase (Fin n) d, p.Succeeds m s δ ij z →
        p.Succeeds m s ε ij z ∧ (p ≠ .normal → AllEscape m s z) := by
  cases p with
  | normal =>
    exact .of_forall fun _ _ _ _ _ hz =>
      ⟨⟨hz.1, fun h => (h rfl).elim⟩, fun h => (h rfl).elim⟩
  | explosive =>
    refine .of_forall fun _ hδ hd ij z hz => ⟨⟨hz.1, fun h => ?_⟩, fun h => ?_⟩
    · exact weaken (hz.2 h) hd (hz.1.1.2.2.eventually (eventually_ge_atTop _))
    · exact escape_explosive (hz.2 h) hz.1.1 hδ
  | super l =>
    obtain ⟨a, ha, ha'⟩ := EReal.exists_between_coe_real (super_lower hp)
    have hlim : Tendsto (fun δ : ℝ => (1 - δ)⁻¹) (𝓝 0) (𝓝 1) := by
      simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_sub 1).inv₀ (by simp)
    filter_upwards [hlim.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.mp ha))]
      with δ hlt hδ hd ij z hz
    refine ⟨⟨hz.1, fun h => weaken (hz.2 h) hd ?_⟩, fun h => escape_super (hz.2 h) hz.1.1 hδ ?_⟩
    · rw [VF.endFilter, endFilter, ite_eq_left hz.1.1.2.1]
      filter_upwards [hz.1.1.2.2.eventually (eventually_ge_atTop 1),
        eventually_ge_atTop 1] with t ht ht₁
      exact ht₁.trans ((one_le_div₀ (zero_lt_one.trans_le ht₁)).mp ht)
    · exact ((EReal.coe_lt_coe_iff.mpr hlt).trans ha').trans_eq hz.1.2.1.symm

@[expose] public def Prescription.SucceedsPlus (p : Prescription) (m : Mass (Fin n))
    (s : Side) (ε : ℝ) (ij : ShrinkingPair (Fin n)) (z : Phase (Fin n) d) : Prop :=
  p.Succeeds m s ε ij z ∧ (p ≠ .normal → AllEscape m s z)

/-- With the indicated level and volume, for some fixed choice of pair, there is
an infinite volume of launches with property `P`. Expressed with an explicit
Borel set on the locus for convenience. -/
@[expose] public def InfiniteLaunches (m : Mass (Fin n)) (l : Level d)
    (P : ShrinkingPair (Fin n) → Phase (Fin n) d → Prop) : Prop :=
  ∃ ij S, MeasurableSet S ∧ S ⊆ m.locus l ∧ m.vol l S = ⊤ ∧ ∀ z ∈ S, P ij z

private lemma InfiniteLaunches.mono {l : Level d}
    {P Q : ShrinkingPair (Fin n) → Phase (Fin n) d → Prop}
    (h : InfiniteLaunches m l P) (hPQ : ∀ ij z, P ij z → Q ij z) : InfiniteLaunches m l Q :=
  let ⟨ij, S, hm, hs, hv, hp⟩ := h
  ⟨ij, S, hm, hs, hv, fun z hz => hPQ ij z (hp z hz)⟩

private lemma fixedPair {l : Level d} {P : ShrinkingPair (Fin n) → Phase (Fin n) d → Prop}
    (hv : m.vol l {z | ∃ ij, P ij z} = ⊤) (hp : ∀ ij, MeasurableSet {z | P ij z}) :
    InfiniteLaunches m l P := by
  rw [ofPred_exists] at hv
  obtain ⟨ij, h⟩ : ∃ ij, m.vol l {z | P ij z} = ⊤ := by
    by_contra! hw
    have hv' := measure_biUnion_lt_top (f := fun ij => {z | P ij z}) (μ := m.vol l)
      finite_univ (fun ij _ => (hw ij).lt_top)
    rw [biUnion_univ, hv] at hv'
    exact lt_irrefl _ hv'
  refine ⟨ij, {z | P ij z} ∩ m.locus l, (hp ij).inter (m.measurableSet_locus l),
    inter_subset_right, ?_, fun _ hz => hz.1⟩
  exact (measure_inter_conull (m.ae_mem_locus l)).trans h

/-- Adds escape of every body also in absolute coordinates; allows
any positive loss in the recession inequality. -/
public theorem StrongRealizationAt.escape {l : Level d} (h : StrongRealizationAt m l) (hm : m.Pos)
    (hε : 0 < ε) (p q : Prescription) (hp : p.Valid n d) (hq : q.Valid n d) :
    InfiniteLaunches m l (fun ij z =>
      p.SucceedsPlus m .past ε ij z ∧ q.SucceedsPlus m .future ε ij z) := by
  have hv := (enhance hp m .past ε).and (enhance hq m .future ε)
  have hv' := ((hv.and (gt_mem_nhds zero_lt_one)).and
    (ge_mem_nhds hε)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨δ, ⟨⟨⟨h1, h2⟩, hδ⟩, hd⟩, hd'⟩ := (hv'.and eventually_mem_nhdsWithin).exists
  have h' := fixedPair (h δ ⟨hd', hδ⟩ p q hp hq) (fun ij =>
    (hp.measurableSet_succeeds hm hδ _ ij).inter (hq.measurableSet_succeeds hm hδ _ ij))
  exact h'.mono fun _ _ hz => ⟨h1 hδ hd _ _ hz.1, h2 hδ hd _ _ hz.2⟩

/-! ### The constant-slope corollary (ZA)

With these prescriptions diameter grows comparably to

* remaining time to power `-ρ/(1 - ρ)` in the explosive case (ρ < 1),
* an exponential with positive exponent for ρ = 1,
* elapsed time to power `ρ/(ρ-1)` for ρ > 1.

In the first row, in Lean the rate uses the paper's scale (reciprocal remaining time)
and thus a positive power.
-/

@[expose] public noncomputable def constantPrescription (ρ : ℝ) (w : Set ℝ) : Prescription :=
  if ρ < 1 then .explosive (.finite (ρ / (1 - ρ)) (ρ / (1 - ρ))) w
  else if ρ = 1 then .super .exp
  else .super (.finite (ρ / (ρ - 1)) (ρ / (ρ - 1)))

public theorem valid_constantPrescription
    (hn : 5 ≤ n) (hd : d = 2 ∨ d = 3) {ρ : ℝ} {w : Set ℝ} (hρ : 0 < ρ)
    (ha : IsAlgebraic ℚ ρ) (hs : 0 < surplus n d ((2 + ρ)⁻¹))
    (hw : ρ < 1 → w ⊆ Ioi 0 ∧ MeasurableSet w ∧ 0 < volume w) :
    (constantPrescription ρ w).Valid n d := by
  have hn6 (h : ρ ≤ 1) : 6 ≤ n := by
    rcases hn.eq_or_lt with h5|h5
    · subst n
      rcases hd with rfl|rfl <;>
        norm_num [surplus, fluxPower, bivDim] at hs <;>
        exfalso <;> est [hρ, h, hs]
    · exact h5
  unfold constantPrescription
  split
  · rename_i h
    have i : ρ / (1 - ρ) ∈ explInterior n d := by
      rw [explInterior, ite_eq_right (hn6 h.le).not_gt]
      split
      · obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
        norm_num [surplus, fluxPower, bivDim] at hs
        rw [mem_Ioi, lt_div_iff₀ (sub_pos.mpr h)]
        est [hs, hρ]
      · exact div_pos hρ (sub_pos.mpr h)
    have b : IsAlgebraic ℚ (ρ / (1 - ρ)) := by
      rw [div_eq_mul_inv]
      exact ha.mul (isAlgebraic_one.sub ha).inv
    exact ⟨⟨i, i, le_rfl, Or.inl ⟨b, b⟩⟩, hw h⟩
  split
  · exact ⟨hn6 (le_of_eq ‹_›), trivial⟩
  have h : 0 < ρ - 1 := sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt ‹_›) (Ne.symm ‹_›))
  have i : ρ / (ρ - 1) ∈ superInterior n d := by
    have h' : 1 < ρ / (ρ - 1) := (lt_div_iff₀ h).mpr (by est)
    rw [superInterior, ite_eq_right hn.not_gt]
    split
    · obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
      norm_num [surplus, fluxPower, bivDim] at hs
      exact ⟨h', (div_lt_iff₀ h).mpr (by est [hs, hρ])⟩
    · exact h'
  have b : IsAlgebraic ℚ (ρ / (ρ - 1)) := by
    rw [div_eq_mul_inv]
    exact ha.mul (ha.sub isAlgebraic_one).inv
  exact ⟨i, i, le_rfl, Or.inl ⟨b, b⟩⟩

variable {l : Level d}

public theorem StrongRealizationAt.twoEnds (h : StrongRealizationAt m l) (hm : m.Pos)
    (hn : 5 ≤ n) (hd : d = 2 ∨ d = 3) (hε : 0 < ε) (ρ : Side → ℝ) (w : Side → Set ℝ)
    (hρ : ∀ s, 0 < ρ s) (ha : ∀ s, IsAlgebraic ℚ (ρ s))
    (hs : ∀ s, 0 < surplus n d ((2 + ρ s)⁻¹))
    (hw : ∀ s, ρ s < 1 → w s ⊆ Ioi 0 ∧ MeasurableSet (w s) ∧ 0 < volume (w s)) :
    InfiniteLaunches m l (fun ij z => ∀ s,
      (constantPrescription (ρ s) (w s)).SucceedsPlus m s ε ij z) := by
  have hv s := valid_constantPrescription hn hd (hρ s) (ha s) (hs s) (hw s)
  exact (h.escape hm hε _ _ (hv .past) (hv .future)).mono fun _ _ hz =>
    (fun | .past => hz.1 | .future => hz.2)

/-! ### Introductory examples -/

private lemma escape_example (h : StrongRealizationAt m l) (hm : m.Pos) (hε : 0 < ε)
    {p : Prescription} (hp : p.Valid n d) (hne : p ≠ .normal) :
    InfiniteLaunches m l (fun ij z => m.Normal .past z ∧ p.Holds m .future z ∧ AllEscape m .future z ∧
      Recedes m .future ε ij z) := by
  refine (h.escape hm hε .normal p trivial hp).mono ?_
  rintro _ _ ⟨hn, hp⟩
  exact ⟨hn.1.1, hp.1.1, hp.2 hne, hp.1.2 hne⟩

/-- Escape in arbitrarily short time; fourth power of inverse remaining time. -/
public theorem StrongRealizationAt.escape_fast (h : StrongRealizationAt m l) (hm : m.Pos)
    (hn : 6 ≤ n) (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ) :
    InfiniteLaunches m l (fun ij z => m.Normal .past z ∧
      (Prescription.explosive (.finite 4 4) (Ioo 0 τ)).Holds m .future z ∧
      AllEscape m .future z ∧ Recedes m .future ε ij z) := by
  have i : 4 ∈ explInterior n d := by
    rw [explInterior, ite_eq_right hn.not_gt]
    split <;> norm_num
  have b : IsAlgebraic ℚ (4 : ℝ) := by
    simpa using isAlgebraic_algebraMap (A := ℝ) (4 : ℚ)
  exact escape_example h hm hε ⟨⟨i, i, le_rfl, Or.inl ⟨b, b⟩⟩, Ioo_subset_Ioi_self, measurableSet_Ioo,
    isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr hτ)⟩ (by nofun)

/-- Superhyperbolic escape; exponent 9/8. -/
public theorem StrongRealizationAt.escape_super (h : StrongRealizationAt m l) (hm : m.Pos)
    (hn : 5 ≤ n) (hε : 0 < ε) :
    InfiniteLaunches m l (fun ij z => m.Normal .past z ∧
      (Prescription.super (.finite (9/8) (9/8))).Holds m .future z ∧
      AllEscape m .future z ∧ Recedes m .future ε ij z) := by
  have i : 9/8 ∈ superInterior n d := by
    rw [superInterior, ite_eq_right hn.not_gt]
    split <;> norm_num
  have b : IsAlgebraic ℚ (9/8 : ℝ) := by
    simpa using isAlgebraic_algebraMap (A := ℝ) (9/8 : ℚ)
  exact escape_example h hm hε ⟨i, i, le_rfl, Or.inl ⟨b, b⟩⟩ (by nofun)

end OAI.MathematicalPhysics.NewtonianGravity.One

module

public import OAI.NumberTheory.EffectiveVojta.Transfer.LimitFields
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Basic
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ConjugateSequences
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.LocalDeterminant
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.EtaleOrbits
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ConjugateTensor
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.BoundedDegree
import OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorBound
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry
import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCertificate

/-!
# Tensor valuation estimate

We apply the Vojta library's slope tensor bound over the invariant field L of a
packet of conjugates. A globally valued field on E must satisfy LogJac over ℚ on restriction
to L. `Covers` gives purely local conditions for a price p to pay for
a given chart. The conclusion `pay` states that any system of costs
covering all copies must have nonnegative average for at least one copy.

Adapted from `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Packet

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian MeasureTheory

variable {G K I : Type} [Group G] [Field K] (W : Packet G K)
local notation "inc" => algebraMap (Packet.L W) (Packet.E W)

public instance : Countable W.E := OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.countable W.E
public instance : Countable W.L := (inc).injective.countable

section Spot

variable (w : AbsoluteValue W.E ℝ) (hw : IsNonarchimedean w) (τ : ℝ) (g : G)

/-- The prime-step parameter is τ; the price p is nonnegative. Nothing
more is required at zero step, nor in case of good reduction (all tests
zero or unit). Otherwise L must have a uniformizer of log-value −τ. A
full step must be paid if any coordinate in this conjugate is a non-unit,
and in any case p must cover log-values up to (excluding) τ in the field
fixed by the pointwise stabilizer of this conjugate. -/
@[expose] public def Covers (x : I → K) (p : ℝ) : Prop :=
  0 ≤ p ∧
    (0 < τ →
     ¬ (∀ a, Real.log (w (tests (fun h i => W.θ h (x i)) a)) = 0) →
     (∃ t, Real.log (w (inc t)) = -τ) ∧
     (∀ i, Real.log (w (W.θ g (x i))) ≠ 0 → τ ≤ p) ∧
     ∀ z, (∀ h : G, (∀ y, h • W.θ g y = W.θ g y) → h • z = z) →
       Real.log (w z) < τ → Real.log (w z) ≤ p)

private def ball : Set (Derivation ℚ W.L W.L) :=
  {d | ∀ z, (τ = 0 ∨ w (inc z) = 1) → w (inc (d z / z)) ≤ 1}

include hw in
private lemma ball_integral {d} (hd : d ∈ W.ball w τ)
    (z) (hz : w (inc z) ≤ 1) :
    w (extend W.E d (KaehlerDifferential.D ℚ W.E (inc z))) ≤ 1 := by
  rw [extend_D]
  have unit y (hy : w (inc y) = 1) : w (inc (d y)) ≤ 1 := by
    have h := hd y (Or.inr hy)
    rwa [map_div₀, map_div₀, hy, div_one] at h
  rcases hz.eq_or_lt with h|h
  · exact unit z h
  have h1 : w (inc (z + 1)) = 1 := by
    rw [map_add, map_one, hw.add_eq_right_of_lt w.map_neg, map_one]
    rwa [map_one]
  simpa only [map_add, d.map_one_eq_zero, add_zero] using unit _ h1

private lemma powers (pos : 0 < τ)
    (gap : ∀ z, Real.log (w (inc z)) ≤ 0 ∨ τ ≤ Real.log (w (inc z)))
    {t} (he : Real.log (w (inc t)) = -τ) (ht : 0 < w (inc t))
    (z) (hz : z ≠ 0) :
    ∃ n : ℤ, w (inc z) = w (inc t) ^ n := by
  have hz' := w.pos ((map_ne_zero inc).mpr hz)
  obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico pos (Real.log (w (inc z))) 0
  change _ ∈ Set.Ico _ _ at hn
  rw [zero_add, zsmul_eq_mul] at hn
  have h := gap (z * t ^ n)
  rw [map_mul, map_zpow₀, map_mul, map_zpow₀, Real.log_mul hz'.ne' (zpow_pos ht n).ne',
    Real.log_zpow, he, mul_neg, ← sub_eq_add_neg] at h
  refine ⟨-n, Real.log_injOn_pos hz' (zpow_pos ht _) ?_⟩
  rw [Real.log_zpow, he, Int.cast_neg, neg_mul_neg]
  exact sub_eq_zero.mp (le_antisymm (h.resolve_right hn.2.not_ge) hn.1)

private lemma unit (z : W.E) (h : Real.log (w z) = 0) (hz : z ≠ 0) :
    w z = 1 :=
  Real.log_injOn_pos (w.pos hz) (Set.mem_Ioi.mpr zero_lt_one) (h.trans Real.log_one.symm)

include hw

private lemma spot [Fintype I] [DecidableEq I] [Finite G] (nonneg : 0 ≤ τ)
    (gap : ∀ z, Real.log (w (inc z)) ≤ 0 ∨ τ ≤ Real.log (w (inc z)))
    (triv : ∀ q, w (algebraMap ℚ W.E q) ≤ 1)
    {x : I → K} (hx : ∀ i, x i ≠ 0) {p} (hp : W.Covers w τ g x p)
    (d : I → Derivation ℚ W.L W.L) (hd : ∀ i, d i ∈ W.ball w τ) :
    w (logdet d (fun i => W.θ g (x i))) ≤ Real.exp p := by
  have hn := Real.one_le_exp hp.1
  rcases nonneg.eq_or_lt with hτ | hτ
  · -- Logarithmic case
    refine le_trans ?_ hn
    apply DlogIsometry.det_log w hw W.L dlogIsometry triv
    intro i z
    rw [extend_dlog]
    exact hd i z (.inl hτ.symm)

  have integ i := W.ball_integral w hw τ (hd i)
  by_cases clean : ∀ a, Real.log (w (tests (fun h i => W.θ h (x i)) a)) = 0
  · -- Étale case
    have hunit h i : w (W.θ h (x i)) = 1 :=
      W.unit w _ (clean (.inl (h, i))) ((map_ne_zero _).mpr (hx i))
    refine le_trans ?_ hn
    apply DlogIsometry.det_etale w hw W.L _ integ _ (hunit g)
    intro i
    apply DlogIsometry.orbit_etale w hw W.L G (fun z => (W.fixed z).mp)
    · intro h
      rw [W.smul_θ, hunit]
    · intro h
      rw [W.smul_θ]
      exact fun hne => W.unit w _ (clean (.inr (g, h * g, i))) (sub_ne_zero.mpr hne)

  -- Discrete uniformizer case
  obtain ⟨⟨t, he⟩, pay, round⟩ := hp.2 hτ clean
  have ht : 0 < w (inc t) := lt_of_le_of_ne (w.nonneg _) (by
    intro h
    rw [← h, Real.log_zero] at he
    exact (neg_neg_of_pos hτ).ne he.symm)
  have hlt : w (inc t) < 1 := (Real.log_neg_iff ht).mp (he ▸ neg_neg_of_pos hτ)
  have bounds := DlogIsometry.det_discrete w hw W.L dlogIsometry triv t ht hlt
    (W.powers w τ hτ gap he ht) _ integ (fun i => W.θ g (x i))
  rw [← Real.exp_log ht, he, Real.exp_neg, inv_inv] at bounds
  by_cases hu : ∀ i, Real.log (w (W.θ g (x i))) = 0
  · rcases le_or_gt (w (logdet d (fun i => W.θ g (x i)))) 0 with h|h
    · exact h.trans (Real.exp_pos _).le
    have hs := bounds.2 fun i => W.unit w _ (hu i) ((map_ne_zero _).mpr (hx i))
    apply (Real.log_le_iff_le_exp h).mp
    refine round _ ?_ ((Real.log_lt_iff_lt_exp h).mpr hs)
    intro h fix
    change conjugate W.fixed h _ = _
    rw [logdet_map]
    exact congrArg (logdet d) (funext fun i => fix (x i))
  · obtain ⟨i, hi⟩ := not_forall.mp hu
    exact bounds.1.trans (Real.exp_le_exp.mpr (pay i hi))

end Spot

/-- The global covering estimate. -/
public theorem pay [Finite G] [CharZero K] {V A : Type} [MeasurableSpace V]
    (P : GloballyValuedField W.E V) (τ : V → ℝ)
    (triv : ∀ v q, P.abs v (algebraMap ℚ W.E q) ≤ 1)
    (hs : (ArithmeticLimit.restrict P inc).Steps τ)
    (hj : (ArithmeticLimit.restrict P inc).LogJac ℚ τ)
    [Fintype I] [DecidableEq I] (b : Module.Basis I K Ω[K⁄ℚ])
    (f : A → I → K) (J : A → K)
    (hf : ∀ a i, f a i ≠ 0)
    (hJ : ∀ a, J a = b.det (fun i => dlog ℚ (f a i)))
    (hn : ∀ a, J a ≠ 0)
    (C : G → V → ℝ)
    (hint : ∀ g, Integrable (C g) P.μ)
    (hC : ∀ g v, ∃ a,
      W.Covers (P.abs v) (τ v) g (f a) (C g v + Real.log (P.abs v (W.θ g (J a))))) :
    ∃ g, 0 ≤ ∫ v, C g v ∂P.μ := by
  let := Fintype.ofFinite G
  by_contra! neg
  have hneg : (∫ v, ∑ g, C g v ∂P.μ) < 0 := by
    rw [integral_finsetSum _ (fun g _ => hint g)]
    exact Finset.sum_neg (fun g _ => neg g) Finset.univ_nonempty

  obtain ⟨m, hm, localBound⟩ := exists_tensor W.fixed W.θ W.smul_θ b f J hJ hn
  let R := ArithmeticLimit.restrict P inc
  have tr v q : R.abs v (algebraMap ℚ W.L q) ≤ 1 := by
    change P.abs v (inc _) ≤ 1
    rw [← IsScalarTower.algebraMap_apply]
    exact triv v q
  have := OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.finite_der W.L W.E
  refine hneg.not_ge (tensorBound InvariantTheory.tensorPrinciple dlogIsometry W.L V ℚ R τ
    (.of_forall tr) hs hj _ m hm _ (integrable_finsetSum _ (fun g _ => hint g)) ?_)
  filter_upwards [hs.nonneg, hs.discrete] with v nonneg gap
  refine localBound (P.abs v) (P.nonarch v) (W.ball (P.abs v) (τ v)) (fun g => C g v)
    (fun g => ?_)
  obtain ⟨a, hp⟩ := hC g v
  refine ⟨a, fun d hd => (W.spot (P.abs v) (P.nonarch v) (τ v) g nonneg gap
    (triv v) (hf a) hp d hd).trans_eq ?_⟩
  rw [Real.exp_add, Real.exp_log ((P.abs v).pos ((map_ne_zero _).mpr (hn a)))]

end OAI.NumberTheory.EffectiveVojta.Transfer.Packet

module
public import OAI.NumberTheory.HeckeWeil.T.Score.Map

/-!
# Continuity in price via marginal approximation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open Filter Topology
open scoped Classical OAI.NumberTheory.ExtendedRiemannHypothesis

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable {X : Type} [Finite X]
variable {V : View E X} {s : X → ℝ}

variable (C)

lemma continuous_scReal (hv : V.Separates) (hs : V.Score s) (T : X → K) :
    Continuous (fun P : Price E C => P.scoreReal V s T) := by
  by_cases hz : T = 0
  · simp [hz, scoreReal_zero, continuous_const]
  rcases isEmpty_or_nonempty (Price E C) with hem | ⟨⟨Q⟩⟩
  · rw [continuous_iff_continuousAt]; exact fun x => isEmptyElim x
  obtain ⟨u, hu, hvU⟩ := finite_cover V.fin
  have hw := (Q.fold hu).nonneg
  apply continuous_of_uniform_approx_of_continuous
  intro r hr
  obtain ⟨ε, he, le⟩ := Metric.mem_uniformity_dist.mp hr
  obtain ⟨n, hn, l⟩ := ((eventually_gt_atTop 0).and (marginal_light V hw (half_pos he))).exists
  let f (P : Price E C) := soft (C.pad u) (P.bid (V := V) (n := n) T s)
  have cf : Continuous f :=
    (OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_soft hw).comp (continuous_pi fun _ =>
      (continuous_val C _ _).add continuous_const)
  have band (P : Price E C) : Band (↑(n * P.scoreReal V s T)) (f P) (n * (ε / 2)) := by
    rw [← nsmul_eq_mul, WithBot.coe_nsmul, P.coe_sc hv _ hz]
    exact P.bid_band (P.fold hu) hvU hn hs T l
  have exists_g (P) : ∃ y : ℝ, ↑y = f P :=
    WithBot.ne_bot_iff_exists.mp ((WithBot.bot_lt_coe _).trans_le (band P).le).ne'
  choose g eq using exists_g
  have cg : Continuous g := WithBot.isEmbedding_coe.continuous_iff.mpr
    (cf.congr (fun P => (eq P).symm))
  refine ⟨fun P => (n : ℝ)⁻¹ * g P, continuous_const.mul cg, fun P => le ?_⟩
  obtain ⟨a, b⟩ := band P
  rw [← eq, WithBot.coe_le_coe, ← le_inv_mul_iff₀ (by positivity)] at a
  rw [← eq, ← WithBot.coe_add, WithBot.coe_le_coe, ← mul_add,
    ← inv_mul_le_iff₀ (by positivity)] at b
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr a)]
  linarith

lemma bounded_sc (hv : V.Separates) (hs : V.Score s) (T : X → K) :
    Bounded (fun P : Price E C => P.scoreReal V s T) := by
  obtain ⟨b, hb⟩ := (isCompact_range (continuous_scReal C hv hs T).abs).bddAbove
  exact ⟨b, fun P => hb (Set.mem_range_self P)⟩

variable {C}

lemma cyl {f : Price E C → ℝ} (hf : Continuous f) : Cyl f := by
  let : MeasurableSpace (Price E C) := .comap coords inferInstance
  change Measurable f
  refine measurable_of_Iio fun a => ?_
  have openS := (isOpen_Iio (a := a)).preimage hf
  obtain ⟨U, hU, eU⟩ := isOpen_induced_iff.mp openS
  have sep (q : {q : ℚ // ↑q < a}) :
      ∃ B, MeasurableSet B ∧ f ⁻¹' Set.Iic (q.val : ℝ) ⊆ B ∧ B ⊆ f ⁻¹' Set.Iio a := by
    let D := f ⁻¹' Set.Iic (q.val : ℝ)
    have hD : IsCompact D := (isClosed_Iic.preimage hf).isCompact
    have pull (x : D) : coords x.val ∈ U := by
      change x.val ∈ coords ⁻¹' U
      rw [eU]
      exact lt_of_le_of_lt x.property q.property
    choose I u hu sub using (fun x : D => isOpen_pi_iff.mp hU _ (pull x))
    let B (x : D) := (coords : Price E C → _) ⁻¹' ((I x : Set _).pi (u x))
    have meas (x) : MeasurableSet (B x) :=
      ⟨_, MeasurableSet.pi (I x).countable_toSet (fun i hi => (hu x i hi).1.measurableSet), rfl⟩
    have op (x) : IsOpen (B x) :=
      isOpen_induced_iff.mpr ⟨_, isOpen_set_pi (I x).finite_toSet (fun i hi => (hu x i hi).1), rfl⟩
    obtain ⟨t, ht⟩ := hD.elim_finite_subcover B op
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, fun i hi => (hu ⟨x, hx⟩ i hi).2⟩)
    refine ⟨_, Finset.measurableSet_biUnion t (fun x _ => meas x), ht, ?_⟩
    rw [← eU]
    exact Set.iUnion₂_subset (fun x _ => Set.preimage_mono (sub x))
  choose B meas lower upper using sep
  have e : f ⁻¹' Set.Iio a = ⋃ q, B q := by
    refine Set.Subset.antisymm (fun x hx => ?_) (Set.iUnion_subset upper)
    obtain ⟨q, l, r⟩ := exists_rat_btwn (show f x < a from hx)
    exact Set.mem_iUnion.mpr ⟨⟨q, r⟩, lower ⟨q, r⟩ l.le⟩
  rw [e]
  exact MeasurableSet.iUnion meas

end Price

end OAI.NumberTheory.HeckeWeil.T

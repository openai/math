module

public import OAI.ArithmeticGeometry.Langlands.FF.Theta
public import OAI.ArithmeticGeometry.Langlands.FF.Witt
public import OAI.ArithmeticGeometry.Langlands.FF.Estimates
import OAI.NumberTheory.Langlands.PerfectoidBounded
import OAI.NumberTheory.Langlands.Witt.Laurent.Carry

/-!
# Evaluation and approximation from Witt axioms
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF

open NumberTheory.Langlands

open Filter Topology

open B NumberTheory.Langlands.Witt

private lemma extend_alg {K A X Y : Type*} [CommSemiring K]
    [CommRing A] [NormedCommRing X] [NormedCommRing Y]
    [Algebra K A] [Algebra K X] [Algebra K Y] [CompleteSpace Y]
    (i : A →ₐ[K] X) (f : A →ₐ[K] Y) (hd : DenseRange i) (hb : ∀ a, ‖f a‖ ≤ ‖i a‖) :
    ∃ g : X →ₐ[K] Y, (∀ x, ‖g x‖ ≤ ‖x‖) ∧ ∀ a, g (i a) = f a := by
  let : PseudoMetricSpace A := .induced i inferInstance
  have hi : Isometry i.toRingHom := fun _ _ => rfl
  have hf : LipschitzWith 1 f.toRingHom := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change dist (f x) (f y) ≤ _ * dist (i x) (i y)
    simpa [dist_eq_norm] using hb (x-y)
  let e := IsDenseInducing.extendRingHom hi.isUniformInducing hd hf.uniformContinuous
  have he : Continuous e :=
    (uniformContinuous_uniformly_extend hi.isUniformInducing hd hf.uniformContinuous).continuous
  have ha (a) : e (i a) = f a :=
    (hi.isUniformInducing.isDenseInducing hd).extend_eq hf.continuous a
  have comm (c : K) : e (algebraMap _ _ c) = algebraMap _ _ c := by
    rw [← i.commutes, ha, f.commutes]
  refine ⟨⟨e, comm⟩, ?_, ha⟩
  change ∀ x, ‖e x‖ ≤ ‖x‖
  intro x
  exact hd.induction_on x (isClosed_le he.norm continuous_norm) (fun a => by rw [ha]; exact hb a)

variable [Theory] [WittData]

public theorem theta_nonempty : Nonempty Theta := by
  suffices h : ∀ (p : ℕ) [Fact p.Prime]
    (A : Type) [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
      [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A] [Perfectoid p A],
      Nonempty (Evaluation p A) by
    exact ⟨⟨fun p _ A _ _ _ _ _ _ _ => (h p A).some⟩⟩
  intro p _ A _ _ _ _ _ _ _
  have hu : ¬ Region.unit.plus := not_false
  obtain ⟨g, hg, ha⟩ := extend_alg (ofBounded p _ hu) (Ainf.thetaBounded p A)
    (denseRange_ofBounded hu) (fun x => by
      rw [norm_unit, gauss_ofBounded (by simp)]
      exact Ainf.norm_thetaBounded_le x)
  refine ⟨⟨g, hg, ?_, ?_⟩⟩
  · intro x
    rw [← ofBounded_teich (h := hu), ha, Ainf.thetaBounded_teich]
  · intro y
    obtain ⟨x, rfl⟩ := Ainf.thetaQ_surjective p A y
    exact ⟨_, (ha _).trans (Ainf.thetaBounded_of x)⟩

variable {p : ℕ} [Fact p.Prime]
variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
variable {I : Region}

omit [Theory] [WittData] in
private lemma gauss_error {s : ℝ} (hs : 0 < s) (x y : R) :
    Bounded.gauss s (Bounded.teich p (x+y) - (Bounded.teich p x + Bounded.teich p y)) ≤
      (p : ℝ)⁻¹ * max (‖x‖ ^ s) (‖y‖ ^ s) := by
  let z := Laurent.teich p (x+y) - (Laurent.teich p x + Laurent.teich p y)
  have bnd (i : ℤ) : ‖z.digit i‖ ≤ max ‖x‖ ‖y‖ := by
    have aux {a : R} (ha : ‖a‖ ≤ max ‖x‖ ‖y‖) (j : ℤ) :
        ‖(Laurent.teich p a).digit j‖ ≤ max ‖x‖ ‖y‖ := by
      rw [Laurent.digit_teich]
      split
      · exact ha
      · rw [norm_zero]; positivity
    unfold z
    rw [sub_eq_add_neg]
    exact Laurent.digit_add_le (aux (IsUltrametricDist.norm_add_le_max ..))
      (Laurent.digit_neg_le (Laurent.digit_add_le (aux (le_max_left ..))
        (aux (le_max_right ..)))) _
  have zero (i : ℤ) (hi : i ≤ 0) : z.digit i = 0 := by
    simp only [z, Laurent.teich_def, ← map_add, ← map_sub]
    rcases hi.eq_or_lt with rfl | hi
    · rw [← Int.natCast_zero, Laurent.digit_of_nat, WittVector.digit_zero_eq]
      rw [← WittVector.constantCoeff_apply, map_sub, map_add WittVector.constantCoeff]
      simp
    · exact Laurent.digit_of_neg _ hi
  refine Bounded.gauss_le fun i => ?_
  rw [Bounded.weight, ← Bounded.digit_toLaurent, map_sub, map_add Bounded.toLaurent,
    Bounded.toLaurent_teich,
    Bounded.toLaurent_teich, Bounded.toLaurent_teich]
  change _ * ‖z.digit i‖ ^ s ≤ _
  by_cases hi : i ≤ 0
  · rw [zero i hi, norm_zero, Real.zero_rpow hs.ne', mul_zero]; positivity
  refine mul_le_mul ?_ ?_ (Real.rpow_nonneg (norm_nonneg _) _) (inv_nonneg.mpr (p_pos p).le)
  · rw [← zpow_neg_one]
    exact zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)
  · rcases le_max_iff.mp (bnd i) with h | h
    · exact (Real.rpow_le_rpow (norm_nonneg _) h hs.le).trans (le_max_left ..)
    · exact (Real.rpow_le_rpow (norm_nonneg _) h hs.le).trans (le_max_right ..)

private lemma exists_match (s : ℝ) (x : B p R I) :
    ∃ y : base p R I, gauss s (embed p R I y) = gauss s x := by
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx, map_zero]⟩
  obtain ⟨_, he, y, rfl⟩ := mem_closure_iff.mp (denseRange_embed x)
    {y | gauss s (y - x) < gauss s x}
    (isOpen_lt ((continuous_gauss s).comp (continuous_id.sub continuous_const)) continuous_const)
    (by simpa using gauss_pos s hx)
  exact ⟨y, gauss_eq_of_sub_lt _ _ he⟩

private lemma approx_bounded [I.IsBounded] (x : B p R I) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : base p R I, ‖embed p R I y‖ ≤ ‖x‖ ∧ dist x (embed p R I y) < ε := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx, hε]⟩
  obtain ⟨y, hy⟩ := denseRange_embed.exists_dist_lt x (lt_min hε (norm_pos_iff.mpr hx))
  refine ⟨y, ?_, (lt_min_iff.mp hy).1⟩
  rw [← sub_add_cancel (embed p R I y) x]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ le_rfl)
  rw [← dist_eq_norm, dist_comm]
  exact (lt_min_iff.mp hy).2.le

public theorem estimates : Estimates where
  gauss_sub_teich_add_le := by
    intro p _ R _ _ _ _ _ _ I s hs x y hx hy
    have hxy (hp : I.plus) : ‖x+y‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx hp) (hy hp))
    rw [← embed_teich _ hxy, ← embed_teich _ hx, ← embed_teich _ hy,
      ← map_add, ← map_sub, gauss_embed hs]
    exact gauss_error (I.pos hs) x y
  gauss_eq_weight := by
    intro p _ R _ _ _ _ _ _ I s hs x
    obtain ⟨y, hy⟩ := exists_match s x
    obtain ⟨i, hi⟩ := Bounded.exists_weight_eq_gauss (I.pos hs) y.val
    rw [← hy, gauss_embed hs, ← hi]
    exact ⟨-i, y.val.digit i, rfl⟩
  exists_approx_bounded := by
    intro p _ R _ _ _ _ _ _ I _ x ε hε
    obtain ⟨y, hy, he⟩ := approx_bounded x hε
    let a := y.val.digit
    have hc := (hasSum_embed y).eventually
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball'.mpr he))
    obtain ⟨S, hS⟩ := hc.exists
    refine ⟨S, a, ?_, ?_⟩
    · intro i _
      have h (hp : I.plus) : ‖a i‖ ≤ 1 := mem_base.mp y.2 hp i
      refine ⟨h, le_trans ((B.norm_le_iff ..).mpr ?_) hy⟩
      intro s hs
      refine le_trans ?_ (gauss_le_norm _ hs)
      rw [gauss_smul, norm_zpow, Padic.norm_p, inv_zpow, ← zpow_neg, gauss_teich hs _ h,
        gauss_embed hs]
      exact Bounded.weight_le_gauss (I.pos hs) _ _
    · rw [← dist_eq_norm]
      exact Metric.mem_ball'.mp hS

end OAI.ArithmeticGeometry.Langlands.FF

module

public import OAI.ArithmeticGeometry.Langlands.FF.B.WittMaps
public import OAI.ArithmeticGeometry.Langlands.FF.BaseChange
public import OAI.NumberTheory.Langlands.PerfectoidBounded

/-!
# Untilting and Witt maps

Compatibility of θ with the embeddings of Ainf and other Witt rings.
Also compatibility of base-change maps and a multiplicativity
result for factors over Cp.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF

open NumberTheory.Langlands

open Filter Topology

open NumberTheory.Langlands.Witt B

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]
variable {I : Region}
variable [WittData]

section
variable [Theta] [Perfectoid p A]

@[simp] lemma theta_ofBounded {h : ¬ Region.unit.plus} (x : Bounded p (Tilt p A)) :
    theta p A (ofBounded p _ h x) = Ainf.thetaBounded p A x := by
  let T := (theta p A).comp (ofBounded p _ h)
  let T' := Ainf.thetaBounded p A
  change T x = T' x
  have est (z : Bounded p (Tilt p A)) : ‖T z - T' z‖ ≤ z.gauss 1 := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
    · refine (norm_theta_le (ofBounded p _ h z)).trans ?_
      rw [norm_unit, gauss_ofBounded (by simp)]
    · rw [norm_neg]
      exact Ainf.norm_thetaBounded_le _
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto (Bounded.tendsto_sum_digit one_pos x) (.of_forall fun s => ?_)
  specialize est (x - ∑ i ∈ s, (p : ℚ_[p]) ^ i • Bounded.teich p (x.digit i))
  have pair (a) : T (Bounded.teich p a) = T' (Bounded.teich p a) := by simp [T, T']
  rw [map_sub, map_sub, map_sum, map_sum] at est
  simp only [map_smul, pair, sub_sub_sub_cancel_right] at est
  exact est

@[simp] lemma theta_ofLaurent (x : AinfQ p A) :
    theta p A (ofLaurent p _ _ x) = Ainf.thetaQ p A x := by
  erw [← ofBounded_of (h := not_false), theta_ofBounded, Ainf.thetaBounded_of]

@[simp] lemma theta_ofWitt (x : Ainf p A) :
    theta p A (ofWitt p _ _ x) = Ainf.theta p A x := by
  rw [← ofLaurent_of, theta_ofLaurent, Ainf.thetaQ_of]

lemma theta_phi_ofWitt (x : Ainf p A) (n : ℤ) (h : Region.Fits ((p : ℝ)^n) I .unit) :
    theta p A (phi p _ n h (ofWitt p _ _ x)) = Ainf.thetaIterate p A n x := by
  rw [phi_ofWitt, theta_ofWitt]
  rfl

lemma theta_res_surjective (h : (1 : ℝ) ∈ I) :
    Function.Surjective ((theta p A).comp (res p _ (Region.unit_le h))) := by
  intro x
  obtain ⟨y, rfl⟩ := Ainf.thetaQ_surjective p A x
  exact ⟨ofLaurent p _ _ y, by rw [AlgHom.comp_apply, res_ofLaurent, theta_ofLaurent]⟩

end

section
variable {A' : Type} [NormedCommRing A'] [NormedAlgebra ℚ_[p] A']
  [IsUltrametricDist A'] [NormOneClass A'] [NormPowClass A'] [CompleteSpace A']
variable {f : A →+* A'} {hf : ∀ x, ‖f x‖ ≤ ‖x‖}

lemma mapA_ofWitt (x : Ainf p A) :
    mapA p I f hf (ofWitt p _ _ x) = ofWitt p _ _ (Ainf.map p f hf x) :=
  map_ofWitt _

lemma mapA_ofLaurent (x : AinfQ p A) :
    mapA p I f hf (ofLaurent p _ _ x) =
      ofLaurent p _ _ (Laurent.map (Tilt.mapInt p f hf) x) :=
  map_ofLaurent _

end

section Multiplicativity

variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
variable {S : Type} [NormedCommRing S] [NormOneClass S] [NormPowClass S]
  [IsUltrametricDist S] [CharP S p] [PerfectRing S p]

variable {f : R →+* S} {hf : ∀ x, ‖f x‖ ≤ ‖x‖}
variable (mul : ∀ a b, ‖f a * b‖ = ‖f a‖ * ‖b‖)
include mul

private lemma gauss_mul_map_aux (h : ¬ I.plus) {s : ℝ} (hs : s ∈ I)
    (x : B p R I) (y : B p S I) :
    gauss s (map p I f hf x * y) = gauss s (map p I f hf x) * gauss s y := by
  induction x using (denseRange_ofBounded h).induction_on with
  | hp =>
    exact isClosed_eq ((continuous_gauss s).comp (continuous_map.mul continuous_const))
      (((continuous_gauss s).comp continuous_map).mul continuous_const)
  | ih x =>
    induction y using (denseRange_ofBounded h).induction_on with
    | hp =>
      exact isClosed_eq ((continuous_gauss s).comp (continuous_const.mul continuous_id))
        (continuous_const.mul (continuous_gauss s))
    | ih y =>
      rw [map_ofBounded, ← map_mul, gauss_ofBounded hs, gauss_ofBounded hs, gauss_ofBounded hs]
      exact Bounded.gauss_mul_of_digit_mul (I.pos hs) _ _
        (fun _ _ => by rw [Bounded.digit_transport, mul])

lemma gauss_mul_map {s : ℝ} (hs : s ∈ I) (x : B p R I) (y : B p S I) :
    gauss s (map p I f hf x * y) = gauss s (map p I f hf x) * gauss s y := by
  have h : Region.circle s (I.pos hs) ≤ I := Region.circle_le hs
  have hs' : s ∈ Region.circle s (I.pos hs) := by simp
  rw [← gauss_res (h := h) hs', map_mul, ← map_res, gauss_mul_map_aux mul not_false hs',
    map_res, gauss_res hs', gauss_res hs']

end Multiplicativity

variable [NormedAlgebra (Cp p) A]

lemma ofCp_ofWitt (x : AinfC p) :
    ofCp p A I (ofWitt p _ _ x) = ofWitt p _ _ (algebraMap _ _ x) :=
  mapA_ofWitt _

lemma ofCp_ofLaurent (x : AinfQ p (Cp p)) :
    ofCp p A I (ofLaurent p _ _ x) =
      ofLaurent p _ _ (Laurent.map (algebraMap _ _) x) :=
  mapA_ofLaurent _

lemma gauss_mul_ofCp {s : ℝ} (hs : s ∈ I) (x : Bt p (Cp p) I) (y : Bt p A I) :
    gauss s (ofCp p A I x * y) = gauss s x * gauss s y := by
  rw [← gauss_ofCp (A := A) hs x, ofCp_eq_map, gauss_mul_map _ hs]
  intro a b
  rw [← Algebra.smul_def, norm_smul, norm_algebraMap, norm_one, mul_one]

@[simp] lemma ofWitt_xi :
    ofWitt p _ I (Ainf.xi p) = xi p (Cp p) I := by
  rw [Ainf.xi, map_sum, xi]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [map_pow, ofWitt_teichmuller]
  rfl

lemma ofWitt_map_xi :
    ofWitt p _ I (algebraMap _ _ (Ainf.xi p)) = xi p A I := by
  rw [← ofCp_ofWitt, ofWitt_xi, ofCp_xi]

end OAI.ArithmeticGeometry.Langlands.FF

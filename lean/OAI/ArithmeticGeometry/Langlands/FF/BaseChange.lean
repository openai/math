module

public import OAI.ArithmeticGeometry.Langlands.FF.ThetaLog
public import OAI.ArithmeticGeometry.Langlands.FF.Divisors

/-!
# Functoriality at the distinguished point

For a norm nonincreasing homomorphism of the untilts we get a map
`mapA` of the annulus rings taking θ to θ, and if it preserves the roots
of unity then it also respects t. Particularly we study the structural
inclusion `ofCp` over Cp.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF

open NumberTheory.Langlands

open Filter Topology

open B

lemma continuous_of_norm_le {A A' : Type*} [NormedCommRing A] [NormedCommRing A']
    {f : A →+* A'} (h : ∀ x, ‖f x‖ ≤ ‖x‖) : Continuous f := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
  exact h _

lemma unique_from_padic {p : ℕ} [Fact p.Prime] {A : Type*}
    [CommRing A] [TopologicalSpace A] [T2Space A]
    {f g : ℚ_[p] →+* A} (hf : Continuous f) (hg : Continuous g)
    (x : ℚ_[p]) : f x = g x := by
  refine (Padic.denseRange_ratCast p).induction_on x (isClosed_eq hf hg) fun q => ?_
  exact DFunLike.congr_fun (RingHom.ext_rat (f.comp (Rat.castHom _)) (g.comp (Rat.castHom _))) q

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]
variable {A' : Type} [NormedCommRing A'] [NormedAlgebra ℚ_[p] A']
  [IsUltrametricDist A'] [NormOneClass A'] [NormPowClass A'] [CompleteSpace A']
variable {I J : Region}

variable (p I) in
def mapA (f : A →+* A') (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    Bt p A I →ₐ[ℚ_[p]] Bt p A' I :=
  B.map p I (Tilt.map p f (continuous_of_norm_le hf)) (fun _ => by
    rw [← Tilt.norm_sharp, Tilt.sharp_map, ← Tilt.norm_sharp]
    exact hf _)

section

variable {f : A →+* A'} {hf : ∀ x, ‖f x‖ ≤ ‖x‖}

@[fun_prop]
lemma continuous_mapA : Continuous (mapA p I f hf) := continuous_map

lemma mapA_teich (x : Tilt p A) (hx : I.plus → ‖x‖ ≤ 1) :
    mapA p I f hf (teich p I x) = teich p I (Tilt.map p f (continuous_of_norm_le hf) x) :=
  map_teich x hx

lemma mapA_res (h : J ≤ I) (x : Bt p A I) :
    mapA p J f hf (res p _ h x) = res p _ h (mapA p I f hf x) :=
  map_res _

lemma mapA_phi {n : ℤ} (h : Region.Fits ((p : ℝ)^n) I J) (x : Bt p A I) :
    mapA p J f hf (phi p _ n h x) = phi p _ n h (mapA p I f hf x) :=
  map_phi _

lemma mapA_frob (x : Bt p A .allPlus) :
    mapA p _ f hf (frob p _ x) = frob p _ (mapA p _ f hf x) :=
  mapA_phi _ _

lemma theta_mapA [Theta] [Perfectoid p A] [Perfectoid p A'] (x : Bt p A .unit) :
    theta p A' (mapA p _ f hf x) = f (theta p A x) := by
  have e (c : ℚ_[p]) : f (algebraMap _ _ c) = algebraMap _ _ c :=
    unique_from_padic (f := f.comp (algebraMap _ _))
      ((continuous_of_norm_le hf).comp (continuous_algebraMap ..)) (continuous_algebraMap ..) c
  induction x using B.induction_on with
  | closed =>
    exact isClosed_eq (continuous_theta.comp continuous_mapA)
      ((continuous_of_norm_le hf).comp continuous_theta)
  | teich a ha => rw [mapA_teich a ha, theta_teich, theta_teich, Tilt.sharp_map]
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul _ _ hx =>
    rw [map_smul, map_smul, map_smul, hx, Algebra.smul_def, Algebra.smul_def, map_mul, e]

lemma gauss_mapA (iso : ∀ x, ‖f x‖ = ‖x‖) {s : ℝ} (hs : s ∈ I) (x : Bt p A I) :
    gauss s (mapA p I f hf x) = gauss s x :=
  gauss_map (fun _ => by rw [← Tilt.norm_sharp, Tilt.sharp_map, iso, Tilt.norm_sharp]) hs x

lemma mapA_injective (iso : ∀ x, ‖f x‖ = ‖x‖) : Function.Injective (mapA p I f hf) :=
  map_injective (fun _ => by rw [← Tilt.norm_sharp, Tilt.sharp_map, iso, Tilt.norm_sharp])

lemma mapA_id (x : Bt p A I) :
    mapA p I (RingHom.id _) (fun _ => le_rfl) x = x :=
  map_eq_id (fun _ => rfl) _

variable {A'' : Type} [NormedCommRing A''] [NormedAlgebra ℚ_[p] A'']
  [IsUltrametricDist A''] [NormOneClass A''] [NormPowClass A''] [CompleteSpace A'']

lemma mapA_mapA {g : A' →+* A''} {hg : ∀ x, ‖g x‖ ≤ ‖x‖}
    {k : A →+* A''} {hk : ∀ x, ‖k x‖ ≤ ‖x‖} (e : ∀ x, g (f x) = k x)
    (x : Bt p A I) :
    mapA p I g hg (mapA p I f hf x) = mapA p I k hk x :=
  transport_transport (fun _ => Tilt.ext (fun _ => e _)) _

variable [NormedAlgebra (Cp p) A] [NormedAlgebra (Cp p) A']

lemma mapA_t (he : Tilt.map p f (continuous_of_norm_le hf) (eps p A) = eps p A') :
    mapA p I f hf (t p A I) = t p A' I := by
  rw [← logTeich_eps, mapA, map_logTeich eps_near, he, logTeich_eps]

end

variable [NormedAlgebra (Cp p) A] [NormedAlgebra (Cp p) A']

variable (p A I) in
def ofCp : Bt p (Cp p) I →ₐ[ℚ_[p]] Bt p A I :=
  mapA p I (algebraMap _ _) (by simp)

lemma ofCp_eq_map :
    ofCp p A I = B.map p I (algebraMap _ _) (by simp) := rfl

lemma ofCp_teich (x : Tilt p (Cp p)) (hx : I.plus → ‖x‖ ≤ 1) :
    ofCp p A I (teich p I x) = teich p I (algebraMap _ _ x) :=
  mapA_teich _ hx

@[fun_prop] lemma continuous_ofCp : Continuous (ofCp p A I) :=
  continuous_mapA

lemma ofCp_injective : Function.Injective (ofCp p A I) :=
  mapA_injective (by simp)

lemma gauss_ofCp {s : ℝ} (hs : s ∈ I) (x : Bt p (Cp p) I) :
    gauss s (ofCp p A I x) = gauss s x :=
  gauss_mapA (by simp) hs _

lemma norm_ofCp [I.IsBounded] (x : Bt p (Cp p) I) :
    ‖ofCp p A I x‖ = ‖x‖ :=
  eq_of_forall_ge_iff fun _ => by
    rw [B.norm_le_iff, B.norm_le_iff]
    exact forall₂_congr fun _ hs => by rw [gauss_ofCp hs]

lemma ofCp_res (h : J ≤ I) (x : Bt p (Cp p) I) :
    ofCp p A J (res p _ h x) = res p _ h (ofCp p A I x) :=
  mapA_res _ _

lemma ofCp_phi {n : ℤ} (h : Region.Fits ((p : ℝ)^n) I J) (x : Bt p (Cp p) I) :
    ofCp p A J (phi p _ n h x) = phi p _ n h (ofCp p A I x) :=
  mapA_phi _ _

lemma theta_ofCp [Theta] [Perfectoid p A] (x : Bt p (Cp p) .unit) :
    theta p A (ofCp p A _ x) = algebraMap _ _ (theta p (Cp p) x) :=
  theta_mapA _

@[simp] lemma ofCp_t : ofCp p A I (t p (Cp p) I) = t p A I :=
  mapA_t (by rw [eps_cp]; rfl)

@[simp] lemma ofCp_mu : ofCp p A I (mu p (Cp p) I) = mu p A I := by
  rw [mu, map_sub, map_one, ofCp_teich _ (by simp), eps_cp]; rfl

@[simp] lemma ofCp_xi : ofCp p A I (xi p (Cp p) I) = xi p A I := by
  rw [xi, map_sum, xi]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_pow, ofCp_teich]
  · rfl
  · intro _
    exact (Tilt.epsRoot p).2

omit [Theory] in
lemma pFlat_cp : pFlat p (Cp p) = (Tilt.pFlat p).val := rfl

omit [Theory] in
@[simp] lemma sharp_pFlat : (pFlat p A).sharp = p := by simp [pFlat]

omit [Theory] in
@[simp] lemma norm_pFlat : ‖pFlat p A‖ = (p : ℝ)⁻¹ := by
  rw [pFlat, norm_algebraMap, norm_one, mul_one]
  exact Tilt.norm_pFlat _

@[simp] lemma ofCp_xiP : ofCp p A I (xiP p (Cp p) I) = xiP p A I := by
  rw [xiP, map_sub, map_natCast, pFlat_cp, ofCp_teich _ (fun _ => (Tilt.pFlat p).2)]
  rfl

@[simp] lemma ofCp_self (x : Bt p (Cp p) I) : ofCp p (Cp p) I x = x :=
  mapA_id x

lemma mapA_ofCp {f : A →+* A'} {hf : ∀ x, ‖f x‖ ≤ ‖x‖}
    (e : ∀ z : Cp p, f (algebraMap _ _ z) = algebraMap _ _ z)
    (x : Bt p (Cp p) I) :
    mapA p I f hf (ofCp p A I x) = ofCp p A' I x :=
  mapA_mapA e x

end OAI.ArithmeticGeometry.Langlands.FF

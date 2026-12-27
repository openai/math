module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient

/-!
# Endpoints and Galois transport

Here we work under basic geometric and analytic conditions to establish
the properties of endpoints, especially how to lift Galois transport
to lattice coordinates at a given finite level.

The endpoints of vectors mapping to the same source-lattice element
differ by torsion. Importantly, the difference vector lies in the
absolute Betti lattice; the endpoint difference is the torsion
point corresponding to that absolute vector.

For the geometric conditions, we use a Prop class `HasEndpoints` in
this file; the instance for semiabelian varieties will be provided
separately.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix

/-- Basic assumptions on the endpoints; automatic in the semiabelian case. -/
class HasEndpoints (Y : GS ℚ) : Prop where
  exp_surjective : Function.Surjective (Y.expOver ℂ)
  injective : Function.Injective (Y.mapPts qbarComplex)
  image {a : Shape} (M : OneMotive Y a) (n : ℕ) (v : M.shape → ℤ) :
    Y.mapPts qbarComplex (M.endpoint n v) =
      Y.expOver ℂ ((n : ℂ)⁻¹ • M.perZ v)

variable {Y : GS ℚ} {a : Shape} (M : OneMotive Y a) [HasEndpoints Y]

lemma map_endpoint (n : ℕ) (v : M.shape → ℤ) :
    Y.mapPts qbarComplex (M.endpoint n v) =
      Y.expOver ℂ ((n : ℂ)⁻¹ • M.perZ v) :=
  HasEndpoints.image ..

@[simp] lemma endpoint_zero (n : ℕ) : M.endpoint n 0 = 0 := by
  apply HasEndpoints.injective
  rw [map_endpoint, map_zero, smul_zero, map_zero, map_zero]

@[simp] lemma endpoint_add (n : ℕ) (v w : M.shape → ℤ) :
    M.endpoint n (v + w) = M.endpoint n v + M.endpoint n w := by
  apply HasEndpoints.injective
  rw [map_add, map_endpoint, map_endpoint, map_endpoint, map_add, smul_add, map_add]

/-- Endpoints as an additive map. -/
def endpointHom (n : ℕ) : (M.shape → ℤ) →+ Y.pts (AlgebraicClosure ℚ) :=
  ⟨⟨M.endpoint n, M.endpoint_zero n⟩, M.endpoint_add n⟩

@[simp] lemma endpointHom_apply (n : ℕ) (v : M.shape → ℤ) :
    M.endpointHom n v = M.endpoint n v := rfl

@[simp] lemma endpoint_neg (n : ℕ) (v : M.shape → ℤ) :
    M.endpoint n (-v) = -M.endpoint n v :=
  map_neg (M.endpointHom n) v

@[simp] lemma endpoint_sub (n : ℕ) (v w : M.shape → ℤ) :
    M.endpoint n (v - w) = M.endpoint n v - M.endpoint n w :=
  map_sub (M.endpointHom n) v w

lemma endpoint_nsmul (n k : ℕ) (v : M.shape → ℤ) :
    M.endpoint n (k • v) = k • M.endpoint n v :=
  map_nsmul (M.endpointHom n) k v

lemma endpoint_zsmul (n : ℕ) (k : ℤ) (v : M.shape → ℤ) :
    M.endpoint n (k • v) = k • M.endpoint n v :=
  map_zsmul (M.endpointHom n) k v

lemma endpoint_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → M.shape → ℤ) :
    M.endpoint n (∑ i ∈ s, f i) = ∑ i ∈ s, M.endpoint n (f i) :=
  map_sum (M.endpointHom n) _ _

@[simp] lemma endpoint_one (v : M.shape → ℤ) :
    M.endpoint 1 v = Y.extend ℚ _ (M.points (M.proj v)) := by
  apply HasEndpoints.injective
  rw [map_endpoint, GS.mapPts_extend, Nat.cast_one, inv_one, one_smul, exp_perZ]

lemma endpoint_incl (n : ℕ) (v : Y.cofShape → ℤ) :
    M.endpoint n (M.incl v) = Y.emptyMotive.endpoint n v := by
  apply HasEndpoints.injective
  rw [map_endpoint, map_endpoint, perZ_incl]

lemma smul_endpoint_mul (n : ℕ) {k : ℕ} (hk : k ≠ 0) (v : M.shape → ℤ) :
    k • M.endpoint (n * k) v = M.endpoint n v := by
  apply HasEndpoints.injective
  rw [map_nsmul, map_endpoint, map_endpoint, ← map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_mul, _root_.mul_inv_rev, ← _root_.mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk), one_mul]

lemma smul_endpoint {n : ℕ} (hn : n ≠ 0) (v : M.shape → ℤ) :
    n • M.endpoint n v = Y.extend ℚ _ (M.points (M.proj v)) := by
  simpa only [one_mul, endpoint_one] using M.smul_endpoint_mul 1 hn v

variable {M} {σ τ : GalAbs ℚ} {n : ℕ} {v w v' w' : M.shape → ℤ}

namespace Transform

omit [HasEndpoints Y] in
lemma proj (h : M.Transform σ n v w) : M.proj w = M.proj v := h.1

omit [HasEndpoints Y] in
lemma endpoint (h : M.Transform σ n v w) :
    M.endpoint n w = σ • M.endpoint n v := h.2

omit [HasEndpoints Y] in
lemma one : M.Transform 1 n v v :=
  ⟨rfl, (one_smul _ _).symm⟩

omit [HasEndpoints Y] in
lemma comp (h : M.Transform σ n w v') (h' : M.Transform τ n v w) :
    M.Transform (σ * τ) n v v' :=
  ⟨h.1.trans h'.1, by rw [h.2, h'.2, mul_smul]⟩

lemma zero : M.Transform σ n 0 0 :=
  ⟨rfl, by simp⟩

lemma add (h : M.Transform σ n v w) (h' : M.Transform σ n v' w') :
    M.Transform σ n (v + v') (w + w') :=
  ⟨by rw [map_add, map_add, h.1, h'.1],
    by rw [endpoint_add, endpoint_add, h.2, h'.2, smul_add]⟩

lemma zsmul (h : M.Transform σ n v w) (k : ℤ) :
    M.Transform σ n (k • v) (k • w) :=
  ⟨by rw [map_smul, map_smul, h.1],
    by rw [endpoint_zsmul, endpoint_zsmul, h.2, smul_comm]⟩

lemma sum {ι : Type*} (s : Finset ι) (f g : ι → M.shape → ℤ)
    (h : ∀ i ∈ s, M.Transform σ n (f i) (g i)) :
    M.Transform σ n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  constructor
  · rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).1
  · rw [endpoint_sum, endpoint_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).2

lemma incl {v w : Y.cofShape → ℤ} (h : Y.emptyMotive.Transform σ n v w) :
    M.Transform σ n (M.incl v) (M.incl w) :=
  ⟨rfl, by rw [endpoint_incl, endpoint_incl, h.2]⟩

lemma weaken {m : ℕ} (h : M.Transform σ n v w) (hm : m ∣ n) (hn : n ≠ 0) :
    M.Transform σ m v w := by
  obtain ⟨k, rfl⟩ := hm
  have hk : k ≠ 0 := right_ne_zero_of_mul hn
  exact ⟨h.1, by rw [← M.smul_endpoint_mul m hk w, ← M.smul_endpoint_mul m hk v,
    h.2, smul_comm]⟩

end Transform

variable {X X' : Matrix M.shape M.shape ℤ}

namespace TransformMat

omit [HasEndpoints Y] in
lemma col (h : M.TransformMat σ n X) (j : M.shape) :
    M.Transform σ n (Pi.single j 1) (X.col j) := by
  rw [← mulVec_single_one]
  exact h _

lemma of_col (h : ∀ j, M.Transform σ n (Pi.single j 1) (X.col j)) :
    M.TransformMat σ n X := by
  intro v
  rw [mulVec_sum_col]
  nth_rw 1 [← Finset.univ_sum_single v]
  apply Transform.sum
  intro j _
  have hj : Pi.single j (v j) = v j • (Pi.single j 1 : M.shape → ℤ) := by
    funext i
    rw [Pi.smul_apply, Pi.single_apply, Pi.single_apply]
    split
    · exact (mul_one _).symm
    · exact (smul_zero _).symm
  rw [hj]
  exact (h j).zsmul _

omit [HasEndpoints Y] in
lemma one : M.TransformMat 1 n 1 := by
  intro v
  rw [one_mulVec]
  exact .one

omit [HasEndpoints Y] in
lemma mul (h : M.TransformMat σ n X) (h' : M.TransformMat τ n X') :
    M.TransformMat (σ * τ) n (X * X') := by
  intro v
  rw [← mulVec_mulVec]
  exact (h _).comp (h' v)

lemma weaken {m : ℕ} (h : M.TransformMat σ n X) (hm : m ∣ n) (hn : n ≠ 0) :
    M.TransformMat σ m X :=
  fun v => (h v).weaken hm hn

omit [HasEndpoints Y] in
lemma projMat_mul (h : M.TransformMat σ n X) :
    M.projMat ℤ * X = M.projMat ℤ := by
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, mulVec_projMat, mulVec_projMat]
  exact (h _).proj

end TransformMat

/-! ## Coordinates modulo n -/

variable [Module.Free ℤ Y.betti] [Module.Finite ℤ Y.betti]

/-- A pair (u,x) with nx = the marked-point combination indexed
by u can be represented by the projection and endpoint of a Betti vector. -/
lemma exists_endpoint (M : OneMotive Y a) (hn : n ≠ 0)
    (u : a → ℤ) (x : Y.pts (AlgebraicClosure ℚ))
    (h : n • x = Y.extend ℚ _ (M.points u)) :
    ∃ w, M.proj w = u ∧ M.endpoint n w = x := by
  obtain ⟨y, hy⟩ := HasEndpoints.exp_surjective (Y.mapPts qbarComplex x)
  have h' : Y.expOver ℂ (n • y) = Y.extend ℚ ℂ (M.points u) := by
    rw [map_nsmul, hy, ← map_nsmul, h, GS.mapPts_extend]
  refine ⟨M.vec u (n • y), M.proj_vec h', HasEndpoints.injective ?_⟩
  rw [map_endpoint, M.perZ_vec h', ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn), hy]

lemma exists_transform (M : OneMotive Y a) (σ : GalAbs ℚ) (hn : n ≠ 0)
    (v : M.shape → ℤ) : ∃ w, M.Transform σ n v w :=
  M.exists_endpoint hn _ _ (by rw [smul_comm, M.smul_endpoint hn, GS.smul_extend])

lemma exists_transformMat (M : OneMotive Y a) (σ : GalAbs ℚ) (hn : n ≠ 0) :
    ∃ X, M.TransformMat σ n X := by
  choose w hw using (fun i : M.shape => M.exists_transform σ hn (Pi.single i 1))
  exact ⟨.of fun i j => w j i, TransformMat.of_col hw⟩

lemma endpoint_eq_zero_iff (hn : n ≠ 0) (h : M.proj v = 0) :
    M.endpoint n v = 0 ↔ ∃ u, v = n • M.incl u := by
  constructor
  · intro he
    let b : Y.betti :=
      ⟨(n : ℂ)⁻¹ • M.perZ v, (Y.mem_betti _).mpr (by rw [← map_endpoint, he, map_zero])⟩
    refine ⟨Y.ofBetti b, M.ext_perZ ?_ ?_⟩
    · rw [h, map_nsmul, proj_incl, smul_zero]
    · rw [map_nsmul, perZ_incl, GS.perZ_ofBetti, ← Nat.cast_smul_eq_nsmul ℂ]
      exact (smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn) _).symm
  · rintro ⟨u, rfl⟩
    rw [endpoint_nsmul, M.smul_endpoint hn, proj_incl, map_zero, map_zero]

lemma endpoint_eq_iff (hn : n ≠ 0) (h : M.proj v = M.proj w) :
    M.endpoint n v = M.endpoint n w ↔ ∃ u, v - w = n • M.incl u := by
  rw [← sub_eq_zero, ← endpoint_sub]
  exact endpoint_eq_zero_iff hn (by rw [map_sub, h, sub_self])

lemma endpoint_eq_iff_mod (hn : n ≠ 0) (h : M.proj v = M.proj w) :
    M.endpoint n v = M.endpoint n w ↔
      ∀ i, (v i : ZMod n) = (w i : ZMod n) := by
  rw [eq_comm, endpoint_eq_iff hn h.symm]
  simp only [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨u, hu⟩ i
    refine ⟨M.incl u i, ?_⟩
    simpa only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul] using congrFun hu i
  · intro h'
    choose x hx using h'
    refine ⟨M.rest x, M.blocks_ext ?_ ?_⟩
    · rw [map_nsmul, rest_incl]
      funext i
      rw [rest_apply, Pi.sub_apply, Pi.smul_apply, rest_apply, nsmul_eq_mul]
      exact hx _
    · rw [map_sub, h, sub_self, map_nsmul, proj_incl, smul_zero]

lemma Transform.mod_eq (h : M.Transform σ n v w) (h' : M.Transform σ n v w')
    (hn : n ≠ 0) (i : M.shape) : (w i : ZMod n) = (w' i : ZMod n) :=
  (endpoint_eq_iff_mod hn (h.1.trans h'.1.symm)).mp (h.2.trans h'.2.symm) i

lemma TransformMat.mod_eq (h : M.TransformMat σ n X) (h' : M.TransformMat σ n X')
    (hn : n ≠ 0) : X.castInt (ZMod n) = X'.castInt (ZMod n) :=
  Matrix.ext fun i j => (h.col j).mod_eq (h'.col j) hn i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive

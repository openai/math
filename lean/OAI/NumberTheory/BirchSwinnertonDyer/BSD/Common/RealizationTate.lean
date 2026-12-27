module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tate.Lattice

/-!
# Comparison with the Tate module; Kummer columns

For a semiabelian variety over ℚ, the absolute coefficient lattice
completed at p is identified with the Tate module, via the exponential
in our complex embedding. This identification matches the actions
by construction. In the marked case, for any integral Betti vector,
its difference cocycle (action minus identity on that vector) lands
in the absolute submodule; the identification relates it to the
Kummer cocycle of the corresponding rational point. We give the
exact cocycle formula using the tower of division points obtained from
the period of the vector.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix CategoryTheory

namespace BSD.Common

variable {Y Z : GS ℚ} [Y.IsSemiAV] [Z.IsSemiAV]
variable {a : Shape} (M : OneMotive Y a)

namespace OneMotive

lemma step_endpoint (p : Nat.Primes) (k : ℕ) (v : M.shape → ℤ) :
    (p : ℕ) • M.endpoint ((p : ℕ)^(k+1)) v = M.endpoint ((p : ℕ)^k) v := by
  rw [pow_succ, M.smul_endpoint_mul _ p.prop.ne_zero]

end OneMotive

namespace GS

open OneMotive

variable (Y) (p : Nat.Primes)

/-- From absolute integral coordinates to the Tate module. -/
def tpCof : (Y.cofShape → ℤ) →ₗ[ℤ] Y.Tp p where
  toFun v :=
    { seq k := Y.emptyMotive.endpoint ((p : ℕ)^k) v
      zero' := by rw [pow_zero, endpoint_one, Subsingleton.elim (Y.emptyMotive.proj v) 0,
        map_zero, map_zero]
      step' k := step_endpoint .. }
  map_add' v w := Tate.ext fun _ => endpoint_add ..
  map_smul' _ _ := Tate.ext fun _ => endpoint_zsmul ..

lemma tpCof_apply (v : Y.cofShape → ℤ) (k : ℕ) :
    Y.tpCof p v k = Y.emptyMotive.endpoint ((p : ℕ)^k) v := rfl

lemma tpCof_baseChange : IsBaseChange ℤ_[p] (Y.tpCof p) := by
  have hn := pow_ne_zero 1 p.prop.ne_zero
  apply Tate.isBaseChange
  · intro x
    obtain ⟨v, -, hv⟩ := Y.emptyMotive.exists_endpoint hn 0 (x 1)
      (by rw [map_zero, map_zero]; exact x.pow_smul _)
    exact ⟨v, hv⟩
  · intro v hv
    rw [tpCof_apply, endpoint_eq_zero_iff hn (Subsingleton.elim _ 0)] at hv
    obtain ⟨w, hw⟩ := hv
    rw [pow_one] at hw
    exact ⟨_, hw⟩

end GS

namespace OneMotive

variable {ι : Type*} (R : Type*) [CommRing R]

/-- Cast coordinates to R. -/
def castVec : (ι → ℤ) →ₗ[ℤ] (ι → R) :=
  LinearMap.pi fun i => (Algebra.linearMap ℤ R).comp (LinearMap.proj i)

lemma castVec_apply (v : ι → ℤ) (i : ι) : castVec R v i = v i := rfl

lemma castBaseChange [Finite ι] : IsBaseChange R (castVec (ι := ι) R) :=
  IsBaseChange.pi _ (fun _ => IsBaseChange.linearMap ..)

end OneMotive

namespace GS

open OneMotive

variable (Y) (p : Nat.Primes)

/-- Tate-module comparison, from coefficient coordinates. -/
def tateCofEquiv : (Y.cofShape → ℤ_[p]) ≃ₗ[ℤ_[p]] Y.Tp p :=
  (castBaseChange ℤ_[p]).equiv.symm.trans (Y.tpCof_baseChange p).equiv

lemma tateCofEquiv_int (v : Y.cofShape → ℤ) :
    Y.tateCofEquiv p (fun i => v i) = Y.tpCof p v := by
  change Y.tateCofEquiv p (castVec ℤ_[p] v) = _
  rw [tateCofEquiv, LinearEquiv.trans_apply, IsBaseChange.equiv_symm_apply,
    IsBaseChange.equiv_tmul, one_smul]

lemma tateCofEquiv_eval {x : Y.cofShape → ℤ_[p]} {k : ℕ} {v : Y.cofShape → ℤ}
    (h : ∀ i, PadicInt.toZModPow k (x i) = v i) :
    Y.tateCofEquiv p x k = Y.emptyMotive.endpoint ((p : ℕ)^k) v := by
  have h' i : ∃ c : ℤ_[p], x i - v i = (p : ℕ)^k • c := by
    simp only [nsmul_eq_mul, Nat.cast_pow]
    rw [← dvd_def, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    rw [map_sub, h, map_intCast, sub_self]
  choose y hy using h'
  have H : x - (fun i => (v i : ℤ_[p])) = (p : ℕ)^k • y := funext hy
  rw [← tpCof_apply, ← tateCofEquiv_int, ← sub_eq_zero, ← Tate.sub_apply, ← map_sub, H,
      map_nsmul, Tate.nsmul_apply, Tate.pow_smul]

variable {Y p}

lemma tateCofEquiv_square (F : Y.Tp p →ₗ[ℤ_[p]] Z.Tp p)
    (X : Matrix Z.cofShape Y.cofShape ℤ_[p])
    (h : ∀ v : Y.cofShape → ℤ,
      Z.tateCofEquiv p (X *ᵥ (fun i => v i)) = F (Y.tpCof p v))
    (x : Y.cofShape → ℤ_[p]) :
    Z.tateCofEquiv p (X *ᵥ x) = F (Y.tateCofEquiv p x) := by
  refine LinearMap.congr_fun ((castBaseChange ℤ_[p]).algHom_ext
    ((Z.tateCofEquiv p).toLinearMap.comp (Matrix.toLin' X))
    (F.comp (Y.tateCofEquiv p).toLinearMap) ?_) x
  intro v
  exact (h v).trans (congrArg F (Y.tateCofEquiv_int p v).symm)

variable (Y p)

lemma tateCofEquiv_act (σ : GalAbs ℚ) (x : Y.cofShape → ℤ_[p]) :
    Y.tateCofEquiv p (Y.cof.act p σ *ᵥ x) = Y.ρT p σ (Y.tateCofEquiv p x) := by
  refine tateCofEquiv_square _ _ ?_ x
  intro v
  refine Tate.ext fun k => ?_
  obtain ⟨w, hw⟩ := Y.emptyMotive.exists_transform σ (pow_ne_zero k p.prop.ne_zero) v
  rw [ρT_apply_apply, tpCof_apply, ← hw.endpoint]
  exact Y.tateCofEquiv_eval p (hw.act_red p)

namespace NatHom

variable {Y}

/-- Compatibility for a geometric morphism (over ℚbar). -/
lemma tateCofEquiv_geoMat (u : Y.HomOver Z (AlgebraicClosure ℚ)) (x : Y.cofShape → ℤ_[p]) :
    Z.tateCofEquiv p (u.geoMat.castInt ℤ_[p] *ᵥ x) =
      Tate.map u.onBase (Y.tateCofEquiv p x) := by
  refine tateCofEquiv_square _ _ ?_ x
  intro v
  rw [funext (castInt_mulVec_apply (R := ℤ_[p]) u.geoMat v), tateCofEquiv_int]
  exact Tate.ext fun _ => u.geoMat_endpoint _ _

lemma tateCofEquiv_cof (u : Y ⟶ Z) (x : Y.cofShape → ℤ_[p]) :
    Z.tateCofEquiv p (u.cof.matrix.castInt ℤ_[p] *ᵥ x) =
      u.onTp p (Y.tateCofEquiv p x) := by
  rw [← u.baseChange_geoMat, tateCofEquiv_geoMat]
  rfl

end NatHom

end GS

namespace OneMotive

/-! ## Difference cocycles -/

variable (p : Nat.Primes)

lemma act_inclMat (σ : GalAbs ℚ) :
    M.cof.act p σ * M.inclMat ℤ_[p] = M.inclMat ℤ_[p] * Y.cof.act p σ := by
  rw [← castInt_inclMat, ← M.ι_matrix, M.ι.act p σ]

lemma act_incl (σ : GalAbs ℚ) (v : Y.cofShape → ℤ_[p]) :
    M.cof.act p σ *ᵥ M.incl v = M.incl (Y.cof.act p σ *ᵥ v) := by
  rw [← mulVec_inclMat, mulVec_mulVec, act_inclMat, ← mulVec_mulVec, mulVec_inclMat]

/-- Difference cocycle in absolute coefficient coordinates. -/
def diff (x : M.shape → ℤ_[p]) (σ : GalAbs ℚ) : Y.cofShape → ℤ_[p] :=
  M.rest (M.cof.act p σ *ᵥ x - x)

lemma incl_diff (x : M.shape → ℤ_[p]) (σ : GalAbs ℚ) :
    M.incl (M.diff p x σ) = M.cof.act p σ *ᵥ x - x := by
  apply M.blocks_ext
  · rw [rest_incl]; rfl
  · rw [proj_incl, map_sub, proj_act, sub_self]

lemma diff_mul (x : M.shape → ℤ_[p]) (σ τ : GalAbs ℚ) :
    M.diff p x (σ * τ) = M.diff p x σ + Y.cof.act p σ *ᵥ M.diff p x τ := by
  apply M.incl_injective
  rw [incl_diff, map_add, ← act_incl, incl_diff, incl_diff, mulVec_sub,
    mulVec_mulVec, map_mul, add_comm, sub_add_sub_cancel]

lemma diff_incl (v : Y.cofShape → ℤ_[p]) (σ : GalAbs ℚ) :
    M.diff p (M.incl v) σ = Y.cof.act p σ *ᵥ v - v := by
  rw [diff, act_incl]
  exact (congrArg M.rest (map_sub M.incl (Y.cof.act p σ *ᵥ v) v).symm).trans
    (M.rest_incl _)

omit [Y.IsSemiAV] in section

lemma diff_single (i : a) (σ : GalAbs ℚ) :
    M.diff p (Pi.single (M.right i) 1) σ = fun j => M.cof.act p σ (M.left j) (M.right i) := by
  rw [diff, map_sub, rest_single_right, sub_zero, mulVec_single_one]
  rfl

lemma diff_continuous (x : M.shape → ℤ_[p]) : Continuous (M.diff p x) :=
  continuous_pi fun i => (continuous_apply (M.left i)).comp
    (((M.cof.continuous_act p).matrix_mulVec continuous_const).sub continuous_const)

lemma diff_add (x y : M.shape → ℤ_[p]) (σ : GalAbs ℚ) :
    M.diff p (x + y) σ = M.diff p x σ + M.diff p y σ := by
  unfold diff
  rw [mulVec_add, add_sub_add_comm, map_add]

lemma diff_smul (c : ℤ_[p]) (x : M.shape → ℤ_[p]) (σ : GalAbs ℚ) :
    M.diff p (c • x) σ = c • M.diff p x σ := by
  unfold diff
  rw [mulVec_smul, ← smul_sub, map_smul]

end

/-- At an integral vector, comparison identifies the difference
cocycle with a Kummer cocycle, on the nose (not only the class). -/
lemma diff_eval (v : M.shape → ℤ) (σ : GalAbs ℚ) (k : ℕ) :
    Y.tateCofEquiv p (M.diff p (fun i => v i) σ) k =
      σ • M.endpoint ((p : ℕ)^k) v - M.endpoint ((p : ℕ)^k) v := by
  obtain ⟨w, hw⟩ := M.exists_transform σ (pow_ne_zero k p.prop.ne_zero) v
  have h : M.incl (M.rest (w - v)) = w - v := by
    apply M.blocks_ext
    · rw [rest_incl]
    · rw [proj_incl, map_sub, hw.proj, sub_self]
  rw [← hw.endpoint, ← endpoint_sub]
  nth_rw 1 [← h]
  rw [endpoint_incl]
  apply Y.tateCofEquiv_eval
  intro i
  rw [diff, rest_apply, rest_apply, Pi.sub_apply, Pi.sub_apply, map_sub,
      map_intCast, Int.cast_sub]
  exact congrArg (· - _) (hw.act_red p (M.left i))

lemma diff_single_eval (i : a) (σ : GalAbs ℚ) (k : ℕ) :
    Y.tateCofEquiv p (M.diff p (Pi.single (M.right i) 1) σ) k =
      σ • M.endpoint ((p : ℕ)^k) (Pi.single (M.right i) 1) -
        M.endpoint ((p : ℕ)^k) (Pi.single (M.right i) 1) := by
  rw [← diff_eval]
  have h : (fun j => ((Pi.single (M.right i) 1 : M.shape → ℤ) j : ℤ_[p])) =
      Pi.single (M.right i) 1 := by
    funext j
    simp [Pi.single_apply]
  rw [h]

/-- Naturality in a morphism over ℚ. -/
lemma diff_map {b : Shape} (N : OneMotive Z b)
    {u : Y ⟶ Z} {d : Matrix b a ℤ} (h : M.IsMap N u d)
    (x : M.shape → ℤ_[p]) (σ : GalAbs ℚ) :
    N.diff p ((M.map N u d h).matrix.castInt ℤ_[p] *ᵥ x) σ =
      u.cof.matrix.castInt ℤ_[p] *ᵥ M.diff p x σ := by
  have hM := congrArg (fun f => (BSD.P4.Coeff.Hom.matrix f).castInt ℤ_[p]) (M.ι_map N h)
  simp only [P4.Coeff.comp_matrix, ι_matrix, castInt_mul] at hM
  rw [castInt_inclMat, castInt_inclMat] at hM
  apply N.incl_injective
  rw [incl_diff, ← mulVec_inclMat, mulVec_mulVec, mulVec_mulVec,
      ← hM, ← mulVec_mulVec (M.diff p x σ), mulVec_inclMat, incl_diff,
      mulVec_sub, mulVec_mulVec, P4.Coeff.Hom.act]

/-- A vector with vanishing period is Galois fixed. -/
lemma diff_zero_of_perZ_zero {v : M.shape → ℤ} (h : M.perZ v = 0)
    (σ : GalAbs ℚ) :
    M.diff p (fun i => v i) σ = 0 := by
  apply (Y.tateCofEquiv p).injective
  rw [map_zero]
  refine Tate.ext fun k => ?_
  have he (n) : M.endpoint n v = 0 := by
    apply HasEndpoints.injective
    rw [map_endpoint, h, smul_zero, map_zero, map_zero]
  rw [diff_eval, he, smul_zero, sub_self, Tate.zero_apply]

/-- The cocycle depends only on the period of the vector. -/
lemma diff_eq_of_perZ_eq {v w : M.shape → ℤ} (h : M.perZ v = M.perZ w)
    (σ : GalAbs ℚ) :
    M.diff p (fun i => v i) σ = M.diff p (fun i => w i) σ := by
  apply (Y.tateCofEquiv p).injective
  refine Tate.ext fun k => ?_
  have he (n) : M.endpoint n v = M.endpoint n w := by
    apply HasEndpoints.injective
    rw [map_endpoint, map_endpoint, h]
  rw [diff_eval, diff_eval, he]

/-- In particular, the cocycle in a split mark is the
coboundary of the corresponding absolute period. -/
lemma diff_single_of_log {i : a} {w : Y.cofShape → ℤ}
    (h : M.log i = Y.perZ w) (σ : GalAbs ℚ) :
    M.diff p (Pi.single (M.right i) 1) σ =
      Y.cof.act p σ *ᵥ (fun j => w j) - (fun j => (w j : ℤ_[p])) := by
  let v : M.shape → ℤ := Pi.single (M.right i) 1
  have h₁ : M.perZ v = M.perZ (M.incl w) := by
    simpa [v, right] using h
  have h₂ : (fun j => (v j : ℤ_[p])) = Pi.single (M.right i) 1 := by
    funext j
    simp [v, Pi.single_apply]
  have h₃ : (fun j => ((M.incl w j : ℤ) : ℤ_[p])) = M.incl (fun j => (w j : ℤ_[p])) :=
    M.map_incl (Int.castRingHom ℤ_[p]) w
  rw [← h₂, M.diff_eq_of_perZ_eq p h₁ σ, h₃]
  exact M.diff_incl ..

lemma conj_fix_iff (v : M.shape → ℤ) :
    M.cof.conj *ᵥ v = v ↔ (Complex.conjAe.restrictScalars ℚ) • M.perZ v = M.perZ v := by
  rw [← M.perZ_conj]
  exact ⟨congrArg _, M.ext_perZ (M.proj_conj v)⟩

lemma conj_single {i : a}
    (h : (Complex.conjAe.restrictScalars ℚ) • M.log i = M.log i) :
    M.cof.conj *ᵥ Pi.single (M.right i) 1 = Pi.single (M.right i) 1 := by
  rw [conj_fix_iff, perZ_single, one_smul]
  exact h

end OneMotive

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer

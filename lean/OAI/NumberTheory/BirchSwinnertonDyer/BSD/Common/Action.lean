module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Inputs.Inputs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Coefficient.Construction

/-!
# Galois on the completed Betti lattices

Combines the endpoint construction with archimedean inputs. In
particular the Galois action on the coefficient of a 1-motive
matches complex conjugation on periods, and reduces to Galois
transport on endpoints at prime-power level.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix

namespace BSD.Common

variable (Y : GS ℚ) [Y.IsSemiAV]

/- These instances let us use Betti bases without requiring
further imports of Arch modules describing the lattice. -/
instance (priority := 1100) : Module.Finite ℤ Y.betti :=
  (OneMotive.Inputs.finite_free Y).1

instance (priority := 1100) : Module.Free ℤ Y.betti :=
  (OneMotive.Inputs.finite_free Y).2

instance : OneMotive.HasEndpoints Y :=
  OneMotive.Inputs.endpoints Y

lemma GS.per_surjective : Function.Surjective Y.per :=
  LinearMap.range_eq_top.mp ((GS.range_per Y).trans (OneMotive.Inputs.span Y))

namespace OneMotive

variable {Y} {a : Shape} (M : OneMotive Y a)

/-- Choose logarithms over the given marking. -/
def ofPoints (f : a → Y.pts ℚ) : OneMotive Y a where
  point := f
  log i := (HasEndpoints.exp_surjective (Y.extend ℚ ℂ (f i))).choose
  exp_log i := (HasEndpoints.exp_surjective (Y.extend ℚ ℂ (f i))).choose_spec

@[simp] lemma ofPoints_point (f : a → Y.pts ℚ) : (ofPoints f).point = f := rfl

lemma per_surjective : Function.Surjective M.per :=
  M.per_surjective_of Y.per_surjective

private lemma has_conj :
    ∃ C : Matrix M.shape M.shape ℤ, ∀ v,
      M.proj (C *ᵥ v) = M.proj v ∧
      M.perZ (C *ᵥ v) = (Complex.conjAe.restrictScalars ℚ) • M.perZ v := by
  let j := Complex.conjAe.restrictScalars ℚ
  let f := ((Y.lieMapOver j.toAlgHom).restrictScalars ℤ).comp M.perZ
  have h (v) : Y.expOver ℂ (j • M.perZ v) = Y.extend ℚ ℂ (M.points (M.proj v)) := by
    rw [Inputs.exp_conj, exp_perZ, GS.smul_extend]
  exact ⟨M.vecMat M.proj f, M.vecMat_spec M.proj f h⟩

omit [Y.IsSemiAV] in
private lemma conj_mapPts (x : Y.pts (AlgebraicClosure ℚ)) :
    Y.mapPts qbarComplex (qbarConj • x) =
      (Complex.conjAe.restrictScalars ℚ) • Y.mapPts qbarComplex x := by
  rw [GS.smul_pts, GS.smul_pts, GS.mapPts_mapPts, GS.mapPts_mapPts]
  have hj : qbarComplex.comp qbarConj.toAlgHom =
      (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp qbarComplex :=
    AlgHom.ext qbarComplex_qbarConj
  rw [hj]

private lemma conj_transform (C : Matrix M.shape M.shape ℤ)
    (h : ∀ v,
      M.proj (C *ᵥ v) = M.proj v ∧
      M.perZ (C *ᵥ v) = (Complex.conjAe.restrictScalars ℚ) • M.perZ v)
    (n : ℕ) : M.TransformMat qbarConj n C := by
  intro v
  refine ⟨(h v).1, HasEndpoints.injective ?_⟩
  rw [conj_mapPts, map_endpoint, map_endpoint, ← Inputs.exp_conj, GS.smul_smul_lie,
    _root_.map_inv₀, map_natCast, (h v).2]

private lemma conj_ok :
    ∀ v, M.proj (M.cof.conj *ᵥ v) = M.proj v ∧
      M.perZ (M.cof.conj *ᵥ v) = (Complex.conjAe.restrictScalars ℚ) • M.perZ v := by
  obtain ⟨C, h⟩ := M.has_conj
  rw [Coefficient.chosen_conj M (Inputs.gal_pts Y) C (fun n _ => M.conj_transform C h n)]
  exact h

lemma proj_conj (v : M.shape → ℤ) : M.proj (M.cof.conj *ᵥ v) = M.proj v :=
  (M.conj_ok v).1

lemma perZ_conj (v : M.shape → ℤ) :
    M.perZ (M.cof.conj *ᵥ v) = (Complex.conjAe.restrictScalars ℚ) • M.perZ v :=
  (M.conj_ok v).2

lemma transformMat_conj (n : ℕ) : M.TransformMat qbarConj n M.cof.conj :=
  M.conj_transform M.cof.conj M.conj_ok n

omit [Y.IsSemiAV] in
lemma per_castInt_mulVec {ι : Type*} [Fintype ι] (X : Matrix M.shape ι ℤ) (v : ι → ℂ) :
    M.per (X.castInt ℂ *ᵥ v) = ∑ i, v i • M.perZ (X.col i) := by
  rw [mulVec_sum_col, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, perZ_eq]; rfl

lemma perZ_conj_col (i : M.shape) : M.perZ (M.cof.conj.col i) =
    (Complex.conjAe.restrictScalars ℚ) • M.perCol i := by
  rw [← mulVec_single_one, perZ_conj, perZ_single, one_smul]

lemma per_conj (v : M.shape → ℂ) :
    M.per (M.cof.conj.castInt ℂ *ᵥ (fun i => star (v i))) =
      (Complex.conjAe.restrictScalars ℚ) • M.per v := by
  rw [per_castInt_mulVec, per_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [perZ_conj_col, GS.smul_smul_lie]; rfl

variable {M} {p : Nat.Primes} {σ : GalAbs ℚ} {k : ℕ}

/-- Reduction of the action at any prime-power level is given by
any matrix effecting Galois transport at that level; such matrices
exist by `exists_transformMat`. -/
theorem act_red {X : Matrix M.shape M.shape ℤ} (h : M.TransformMat σ ((p : ℕ) ^ k) X) :
    (M.cof.act p σ).map (PadicInt.toZModPow k) = X.castInt _ :=
  Coefficient.chosen_spec M (Inputs.gal_pts Y) M.cof.conj
    (fun n _ => M.transformMat_conj n) p σ k X h

lemma castInt_mulVec_apply {ι κ R : Type*} [Fintype κ] [Ring R]
    (X : Matrix ι κ ℤ) (v : κ → ℤ) (i : ι) :
    (X.castInt R *ᵥ (fun j => (v j : R))) i = ((X *ᵥ v) i : R) :=
  ((Int.castRingHom R).map_mulVec X v i).symm

lemma transform_iff (p : Nat.Primes) {v w : M.shape → ℤ} :
    M.Transform σ ((p : ℕ) ^ k) v w ↔ M.proj w = M.proj v ∧
      ∀ i, PadicInt.toZModPow k ((M.cof.act p σ *ᵥ (fun j => (v j : ℤ_[p]))) i) = w i := by
  have hn : (p : ℕ)^k ≠ 0 := pow_ne_zero _ p.prop.ne_zero
  obtain ⟨X, hX⟩ := M.exists_transformMat σ hn
  unfold Transform
  rw [← (hX v).endpoint]
  apply and_congr_right
  intro h
  rw [eq_comm, endpoint_eq_iff_mod hn ((hX v).proj.trans h.symm)]
  apply forall_congr'
  intro i
  erw [RingHom.map_mulVec, act_red hX,
    show (PadicInt.toZModPow k) ∘ (fun j => (v j : ℤ_[p])) =
      (fun j => (v j : ZMod ((p : ℕ)^k))) from funext fun _ => map_intCast _ _]
  erw [castInt_mulVec_apply (R := ZMod ((p : ℕ)^k)) X v i]

lemma Transform.act_red (p : Nat.Primes) {v w : M.shape → ℤ}
    (h : M.Transform σ ((p : ℕ) ^ k) v w) (i : M.shape) :
    PadicInt.toZModPow k ((M.cof.act p σ *ᵥ (fun j => (v j : ℤ_[p]))) i) = w i :=
  ((transform_iff p).mp h).2 i

lemma mat_ext_red {ι κ : Type*} {X X' : Matrix ι κ ℤ_[p]}
    (h : ∀ k, X.map (PadicInt.toZModPow k) = X'.map (PadicInt.toZModPow k)) :
    X = X' :=
  Matrix.ext fun i j => PadicInt.ext_of_toZModPow.mp fun k =>
    congrArg (fun U => U i j) (h k)

lemma map_castInt {ι κ R S : Type*} [Ring R] [Ring S] (f : R →+* S) (X : Matrix ι κ ℤ) :
    (X.castInt R).map f = X.castInt S :=
  Matrix.ext fun i j => map_intCast f (X i j)

omit [Y.IsSemiAV] in section

@[simp] lemma castInt_projMat (R : Type*) [Ring R] :
    (M.projMat ℤ).castInt R = M.projMat R :=
  map_projMat ..

@[simp] lemma castInt_inclMat (R : Type*) [Ring R] :
    (M.inclMat ℤ).castInt R = M.inclMat R :=
  map_inclMat ..

end

lemma projMat_mul_act (p : Nat.Primes) (σ : GalAbs ℚ) :
    M.projMat ℤ_[p] * M.cof.act p σ = M.projMat ℤ_[p] := by
  apply mat_ext_red
  intro k
  obtain ⟨X, hX⟩ := M.exists_transformMat σ (pow_ne_zero k p.prop.ne_zero)
  rw [Matrix.map_mul, map_projMat, act_red hX, ← castInt_projMat,
      ← castInt_mul, hX.projMat_mul]

lemma proj_act (σ : GalAbs ℚ) (v : M.shape → ℤ_[p]) :
    M.proj (M.cof.act p σ *ᵥ v) = M.proj v := by
  rw [← mulVec_projMat, mulVec_mulVec, projMat_mul_act, mulVec_projMat]

end OneMotive

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer

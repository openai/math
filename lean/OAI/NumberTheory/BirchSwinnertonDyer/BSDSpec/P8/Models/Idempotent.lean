module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Models
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complement
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFinite
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Algebraic models for idempotents

Isogeny complements imply semisimplicity; classify by ranks on split blocks
before and after extending.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Models

open CategoryTheory BSD BSD.Common BSDSpec.Abelian
open scoped TensorProduct

local instance : IsAlgClosure ℚ k := algebraicClosure.isAlgClosure ℚ ℂ
local instance : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
local instance : IsGalois ℚ k := {}

section Semisimple
universe u
variable {R : Type u} [Ring R]
variable {F : Type} [Field F]
abbrev E (F : Type) [Field F] (R : Type u) [Ring R] := F ⊗[ℤ] R
open Ring

lemma zero_of_regular {x : R} (h : x ∈ jacobson R) (y : R) (he : x * y * x = x) : x = 0 := by
  rw [← Ideal.jacobson_bot] at h
  obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.mp h (-y)
  have hz' : z * -y * x + z = 1 := sub_eq_zero.mp hz
  have H : y * x = 0 := by
    calc
      _ = (z * -y * x + z) * y * x := by rw [hz', one_mul]
      _ = z * -y * (x * y * x) + z * y * x := by rw [add_mul, add_mul, mul_assoc (z * _) x y,
          mul_assoc (z * _)]
      _ = 0 := by rw [he, mul_neg, neg_mul, neg_add_cancel]
  rw [mul_assoc, H, mul_zero] at he
  exact he.symm

variable (reg : ∀ x : R, ∃ (n : ℕ), 0 < n ∧ ∃ y, x * y * x = n • x)

variable [CharZero F]
include reg in
lemma pure (x : R) (h : (1 : F) ⊗ₜ[ℤ] x ∈ jacobson (E F R)) : (1 : F) ⊗ₜ[ℤ] x = 0 := by
  obtain ⟨n, hn, y, he⟩ := reg x
  apply zero_of_regular h ((n : F)⁻¹ ⊗ₜ y)
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, he, ← TensorProduct.smul_tmul, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]

variable {ι : Type*} (b : Module.Basis ι ℤ R)

def gal (σ : Gal(F/ℚ)) : E F R ≃ₐ[ℤ] E F R :=
  Algebra.TensorProduct.congr (σ.restrictScalars ℤ) (.refl ..)

lemma coord_gal (σ : Gal(F/ℚ)) (x : E F R) (i) :
    (b.baseChange F).repr (gal σ x) i = σ ((b.baseChange F).repr x i) := by
  induction x using _root_.TensorProduct.inductionOn with
  | tmul a r =>
    change (b.baseChange F).repr (σ a ⊗ₜ r) i = _
    rw [Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul, map_zsmul]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

variable [Fintype ι]

variable [IsGalois ℚ F]
include reg b
lemma zero_fixed (x : E F R) (h : x ∈ jacobson (E F R)) (hf : ∀ σ, gal σ x = x) : x = 0 := by
  choose q hq using show ∀ i, ∃ q, algebraMap ℚ F q = (b.baseChange F).repr x i from
    fun i => (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => by
      rw [← coord_gal, hf]
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose n hn using hd
  have hm (i : ι) : (d.val : F) * ((b.baseChange F).repr x i) = (n i : F) := by
    rw [← hq]
    simpa [zsmul_eq_mul] using congrArg (algebraMap ℚ F) (hn i).symm

  have hd0 : (d.val : F) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero d.prop)
  have hc : (d.val : F) • x = (1 : F) ⊗ₜ ∑ i, n i • b i := by
    conv_lhs => rw [← (b.baseChange F).sum_repr x]
    rw [Finset.smul_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, hm, Module.Basis.baseChange_apply, ← TensorProduct.smul_tmul,
        zsmul_eq_mul, TensorProduct.smul_tmul', smul_eq_mul]
  have hz : (d.val : F) • x = 0 := by
    rw [hc]
    apply pure reg
    rw [← hc, Algebra.smul_def (d.val : F) x]
    exact Ideal.mul_mem_left _ _ h
  exact (smul_eq_zero.mp hz).resolve_left hd0

lemma radical (s : Finset ι) (x : E F R) (h : x ∈ jacobson (E F R))
    (hs : ∀ i ∉ s, (b.baseChange F).repr x i = 0) : x = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    let B := (b.baseChange F).repr
    by_cases h0 : ∀ i, B x i = 0
    · apply B.injective; rw [map_zero]; exact Finsupp.ext h0
    obtain ⟨i, hi⟩ := not_forall.mp h0
    have mem : i ∈ s := by_contradiction fun hn => hi (hs i hn)
    let y := (B x i)⁻¹ • x
    have hy : y ∈ jacobson (E F R) := by
      unfold y; rw [Algebra.smul_def (B x i)⁻¹ x]
      exact Ideal.mul_mem_left _ _ h
    suffices y = 0 from (smul_eq_zero.mp this).resolve_left (inv_ne_zero hi)
    apply zero_fixed reg b y hy
    intro σ
    rw [← sub_eq_zero]
    apply ih (s.erase i) (Finset.erase_ssubset mem)
    · apply sub_mem _ hy
      have : RingHomSurjective (gal (R := R) σ).toRingEquiv.toRingHom := ⟨(gal σ).surjective⟩
      exact le_comap_jacobson (gal σ).toRingEquiv.toRingHom hy
    · intro j hj
      rw [map_sub, Finsupp.sub_apply, coord_gal, sub_eq_zero]
      change σ (B (_ • x) j) = B (_ • x) j
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      by_cases he : j = i
      · rw [he, inv_mul_cancel₀ hi, map_one]
      · have hj0 : B x j = 0 := hs j fun hm => hj (Finset.mem_erase.mpr ⟨he, hm⟩)
        rw [hj0, mul_zero, map_zero]

omit b in
lemma semisimple [Module.Finite ℤ R] [Module.Free ℤ R] : IsSemisimpleRing (E F R) := by
  have := IsArtinianRing.of_finite F (E F R)
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  intro x hx
  exact radical reg (Module.Free.chooseBasis ℤ R) Finset.univ x hx (by simp)
end Semisimple

section Matrix
variable {F V : Type} [Field F] [CharZero F]
variable [AddCommGroup V] [Module F V] [FiniteDimensional F V]

lemma class_end {f g : V →ₗ[F] V} (hf : IsIdempotentElem f) (hg : IsIdempotentElem g)
    (ht : LinearMap.trace F V f = LinearMap.trace F V g) : IsConj f g := by
  have h := LinearMap.IsIdempotentElem.isProj_range f hf
  have k' := LinearMap.IsIdempotentElem.isProj_range g hg
  rw [h.trace, k'.trace, Nat.cast_inj] at ht
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ht
  have kt : Module.finrank F (LinearMap.ker f) = Module.finrank F (LinearMap.ker g) := by
    have v := f.finrank_range_add_finrank_ker
    rw [ht] at v
    exact Nat.add_left_cancel (v.trans g.finrank_range_add_finrank_ker.symm)
  obtain ⟨d⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq kt
  let S := Submodule.prodEquivOfIsCompl _ _ h.isCompl
  let T := Submodule.prodEquivOfIsCompl _ _ k'.isCompl
  let u := S.symm ≪≫ₗ e.prodCongr d ≪≫ₗ T
  have hu : IsUnit u.toLinearMap := (Module.End.isUnit_iff _).mpr u.bijective
  refine ⟨hu.unit, LinearMap.ext fun x => ?_⟩
  change u (f x) = g (u x)
  obtain ⟨⟨a,b⟩, rfl⟩ := S.surjective x
  have hs (a) (b) : u (S (a,b)) = T (e a, d b) := by
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, S.symm_apply_apply]
    rfl
  rw [hs]
  have hc : f (S (a,b)) = S (a, 0) := by
    change f (a+b) = (a : V) + 0
    rw [map_add, h.mem_iff_map_id.mp a.2, LinearMap.mem_ker.mp b.2]
  rw [hc, hs, map_zero]
  change (e a : V) + 0 = g (e a + d b)
  rw [map_add, k'.mem_iff_map_id.mp (e a).2, LinearMap.mem_ker.mp (d b).2]

abbrev M (n : ℕ) (F : Type) := Matrix (Fin n) (Fin n) F
variable {n : ℕ}

lemma isConj_equiv {K : Type*} [CommSemiring K] {R S : Type*} [Ring R] [Ring S]
    [Algebra K R] [Algebra K S] (e : R ≃ₐ[K] S) (x y : R) :
    IsConj (e x) (e y) ↔ IsConj x y := by
  refine ⟨fun h => ?_, e.toAlgHom.toMonoidHom.map_isConj⟩
  have h' : IsConj (e.symm (e x)) (e.symm (e y)) := e.symm.toAlgHom.toMonoidHom.map_isConj h
  simpa only [AlgEquiv.symm_apply_apply] using h'

lemma class_matrix {a b : M n F} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) :
    IsConj a b ↔ a.trace = b.trace := by
  constructor
  · rintro ⟨u, hu⟩
    rw [← Matrix.trace_units_conj u a, hu.eq, mul_assoc, Units.mul_inv, mul_one]
  · intro h
    rw [← isConj_equiv Matrix.toLinAlgEquiv']
    apply class_end (ha.map _) (hb.map _)
    exact a.trace_toLin'_eq.trans (h.trans b.trace_toLin'_eq.symm)

omit [CharZero F] in
lemma trace_range {a : M n F} (ha : IsIdempotentElem a) :
    ∃ r : ℕ, r ≤ n ∧ a.trace = r := by
  have hi : IsIdempotentElem a.toLin' := ha.map Matrix.toLinAlgEquiv'
  rw [← a.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hi).trace]
  exact ⟨_, by simpa using (LinearMap.range a.toLin').finrank_le, rfl⟩

omit [CharZero F] in
lemma trace_surj (r : ℕ) (hr : r ≤ n) :
    ∃ a : M n F, IsIdempotentElem a ∧ a.trace = r := by
  let s : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hr)
  have hs : s.card = r := by simp [s]
  refine ⟨Matrix.diagonal (fun i => if i ∈ s then 1 else 0), ?_, ?_⟩
  · rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; split <;> simp
  · rw [Matrix.trace_diagonal, Finset.sum_boole]
    have h : Finset.univ.filter (· ∈ s) = s := by ext; simp
    rw [h, hs]
end Matrix

section Blocks
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {R : Type*} [Ring R]
variable {n : ℕ} {d : Fin n → ℕ}

lemma class_blocks {K : Type} [Field K] [Algebra K R] [Algebra K F] [CharZero F]
    (e : R ≃ₐ[K] ∀ i, M (d i) F)
    {a b : R} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) :
    IsConj a b ↔ ∀ i, (e a i).trace = (e b i).trace := by
  rw [← isConj_equiv e]
  have h (i) := class_matrix (a := e a i) (b := e b i)
    (congrFun (ha.map e) i) (congrFun (hb.map e) i)
  simp only [← h]
  constructor
  · intro he i
    exact (Pi.evalMonoidHom (fun i => M (d i) F) i).map_isConj he
  · intro he
    choose u hu using he
    exact ⟨⟨fun i => u i, fun i => ↑(u i)⁻¹, funext (fun i => (u i).mul_inv),
      funext (fun i => (u i).inv_mul)⟩, funext hu⟩

def mapi : E F R →ₐ[ℤ] E L R :=
  Algebra.TensorProduct.map (algebraMap F L).toIntAlgHom (.id _ _)

variable (L)
variable (e : E F R ≃ₐ[F] ∀ i, M (d i) F)

def assoc : E L R ≃ₐ[F] (L ⊗[F] E F R) :=
  (Algebra.TensorProduct.congr (Algebra.TensorProduct.rid F F L).symm (.refl ..)).trans
    (Algebra.TensorProduct.assoc ℤ F F L F R)

def spread : E L R ≃ₐ[F] ∀ i, M (d i) L :=
  (assoc L).trans <| (Algebra.TensorProduct.congr (.refl ..) e).trans <|
    (Algebra.TensorProduct.piRight F F L _).trans
      (AlgEquiv.piCongrRight (fun _ => (matrixEquivTensor _ F L).symm))

lemma tr_spread (x : E F R) (i) :
    (spread L e (mapi x) i).trace = algebraMap F L (e x i).trace := by
  have h : assoc (F := F) L (mapi x) = 1 ⊗ₜ x := by
    apply (assoc (F:=F) (R:=R) L).symm.injective
    rw [AlgEquiv.symm_apply_apply]
    induction x using _root_.TensorProduct.inductionOn with
    | add _ _ h h' => rw [map_add, TensorProduct.tmul_add, map_add, h, h']
    | tmul a x =>
      change algebraMap F L a ⊗ₜ x = (a • (1:L)) ⊗ₜ x
      rw [Algebra.smul_def, mul_one]
  rw [spread, AlgEquiv.trans_apply, h]
  change ((matrixEquivTensor _ F L).symm (1 ⊗ₜ (e x i))).trace = _
  rw [matrixEquivTensor_apply_symm, one_smul]
  simp [Matrix.trace]

variable [CharZero F] [CharZero L]
include e

omit [CharZero F] in
lemma lift_blocks (x : E L R) (hx : IsIdempotentElem x) :
    ∃ a : E F R, IsIdempotentElem a ∧ IsConj x (mapi a) := by
  choose y hy hy' using show ∀ i, ∃ y : M (d i) F, IsIdempotentElem y ∧
      (spread L e x i).trace = algebraMap F L y.trace from by
    intro i
    have hi : IsIdempotentElem (spread L e x i) := congrFun (hx.map (spread L e)) i
    obtain ⟨r, hr, ht⟩ := trace_range hi
    obtain ⟨y, hy, hy'⟩ := trace_surj (F := F) r hr
    exact ⟨y, hy, by rw [ht, hy', map_natCast]⟩
  obtain ⟨a,rfl⟩ := e.surjective y
  have ha : IsIdempotentElem a := e.injective ((map_mul e a a).trans (funext hy))
  refine ⟨a, ha, (class_blocks (spread L e) hx (ha.map _)).mpr fun i => ?_⟩
  rw [tr_spread]
  exact hy' _

lemma unique_blocks {x y : E F R} (hx : IsIdempotentElem x) (hy : IsIdempotentElem y)
    (h : IsConj (mapi x : E L R) (mapi y)) : IsConj x y := by
  rw [class_blocks (spread L e) (hx.map _) (hy.map _)] at h
  rw [class_blocks e hx hy]
  intro i
  specialize h i
  rw [tr_spread, tr_spread] at h
  exact (algebraMap F L).injective h

end Blocks

public theorem coefficients {K : Type} [Field K] (A : Points K) (hA : A.IsAV)
    (e : A.Coeff) (he : IsIdempotentElem e) :
    (∃ a, ModelsCoeff e a) ∧ ∀ a b, ModelsCoeff e a → ModelsCoeff e b → IsConj a b := by
  let B := hA.av
  have : Module.Finite ℤ (End A) := Module.Finite.equiv (homLinearEquiv B.toGS B.toGS).symm
  have : Module.Free ℤ (End A) := Module.Free.of_equiv (homLinearEquiv B.toGS B.toGS).symm
  have : IsSemisimpleRing (E k (End A)) := by
    apply semisimple
    intro x
    obtain ⟨n, hn, y, hy⟩ := AV.exists_quasinverse (A := B) (B := B) (endEquiv B.toGS x)
    refine ⟨n, hn, (endEquiv B.toGS).symm y, ?_⟩
    apply (endEquiv B.toGS).injective
    rw [map_mul, map_mul, RingEquiv.apply_symm_apply, map_nsmul]
    exact hy
  obtain ⟨n, d, _, ⟨q⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k (E k (End A))
  refine ⟨lift_blocks ℂ q e he, fun a b ha hb => ?_⟩
  exact unique_blocks ℂ q ha.1 hb.1 (ha.2.symm.trans hb.2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Models

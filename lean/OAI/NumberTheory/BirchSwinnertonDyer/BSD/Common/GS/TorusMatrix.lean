module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorusMap
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Matrix computation for a torus

For T a torus over k with q elements, choose a splitting over the algebraic
closure. This gives matrix coordinates on endomorphisms; arithmetic Frobenius
corresponds to a matrix M satisfying M^n = q^n (by descent).

For M integral matrix with M^n = q^n, compute fixed points, rational
geometric polynomial, determinant and weights.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS.TorusMatrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section Kernel

variable {K L : Type} [Field K] [Field L]

private lemma dual_card (i : K →+* L) [IsAlgClosed L] (Q : Type) [AddCommGroup Q]
    (ne : (Nat.card Q : L) ≠ 0) :
    Nat.card (Q →ₗ[ℤ] (Gm K).pt i) = Nat.card Q := by
  have : Finite Q := (Nat.card_ne_zero.mp (mt (fun h => by rw [h,Nat.cast_zero]) ne)).2
  let e : (Q →ₗ[ℤ] (Gm K).pt i) ≃ (Q →+ Additive Lˣ) :=
    ⟨fun f => f.toAddMonoidHom, fun f => f.toIntLinearMap, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr (e.trans AddMonoidHom.toMultiplicative)]
  have : NeZero (Nat.card (Multiplicative Q) : L) := ⟨ne⟩
  have : HasEnoughRootsOfUnity L (Monoid.exponent (Multiplicative Q)) :=
    HasEnoughRootsOfUnity.of_dvd _ Group.exponent_dvd_nat_card
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative Q) L

lemma card_ker (i : K →+* L) [IsAlgClosed L] (M : Matrix ι ι ℤ)
    (h : (M.det : L) ≠ 0) :
    Nat.card ((torusMap K M).app i).ker = M.det.natAbs := by
  let t := Matrix.toLin' M.transpose
  let Q := (ι → ℤ) ⧸ LinearMap.range t
  have inj : Function.Injective t := Matrix.mulVec_injective_iff.mpr
    (Matrix.linearIndependent_cols_of_det_ne_zero
      (by rw [Matrix.det_transpose]; intro e; rw [e,Int.cast_zero] at h; contradiction))
  have card : Nat.card Q = M.det.natAbs := by
    rw [← Matrix.det_transpose, ← LinearMap.det_toLin']
    exact (Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective t inj)).symm
  have ne : (Nat.card Q : L) ≠ 0 := by
    rw [card]
    rcases Int.natAbs_eq M.det with e|e <;> rw [e] at h <;> simpa using h
  rw [← card, ← dual_card i Q ne]
  let b := Pi.basisFun ℤ ι
  let τ := (torusMap K M).app i
  let s := (LinearMap.range t).mkQ
  let N := (Gm K).pt i
  have row (j) : t (b j) = ∑ k, M j k • b k := by
    simpa [t,b] using (b.sum_repr (t (b j))).symm
  have eq (f : (ι → ℤ) →ₗ[ℤ] N) (j) :
      τ (fun k => f (b k)) j = f (t (b j)) := by
    rw [row,map_sum]
    simp only [τ,torusMap_app,map_smul]
  let g (f : Q →ₗ[ℤ] N) : τ.ker := ⟨fun j => (f ∘ₗ s) (b j), by
    rw [AddMonoidHom.mem_ker]
    funext j
    have hs : s (t (b j)) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
    rw [eq,LinearMap.comp_apply]
    exact (congrArg f hs).trans (map_zero f)⟩
  refine (Nat.card_congr (Equiv.ofBijective g ⟨?_,?_⟩)).symm
  · intro f f' h
    have h' : f ∘ₗ s = f' ∘ₗ s :=
      b.ext (fun j => congrArg (fun x : τ.ker => x.val j) h)
    refine LinearMap.ext fun x => ?_
    obtain ⟨y,rfl⟩ := (LinearMap.range t).mkQ_surjective x
    exact DFunLike.congr_fun h' y
  · rintro ⟨x,hx⟩
    let f := b.constr ℤ (show ι → N from x)
    have hf : (fun k => f (b k)) = x := funext (b.constr_basis ℤ _)
    have z : f ∘ₗ t = 0 := by
      refine b.ext fun j => ?_
      rw [LinearMap.comp_apply, ← eq,hf, AddMonoidHom.mem_ker.mp hx]; rfl
    refine ⟨(LinearMap.range t).liftQ f ?_,Subtype.ext hf⟩
    exact fun _ ⟨y,e⟩ => e ▸ LinearMap.mem_ker.mpr (DFunLike.congr_fun z y)

end Kernel

open Polynomial

def rational (M : Matrix ι ι ℤ) : Matrix ι ι ℚ := (algebraMap ℤ ℚ).mapMatrix M

def geo (M : Matrix ι ι ℤ) := (rational M)⁻¹

variable {M : Matrix ι ι ℤ} {q n : ℕ} (hq : 1 < q) (hn : 0 < n)
  (h : M^n = (q : Matrix ι ι ℤ)^n)

lemma rational_det (M : Matrix ι ι ℤ) : (rational M).det = M.det :=
  ((algebraMap ℤ ℚ).map_det _).symm

include h hn

lemma det_sub_one_ne_zero {L : Type} [Field L] (hL : (q : L) = 0) :
    ((M - 1).det : L) ≠ 0 := by
  let f := algebraMap ℤ L
  have nil : IsNilpotent (f.mapMatrix M) := by
    use n
    rw [← map_pow,h,map_pow,map_natCast,← map_natCast (algebraMap L (Matrix ι ι L)),hL,
      map_zero,zero_pow hn.ne']
  change f _ ≠ 0
  rw [f.map_det]
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det]
  change IsUnit (f.mapMatrix _)
  rw [map_sub,map_one,← neg_sub]
  exact nil.isUnit_one_sub.neg

include hq

lemma abs_det : |(rational M).det| = (q : ℚ)^Fintype.card ι := by
  have pow : (rational M)^n = ((q : ℚ) • (1 : Matrix ι ι ℚ))^n := by
    rw [rational, ← map_pow,h,map_pow,map_natCast,Nat.cast_smul_eq_nsmul,nsmul_one]
  apply pow_left_inj₀ (abs_nonneg _) (by positivity) hn.ne' |>.mp
  rw [← abs_pow, ← Matrix.det_pow,pow, Matrix.det_pow, Matrix.det_smul,
    Matrix.det_one,mul_one, abs_of_nonneg (by positivity)]

lemma geo_mul : geo M * rational M = 1 := by
  have pos : 0 < q := by omega
  apply Matrix.nonsing_inv_mul
  rw [isUnit_iff_ne_zero, ← abs_pos, abs_det hq hn h]
  positivity

lemma geo_pow : ((q : Matrix ι ι ℚ) * geo M)^n = 1 := by
  have pow : (rational M)^n = _ := (map_pow _ M n).symm
  rw [h,map_pow,map_natCast] at pow
  rw [Nat.cast_commute, (Nat.cast_commute q (geo M)).symm.mul_pow, ← pow]
  exact pow_mul_pow_eq_one _ (geo_mul hq hn h)

private lemma root_aux {L : Type} [Field L] [Algebra ℚ L] (x y : L)
    (ne : ((algebraMap L (Matrix ι ι L)) y -
      x • (algebraMap ℚ L).mapMatrix (geo M)).det = 0) :
    ((q : L) * y)^n = x^n := by
  let N := (algebraMap ℚ L).mapMatrix (geo M)
  have pow : ((q : Matrix ι ι L) * N)^n = 1 := by
    simpa only [map_pow,map_mul,map_natCast,map_one] using
      congrArg (algebraMap ℚ L).mapMatrix (geo_pow hq hn h)
  let a := algebraMap L (Matrix ι ι L)
  have d : (a (q*y) - x • ((q : Matrix ι ι L)*N)).det = 0 := by
    rw [map_mul,map_natCast, ← mul_smul_comm, ← mul_sub,Matrix.det_mul,ne,mul_zero]
  have e := congrArg Matrix.det
    (Commute.geom_sum₂_mul (Algebra.commutes (q*y) (x • ((q : Matrix ι ι L)*N))) n)
  rw [Matrix.det_mul,d,mul_zero,smul_pow,pow, ← Algebra.algebraMap_eq_smul_one,
    ← map_pow, ← map_sub] at e
  by_contra bad
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp
    ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr bad)).map a)).ne_zero e.symm

lemma weight (z : ℂ) (hz : aeval z (geo M).charpoly = 0) :
    ‖z‖ = (q : ℝ)⁻¹ ∧ IsIntegral ℤ ((q : ℂ)*z) := by
  have pow := root_aux hq hn h 1 z (by
    rw [one_smul]
    rw [← eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly] at hz
    exact hz)
  rw [one_pow] at pow
  constructor
  · have e := congrArg norm pow
    rw [norm_pow,norm_mul,Complex.norm_natCast,norm_one] at e
    apply eq_inv_of_mul_eq_one_right
    apply (pow_left_inj₀ (by positivity) (by positivity) hn.ne').mp
    rw [one_pow,e]
  · exact ⟨X^n - C 1, monic_X_pow_sub_C _ hn.ne', by simp [pow]⟩

lemma det_geo_pos : 0 < (1 - geo M).det := by
  let N := (algebraMap ℚ ℝ).mapMatrix (geo M)
  let f := fun x : ℝ => (1 - x • N).det
  have cf : Continuous f := (continuous_const.sub (continuous_id.smul continuous_const)).matrix_det
  have pos : 0 < f 1 := by
    by_contra! bad
    obtain ⟨x,⟨hx,hx'⟩,e⟩ := intermediate_value_Icc' zero_le_one cf.continuousOn
      ⟨bad, by simp [f]⟩
    have eq := root_aux hq hn h x 1 (by rw [map_one]; exact e)
    rw [mul_one, pow_left_inj₀ (by positivity) hx hn.ne'] at eq
    exact (not_lt_of_ge hx') (eq ▸ (by exact_mod_cast hq : (1:ℝ) < q))
  have pos' : 0 < algebraMap ℚ ℝ (1 - geo M).det := by
    rw [RingHom.map_det]
    change 0 < ((algebraMap ℚ ℝ).mapMatrix _).det
    rw [map_sub,map_one]
    simpa only [f,one_smul] using pos
  simpa using pos'

lemma count :
    (geo M).charpoly.eval 1 =
      (M - 1).det.natAbs / (q : ℚ)^Fintype.card ι := by
  have mul : (1 - geo M) * rational M = rational (M-1) := by
    rw [sub_mul,one_mul,geo_mul hq hn h]
    rw [rational, rational, map_sub,map_one]
  have pos : 0 < q := by omega
  rw [eq_div_iff (by positivity), Matrix.eval_charpoly,map_one,
    ← abs_det hq hn h,← abs_of_pos (det_geo_pos hq hn h),← abs_mul,
    ← Matrix.det_mul,mul,rational_det,Nat.cast_natAbs, Int.cast_abs]

end BSD.Common.GS.TorusMatrix

namespace BSD.Common.GS

variable {k : Type} [Field k] {T : GS k}

abbrev bar (T : GS k) := T.bc (algebraMap k (AlgebraicClosure k))

variable {ι : Type} [Fintype ι]

/-- Splitting of a torus over the algebraic closure. -/
structure TorusBasis (T : GS k) (ι : Type) [Fintype ι] where
  iso : T.bar ≅ splitTorus (AlgebraicClosure k) ι

namespace TorusBasis


lemma nonempty_some (T : GS k) [h : T.IsTorus] : ∃ n, Nonempty (TorusBasis T (Fin n)) := by
  obtain ⟨n,⟨e⟩⟩ := h.geometric_split (algebraMap k (AlgebraicClosure k))
  exact ⟨n, ⟨⟨e⟩⟩⟩

variable (b : TorusBasis T ι)

/-- Matrix in torus coordinates. -/
def mat (u : End T) : Matrix ι ι ℤ :=
  (torusEquiv (AlgebraicClosure k) ι ι).symm
    (b.iso.inv ≫ u.bc _ ≫ b.iso.hom)

lemma hom_mat (u : End T) :
    b.iso.hom ≫ torusMap (AlgebraicClosure k) (b.mat u) = u.bc _ ≫ b.iso.hom := by
  rw [← torusEquiv_apply, mat, AddEquiv.apply_symm_apply, Iso.hom_inv_id_assoc]

lemma mat_eq {u : End T} {M : Matrix ι ι ℤ}
    (h : u.bc (algebraMap k (AlgebraicClosure k)) ≫ b.iso.hom =
      b.iso.hom ≫ torusMap _ M) : b.mat u = M := by
  apply torusMap_injective (AlgebraicClosure k)
  rw [← cancel_epi b.iso.hom, hom_mat,h]


variable [DecidableEq ι]

def matHom : End T →+* Matrix ι ι ℤ where
  toFun := b.mat
  map_add' := by
    intro x y
    apply b.mat_eq
    rw [torusMap_add, Preadditive.comp_add, hom_mat, hom_mat, ← Preadditive.add_comp]
    rfl
  map_one' := by
    apply b.mat_eq
    rw [torusMap_one,Category.comp_id]
    exact Category.id_comp _
  map_mul' := by
    intro x y
    apply b.mat_eq
    rw [torusMap_mul, ← Category.assoc, hom_mat, Category.assoc,hom_mat, ← Category.assoc]
    rfl
  map_zero' := by
    rw [mat]
    change (torusEquiv _ _ _).symm (b.iso.inv ≫ 0 ≫ b.iso.hom) = _
    simp

end TorusBasis

variable [Finite k]

private abbrev ar (T : GS k) : End T := T.frob

private lemma frob_pow_app {R : Type} [CommRing R] (f : k →+* R) (n : ℕ)
    (i : R →+* R) (comm : i.comp f = f)
    (h : ∀ a, i a = a ^ (Nat.card k ^ n)) :
    ((ar T)^n).app f = T.map i comm := by
  suffices s : ∃ (j : R →+* R) (g : j.comp f = f),
      (∀ a, j a = a ^ (Nat.card k ^ n)) ∧
      ((ar T)^n).app f = T.map j g by
    obtain ⟨j,g,jp,eq⟩ := s
    have : j = i := RingHom.ext fun a => (jp a).trans (h a).symm
    subst j; exact eq
  clear comm h i
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨.id _, rfl, by simp, AddMonoidHom.ext fun x => (T.map_id x).symm⟩
  | succ n ih =>
    obtain ⟨j,g,p,eq⟩ := ih
    refine ⟨(qfrob f).comp j, by rw [RingHom.comp_assoc, g, qfrob_comp],
      fun a => by rw [RingHom.comp_apply,qfrob_apply,p,pow_succ,pow_mul], ?_⟩
    rw [pow_succ']
    refine AddMonoidHom.ext fun x => ?_
    change T.frob.app f (((ar T)^n).app f x) = _
    rw [eq,frob_app,T.map_map]

lemma bc_frob_pow (T : GS k) (L : Type) [Field L] [Algebra k L]
    [Finite L] :
    ((show End T from T.frob) ^ Module.finrank k L).bc (algebraMap k L) = (T.bc (algebraMap k L)).frob := by
  refine hom_ext fun f x => ?_
  change ((ar T) ^ _).app (f.comp (algebraMap k L)) x = _
  rw [frob_pow_app _ _ (qfrob f) (by rw [← RingHom.comp_assoc,qfrob_comp])]
  · rfl
  · exact fun a => by rw [qfrob_apply, ← Module.natCard_eq_pow_finrank]

lemma frob_splitTorus :
    (splitTorus k ι).frob = Nat.card k • 𝟙 (splitTorus k ι) := by
  refine hom_ext fun f x => funext fun i => Gm.ext_val ?_
  exact qfrob_apply f _

namespace TorusBasis

variable (b : TorusBasis T ι)

/-- A power of the Frobenius is scalar after splitting. -/
private lemma pow_scalar [T.FiniteType] :
    ∃ n : ℕ, 0 < n ∧
      ((ar T)^n).bc (algebraMap k (AlgebraicClosure k)) ≫ b.iso.hom =
        (Nat.card k)^n • b.iso.hom := by
  obtain ⟨F,_,v,h⟩ := GS.exists_hom_finite_base (Y := splitTorus k ι) (X := T)
    (L := AlgebraicClosure k) b.iso.hom
  change v.bc (algebraMap F (AlgebraicClosure k)) = b.iso.hom at h
  refine ⟨Module.finrank k F,Module.finrank_pos,?_⟩
  have : Finite F := Module.finite_of_finite k
  have hv : ((ar T)^Module.finrank k F).bc (algebraMap k F) ≫ v = Nat.card F • v := by
    rw [bc_frob_pow,frob_naturality]
    change _ ≫ (splitTorus F ι).frob = _
    rw [frob_splitTorus,Preadditive.comp_nsmul, Category.comp_id]
  rw [← h, ← Module.natCard_eq_pow_finrank]
  exact congrArg (fun w => w.bc (algebraMap F (AlgebraicClosure k))) hv

lemma pow_matrix [T.FiniteType] [DecidableEq ι] :
    ∃ n : ℕ, 0 < n ∧ (b.mat T.frob)^n = (Nat.card k : Matrix ι ι ℤ)^n := by
  obtain ⟨n,hn,h⟩ := b.pow_scalar
  let s := Nat.card k ^ n
  have h' : ((ar T)^n).bc (algebraMap k (AlgebraicClosure k)) ≫ b.iso.hom =
      (s • (1 : End T)).bc _ ≫ b.iso.hom :=
    h.trans (show _ = (s • 𝟙 _) ≫ b.iso.hom from by rw [Preadditive.nsmul_comp,Category.id_comp])
  rw [b.hom_mat (s • (1 : End T)) |>.symm] at h'
  have e := b.mat_eq h'
  change b.matHom _ = b.matHom _ at e
  rw [map_pow,nsmul_one,map_natCast] at e
  exact ⟨n,hn,e.trans (Nat.cast_pow _ _)⟩

def pts : T.pts (AlgebraicClosure k) ≃+
    (splitTorus (AlgebraicClosure k) ι).pt (.id _) :=
  isoPt b.iso (.id _)

omit [Finite k] in
lemma pts_mat (u : End T) (x : T.pts (AlgebraicClosure k)) :
    (torusMap _ (b.mat u)).app (.id _) (b.pts x) = b.pts (u.onPts _ x) :=
  congrArg (fun f => f.app (.id _) x) (b.hom_mat u)

lemma pts_card [T.FiniteType] [DecidableEq ι] :
    Nat.card (T.pts k) = (b.mat T.frob - 1).det.natAbs := by
  have inj : Function.Injective (T.extend k (AlgebraicClosure k)) := T.map_injective_ff (ff_field _) _
  rw [Nat.card_congr (AddMonoidHom.ofInjective inj).toEquiv, ← ker_lang]
  obtain ⟨n,hn,h⟩ := b.pow_matrix
  have zero : (Nat.card k : AlgebraicClosure k) = 0 := by
    let := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card, ← map_natCast (algebraMap k (AlgebraicClosure k)),
      FiniteField.cast_card_eq_zero, map_zero]
  have m : b.mat (ar T - 1) = b.mat T.frob - 1 := by
    change b.matHom _ = _
    rw [map_sub,map_one]
    rfl
  rw [← TorusMatrix.card_ker (.id _) _ (TorusMatrix.det_sub_one_ne_zero hn h zero), ← m]
  refine Nat.card_congr (b.pts.toEquiv.subtypeEquiv (fun x => ?_))
  change (ar T - 1).onPts _ x = 0 ↔ (torusMap _ _).app _ (b.pts x) = 0
  rw [pts_mat, map_eq_zero_iff _ b.pts.injective]

end TorusBasis
end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer

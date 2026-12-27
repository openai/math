module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorusMatrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gm.TateGm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AVResult
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LangPoints
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Chevalley
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AffineGroupsDecomposition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimFormula

/-!
# Finite factor for a torus, and assembly
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Polynomial

namespace BSD.Common.GS.TorusBasis

variable {k : Type} [Field k] {T : GS k} {ι : Type} [Fintype ι]

section Basis

variable (b : TorusBasis T ι) (p : Nat.Primes)

def splitTp : T.Tp p ≃ₗ[ℤ_[p]] (splitTorus k ι).Tp p where
  __ := Tate.map b.pts
  invFun := Tate.map b.pts.symm
  left_inv _ := Tate.ext fun _ => b.pts.symm_apply_apply _
  right_inv _ := Tate.ext fun _ => b.pts.apply_symm_apply _

lemma splitTp_mat (u : End T) (x : T.Tp p) :
    b.splitTp p (u.onTp p x) =
      (torusMap k (b.mat u)).onTp p (b.splitTp p x) := by
  refine Tate.ext fun n => ?_
  have eq := (b.pts_mat u (x n)).symm
  rw [← bc_torusMap (algebraMap k _)] at eq
  exact eq

def splitVp : T.Vp p ≃ₗ[ℚ_[p]] (splitTorus k ι).Vp p :=
  (b.splitTp p).baseChange _ _ _ _

lemma splitVp_mat (u : End T) (x : T.Vp p) :
    b.splitVp p (u.onVp p x) =
      (torusMap k (b.mat u)).onVp p (b.splitVp p x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul => rw [splitVp,onVp_tmul, LinearEquiv.baseChange_tmul,
      LinearEquiv.baseChange_tmul, onVp_tmul,splitTp_mat]

variable [NeZero (p.val : k)]

def coord : (Gm k).Vp p ≃ₗ[ℚ_[p]] ℚ_[p] :=
  (Gm.genV (Gm.exists_gen k p).choose_spec).symm

def coordinates : T.Vp p ≃ₗ[ℚ_[p]] (ι → ℚ_[p]) :=
  (b.splitVp p).trans ((piVp p _).toLinearEquiv.trans
    (LinearEquiv.piCongrRight (fun _ => coord p)))


lemma coordinates_mat (u : End T) (x : T.Vp p) (i : ι) :
    b.coordinates p (u.onVp p x) i =
      ∑ j, (b.mat u i j) • b.coordinates p x j := by
  change coord p ((piπ (fun _ => Gm k) i).onVp p (b.splitVp p (u.onVp p x))) = _
  rw [splitVp_mat, ← LinearMap.comp_apply, ← onVp_comp, torusMap_π, torusChar_sum]
  change coord p (onVpAdd p _ _) = _
  simp only [map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply]
  rfl

def basis : Module.Basis ι ℚ_[p] (T.Vp p) := .ofEquivFun (b.coordinates p)

lemma repr (x : T.Vp p) (i : ι) : (b.basis p).repr x i = b.coordinates p x i :=
  Module.Basis.ofEquivFun_repr_apply ..

variable [DecidableEq ι]

lemma toMatrix_mat (u : End T) :
    LinearMap.toMatrix (b.basis p) (b.basis p) (onVpEnd p u) =
      (algebraMap ℚ ℚ_[p]).mapMatrix (TorusMatrix.rational (b.mat u)) := by
  ext i j
  rw [LinearMap.toMatrix_apply,repr,onVpEnd_apply,coordinates_mat]
  simp_rw [← repr]
  simp [TorusMatrix.rational, Finsupp.single_apply]

end Basis

variable (b : TorusBasis T ι)
include b in
lemma dim [T.IsSmooth] : T.dim = Fintype.card ι := by
  have h := dim_iso b.iso
  rw [dim_splitTorus,Nat.card_eq_fintype_card] at h
  exact (T.dim_bc _).symm.trans h

variable [Finite k] [T.FiniteType] [DecidableEq ι]

open TorusMatrix

lemma toMatrix_geo (p : Nat.Primes) [NeZero (p.val : k)] :
    LinearMap.toMatrix (b.basis p) (b.basis p) (T.ffGeo p) =
      (algebraMap ℚ ℚ_[p]).mapMatrix (geo (b.mat T.frob)) := by
  obtain ⟨n,hn,h⟩ := b.pow_matrix
  refine left_inv_eq_right_inv (a := LinearMap.toMatrix (b.basis p) (b.basis p)
    (onVpEnd p T.arith)) ?_ ?_
  · rw [← LinearMap.toMatrix_mul, ffGeo_mul_arith, LinearMap.toMatrix_one]
  · rw [toMatrix_mat,mul_eq_one_comm, ← map_mul]
    exact (congrArg _ (geo_mul Finite.one_lt_card hn h)).trans (map_one _)

lemma finiteFactor [T.IsSmooth] :
    T.FiniteFactor (geo (b.mat T.frob)).charpoly T.dim := by
  obtain ⟨n,hn,h⟩ := b.pow_matrix
  have hq : 1 < Nat.card k := Finite.one_lt_card
  constructor
  · intro p _
    rw [← LinearMap.charpoly_toMatrix _ (b.basis p), b.toMatrix_geo]
    exact Matrix.charpoly_map ..
  · exact fun hz => (weight hq hn h _ hz).imp_left Or.inr
  · rw [b.dim, b.pts_card]
    exact count hq hn h

  · intro p _
    change LinearMap.det (onVpEnd p T.arith) ^ 2 = _
    rw [← LinearMap.det_toMatrix (b.basis p), b.toMatrix_mat, b.dim]
    let f := algebraMap ℚ ℚ_[p]
    have hsq := congrArg (fun x => f (x^2)) (abs_det hq hn h)
    rw [sq_abs,map_pow,map_pow,map_pow,map_natCast, f.map_det] at hsq
    exact hsq
  · intro x m
    refine ⟨(rational (b.mat x) * geo (b.mat T.frob)^m).trace, fun p _ => ?_⟩
    rw [LinearMap.trace_eq_matrix_trace _ (b.basis p),LinearMap.toMatrix_mul,
      ← LinearMap.toMatrix_pow,b.toMatrix_mat,b.toMatrix_geo, ← map_pow, ← map_mul]
    unfold Matrix.trace
    rw [map_sum]; rfl

lemma finiteFactor_torus (T : GS k) [T.IsTorus] :
    ∃ P, T.FiniteFactor P T.dim := by
  obtain ⟨n,⟨b⟩⟩ := nonempty_some T
  exact ⟨_,b.finiteFactor⟩

end BSD.Common.GS.TorusBasis

namespace BSD.Common.GS

variable {k : Type} [Field k] [Finite k]
variable {G H I : GS k}

private lemma lang_app_comm (u : G ⟶ H) {R : Type} [CommRing R]
    (a : k →+* R) (x : G.pt a) :
    u.app a (G.lang.app a x) = H.lang.app a (u.app a x) :=
  congrArg (fun w => w.app a x) (lang_naturality u)

lemma SmoothExact.surjective_base [G.GeomConnected] [G.FiniteType] [G.Separated]
    {i : G ⟶ H} {j : H ⟶ I} (h : SmoothExact i j) :
    Function.Surjective (j.onPts k) := by
  have := h.isSmooth
  intro z
  let a := algebraMap k (AlgebraicClosure k)
  obtain ⟨y,hy⟩ := h.surjective_app a (I.map a rfl z)
  obtain ⟨x,hx⟩ := (h.exact a (H.lang.app a y)).mp (by
    rw [lang_app_comm, hy]
    exact sub_eq_zero.mpr ((I.frob_fixed_iff a _).mpr ⟨_,rfl⟩))
  obtain ⟨v,hv : G.lang.app a v = x⟩ := G.surjective_lang a x
  have e : H.lang.app a (y - i.app a v) = 0 := by
    rw [map_sub, ← lang_app_comm,hv,hx,sub_self]
  obtain ⟨w,hw⟩ := (H.frob_fixed_iff a _).mp (sub_eq_zero.mp e)
  refine ⟨w,I.map_injective_ff (ff_field a) rfl ?_⟩
  rw [← j.naturality, hw]
  change j.app a _ = _
  rw [map_sub,(h.exact a).apply_apply_eq_zero,sub_zero,hy]

lemma SmoothExact.finiteFactor
    [G.GeomConnected] [G.IsSmooth] [G.FiniteType] [G.Separated]
    [H.IsSmooth] [H.FiniteType] [I.IsSmooth] [I.FiniteType]
    {i : G ⟶ H} {j : H ⟶ I} (h : SmoothExact i j)
    (zero : ∀ f : G ⟶ I, f = 0)
    {P Q : ℚ[X]} {a b : ℕ} (hP : G.FiniteFactor P a) (hQ : I.FiniteFactor Q b) :
    H.FiniteFactor (P*Q) (a+b) := by
  refine hP.mul hQ i j h.dim ?_ ?_ (fun p _ =>
    ⟨h.injective_onVp p,h.exact_onVp p,h.surjective_onVp p⟩)
  · have inj : Function.Injective (i.onPts k) := h.injective _
    have ex : Function.Exact (i.onPts k) (j.onPts k) := h.exact _
    rw [(j.onPts k).ker.card_eq_card_quotient_mul_card_addSubgroup,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ h.surjective_base).toEquiv,
      ex.addMonoidHom_ker_eq, ← Nat.card_congr (AddMonoidHom.ofInjective inj).toEquiv, mul_comm]
  · intro y
    obtain ⟨x,hx⟩ := h.fpqc.lift (i ≫ y) (zero _)
    obtain ⟨z,hz⟩ := h.fpqc.desc (y ≫ j) (zero _)
    exact ⟨x,z,hx,hz.symm⟩

open AlgebraicGeometry


section
omit [Finite k]

private lemma prodEx [G.IsSmooth] :
    SmoothExact (prodInl G H) (prodSnd G H) := by
  refine FpqcExact.smooth ⟨fun _ _ _ h => congrArg Prod.fst h, ?_, ?_⟩
  · exact fun _ x => ⟨fun h => ⟨x.1,Prod.ext rfl h.symm⟩, by rintro ⟨_,rfl⟩; rfl⟩
  · exact Sch.FpqcEpi.of_surjective (u := (prodSnd G H).space) (fun _ y => ⟨(0,y),rfl⟩)

private lemma sepAffine (G : GS k) [IsAffine G.scheme.left] :
    G.Separated :=
  ⟨G.model,(inferInstanceAs (IsSeparated G.scheme.hom))⟩

private lemma sepTorus (G : GS k) [G.IsTorus] : G.Separated := by
  obtain ⟨_,⟨b⟩⟩ := TorusBasis.nonempty_some G
  have := Separated.of_iso b.iso
  exact Separated.of_bc G (algebraMap k (AlgebraicClosure k))

private lemma dimZero [H.IsSmooth] [H.GeomConnected] [H.FiniteType]
    [IsAffine H.scheme.left] (h : H.dim = 0) :
    Nonempty (G.prod H ≅ G) := by
  have : IsFinite H.scheme.hom := (Sch.dim_zero_iff H.space).mp h
  have : H.IsAV := H.isAV_of_proper
  have z : prodInr G H = 0 := by
    rw [← Category.id_comp (prodInr G H), to_affine_zero (𝟙 H)]
    simp
  exact ⟨⟨prodFst G H,prodInl G H, by simpa [z] using prod_total G H, rfl⟩⟩


private lemma fromTorusKilled [G.IsTorus] [H.Separated] [H.FiniteType]
    {n : ℕ} (hn : n ≠ 0) (kill : n • 𝟙 H = 0) (f : G ⟶ H) : f = 0 := by
  let a := algebraMap k (AlgebraicClosure k)
  obtain ⟨_,⟨b⟩⟩ := TorusBasis.nonempty_some G
  have : NeZero n := ⟨hn⟩
  have ptsZero (x : G.pt a) : f.app a x = 0 := by
    choose y hy using fun i => Gm.smul_surjective _ n (b.pts x i)
    have e : n • b.pts.symm y = x := b.pts.injective (by
      rw [map_nsmul,AddEquiv.apply_symm_apply]
      exact funext hy)
    rw [← e,map_nsmul]
    exact congrArg (fun z => z.app a (f.app a (b.pts.symm y))) kill
  apply bc_injective_ff (ff_field a)
  apply (forgetSpace (AlgebraicClosure k)).map_injective
  have := SmoothIntegral.reduced G.bar.scheme.hom
  exact Sch.hom_ext_ac (X := G.bar.space) (Y := H.bar.space) (fun x => ptsZero x)

end

private lemma finiteFactor_affine (G : GS k)
    [G.GeomConnected] [G.IsSmooth] [G.FiniteType]
    (ha : IsAffine G.scheme.left) :
    ∃ P d, G.FiniteFactor P d ∧ (d = G.dim → G.IsTorus) := by
  have pos : 0 < ringChar k := (CharP.char_is_prime k _).pos
  obtain ⟨T,U,_,_,_,_,ua,⟨m,kill⟩,⟨e⟩⟩ := exists_torus_prod pos G ha
  have := sepTorus T
  have := sepAffine U
  have h := (prodEx (G := T) (H := U)).iso_middle e.symm
  obtain ⟨_,hT⟩ := TorusBasis.finiteFactor_torus T
  have nz := pow_ne_zero m pos.ne'
  have hU := finiteFactor_killed nz kill (card_points_unipotent U ua ⟨m,kill⟩)
  refine ⟨_,_,h.finiteFactor (fromTorusKilled nz kill) hT hU,fun eq => ?_⟩
  obtain ⟨u⟩ := dimZero (G := T) (H := U) (add_left_cancel (eq.trans h.dim)).symm
  exact IsTorus.of_iso (e ≪≫ u)

theorem finiteCalculation (G : GS k)
    [G.GeomConnected] [G.IsSmooth] [G.FiniteType] :
    ∃ P d, G.FiniteFactor P d ∧ (d = G.dim → G.IsSemiAV) := by
  obtain ⟨L,A,i,p,_,_,la,h,zero⟩ := G.exists_chevalley
  have := sepAffine L
  have := h.isSmooth
  obtain ⟨_,_,hL,t⟩ := finiteFactor_affine L la
  obtain ⟨w⟩ := nonempty_avWeil A.toGS

  refine ⟨_,_,h.finiteFactor zero hL w.finiteFactor, fun eq => ?_⟩
  have := t (add_right_cancel (eq.trans h.dim))
  exact h.isSemiAV

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer

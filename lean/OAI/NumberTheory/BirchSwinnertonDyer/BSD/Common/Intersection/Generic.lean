module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.Embedding.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.AmpleBiext
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Frobenius

/-!
# Degree and positivity on abelian varieties

Evaluation at the generic point. An AV has an embedding as in `Embedding/System.lean`
from an ample biextension. The corresponding linear system evaluated at the
generic point is full; evaluated after a nonzero endomorphism it has positive
integral degree (against any fixed full system; over an algebraically closed
base), and volume computes generic degree up to scaling for dominant endomorphisms.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open Polynomial

namespace BSD.Common.Intersection

variable {K : Type} [Field K]

namespace Embedding

theorem nonempty (A : GS K) [A.IsAV] : Nonempty (Embedding A) := by
  obtain ⟨P,n,-,m,s,h⟩ := AV.exists_biext_ample ⟨A,inferInstance⟩
  exact ⟨⟨P,n,m,s,h⟩⟩

variable {A B : GS K} [AlgebraicGeometry.IsIntegral A.scheme.left]

variable (A)

abbrev generic := (A.space.eta : A.pts A.space.ff)

variable {A}

lemma full (e : Embedding A) : (e.system (generic A)).Full := by
  let L := IntermediateField.adjoin K (e.system (generic A)).ratios
  obtain ⟨b,h⟩ := e.descends (generic A) L (IntermediateField.subset_adjoin _ _)
  have hs : A.space.support b = genericPoint _ := by
    rw [← A.space.support_eta, ← Sch.support_map (X := A.space) L.val.toRingHom L.val.comp_algebraMap b]
    exact congrArg _ h
  have gen : A.space.Generic b := by
    intro x
    rw [Subsingleton.elim x (IsLocalRing.closedPoint L)]
    exact hs
  obtain ⟨i,rfl⟩ := gen.exists_mapPts_eta
  have eq : L.val.comp i = .id K A.space.ff := by
    apply A.space.eta_inj'
    rw [← Sch.mapPts_mapPts, Sch.mapPts_id]
    exact h
  refine top_unique (fun x _ => ?_)
  have hx : (i x : A.space.ff) = x := DFunLike.congr_fun eq x
  rw [← hx]
  exact (i x).prop

lemma exists_trans_ratio [IsAlgClosed K] [IsSeparated B.scheme.hom]
    (e : Embedding B) {u : A ⟶ B} (hu : u ≠ 0) :
    ∃ x ∈ (e.system (u.onPts _ (generic A))).ratios, Transcendental K x := by
  by_contra! hn
  let L : IntermediateField K A.space.ff := ⊥
  obtain ⟨b,h⟩ := e.descends (u.onPts _ (generic A)) L (fun x hx =>
    (show IsAlgebraic K x from not_not.mp (hn x hx)).isIntegral.mem_intermediateField_of_minpoly_splits
      ((IsAlgClosed.splits _).map _))
  let j := (IntermediateField.botEquiv K A.space.ff).toAlgHom
  let c := B.mapPts j b
  have hc : B.mapPts (Algebra.ofId K A.space.ff) c = u.onPts _ (generic A) := by
    rw [← h]
    unfold c
    rw [GS.mapPts_mapPts]
    congr 2
    ext x
    obtain ⟨y,e⟩ := x.prop
    have ey : algebraMap K L y = x := Subtype.ext e
    rw [← ey,AlgHom.commutes,AlgHom.commutes]
  let v : A.space ⟶ B.space := {
    app i _ := B.map i rfl c
    naturality i h x := (B.map_map_eq h _).symm
  }
  have eq : v = u.space := Sch.hom_ext_eta hc
  have ec : c = 0 := by
    have w := congrArg (fun v => v.onPts K (0 : A.pts K)) eq
    change B.map (.id K) _ c = u.onPts K 0 at w
    rwa [B.map_id,map_zero] at w
  apply hu
  refine GS.hom_ext (fun i x => ?_)
  change u.space.app i x = (0 : B.pt i)
  rw [← eq]
  change B.map _ _ c = 0
  rw [ec,map_zero]

end Embedding

lemma avIntegral (A : GS K) [A.IsAV] : AlgebraicGeometry.IsIntegral A.scheme.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton A.scheme.hom

attribute [local instance] avIntegral

namespace Embedding

variable {A B : GS K} [A.IsAV] [B.IsAV]

lemma trdim_ff (A : GS K) [A.IsAV] : trdim K A.space.ff = A.dim := by
  rw [trdim,A.space.dim_eq_trdeg.2,Cardinal.toNat_natCast]

section

variable (e : Embedding B) (U : LinSys K A.space.ff)

def height (u : A ⟶ B) : ℕ :=
  U.degree (e.system (u.onPts _ (generic A)))

lemma height_para (u v : A ⟶ B) :
    e.height U (u+v) + e.height U (u-v) = 2*(e.height U u + e.height U v) :=
  e.degree_para U _ _

lemma height_pos [IsAlgClosed K] (h : U.Full) {u : A ⟶ B} (hu : u ≠ 0) :
    0 < e.height U u :=
  let ⟨_,hx,ht⟩ := e.exists_trans_ratio hu
  h.degree_pos hx ht

end

private lemma exists_positive_quad_ac (A B : GS K) [A.IsAV] [B.IsAV] [IsAlgClosed K] :
    ∃ q : (A ⟶ B) → ℕ,
      (∀ f g, q (f+g) + q (f-g) = 2*(q f+q g)) ∧ (∀ f, f ≠ 0 → 0 < q f) := by
  obtain ⟨e⟩ := nonempty B
  obtain ⟨s⟩ := nonempty A
  exact ⟨e.height (s.system (generic A)), e.height_para _, fun _ => e.height_pos _ s.full⟩

lemma exists_positive_quad (A B : GS K) [A.IsAV] [B.IsAV] :
    ∃ q : (A ⟶ B) → ℕ,
      (∀ f g, q (f+g) + q (f-g) = 2*(q f+q g)) ∧ (∀ f, f ≠ 0 → 0 < q f) := by
  let i := algebraMap K (AlgebraicClosure K)
  obtain ⟨q,h,p⟩ := exists_positive_quad_ac (A.bc i) (B.bc i)
  exact ⟨fun f => q (f.bc i), fun f g => h (f.bc i) (g.bc i),
    fun f u => p _ (fun v => u (GS.bc_injective_ff (ff_field i) v))⟩

section Volume

private lemma vol_map (u : A ⟶ B) [IsDominant u.space.scheme.left] (h : A.dim ≤ B.dim)
    {C : GS K} (e : Embedding C) (c : C.pts B.space.ff) :
    (e.system (C.mapPts u.space.ffMap c)).vol =
      u.space.genericDegree * (e.system c).vol := by
  let := u.space.ffMap.toRingHom.toAlgebra
  have : IsScalarTower K B.space.ff A.space.ff :=
    .of_algebraMap_eq' u.space.ffMap.comp_algebraMap.symm
  have : Module.Finite B.space.ff A.space.ff := u.space.ffMap_finite_of_dim h
  exact e.vol_system_map A.space.ff c

variable (e : Embedding A)

/-- Normalized volume of the image of η. -/
def deg (u : End A) : ℚ :=
  (e.system (u.onPts _ (generic A))).vol / (e.system (generic A)).vol

lemma deg_one : e.deg 1 = 1 :=
  div_self e.full.vol_pos.ne'

lemma deg_mul_aux (u v : End A) [IsDominant u.space.scheme.left] :
    e.deg (v * u) = e.deg v * u.space.genericDegree := by
  unfold deg
  change (e.system (v.onPts _ (u.onPts _ (generic A)))).vol / _ = _
  have eq : A.mapPts u.space.ffMap (generic A) = u.onPts _ (generic A) :=
    u.space.map_ffMap
  rw [← eq, v.onPts_mapPts, vol_map u le_rfl]
  ring

lemma deg_eq (u : End A) [IsDominant u.space.scheme.left] :
    e.deg u = u.space.genericDegree := by
  simpa only [one_mul, e.deg_one] using e.deg_mul_aux u 1

lemma deg_mul (u v : End A) [IsDominant u.space.scheme.left] :
    e.deg (v * u) = e.deg v * e.deg u := by rw [e.deg_mul_aux, e.deg_eq u]

lemma deg_neg (u : End A) : e.deg (-u) = e.deg u := by
  unfold deg
  rw [← e.vol_neg (u.onPts _ (generic A))]
  rfl

lemma deg_nsmul (n : ℕ) :
    e.deg (n • (1 : End A)) = (n:ℚ) ^ (2*A.dim) := by
  rw [deg, div_eq_iff e.full.vol_pos.ne', ← trdim_ff A, ← e.vol_nsmul]
  rfl

lemma deg_intCast (m : ℤ) : e.deg m = (m:ℚ) ^ (2*A.dim) := by
  cases m with
  | ofNat n => simpa only [nsmul_one,Int.ofNat_eq_natCast,Int.cast_natCast] using e.deg_nsmul n
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega, Int.cast_neg, Int.cast_neg, e.deg_neg,
      (even_two_mul _).neg_pow]
    simpa only [nsmul_one,Int.cast_natCast] using e.deg_nsmul (n+1)

lemma genericDegree_nsmul (A : GS K) [A.IsAV] (n : ℕ)
    [h : IsDominant (n • (𝟙 A : A ⟶ A)).space.scheme.left] :
    (n • (𝟙 A : A ⟶ A)).space.genericDegree = n ^ (2*A.dim) := by
  obtain ⟨e⟩ := nonempty A
  have : IsDominant (n • (1 : End A)).space.scheme.left := h
  have eq := e.deg_eq (n • (1 : End A))
  rw [e.deg_nsmul] at eq
  exact_mod_cast eq.symm

lemma exists_poly (u : End A) :
    ∃ P : ℚ[X], P.Monic ∧ P.natDegree = 2*A.dim ∧
      ∀ t : ℤ, P.eval (t : ℚ) = e.deg (t - u) := by
  have pv := e.poly_vol (-(u.onPts _ (generic A))) (generic A)
  rw [trdim_ff] at pv
  obtain ⟨P,hP,c,v⟩ := pv
  let Q := P * C (e.system (generic A)).vol⁻¹
  have le : Q.natDegree ≤ 2*A.dim := natDegree_mul_le.trans (by simpa)
  have top : Q.coeff (2*A.dim) = 1 := by
    unfold Q
    rw [coeff_mul_C, c, mul_inv_cancel₀ e.full.vol_pos.ne']
  refine ⟨Q,monic_of_natDegree_le_of_coeff_eq_one _ le top,
    natDegree_eq_of_le_of_coeff_ne_zero le (top.symm ▸ one_ne_zero),fun t => ?_⟩
  unfold Q
  rw [eval_mul, eval_C, ← v, deg, div_eq_mul_inv,
    ← zsmul_one (R := End A), sub_eq_add_neg, add_comm]
  rfl

end Volume

section Finite

variable [Finite K] (e : Embedding A)

omit [A.IsAV] in
lemma coord_frob {F : Type} [Field F] (i : K →+* F) (a : A.pt i) :
    ∃ r : Fˣ, ∀ j, e.coord (A.frob.app i a) j = r * e.coord a j ^ Nat.card K := by
  have h := e.coord_map (a := a) (b := A.frob.app i a) (qfrob i) (qfrob_comp i) rfl
  simp only [qfrob_apply] at h
  exact ⟨_,h⟩

lemma degree_frob : e.deg A.frob = (Nat.card K : ℚ)^A.dim := by
  obtain ⟨r,h⟩ := e.coord_frob _ (generic A)
  rw [deg, div_eq_iff e.full.vol_pos.ne', ← trdim_ff A, ← LinSys.vol_pow]
  apply LinSys.vol_eq_of_cl
  rw [map_pow]
  exact e.cl_of_coord _ _ r _ h

lemma height_frob {L : Type} [Field L] (i : K →+* L) (f : End A)
    (U : LinSys L (A.bc i).space.ff) :
    (e.bc i).height U ((f ≫ A.frob).bc i) =
      Nat.card K * (e.bc i).height U (f.bc i) := by
  rw [height, height, ← LinSys.degree_pow]
  apply LinSys.degree_eq_of_cl
  rw [map_pow]
  obtain ⟨r,h⟩ := e.coord_frob ((algebraMap L _).comp i)
    ((f.bc i).onPts _ (generic (A.bc i)))
  exact (e.bc i).cl_of_coord _ _ r _ h

lemma exists_height_frob (A : GS K) [A.IsAV] :
    ∃ q : End A → ℕ,
      (∀ f g, q (f+g) + q (f-g) = 2*(q f+q g)) ∧
      (∀ f, f ≠ 0 → 0 < q f) ∧
      ∀ f, q (f ≫ A.frob) = Nat.card K * q f := by
  let i := algebraMap K (AlgebraicClosure K)
  obtain ⟨e⟩ := nonempty A
  let s := e.bc i
  let U := s.system (generic (A.bc i))
  refine ⟨fun f => s.height U (f.bc i),fun f g => s.height_para U (f.bc i) (g.bc i),?_,
    fun f => e.height_frob i f U⟩
  intro f h
  exact s.height_pos U s.full (fun g => h (GS.bc_injective_ff (ff_field i) g))

end Finite

end Embedding

end BSD.Common.Intersection

end OAI.NumberTheory.BirchSwinnertonDyer

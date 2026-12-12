module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.NodeResidue
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.GaussManin

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Collision formula

Log-normal derivative: on classes it is nodeClass ∘ R.
Same for the tangential speed derivative.
-/
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)
open Geometry

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M) {p : B.H.Pt} (e : Edge p)
include h e

variable {i : Option ι}

lemma node_vane (m : i = none ∨ i = some G.u) :
    (L.logDirection i).map (lmap p.toRingHom) = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [logDirection, Matrix.map_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,
    map_mul,lmap_C,lmap_toLaurent]
  change _ * toLaurent ((L.rack p).num (some i) a b) = 0
  rcases m with rfl|rfl
  · rw [show p.toRingHom (fac B none) = 0 from e,map_zero,zero_mul]
  · rw [h.speed p e,Matrix.zero_apply,map_zero,mul_zero]

lemma node_drift (m : i = none ∨ i = some G.u) :
    lmap p.toRingHom (drift B i L.laurentComplex.g) = 0 := by
  apply cf_ext; intro j
  rw [map_zero,cf_lmap,cf_drift,map_mul]
  rcases m with rfl|rfl
  · rw [show p.toRingHom (fac B none) = 0 from e,zero_mul]
  · apply mul_eq_zero_of_right
    rw [show L.laurentComplex.g = G.poly.toLaurent from rfl,cf_toLaurent']
    split
    · exact h.geom.static' _ _ e
    · simp

lemma node_wind (m : i = none ∨ i = some G.u) (j : G.Index n) :
    (L.page p).g • wet p (L.wind i (low j)) =
      (L.page p).MD (((G.k i).map p.toRingHom).toLaurent • low j) := by
  rw [← wet_g,h.wind_eq,weightedFormDerivative,weightedSectionDerivative_eq,low,drift_peg,smul_zero,zero_add,wet,
    map_add,map_sub,carry_mulVec,h.node_vane e m,zero_mulVec,carry_smul,
    h.node_drift e m,zero_smul,sub_zero,zero_add,LaurentComplex.map_MD,map_laurentComplex,carry_smul,
    puff,lmap_toLaurent,carry_peg]

lemma node_col (m : i = none ∨ i = some G.u) (c : ℂ)
    (s : G.Scaling p (c • (G.k i).map p.toRingHom)) (j : G.Index n) :
    c • ((L.gaussManinMatrix i).map p).col j =
      h.nodeClass p (G.R n p *ᵥ Pi.single j 1) := by
  obtain ⟨t,q,z⟩ := s
  let r := t.toLaurent * T (-1)
  have kr : (L.page p).g * r = c • ((G.k i).map p.toRingHom).toLaurent := by
    rw [page_g]
    dsimp only [r]
    rw [← mul_assoc,← map_mul,← q,map_mul,toLaurent_X,mul_assoc,← T_add,
      add_neg_cancel,T_zero,mul_one,_root_.Polynomial.smul_eq_C_mul,map_mul,
      toLaurent_C,LaurentPolynomial.smul_eq_C_mul]
  have d : c • wet p (L.wind i (low j)) = (L.page p).D (r • low j) := by
    have gn : (L.page p).g ≠ 0 := by
      rw [page_g]; exact (map_ne_zero_iff _ toLaurent_injective).mpr (h.monic p).ne_zero
    suffices (L.page p).g • (c • wet p (L.wind i (low j))) =
        (L.page p).g • (L.page p).D (r • low j) from
      funext fun a => mul_left_cancel₀ gn (congrFun this a)
    rw [smul_comm,h.node_wind e m j,← LaurentComplex.MD_g,smul_smul,kr,smul_assoc,← map_smul]
  have lo : Lo r (-1) := (Bound.toLaurent _).mul (Bound.T _)
  have z' : cf (-1) r = G.gap p := by
    rw [show r = t.toLaurent * T (-1) from rfl,cf_mul_T]
    exact (cf_toLaurent 0 _).trans z
  have u : (L.page p).cl (low j) = Pi.single j 1 := by
    simpa [low] using (h.reg p).cl_pack (Pi.single j 1)
  rw [h.gaussManinMatrix_col,← (h.reg p).cl_smul,d,h.nodeClass_of ((low_plus j).scale lo),← u,
    h.R_class e]
  rw [← z']; exact congrArg _ (piece_smul lo (low_plus j))

lemma node_mv (m : i = none ∨ i = some G.u) (c : ℂ)
    (s : G.Scaling p (c • (G.k i).map p.toRingHom)) (v) :
    (c • (L.gaussManinMatrix i).map p) *ᵥ v = h.nodeClass p (G.R n p *ᵥ v) := by
  have r : v = ∑ j, v j • Pi.single j (1 : ℂ) := by
    funext k; simp [Finset.sum_apply,Pi.single_apply]
  rw [r, mulVec_sum, mulVec_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_smul,mulVec_smul,map_smul,smul_mulVec,mulVec_single_one]
  rw [← h.node_col e m c s]

lemma residueCollision (v) :
    (L.gaussManinMatrix none).map p *ᵥ v = h.nodeClass p (G.R n p *ᵥ v) := by
  simpa using h.node_mv e (.inl rfl) 1
    (by rw [one_smul]; exact h.geom.scaling p e) v

lemma residueCollision_speed :
    B.coord p (some G.u) • (L.gaussManinMatrix (some G.u)).map p = (L.gaussManinMatrix none).map p := by
  apply Matrix.ext_of_mulVec_single
  intro
  rw [h.node_mv e (.inr rfl) _ (h.geom.speed p e),h.residueCollision e]

lemma residueCollision_ker :
    LinearMap.ker (G.R n p).mulVecLin =
      LinearMap.ker ((L.gaussManinMatrix none).map p).mulVecLin := by
  ext v
  change _ *ᵥ v = 0 ↔ _ *ᵥ v = 0
  rw [h.residueCollision e,map_eq_zero_iff _ (h.nodeClass_inj e)]

lemma residueCollision_comm :
    G.R n p * (L.gaussManinMatrix none).map p = L.A p * G.R n p := by
  apply Matrix.ext_of_mulVec_single
  intro
  rw [← mulVec_mulVec,h.residueCollision e,h.R_nodeClass e,mulVec_mulVec]

lemma residueCollision_pow (k : ℕ) :
    G.R n p * ((L.gaussManinMatrix none).map p)^k = (L.A p)^k * G.R n p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← Matrix.mul_assoc,ih,Matrix.mul_assoc,h.residueCollision_comm e,pow_succ,Matrix.mul_assoc]

lemma residueCollision_nil : IsNilpotent ((L.gaussManinMatrix none).map p) := by
  obtain ⟨k,n⟩ := (h.double p e).2
  refine ⟨k+1,Matrix.ext_of_mulVec_single fun _ => ?_⟩
  rw [pow_succ',← mulVec_mulVec,h.residueCollision e,mulVec_mulVec,h.residueCollision_pow e,
    n,Matrix.zero_mul,zero_mulVec,map_zero,zero_mulVec]

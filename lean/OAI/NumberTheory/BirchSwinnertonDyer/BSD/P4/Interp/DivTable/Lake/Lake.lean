module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Group
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeries.Bound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeries.Compose
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ample
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Interpolation
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.PowerSeries.WellKnown


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivTable
open BSD.Common PowerSeries
namespace Lake

section Geometry
open LineBundle

variable {K : Type} [Field K] {Y : Curve K} {L : LineBundle Y.toSch}
  {s t : L.Section} {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

-- Compare also Presents.descend in `OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/Album.lean`.
lemma descend (h : L.IsAmpleClosed) {φ : A →ₐ[K] B} (hφ : Function.Injective φ)
    {v : L.Total (algebraMap K B)} (hv : v.coord s = 1)
    (hr : ∀ (d : ℕ) (y : (L ^ d).Section), v.read y ∈ φ.range) :
    ∃ u : L.Total (algebraMap K A), L.mapTotal φ φ.comp_algebraMap u = v := by
  obtain ⟨d, hd, hd'⟩ := h
  obtain ⟨n, a, ha⟩ := hd'.exists_separates
  let b : Option (Fin n) → (L ^ d).Section := fun i => i.elim (s.pow d) a
  have := hd'.isProper
  have hb := (ha.of_subset b (fun i => ⟨some i, rfl⟩)).presents
  choose z hz using fun i => hr d (b i)
  change ∀ i, (φ : A →+* B) (z i) = _ at hz
  change Function.Injective (φ : A →+* B) at hφ
  have hz1 : z none = 1 := hφ <| by
    rw [hz, map_one]
    change v.read (s.pow d) = _
    rw [Total.read_pow, hv, one_pow]
  have hg : Ideal.span (Set.range z) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨_, hz1⟩)
  obtain ⟨w, hw⟩ := (hb.lift (f := algebraMap K A) z hg (fun p hp => hφ (by
    rw [map_zero, MvPolynomial.hom_eval₂, φ.comp_algebraMap]
    simp_rw [hz]
    exact hb.vanishes (v.pow d) p hp))).exists
  have hs : s.SpansAt w.point := by
    rw [← s.contains_basicOpen, ← s.basicOpen_pow_pos _ hd]
    apply (LineMod.Generates.iff_coord w.frame).mpr
    change IsUnit (w.coord (b none))
    rw [congrFun hw none, hz1]; exact isUnit_one
  have hw' : (L ^ d).mapTotal φ φ.comp_algebraMap w = v.pow d :=
    hb.ext _ _ (fun i => by rw [mapTotal_coord, congrFun hw i, hz]; rfl)
  refine ⟨hs.total, total_ext (congrArg (·.point) hw') ?_ hv⟩
  rw [mapTotal_coord, hs.coord, map_one]

lemma arc_unique {u v : L.Total (C (R := K))}
    (hu : u.coord s = 1) (hv : v.coord s = 1)
    (t : L.Section) (ht : v.coord t = u.coord t) (hr : (u.coord t).coeff 1 ≠ 0)
    (hp : Y.center u.point = Y.center v.point) :
    v = u := by
  have := Y.smooth_dim_curve
  have hreg := (Sch.regularArc_ga _).mpr hr
  have h : Y.RegularArc u.point := by
    intro hf
    let u₀ := L.mapTotal C rfl (L.mapTotal constantCoeff constantCoeff_comp_C u)
    let q := Ideal.Quotient.mk (Ideal.span {(X : K⟦X⟧)^2})
    have h0 : u₀.coord s = 1 := by simp [u₀, hu]
    have he : L.mapTotal q rfl u = L.mapTotal q rfl u₀ :=
      total_ext hf (by rw [mapTotal_coord, hu, map_one]) (by rw [mapTotal_coord, h0, map_one])
    have := congrArg (·.coord t) he
    simp only [u₀, mapTotal_coord] at this
    exact hreg this
  obtain ⟨x, ⟨hx, hx'⟩, -⟩ := h.solve _ hp
  have e : L.mapTotal (Sch.changeVar hx) (Sch.changeVar hx).comp_algebraMap u = v :=
    total_ext hx' (by rw [mapTotal_coord, hu, map_one]) hv
  have ex : Sch.changeVar hx (u.coord t) = u.coord t := by
    rw [← e, mapTotal_coord] at ht
    exact ht
  obtain ⟨y, ⟨hy, hy'⟩, -⟩ := h.solve _ rfl
  have e' : L.mapTotal (Sch.changeVar hy) (Sch.changeVar hy).comp_algebraMap u = u :=
    total_ext hy' (by rw [mapTotal_coord, hu, map_one]) hu
  have ey := congrArg (·.coord t) e'
  rw [mapTotal_coord] at ey
  obtain rfl : x = y := (Sch.solve_regular hreg rfl).unique ⟨_, ex⟩ ⟨hy, ey⟩
  exact e.symm.trans e'

lemma sample_full (h : L.IsAmpleClosed) {I : Type} [Fintype I]
    (u : I → L.Total (algebraMap K K)) (hi : Function.Injective (fun i => (u i).point))
    (b : I → K) :
    ∃ (n : ℕ) (y : (L ^ n).Section), ∀ i, (u i).read y = b i := by
  obtain ⟨n, -, hn⟩ := h
  obtain ⟨_, _, hs⟩ := hn.exists_separates
  obtain ⟨y, hy⟩ := LinearMap.range_eq_top.mp
    (hs.sample_peak _ hi (fun i => ((u i).pow n).frame) _ le_rfl) b
  refine ⟨_, _, fun i => (u i).read_powMul y |>.trans ?_⟩
  exact congrFun hy i

end Geometry

open BSD.P2 LineBundle
open scoped Matrix Classical
variable {T : Tower} {U : DivTable T} {n : ℕ+}

section Reads
variable {K : Type} [Field K] (σ : AlgebraicClosure ℚ →+* K)
  {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

lemma ample : ((T.line n).bc σ).IsAmpleClosed :=
  (ample_of_degree_pos (T.degree_line_pos n)).bc σ

/-- Evaluation at one branch. -/
structure Row (t : A) (q : U.Gen n → A)
    (u : ((T.line n).bc σ).Total (algebraMap K A)) : Prop where
  fixed : u.coord ((T.liftSection n T.R).bc σ) = 1
  fiber : u.coord ((U.sec n).bc σ) = t
  read (g : U.Gen n) : u.read (((U.data n).split g).bc σ) = q g

def Reads (t : A) (M : Matrix (U.Gen n) (U.Gen n) A) : Prop :=
  ∀ i, ∃ u, Row σ t (M i) u

variable {σ} {t : A} {q : U.Gen n → A} {M : Matrix (U.Gen n) (U.Gen n) A}

lemma Row.on {u : ((T.line n).bc σ).Total (algebraMap K A)} (h : Row σ t q u)
    {d : ℕ} (z : U.Mon n d → K) :
    u.read (U.sections σ z) = ∑ m, z m • (q m.1.gen * t ^ m.1.x) := by
  simp only [sections, GPencilData.sectionsBC_apply, map_sum, Total.read_smul,
    GPencilData.basisBC_apply, Total.read_bc, GPencilData.read_basis]
  refine Finset.sum_congr rfl fun m _ => ?_
  change _ * ((u.read (((U.data n).split _).bc σ) * u.coord ((U.sec n).bc σ) ^ _) *
    u.coord ((T.liftSection n T.R).bc σ) ^ _) = _
  rw [h.fixed, one_pow, mul_one, h.fiber, h.read, Algebra.smul_def]

lemma Reads.map (h : Reads σ t M) (φ : A →ₐ[K] B) :
    Reads σ (φ t) (M.map φ) := by
  intro i
  obtain ⟨u, hu⟩ := h i
  exact ⟨((T.line n).bc σ).mapTotal φ φ.comp_algebraMap u,
    by rw [mapTotal_coord, hu.fixed, map_one],
    by rw [mapTotal_coord, hu.fiber]; rfl,
    fun g => by rw [Total.map_read, hu.read]; rfl⟩

lemma reads_descend {φ : A →ₐ[K] B} (hφ : Function.Injective φ)
    (h : Reads σ (φ t) (M.map φ)) : Reads σ t M := by
  intro i
  obtain ⟨v, hv⟩ := h i
  obtain ⟨u, rfl⟩ := descend (Y := (T.X n).bc σ) (ample σ) hφ hv.fixed (fun d y => by
    obtain ⟨z, rfl⟩ := (U.sections σ).surjective y
    rw [hv.on]
    refine sum_mem fun m _ => φ.range.smul_mem ?_ _
    rw [Matrix.map_apply]
    exact φ.range.mul_mem ⟨_, rfl⟩ (φ.range.pow_mem ⟨_, rfl⟩ _))
  obtain ⟨hs, ht, hg⟩ := hv
  simp only [mapTotal_coord, Total.map_read] at hs ht hg
  exact ⟨u, hφ (hs.trans (map_one _).symm), hφ ht, fun g => hφ (hg g)⟩

lemma Reads.specialize {x : K⟦X⟧} {W : Matrix (U.Gen n) (U.Gen n) K⟦X⟧}
    (h : Reads σ x W) (hx : x.coeff 1 ≠ 0) (hW : Function.Injective (fun i => W i)) :
    constantCoeff W.det ≠ 0 := by
  choose u hu using h
  let v (i) := ((T.line n).bc σ).mapTotal constantCoeff constantCoeff_comp_C (u i)
  have hi : Function.Injective (fun i => (v i).point) := by
    intro i j hij
    have e : u j = u i := arc_unique (Y := (T.X n).bc σ) (hu i).fixed (hu j).fixed _
      ((hu j).fiber.trans (hu i).fiber.symm) ((congrArg (coeff 1) (hu i).fiber).trans_ne hx) hij
    exact hW (funext fun g => by dsimp only; rw [← (hu i).read, ← (hu j).read, e])
  rw [RingHom.map_det, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit]
  intro b
  obtain ⟨d, y, hy⟩ := sample_full (Y := (T.X n).bc σ) (ample σ) v hi b
  obtain ⟨z, rfl⟩ := (U.sections σ).surjective y
  refine ⟨∑ m, Pi.single m.1.gen (z m * constantCoeff x ^ m.1.x), ?_⟩
  funext i
  rw [Matrix.mulVec_sum, Finset.sum_apply, ← hy]
  dsimp only [v]
  rw [Total.map_read, (hu i).on, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mulVec_single, Algebra.smul_def, map_mul, map_mul, map_pow]
  change constantCoeff (W i _) * _ = constantCoeff (C _) * _
  rw [constantCoeff_C, MulOpposite.unop_op]
  ring
end Reads

section Vand
variable {K : Type} [Field K]

lemma regroup_at (f : K⟦X⟧) {y : K⟦X⟧} (hy : HasSubst y) {e E : ℕ} (he : e ≠ 0)
    (hE : E ≠ 0) (h : y ^ e = X ^ E) :
    ∑ r : Fin e, y ^ r.val * expand E hE (group r f) = substAlgHom hy f := by
  calc
    _ = substAlgHom hy (∑ r : Fin e, X ^ r.val * expand e he (group r f)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, map_pow, substAlgHom_X, expand_apply, expand_apply, coe_substAlgHom,
        subst_comp_subst_apply (.X_pow he) hy, ← coe_substAlgHom hy]
      rw [map_pow, substAlgHom_X, h]
    _ = _ := by rw [regroup]

def vand {A : Type} [CommRing A] (y : U.Slice n → A) :
    Matrix (U.Gen n) (U.Gen n) A :=
  Matrix.of fun i j =>
    if (U.slot n j).1 = (U.slot n i).1 then y (U.slot n i) ^ (U.slot n j).2.val else 0

lemma vand_inj {A : Type} [CommRing A] [Nontrivial A] {y : U.Slice n → A}
    (hy : ∀ a, Function.Injective (fun i => y ⟨a, i⟩)) :
    Function.Injective (fun i => vand y i) := by
  intro i j hij
  apply (U.slot n).injective
  have hh (k : U.Slice n) :
      (if k.1 = (U.slot n i).1 then y (U.slot n i) ^ k.2.val else 0) =
      (if k.1 = (U.slot n j).1 then y (U.slot n j) ^ k.2.val else 0) := by
    obtain ⟨z, rfl⟩ := (U.slot n).surjective k
    exact congrFun hij z
  generalize U.slot n i = u, U.slot n j = v at hh ⊢
  obtain ⟨a, r⟩ := u
  obtain ⟨b, s⟩ := v
  have : a = b := by
    by_contra h
    simpa [h] using hh ⟨a, 0, a.pos⟩
  subst b
  suffices r = s by rw [this]
  by_cases h : 1 < a.mult
  · apply hy a
    simpa using hh ⟨a, 1, h⟩
  · exact Fin.ext (by omega)

lemma reads_formal (σ : AlgebraicClosure ℚ →+* K) {E : ℕ} (hE : E ≠ 0)
    {y : U.Slice n → K⟦X⟧} (hy : ∀ k, HasSubst (y k))
    (h : ∀ k, y k ^ k.1.mult = X ^ E) :
    Reads σ (X ^ E) (vand y * (U.Flocal σ n).map (expand E hE)) := by
  intro i
  let a := (U.slot n i).1
  let ψ := substAlgHom (R := K) (hy (U.slot n i))
  refine ⟨((T.line n).bc σ).mapTotal ψ ψ.comp_algebraMap (a.ev σ), ?_, ?_, fun g => ?_⟩
  · rw [mapTotal_coord, a.ev_R, map_one]
  · rw [mapTotal_coord, a.ev_sec, map_pow]
    exact (congrArg (· ^ a.mult) (substAlgHom_X (hy _))).trans (h _)
  · rw [Total.map_read, ← Index.jet_eq, a.jet_bc, Matrix.mul_apply]
    change ψ (map σ (a.gen U g)) = _
    symm
    calc
      _ = ∑ k : U.Slice n, (if k.1 = a then y (U.slot n i) ^ k.2.val else 0) *
          expand E hE (map σ (group k.2 (k.1.gen U g))) := (U.slot n).sum_comp _
      _ = _ := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
        · simp only [↓reduceIte, ← group_map]
          exact regroup_at _ _ a.pos.ne' _ (h _)
        · intro b _ hb; simp [hb]

lemma map_vand {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (φ : A →ₐ[K] B) (y : U.Slice n → A) :
    (vand y).map φ = vand (fun k => φ (y k)) := by
  ext i j
  simp [vand, apply_ite φ]

lemma Reads.test {σ : AlgebraicClosure ℚ →+* K}
    {x : K⟦X⟧} {F : Matrix (U.Gen n) (U.Gen n) K⟦X⟧} {y : U.Slice n → K⟦X⟧}
    (h : Reads σ x (vand y * F)) (hx : x.coeff 1 ≠ 0)
    (hy : ∀ a, Function.Injective (fun i => y ⟨a, i⟩))
    {p : Polynomial K} (hp : p ≠ 0) (eqn : Polynomial.aeval x p = F.det ^ 2) :
    p.eval (constantCoeff x) ≠ 0 := by
  have hd : F.det ≠ 0 := by
    intro hh
    have ha : IsAlgebraic K x := ⟨p, hp, by rw [eqn, hh, zero_pow (by decide)]⟩
    have hi : IsIntegral K (x - C (constantCoeff x)) :=
      ha.isIntegral.sub (isIntegral_algebraMap)
    have hn : x - C (constantCoeff x) ≠ 0 := sub_ne_zero.mpr (fun he => hx (by rw [he]; simp))
    have := ((hi.isUnit hn).map constantCoeff).ne_zero
    simp at this
  have hj : Function.Injective (fun i => (vand y * F) i) := by
    intro i j he
    change vand y i ᵥ* F = vand y j ᵥ* F at he
    have := congrArg (· ᵥ* F.adjugate) he
    simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul,
      Matrix.vecMul_one] at this
    exact vand_inj hy (smul_right_injective _ hd this)
  have hh := h.specialize hx hj
  rw [Matrix.det_mul, map_mul] at hh
  let φ : K⟦X⟧ →ₐ[K] K := { constantCoeff with commutes' := constantCoeff_C }
  change Polynomial.aeval (φ x) p ≠ _
  rw [Polynomial.aeval_algHom_apply, eqn, map_pow]
  exact pow_ne_zero _ (right_ne_zero_of_mul hh)

end Vand

section Turn
open DiskSeries hiding X
variable {K : Type} [NormedField K] {E : ℕ} {r q : ℝ}

lemma cheap {f : K⟦X⟧} (hf : Converges f r) (hE : E ≠ 0) (hq : q^E ≤ r) :
    Converges (expand E hE f) q := by
  refine converges_of_sparse_bound fun t ht ht' => ?_
  obtain ⟨B, hB⟩ := hf.exists_bound (pow_nonneg ht _) ((pow_lt_pow_left₀ ht' ht hE).trans_le hq)
  refine ⟨B, fun i => ?_⟩
  by_cases d : E ∣ i
  · obtain ⟨j, rfl⟩ := d
    rw [coeff_expand_mul, pow_mul]
    exact hB.norm_coeff_le_mul (pow_nonneg ht _) j
  · rw [coeff_expand_of_not_dvd _ _ _ d, norm_zero, zero_mul]
    exact hB.nonneg

variable [IsAlgClosed K] [CharZero K]

lemma spokes {x : K} (hn : x ≠ 0)
    (ψ : DiskSeries K q →ₐ[K] K⟦X⟧) (hψ : ψ DiskSeries.X = C x + X)
    (hE : E ≠ 0) (a : U.Index n) (ha : a.mult ∣ E) :
    ∃ y : Fin a.mult → DiskSeries K q, (∀ i, HasSubst (val (y i))) ∧
      (∀ i, val (y i) ^ a.mult = X ^ E) ∧ Function.Injective (fun i => ψ (y i)) := by
  obtain ⟨d, rfl⟩ := ha
  have : NeZero a.mult := ⟨a.pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K a.mult
  have hd : d ≠ 0 := right_ne_zero_of_mul hE
  refine ⟨fun i => algebraMap K _ (ζ ^ i.val) * DiskSeries.X ^ d,
    fun i => HasSubst.of_constantCoeff_zero ?_, fun i => ?_, ?_⟩
  · change constantCoeff _ = _
    simp [hd]
  · rw [map_mul, map_pow val, val_X, AlgHom.commutes, mul_pow, ← map_pow,
      ← pow_mul, mul_comm i.val, pow_mul, hζ.pow_eq_one, one_pow, map_one, one_mul,
      mul_comm a.mult, pow_mul]
  · intro i j e
    have e' := congrArg constantCoeff e
    simp [hψ, hn] at e'
    exact Fin.ext (hζ.pow_inj i.isLt j.isLt e')

lemma turn {σ : AlgebraicClosure ℚ →+* K}
    (h : ∀ i j, Converges (U.Flocal σ n i j) r) {p : Polynomial K} (hp : p ≠ 0)
    (eqn : Polynomial.aeval X p = (U.Flocal σ n).det ^ 2)
    (hE : E ≠ 0) (hd : ∀ a : U.Index n, a.mult ∣ E) (hq : q^E ≤ r)
    {x : K} (hn : x ≠ 0)
    (ψ : DiskSeries K q →ₐ[K] K⟦X⟧) (hψ : ψ DiskSeries.X = C x + X) :
    p.eval (x ^ E) ≠ 0 := by
  let D : Matrix (U.Gen n) (U.Gen n) (DiskSeries K q) :=
    Matrix.of fun i j => ⟨_, cheap (h i j) hE hq⟩
  have hD : D.map val = (U.Flocal σ n).map (expand E hE) := rfl
  have hdp : Polynomial.aeval (DiskSeries.X ^ E) p = D.det ^ 2 := by
    apply val_injective
    rw [← Polynomial.aeval_algHom_apply, map_pow, val_X, ← expand_X E hE,
      Polynomial.aeval_algHom_apply, eqn, map_pow, map_pow, AlgHom.map_det, AlgHom.map_det]
    rfl
  choose y hy hy' hy'' using fun a => spokes hn ψ hψ hE a (hd a)
  let z (k : U.Slice n) := y k.1 k.2
  have hr : Reads σ (DiskSeries.X ^ E) (vand z * D) := by
    apply reads_descend val_injective
    rw [Matrix.map_mul, map_vand, map_pow, val_X, hD]
    exact reads_formal σ hE (fun k => hy ..) (fun k => hy' ..)
  have hr' := hr.map ψ
  rw [Matrix.map_mul, map_vand] at hr'
  have hx : constantCoeff (ψ (DiskSeries.X ^ E)) = x ^ E := by simp [hψ]
  rw [← hx]
  apply hr'.test _ hy'' hp
  · rw [Polynomial.aeval_algHom_apply, hdp, map_pow, AlgHom.map_det]
    rfl
  · simp [hψ, coeff_one_pow, hE, hn]

open Topology
lemma roots [CompleteSpace K] {σ : AlgebraicClosure ℚ →+* K}
    (h : ∀ i j, Converges (U.Flocal σ n i j) r) {p : Polynomial K}
    (eqn : Polynomial.aeval X p = (U.Flocal σ n).det ^ 2)
    {b : K} (hb : b ≠ 0) (hlt : ‖b‖ < r) : p.eval b ≠ 0 := by
  have hp : p ≠ 0 := by
    rintro rfl
    exact pow_ne_zero _ (U.Flocal_det_ne σ n) (eqn.symm.trans (map_zero _))
  let e := ∏ a : U.Index n, a.mult
  have he : e ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun a _ => a.pos.ne')
  obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq b (Nat.pos_of_ne_zero he)
  have hx : x ≠ 0 := by rintro rfl; simp [he] at hb
  rw [norm_pow] at hlt
  obtain ⟨q, hq, hq'⟩ := (Filter.Eventually.and self_mem_nhdsWithin
    ((continuous_pow e).continuousAt.continuousWithinAt (gt_mem_nhds hlt)) :
    Filter.Eventually (fun y => y ∈ Set.Ioi ‖x‖ ∧ y ^ e < r) (𝓝[>] ‖x‖)).exists
  obtain ⟨t, ht, ht'⟩ := exists_between (Set.mem_Ioi.mp hq)
  have hs := sub_pos.mpr ht
  have lands : Lands (C x + X) (t - ‖x‖) t q :=
    ⟨hs, ((bound_C _ _).add (bound_X hs.le)).of_le (by linarith), ht'⟩
  exact turn h hp eqn he (fun a => Finset.dvd_prod_of_mem _ (Finset.mem_univ a))
    hq'.le hx lands.arc lands.arc_X
end Turn

open DiskSeries hiding X
variable {K : Type} [NormedField K] {r : ℝ}

lemma liner (hr : 0 < r) {a : K} (ha : r ≤ ‖a‖) :
    IsUnit (algebraMap K (DiskSeries K r) a - DiskSeries.X) := by
  let u := Units.mk0 a (norm_pos_iff.mp (hr.trans_le ha))
  have hc : Converges (invUnitsSub u) r := by
    refine converges_of_sparse_bound fun t ht ht' => ⟨‖a‖⁻¹, fun i => ?_⟩
    rw [coeff_invUnitsSub, one_divp, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, norm_inv,
      norm_pow]
    change (‖a‖ ^ (i+1))⁻¹ * t ^ i ≤ _
    have := hr.trans_le ha
    rw [pow_succ']
    field_simp
    exact pow_le_pow_left₀ ht (ht'.le.trans ha) i
  apply IsUnit.of_mul_eq_one_right ⟨_, hc⟩
  apply val_injective
  rw [map_mul, map_sub, map_one, AlgHom.commutes, val_X]
  exact invUnitsSub_mul_sub u

lemma unit_poly (hr : 0 < r) {p : Polynomial K} (hp : p.Splits)
    (h : ∀ a : K, ‖a‖ < r → p.eval a ≠ 0) :
    IsUnit (Polynomial.aeval (DiskSeries.X : DiskSeries K r) p) := by
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
    rcases hp with ⟨b, rfl⟩|⟨b, rfl⟩
    · rw [Polynomial.aeval_C]
      exact (isUnit_iff_ne_zero.mpr (by simpa using h 0 (by simpa))).map _
    · have hb : r ≤ ‖-b‖ := not_lt.mp (fun hb => (h _ hb) (by simp))
      rw [map_add, Polynomial.aeval_X, Polynomial.aeval_C]
      simpa using (liner hr hb).neg
  | one => simp
  | mul p q _ _ ip iq =>
    simp only [Polynomial.eval_mul, mul_ne_zero_iff] at h
    rw [map_mul]
    exact (ip (fun a ha => (h a ha).1)).mul (iq (fun a ha => (h a ha).2))

public theorem mirror [CompleteSpace K] [IsAlgClosed K]
    {σ : AlgebraicClosure ℚ →+* K} (hr : 0 < r)
    (h : ∀ i j, Converges (U.Flocal σ n i j) r)
    {p : Polynomial K} (hp : (p : K⟦X⟧) = (U.Flocal σ n).det ^ 2)
    (i j : U.Gen n) :
    Converges (map σ (U.V n i j)) r := by
  have : CharZero K := ⟨fun m n h => by
    have : (m : AlgebraicClosure ℚ) = n := σ.injective (by simpa)
    exact_mod_cast this⟩
  have hae : (Polynomial.aeval X : Polynomial K →ₐ[K] K⟦X⟧)
      = Polynomial.coeToPowerSeries.algHom K :=
    Polynomial.algHom_ext (by simp)
  have eqn : Polynomial.aeval X p = (U.Flocal σ n).det ^ 2 := by
    rw [hae]
    simpa using hp
  have h0 : p.eval 0 ≠ 0 := by
    have hu := (U.det_unit n).map (map σ)
    rw [RingHom.map_det] at hu
    have hu' : IsUnit (p : K⟦X⟧) := hp.symm ▸ hu.pow 2
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    simpa using (hu'.map constantCoeff).ne_zero
  have hu := unit_poly hr (IsAlgClosed.splits p) (fun a ha => by
    rcases eq_or_ne a 0 with rfl | hn
    · exact h0
    · exact roots h eqn hn ha)
  let D : Matrix (U.Gen n) (U.Gen n) (DiskSeries K r) :=
    Matrix.of fun i j => ⟨_, h i j⟩
  have hdp : D.det ^ 2 = Polynomial.aeval DiskSeries.X p := by
    apply val_injective
    rw [map_pow, AlgHom.map_det, ← Polynomial.aeval_algHom_apply, val_X, eqn]
    rfl
  rw [← hdp] at hu
  have hd : IsUnit D :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by simpa [sq] using hu)
  obtain ⟨B, hB⟩ := isUnit_iff_exists_inv.mp hd
  have hb : U.Flocal σ n * B.map val = 1 := by
    change D.map val * _ = 1
    rw [← Matrix.map_mul, hB, Matrix.map_one] <;> simp
  have hf : (U.V n).map (map σ) = B.map val :=
    left_inv_eq_right_inv (by rw [Flocal, ← Matrix.map_mul, V_F, Matrix.map_one] <;> simp) hb
  change Converges ((U.V n).map (map σ) i j) _
  rw [hf]
  exact (B i j).converges

end Lake
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivTable

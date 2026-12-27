module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends.Augment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Pair.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Unramified
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DPhi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction

/-!
# Periods on permutation modules

The center coordinate identifies D over Qp with coefficients over K.
This is compatible with crystalline Frobenius; in de Rham theory
the dot product is the trace pairing on K.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends
open Common Hodge Function _root_.CategoryTheory CategoryTheory Module
open scoped Site

variable {p : Nat.Primes} (K : Base p)

abbrev pr (i : Sites K) : Dual ℚ_[p] (P K) := LinearMap.proj i

private abbrev b : Basis (Sites K) ℚ_[p] (P K) := Pi.basisFun ..

private lemma coord (i) : (b K).coord i = pr K i := by rfl

private lemma gal_pr (g : Gp p) (x : Periods p (P K)) (i) :
    Periods.gal (base p) (P K) g x (pr K (g • i)) = g • x (pr K i) := by
  rw [Periods.gal_apply]
  have : (pr K (g • i)).comp ((P K).ρ g) = pr K i :=
    LinearMap.ext fun v => congrArg v (inv_smul_smul g i)
  rw [this]
  rfl

private lemma center_act (g : Gp p) :
    g • center K = (g : Sites K) := congrArg (fun g : Gp p => (g : Sites K)) (mul_one _)

variable {k : Kind}

private lemma val_mk (x : D k (base p) (P K)) (g : Gp p) :
    x.val (pr K (g : Sites K)) = g • x.val (pr K (center K)) := by
  rw [← center_act, ← gal_pr, x.property.1]

private lemma ext_center (x y : D k (base p) (P K))
    (h : x.val (pr K (center K)) = y.val (pr K (center K))) : x = y := by
  apply D.ext
  apply Periods.ext_coord (b K)
  rintro ⟨g⟩
  change x.val ((b K).coord (g : Sites K)) = y.val ((b K).coord (g : Sites K))
  rw [coord, val_mk, val_mk, h]

private lemma extract (x : D k (base p) (P K)) :
    ∃ a : k.coeff K, algebraMap _ _ a = x.val (pr K (center K)) := by
  refine Kind.fixed_frac K (Kind.mem_frac (x.property.2 _)) ?_
  intro g
  have : K.iota g • center K = center K := by
    change K.iota g ∈ MulAction.stabilizer _ _
    rw [stab]
    exact ⟨_,rfl⟩
  rw [← gal_pr, x.property.1, this]

private lemma stable (g : Gp p) {x} (hx : x ∈ k.ring p) : g • x ∈ k.ring p := by
  cases k
  · trivial
  · exact BDR.smul_mem_cris _ hx
  · exact BDR.smul_mem_st _ hx

private lemma create (a : k.coeff K) :
    ∃ x : D k (base p) (P K), algebraMap _ _ a = x.val (pr K (center K)) := by
  let c := algebraMap _ (BDR p) a
  let f : Sites K → BDR p := Quotient.lift (fun g => g • c) (fun g h e => by
    change (QuotientGroup.leftRel (subgroup K)) g h at e
    rw [QuotientGroup.leftRel_apply] at e
    obtain ⟨u,hu⟩ := e
    have : (g⁻¹ * h) • c = c := hu ▸ k.smul_coeff K u a
    rw [mul_smul, inv_smul_eq_iff] at this
    exact this.symm)
  let x := ∑ i, f i • Periods.pure p (P K) (b K i)
  have hx i : x ((b K).coord i) = f i := Periods.coord_sum ..
  have hx' i : x (pr K i) = f i := by rw [← coord]; exact hx _
  refine ⟨⟨x,?_,?_⟩, ((hx' _).trans (one_smul (Gp p) c)).symm⟩
  · intro g
    apply Periods.ext_coord (b K)
    intro i
    obtain ⟨i,rfl⟩ := MulAction.surjective g i
    rw [coord, gal_pr, hx', hx']
    obtain ⟨i⟩ := i
    exact (mul_smul g i c).symm
  · apply (Periods.coord_mem_iff (b K) (k.ring p).toSubmodule x).mp
    rintro ⟨g⟩
    rw [hx]
    exact stable g (k.coeff_mem K a)

variable (k) in
def evalD : D k (base p) (P K) ≃ₗ[ℚ_[p]] k.coeff K where
  toFun x := (extract K x).choose
  invFun a := (create K a).choose
  left_inv x := ext_center K _ _ ((create K _).choose_spec.symm.trans (extract K x).choose_spec)
  right_inv a := (algebraMap _ (BDR p)).injective <|
    (extract K _).choose_spec.trans (create K a).choose_spec.symm
  map_add' x y := (algebraMap _ (BDR p)).injective <| by
    rw [map_add, (extract K _).choose_spec, (extract K x).choose_spec, (extract K y).choose_spec]
    rfl
  map_smul' a x := (algebraMap _ (BDR p)).injective <| by
    rw [algebraMap.smul, (extract K _).choose_spec, (extract K x).choose_spec]
    rfl

lemma algebraMap_evalD (x : D k (base p) (P K)) :
    algebraMap _ _ (evalD K k x) = x.val (pr K (center K)) :=
  (extract K x).choose_spec

lemma evalD_dr (x : DR (base p) (P K)) (i : Sites K) :
    algebraMap _ _ (emb K i (evalD K .dr x)) = x.val (pr K i) := by
  obtain ⟨g⟩ := i
  change algebraMap _ _ (emb K (g : Sites K) (evalD K .dr x)) = _
  rw [emb_mk, ← BDR.smul_algebraMap, ← IsScalarTower.algebraMap_apply, algebraMap_evalD K x]
  exact (val_mk K x g).symm

lemma evalD_phi (x : Cris (base p) (P K)) :
    evalD K .cris (Cris.phi _ _ x) = K.sigma (evalD K .cris x) := by
  apply (algebraMap _ (BDR p)).injective
  rw [← BDR.phi_unr, algebraMap_evalD, algebraMap_evalD K x, Cris.val_phi]
  rfl

section pair

variable {X Y Z : CRep ℚ_[p] (Gp p)}
    [ContinuousSMul ℚ_[p] X] [ContinuousSMul ℚ_[p] Z]
    [Module.Finite ℚ_[p] X] [Module.Finite ℚ_[p] Z]

abbrev SelfPair (X : CRep ℚ_[p] (Gp p)) [ContinuousSMul ℚ_[p] X] :=
  CRep.Pair X (X.tateTwist p 1) (tateQ ℚ_[p] p 1)

variable (z : SelfPair Z)

abbrev pairDR (u v : DR (base p) Z) : ℚ_[p] :=
  z.dr (base p) u (DR.twist (base p) Z 1 v)

lemma algebraMap_pairDR (u v : DR (base p) Z) :
    algebraMap _ _ (pairDR z u v) = z.per (base p) u.val v.val := by
  refine (z.algebraMap_dr (base p) _ _).trans ?_
  rw [DR.twist, D.val_twist, map_smul, smul_eq_mul, mul_comm, ← mul_assoc,
    ← zpow_add₀ (BDR.t_ne_zero p), add_neg_cancel, zpow_zero, one_mul]

private lemma pairDR_restrict (x : SelfPair X) (f : X ⟶ Z)
    (a : ℚ_[p]) (h : ∀ u v, z.map (f u) (f v) = a * x.map u v)
    (s t : DR (base p) X) :
    pairDR z (D.map .dr (base p) f s) (D.map .dr (base p) f t) = a * pairDR x s t := by
  apply (algebraMap _ (BDR p)).injective
  rw [algebraMap_pairDR, D.val_map, D.val_map, map_mul, algebraMap_pairDR]
  induction s.val using Periods.induction with
  | add _ _ ha hb =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb, mul_add]
  | term c u =>
    rw [map_smul, Periods.map_pure, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      CRep.Pair.per_pure_left, CRep.Pair.per_pure_left, Periods.map_apply]
    have e : z.map (f u) ∘ₗ f.hom = a • x.map u := LinearMap.ext (h u)
    rw [e, map_smul, smul_comm, Algebra.smul_def]

omit [ContinuousSMul ℚ_[p] X] in
private lemma pairDR_orthog (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : ∀ u v, z.map (f u) (g v) = 0)
    (s : DR (base p) X) (t : DR (base p) Y) :
    pairDR z (D.map .dr (base p) f s) (D.map .dr (base p) g t) = 0 := by
  apply (algebraMap _ (BDR p)).injective
  rw [algebraMap_pairDR, D.val_map, D.val_map, map_zero]
  induction s.val using Periods.induction with
  | add _ _ ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_zero]
  | term c u =>
    rw [map_smul, Periods.map_pure, map_smul, LinearMap.smul_apply,
      CRep.Pair.per_pure_left, Periods.map_apply]
    have e : z.map (f u) ∘ₗ g.hom = (0 : Dual ℚ_[p] Y) := LinearMap.ext (h u)
    rw [e, map_zero, smul_zero]

end pair

private lemma per_dot (x y : Periods p (P K)) :
    (dot K ℚ_[p]).per (base p) x y = ∑ i, x (pr K i) * y (pr K i) := by
  classical
  conv => lhs; rw [← Periods.sum_coord (b K) x]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, CRep.Pair.per_pure_left, coord]
  have h : (dot K ℚ_[p]).map (b K i) = pr K i := LinearMap.ext fun v => by
    change dotProduct (b K i) v = v i
    simp [b]
  rw [h, smul_eq_mul]

-- Convenient specialization.
abbrev evalDR : DR (base p) (P K) ≃ₗ[ℚ_[p]] K := evalD K .dr

lemma pairDR_dot (x y : DR (base p) (P K)) :
    pairDR (dot K ℚ_[p]) x y = Algebra.trace ℚ_[p] K (evalDR K x * evalDR K y) := by
  apply (algebraMap _ (BDR p)).injective
  rw [algebraMap_pairDR, per_dot, IsScalarTower.algebraMap_apply _ (PadicAlgCl p),
    trace_eq_sum_embeddings, map_sum]
  apply Fintype.sum_equiv (emb K)
  intro i
  rw [map_mul, map_mul, evalDR, evalD_dr, evalD_dr]

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma gram_dot (d : Basis ι ℚ_[p] (DR (base p) (P K))) :
    gram (pairDR (dot K ℚ_[p])) d = Algebra.discr ℚ_[p] (d.map (evalDR K)) := by
  unfold gram Algebra.discr
  congr 1
  ext i j
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.of_apply, pairDR_dot,
    Basis.map_apply, Basis.map_apply]

lemma gram_dot_ne_zero (d : Basis ι ℚ_[p] (DR (base p) (P K))) :
    gram (pairDR (dot K ℚ_[p])) d ≠ 0 := by
  rw [gram_dot]
  exact Algebra.discr_not_zero_of_basis _ _

variable {K} {L : Base p} [NormedAlgebra K L] [IsScalarTower K L (PadicAlgCl p)]

lemma Wide.drSum (hw : Wide K L) :
    IsSum (R := ℚ_[p]) (D.map .dr (base p) (pull ℚ_[p] (K.le L)))
      (D.map .dr (base p) (incl K L ℚ_[p])) :=
  (hw.split ℚ_[p]).periods (K := base p) .dr

omit [IsScalarTower K L (PadicAlgCl p)] in
lemma Wide.val_rank (hw : Wide K L) : (finrank K L : ℚ_[p]).valuation = 0 := by
  let r : ℚ_[p] := finrank K L
  have h : ‖r‖ = 1 := by
    dsimp [r]
    rw [← PadicInt.coe_natCast]
    exact PadicInt.isUnit_iff.mp hw.unit
  have hr := norm_pos_iff.mp (show 0 < ‖r‖ by rw [h]; exact zero_lt_one)
  rw [Padic.norm_eq_zpow_neg_valuation hr, ← zpow_zero (p : ℝ)] at h
  exact neg_eq_zero.mp ((zpow_right_strictMono₀ (by exact_mod_cast p.property.one_lt)).injective h)

lemma Wide.gram (hw : Wide K L)
    (d : Basis ι ℚ_[p] (DR (base p) (P K)))
    (a : Basis κ ℚ_[p] (DR (base p) (A K L))) :
    (gram (pairDR (dot L ℚ_[p])) (hw.drSum.basis d a)).valuation =
      (gram (pairDR (dot K ℚ_[p])) d).valuation +
      (gram (pairDR (dotA K L ℚ_[p])) a).valuation := by
  let r : ℚ_[p] := finrank K L
  have e := hw.drSum.gram_block
    (pairDR (dot K ℚ_[p])) (pairDR (dotA K L ℚ_[p])) (pairDR (dot L ℚ_[p])) r
    (pairDR_restrict _ _ _ _ (dot_pull K L ℚ_[p]))
    (fun x y => (pairDR_restrict _ _ _ 1 (fun _ _ => (one_mul _).symm) x y).trans (one_mul _))
    (pairDR_orthog _ _ _ (dot_orthogonal K L ℚ_[p])) d a
  have hn := gram_dot_ne_zero L (hw.drSum.basis d a)
  rw [e] at hn ⊢
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨h₃,h₄⟩ := mul_ne_zero_iff.mp h₁
  rw [Padic.valuation_mul h₁ h₂, Padic.valuation_mul h₃ h₄, Padic.valuation_pow, hw.val_rank,
    mul_zero, zero_add]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends

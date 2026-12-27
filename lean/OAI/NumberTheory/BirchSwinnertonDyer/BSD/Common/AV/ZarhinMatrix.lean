module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.DualProd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Ample
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl
import Mathlib.Algebra.QuaternionBasis
import Mathlib.NumberTheory.SumFourSquares

/-!
# Zarhin's trick

On X⁴ denote the repeated polarization by f. Take n = m+1 and ν
such that fν and νf are both n. Take a quaternion of norm m (Lagrange);
it and its conjugate give operators D, E on X⁴ adjoint for f and
with DE = ED = m (lemma `four_sq`).

Now (`matrix`) on A × Aᵛ where A = X⁴ consider

    M(x, y) = (fx + Dᵛ y, D x + ν y) =: (u, v)

as a form (map to the dual). This is mono: if it gives zero, then
since f v = Eᵛ u + y we have y = 0; then mx = nx = 0 and x = 0.
Moreover n² M is the pullback of (f, f) by

    S(x, y) = (nx + Eνy, νy).

S is finite since composing further with (a, b) ↦ (a − E b, f b)
gives n. Thus n² M and hence M is a polarization. Hence M,
being mono, is a principal polarization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.AV.Zarhin

open CategoryTheory Preadditive Biprod

variable {K : Type} [Field K] {A : AV K}

section

private def rot (A : AV K) : (A.prod A).Hom (A.prod A) :=
  p₁ A A ≫ i₂ A A - p₂ A A ≫ i₁ A A

private lemma rot_sq (A : AV K) : rot A ≫ rot A = -𝟙 _ := by
  simp only [rot, comp_sub, sub_comp, Category.assoc, i₁_p₁_assoc, i₁_p₂_assoc,
    i₂_p₁_assoc, i₂_p₂_assoc, Limits.zero_comp, Limits.comp_zero, ← total]
  abel

private lemma rot_adj (f : A.Hom A.dual) :
    rot A ≫ polProd f f = -(polProd f f ≫ dualHom (rot A)) := by
  simp only [rot, sub_comp, Category.assoc, i₂_polProd, i₁_polProd, dualHom_sub, dualHom_comp,
    comp_sub, polProd_i₂_assoc, polProd_i₁_assoc, neg_sub]

private lemma step (f : A.Hom A.dual) (I : A.Hom A)
    (h : I ≫ I = -𝟙 _) (h' : I ≫ f = -(f ≫ dualHom I)) :
    ∃ J : (A.prod A).Hom (A.prod A),
      J ≫ J = -𝟙 _ ∧ J ≫ polProd f f = -(polProd f f ≫ dualHom J) ∧
      rot A ≫ J = -(J ≫ rot A) := by
  refine ⟨p₁ A A ≫ I ≫ i₁ A A - p₂ A A ≫ I ≫ i₂ A A, ?_, ?_, ?_⟩
  all_goals
    simp only [rot, comp_sub, sub_comp, dualHom_sub, dualHom_comp, Category.assoc,
      i₁_p₁_assoc, i₁_p₂_assoc, i₂_p₁_assoc, i₂_p₂_assoc, Limits.zero_comp, Limits.comp_zero,
      i₁_polProd, i₂_polProd, polProd_i₁_assoc, polProd_i₂_assoc, reassoc_of% h, reassoc_of% h',
      neg_comp, comp_neg, Category.id_comp]
  · rw [← total]; abel
  · abel
  · abel

open scoped Quaternion

private lemma quat (f : A.Hom A.dual) (I J : A.Hom A)
    (hi : I ≫ I = -𝟙 _) (hj : J ≫ J = -𝟙 _) (hij : I ≫ J = -(J ≫ I))
    (hi' : I ≫ f = -(f ≫ dualHom I)) (hj' : J ≫ f = -(f ≫ dualHom J)) (m : ℕ) :
    ∃ D E : A.Hom A, D ≫ E = m • 𝟙 _ ∧ E ≫ D = m • 𝟙 _ ∧
      D ≫ f = f ≫ dualHom E ∧ E ≫ f = f ≫ dualHom D := by
  have hk' : (J ≫ I) ≫ f = -(f ≫ dualHom (J ≫ I)) := by
    rw [Category.assoc, hi', comp_neg, ← Category.assoc, hj', neg_comp,
      neg_neg, Category.assoc, ← dualHom_comp, hij, dualHom_neg, comp_neg]
  let b : QuaternionAlgebra.Basis (End A.toGS) (-1:ℤ) 0 (-1) :=
    { i := I
      j := J
      k := J ≫ I
      i_mul_i := by
        change I ≫ I = (-1:ℤ) • 𝟙 A.toGS + (0:ℤ) • I
        simp only [hi, neg_smul, one_smul, zero_smul, add_zero]
      j_mul_j := by
        change J ≫ J = (-1:ℤ) • 𝟙 A.toGS
        simp only [hj, neg_smul, one_smul]
      i_mul_j := rfl
      j_mul_i := by
        change I ≫ J = (0:ℤ) • J - J ≫ I
        simp only [hij, zero_smul, zero_sub] }
  let h : ℍ[ℤ] →ₐ[ℤ] End A.toGS := b.liftHom
  let r (q : ℍ[ℤ]) : A.Hom A := h q
  have formula (q : ℍ[ℤ]) :
      r q = q.re • 𝟙 _ + q.imI • I + q.imJ • J + q.imK • (J ≫ I) := by
    change b.lift q = _
    rw [QuaternionAlgebra.Basis.lift, Algebra.algebraMap_eq_smul_one]
    rfl
  have r_adj (q : ℍ[ℤ]) : r q ≫ f = f ≫ dualHom (r (star q)) := by
    simp only [formula, add_comp, dualHom_add, dualHom_zsmul, dualHom_id, comp_add,
      zsmul_comp, comp_zsmul, hi', hj', hk']
    simp only [Category.id_comp, smul_neg, dualHom_comp, Quaternion.re_star, Category.comp_id,
      Quaternion.imI_star, neg_smul, Quaternion.imJ_star, Quaternion.imK_star]
  obtain ⟨q, hq⟩ : ∃ q : ℍ[ℤ], Quaternion.normSq q = (m : ℤ) := by
    obtain ⟨a, b, c, d, h⟩ := m.sum_four_squares
    exact ⟨⟨a, b, c, d⟩, by rw [Quaternion.normSq_def']; dsimp; exact_mod_cast h⟩
  have mul (q q' : ℍ[ℤ]) (e : q' * q = (m : ℍ[ℤ])) :
      r q ≫ r q' = m • 𝟙 _ := by
    change h q' * h q = m • (1 : End A.toGS)
    rw [← map_mul, e, map_natCast, nsmul_eq_mul, mul_one]
  refine ⟨r q, r (star q), mul _ _ ?_, mul _ _ ?_, r_adj q, ?_⟩
  · rw [Quaternion.star_mul_self, hq, Quaternion.coe_natCast]
  · rw [Quaternion.self_mul_star, hq, Quaternion.coe_natCast]
  · rw [r_adj, star_star]

/-- Quaternionic multiplication of norm m (and its adjoint) on the fourth power. -/
lemma four_sq (f : A.Hom A.dual) (m : ℕ) :
    let B := (A.prod A).prod (A.prod A)
    let g := polProd (polProd f f) (polProd f f)
    ∃ D E : B.Hom B, D ≫ E = m • 𝟙 _ ∧ E ≫ D = m • 𝟙 _ ∧
      D ≫ g = g ≫ dualHom E ∧ E ≫ g = g ≫ dualHom D := by
  obtain ⟨J, hj, hj', hij⟩ := step (polProd f f) (rot A) (rot_sq _) (rot_adj _)
  exact quat _ (rot _) J (rot_sq _) hj hij (rot_adj _) hj' _

end

lemma matrix {m : ℕ} (f : A.Hom A.dual) (ν : A.dual.Hom A)
    (hf : A.bidual.hom ≫ dualHom f = f)
    (hfν : f ≫ ν = (m+1) • 𝟙 _) (hνf : ν ≫ f = (m+1) • 𝟙 _)
    {D E : A.Hom A} (hDE : D ≫ E = m • 𝟙 _) (hED : E ≫ D = m • 𝟙 _)
    (hD : D ≫ f = f ≫ dualHom E) (hE : E ≫ f = f ≫ dualHom D) :
    let Y := A.prod A.dual
    ∃ (M : Y.Hom Y.dual) (S : Y.Hom (A.prod A)) (T : (A.prod A).Hom Y),
      Mono M ∧ S ≫ T = (m+1) • 𝟙 _ ∧ T ≫ S = (m+1) • 𝟙 _ ∧
      S ≫ polProd f f ≫ dualHom S = (m+1)^2 • M := by
  let x := p₁ A A.dual
  let y := p₂ A A.dual
  let u := x ≫ f + y ≫ dualHom D
  let v := x ≫ D + y ≫ ν
  have key : v ≫ f = u ≫ dualHom E + y := by
    unfold v u
    rw [add_comp, add_comp, Category.assoc, hD, Category.assoc y ν, hνf,
      Category.assoc, Category.assoc, ← dualHom_comp, hED, dualHom_nsmul, dualHom_id,
      comp_nsmul, comp_nsmul, Category.comp_id, add_smul, one_smul, add_assoc]
  let S := pair ((m+1) • x + y ≫ ν ≫ E) (y ≫ ν)
  refine ⟨dualPair u (v ≫ A.bidual.hom), S,
    pair (p₁ A A - p₂ A A ≫ E) (p₂ A A ≫ f), ?_, ?_, ?_, ?_⟩
  · apply mono_of_cancel_zero
    intro Z j hj
    have ju : j ≫ u = 0 := by
      simpa only [Category.assoc, dualPair_i₁, Limits.zero_comp] using hj =≫ dualHom (i₁ _ _)
    have jv : j ≫ v = 0 := by
      rw [← cancel_mono A.bidual.hom]
      simpa only [Category.assoc, Limits.zero_comp, dualPair_i₂] using hj =≫ dualHom (i₂ _ _)
    have jy : j ≫ y = 0 := by
      simpa only [comp_add, ← Category.assoc, ju, Limits.zero_comp, zero_add, jv] using
        j ≫= key.symm
    simp only [u, v, comp_add, ← Category.assoc, jy, Limits.zero_comp, add_zero] at ju jv
    have h : m • (j ≫ x) = 0 := by
      simpa only [Category.assoc, hDE, comp_nsmul, Category.comp_id, Limits.zero_comp] using jv =≫ E
    have h' : (m+1) • (j ≫ x) = 0 := by
      simpa only [Category.assoc, hfν, comp_nsmul, Category.comp_id, Limits.zero_comp] using ju =≫ ν
    rw [add_smul, h, zero_add, one_smul] at h'
    apply pair_ext <;> rw [Limits.zero_comp]
    · exact h'
    · exact jy
  · apply pair_ext <;> simp only [S, x, y, Category.assoc, pair_p₁, pair_p₂, comp_sub,
      pair_p₂_assoc, add_sub_cancel_right, hνf, nsmul_comp, comp_nsmul, Category.id_comp,
      Category.comp_id]
  · apply pair_ext <;> simp only [S, x, y, Category.assoc, pair_p₁, pair_p₂, comp_add,
      pair_p₂_assoc, hfν, reassoc_of% hfν, nsmul_comp, comp_nsmul, smul_sub, Category.id_comp,
      Category.comp_id, sub_add_cancel]
  have a : (S ≫ p₁ A A) ≫ f = (m+1) • u := by
    simp only [pair_p₁, add_comp, nsmul_comp, Category.assoc, hE, reassoc_of% hνf,
      Category.id_comp, comp_nsmul, smul_add, S, u]
  have b : (S ≫ p₂ A A) ≫ f = (m+1) • y := by
    simp only [pair_p₂, Category.assoc, hνf, comp_nsmul, Category.comp_id, S]
  have c : (u ≫ dualHom E + y) ≫ dualHom ν = (m+1) • (v ≫ A.bidual.hom) := by
    rw [← key, ← hf, Category.assoc, Category.assoc, ← dualHom_comp, hνf]
    simp only [dualHom_nsmul, dualHom_id, comp_nsmul, Category.comp_id]
  rw [polProd_def, add_comp, comp_add]
  simp only [Category.assoc, ← dualHom_comp]
  rw [← Category.assoc S, ← Category.assoc, a, ← Category.assoc S, ← Category.assoc (S ≫ _), b]
  rw [nsmul_comp, nsmul_comp, ← smul_add, sq, mul_smul]
  congr 1
  simp only [S, pair_p₁, pair_p₂, dualHom_add, dualHom_nsmul, dualHom_comp, comp_add,
    comp_nsmul, dualPair, smul_add]
  rw [add_assoc, Category.assoc (dualHom E), ← Category.assoc u, ← add_comp, ← Category.assoc,
    c, nsmul_comp]

end BSD.Common.AV.Zarhin

namespace BSD.Common.AV

open CategoryTheory

variable {K : Type} [Field K] {A : AV K}

lemma IsPolarization.of_nsmul {f : A.Hom A.dual} (n : ℕ) (hn : 0 < n)
    (h : IsPolarization (n • f)) : IsPolarization f := by
  constructor
  · have ht := h.tHom_eq
    rw [tHom_nsmul] at ht
    have := A.finiteHeight.hom_torsionFree A.dual.toGS
    exact (tHom_eq_iff _ _).mp (nsmul_right_injective hn.ne' ht)
  · refine .of_pow n hn (h.ample.of_cl_eq ?_)
    rw [LineBundle.cl_pow]
    exact map_nsmul A.diagonalClass n f

theorem zarhin_impl (A : AV K) :
    let B := (A.prod A).prod (A.prod A)
    let Y := B.prod B.dual
    ∃ f : Y.Hom Y.dual, IsPolarization f ∧ IsIso f := by
  intro B Y
  obtain ⟨p, hp⟩ := A.exists_isPolarization
  let f : B.Hom B.dual := polProd (polProd p p) (polProd p p)
  have hf : IsPolarization f := (hp.prod hp).prod (hp.prod hp)
  obtain ⟨_ | m, hn, ν, hfν, hνf⟩ := hf.isIsogeny
  · simp only [lt_self_iff_false] at hn
  obtain ⟨D, E, hDE, hED, hD, hE⟩ := Zarhin.four_sq p m
  obtain ⟨M, S, T, hM, hST, hTS, e⟩ :=
    Zarhin.matrix f ν hf.tHom_eq hfν hνf hDE hED hD hE
  have hS : S.IsIsogeny := ⟨m+1, hn, T, hST, hTS⟩
  have h : IsPolarization M := by
    apply IsPolarization.of_nsmul ((m+1)^2) (by positivity)
    rw [← e]
    exact (hf.prod hf).pull S (hS.finite Y.finiteHeight)
  exact ⟨M, h, GS.FpqcEpi.isIso_of_mono _ (h.isIsogeny.fpqc Y.dual.finiteHeight).fpqcEpi⟩

end BSD.Common.AV

end OAI.NumberTheory.BirchSwinnertonDyer

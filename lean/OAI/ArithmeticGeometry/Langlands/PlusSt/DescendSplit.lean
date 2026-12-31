module

public import OAI.NumberTheory.Langlands.SplitAPI
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.ArithmeticGeometry.Langlands.PlusSt.DescendRaw
import OAI.NumberTheory.Langlands.FRep.LocalBasic
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective

/-!
# Descending split frames to smaller coefficient fields

Includes the twist of a local geometric representation into the
required range.
-/

public section
set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands.PlusSt

open NumberTheory.Langlands

open Filter LinearAlgebra.Langlands.Descend
open scoped TensorProduct

variable [FF.Theory] {p : ℕ} [Fact p.Prime]
    {R L : Type} [Field R] [Algebra ℚ_[p] R] [Field L] [Algebra ℚ_[p] L] (e : L →ₐ[ℚ_[p]] R)
    {ι : Type} {w : ℕ} {ρ : Gp p → Matrix ι ι R}

private lemma descend_direct [Fintype ι] [DecidableEq ι] (x : DirectFrame w ρ) :
    ∀ᶠ S : Finset R in atTop,
      ∀ (L : Type) [Field L] [Algebra ℚ_[p] L] (e : L →ₐ[ℚ_[p]] R), ↑S ⊆ Set.range e →
      ∀ ρ' : Gp p → Matrix ι ι L, (∀ g, (ρ' g).map e = ρ g) →
        ∃ y : DirectFrame w ρ', y.B.map (lift e) = x.B ∧ y.D.map (lift e) = x.D := by
  filter_upwards [eventually_tensor_matrix x.B, eventually_tensor_matrix x.D,
    eventually_matrix x.F, eventually_matrix x.N] with S h₁ h₂ h₃ h₄ L _ _ e he ρ' hρ
  obtain ⟨B,hB⟩ := h₁ L e he
  obtain ⟨D,hD⟩ := h₂ L e he
  obtain ⟨F,hF⟩ := h₃ L e he
  obtain ⟨N,hN⟩ := h₄ L e he
  have inj : Function.Injective (e.mapMatrix (m := ι)) := Matrix.map_injective e.injective
  have hu : IsUnit F := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← map_ne_zero e, e.map_det]
    change (F.map e).det ≠ 0
    rw [hF]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp x.unit).ne_zero
  have hn : IsNilpotent N := by
    obtain ⟨n,hn⟩ := x.nilpotent
    refine ⟨n, inj ?_⟩
    rw [map_pow, map_zero, show e.mapMatrix N = x.N from hN, hn]
  have hr : N * F = (p : ℚ_[p]) • (F * N) := by
    apply inj
    rw [map_mul, map_smul, map_mul, show e.mapMatrix N = x.N from hN,
      show e.mapMatrix F = x.F from hF, x.relation]
  have hg := x.galois_B.mono (q := fun g =>
      (ρ' g).map (algebraMap _ _) * B.map (galoisL p L g) = B) (by
    intro g hg
    apply matrix_injective e; beta_reduce
    rw [Matrix.map_mul, lift_algebraMap_matrix, lift_galois, hρ, hB, hg])
  refine ⟨⟨B,D,F,N,hu,hn,hr,?_,?_,?_,?_,?_,?_,hg⟩, hB, hD⟩
  all_goals apply matrix_injective e; beta_reduce
  · rw [Matrix.map_mul, lift_tid, hB, hD, x.BD]
  · rw [Matrix.map_mul, lift_tid, hB, hD, x.DB]
  · rw [lift_phi, Matrix.map_mul, lift_algebraMap_matrix, hB, hF, x.phi_B]
  · rw [Matrix.map_mul, lift_phi, Matrix.map_smul _ _ (map_smul _ _),
      lift_algebraMap_matrix, hD, hF, x.phi_D]
  · rw [lift_diff, Matrix.map_neg _ (map_neg _), Matrix.map_mul,
      lift_algebraMap_matrix, hB, hN, x.diff_B]
  · rw [lift_diff, Matrix.map_mul, lift_algebraMap_matrix, hD, hN, x.diff_D]

variable [PeriodRings] [PeriodRingModel] [FF.Theta] [PeriodRealization]

private lemma lift_dr (x : Matrix ι ι (L ⊗[ℚ_[p]] Poly p)) :
    (x.map (toDRPlusL p L)).map (lift e) = (x.map (lift e)).map (toDRPlusL p R) :=
  lift_map_matrix e (toDRPlus p) x

omit [FF.Theory] [PeriodRingModel] [FF.Theta] [PeriodRealization] in
private lemma lift_const (x : Matrix ι ι (L ⊗[ℚ_[p]] QpBar p)) :
    (x.map (constDRPlusL p L)).map (lift e) = (x.map (lift e)).map (constDRPlusL p R) :=
  lift_map_matrix e (IsScalarTower.toAlgHom ..) x

omit [FF.Theory] [PeriodRingModel] [FF.Theta] [PeriodRealization] in
private lemma lift_dvd (x : Matrix ι ι (L ⊗[ℚ_[p]] BdRPlus p)) (n : ℕ) (i j : ι)
    (h : tDRPlusL p R ^ n ∣ x.map (lift e) i j) :
    tDRPlusL p L ^ n ∣ x i j := by
  have aux := dvd_lift e (BdRPlus.t p ^ n) (x i j)
  rw [map_pow, map_pow] at aux
  exact aux.mp h

variable [Fintype ι] [DecidableEq ι]

lemma SplitFrame.descend {f : ι → Fin (w+1)} (x : SplitFrame w f ρ) :
    ∀ᶠ S : Finset R in atTop,
      ∀ (L : Type) [Field L] [Algebra ℚ_[p] L] (e : L →ₐ[ℚ_[p]] R), ↑S ⊆ Set.range e →
      ∀ ρ' : Gp p → Matrix ι ι L, (∀ g, (ρ' g).map e = ρ g) →
        Nonempty (SplitFrame w f ρ') := by
  filter_upwards [descend_direct x.toDirectFrame, eventually_tensor_matrix x.P,
    eventually_tensor_matrix x.Q] with S h₁ h₂ h₃ L _ _ e he ρ' hρ
  obtain ⟨y,hB,hD⟩ := h₁ L e he ρ' hρ
  obtain ⟨P,hP⟩ := h₂ L e he
  obtain ⟨Q,hQ⟩ := h₃ L e he
  refine ⟨⟨y, P, Q, matrix_injective e ?_, fun i j => lift_dvd e _ _ _ _ ?_,
    fun i j => lift_dvd e _ _ _ _ ?_⟩⟩
  · beta_reduce
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), hP, hQ, x.PQ]
  · rw [Matrix.map_mul, lift_dr, lift_const, hB, hP]
    exact x.col i j
  · rw [Matrix.map_mul, lift_dr, lift_const, hD, hQ]
    exact x.row i j

theorem frame [GeoAPI] [SplitFrameAPI]
    (X : FRep (QpBar p) (AbsGal ℚ_[p])) (hx : X.LocalGeometric)
    (b : ℤ) (c : Module.Basis ι (QpBar p) X)
    (τ : PEmbedding p ℚ_[p]) (j : ι → Fin (w+1))
    (hj : X.localHT τ = Finset.univ.val.map (fun i => b - ((j i).val : ℤ))) :
    ∃ S : Finset (QpBar p),
      ∀ (L : Type) [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra ℚ_[p] L]
        (e : L →+* QpBar p), Isometry e → ↑S ⊆ Set.range e →
      ∀ ρ : Gp p → Matrix ι ι L,
        (∀ g, (ρ g).map e = LinearMap.toMatrix c c (X.ρ g)) →
        Nonempty (SplitFrame w j (fun g => cycloPowOver ℚ_[p] p L (-b) g • ρ g)) := by
  let d : Module.Basis ι (QpBar p) (X.tate (-b)) := c
  obtain ⟨x⟩ := (hx.tate (-b)).splitFrame d τ w j (by
    rw [hx.localHT_tate, hj, Multiset.map_map]
    congr 1
    funext i
    dsimp
    omega)
  obtain ⟨S,hS⟩ := x.descend.exists
  refine ⟨S, fun L _ _ _ e he hs ρ hρ => ?_⟩
  let E : L →ₐ[ℚ_[p]] QpBar p := PEmbedding.algHomEquiv ⟨e, he⟩
  apply hS L E hs
  intro g
  have hm : (ρ g).map E = LinearMap.toMatrix c c (X.ρ g) := hρ g
  change _ = LinearMap.toMatrix c c (cycloPow ℚ_[p] p (-b) g • X.ρ g)
  rw [Matrix.map_smul' _ _ _ (map_mul _), hm, map_smul, cycloPowOver_apply',
    map_zpow₀, E.commutes]
  rfl

end OAI.ArithmeticGeometry.Langlands.PlusSt

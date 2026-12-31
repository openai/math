module
import OAI.NumberTheory.Langlands.AddCharacter.ScaleUltra
import OAI.NumberTheory.Langlands.MGL.SimpleBin
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.ShortTests
import OAI.NumberTheory.Langlands.FiniteRS.JacquetGrowth

/-!
# Extension of tests to larger products
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.GCD

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter BZ MGL Matrix
open scoped TensorProduct

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [MeasurableSpace K] [BorelSpace K] {a b n m k : ℕ} {ψ : AddCharacter K}
  {π : SmRep (MGL a K)} {σ : SmRep (MGL b K)}


local notation "Mat" => Matrix (Fin a) (Fin b) K

private lemma small (ψ : AddCharacter K) (ha : 0 < a) (hb : 0 < b)
    {C} (hC : IsCompact C) :
    ∃ φ : Mat → ℂ, Bump (rect ψ) φ ∧
    ∀ g : MGL a K, lastRow g ∈ C → ∀ X, φ X ≠ 0 →
      (ψ (simpleSum (rad₂ a b rfl (g.val * X))) : ℂ) = 1 := by
  have lc : IsLocallyConstant (fun p : (Fin a → K) × Mat =>
      ψ ((p.1 ᵥ* p.2) ⟨0,hb⟩)) :=
    ψ.locallyConstant_ultra.comp_continuous (by fun_prop)
  obtain ⟨u,v,_,ov,s,t,e⟩ := generalized_tube_lemma hC
    (isCompact_singleton (x:=0)) (lc.isOpen_fiber 1) (by
      rintro ⟨y,_⟩ ⟨_,rfl : _ = 0⟩; simp)
  obtain ⟨φ,p,q⟩ := bump (rect ψ) (P:=fun X => X ∈ v) (ov.mem_nhds (t rfl))
  refine ⟨φ,p,fun g hg X hx => ?_⟩
  have z : ψ ((lastRow g ᵥ* X) ⟨0,hb⟩) = 1 :=
    e (a:=(lastRow g,X)) ⟨s hg,q X hx⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [show lastRow g = _ from funext (lastRow_apply g)] at z
  rw [simpleSum_rad₂ _ _ (Fin.last n) ⟨0,hb⟩ rfl rfl]
  exact congrArg _ z


variable [CrossingInput]

private lemma extend_wh (ha : 0 < a) (hb : 0 < b)
    (hψ : ψ ≠ 1) (lp : Line ψ π) (ls : Line ψ σ) {W} (w : W ∈ Whittaker ψ π)
    {C} (hC : IsCompact C) :
    ∃ V ∈ Whittaker ψ (lowerProdAt rfl π σ), ∀ g : MGL a K, lastRow g ∈ C →
      V (embedUL (Nat.le_add_right a b) g) = W g * nu (b/2) g := by
  obtain ⟨L,hL⟩ := lp
  obtain ⟨S,hS⟩ := ls
  obtain ⟨v,rfl⟩ := basis_mem hL w
  obtain ⟨z,hz⟩ : ∃ z, S.val z = 1 := by
    obtain ⟨x,hx⟩ : ∃ x, S.val x ≠ 0 := by
      by_contra! hn
      exact hS.ne (Subtype.ext (LinearMap.ext hn))
    exact ⟨(S.val x)⁻¹ • x, by simp [hx]⟩
  obtain ⟨φ,p,q⟩ := small ψ ha hb hC
  obtain ⟨f,_,ev⟩ := bump_section rfl p (v ⊗ₜ[ℂ] z)
  refine ⟨_,whFn_mem (inducedWh ψ.haar rfl L S) f,fun g hg => ?_⟩
  let e : Mat ≃ₜ Mat :=
    { toFun := (g.val * ·)
      invFun := ((g⁻¹).val * ·)
      left_inv := fun X => by simp [← Matrix.mul_assoc]
      right_inv := fun X => by simp [← Matrix.mul_assoc] }
  let c := (nu (b/2) g)⁻¹ * whFn L v g
  let u := (lowerProdAt rfl π σ).ρ (ul b g) f

  have eq : inducedWhIntegrand rfl L S u = fun Y => φ (e.symm Y) * c := by
    funext Y
    obtain ⟨X,rfl⟩ := e.surjective Y
    rw [e.symm_apply_apply]
    have er : rad₂ a b rfl (e X) * ul b g =
        block₂ a b rfl (g,1) * rad₂ a b rfl X := by
      simp [block₂_mul_rad₂,ul_eq,e]
    unfold u
    rw [inducedWhIntegrand,lowerEval_ρ,er,lowerEval_block,ev,map_smul,map_smul,
      map_smul,TensorProduct.map_tmul,tensorEval_tmul,σ.ρ_one,hz,deltaHalf_nu]
    by_cases hx : φ X = 0
    · simp [hx]
    rw [show e X = g.val * X from rfl,q g hg X hx]
    simp [c,whFn_apply]
    ring
  change (inducedWh _ _ _ _).val u = _
  have eqn : ∫ y, φ (e.symm y) ∂matMeasure _ _ ψ.haar =
      ∫ y, φ y ∂(leftFactor b g⁻¹ • rect ψ) :=
    (Jacobian.left g⁻¹ (rect ψ)).integral_comp e.symm.measurableEmbedding φ
  rw [inducedWh_integral hψ,eq,integral_mul_const,
    eqn,
    integral_smul_nnreal_measure,p.integral,leftFactor_smul]
  · have neg (s) : nu (-s) g⁻¹ = nu s g := by
      rw [nu_neg]
      exact inv_eq_of_mul_eq_one_right (by rw [← map_mul,inv_mul_cancel,map_one])
    rw [neg,mul_one]
    unfold c
    rw [← mul_assoc, ← nu_neg, ← nu_add, show (b:ℂ) + -(b/2) = b/2 by ring, mul_comm]
  · rw [eq]
    exact (p.compact.comp_homeomorph e.symm).mul_right


omit [LocalFld K] [CrossingInput] [MeasurableSpace K] [BorelSpace K] in
private lemma compact_row (h : k ≤ a) {Φ} (p : IsLocalSB Φ) :
    ∃ C, IsCompact C ∧ ∀ g : MGL k K, Φ (lastRow g) ≠ 0 → lastRow (embedUL h g) ∈ C := by
  rcases h.eq_or_lt with rfl|l
  · exact ⟨_,(isLocalSB_iff_of_totallyDisconnected.mp p).2,fun g hg => by rw [embedUL_refl]; exact subset_tsupport _ hg⟩
  · exact ⟨_,isCompact_singleton,fun g _ =>
      mem_mirab.mp (embedUL_mem_mirab h g l)⟩

lemma Test.extend (h : a+b=n) (hb : 0 < b) (hψ : ψ ≠ 1)
    (lp : Line ψ π) (ls : Line ψ σ) {τ : SmRep (MGL m K)} {I}
    (t : Test ψ π τ I) : Test ψ (lowerProdAt h π σ) τ I := by
  subst n
  obtain ⟨k,hk,i,j,W,w,V,v,Φ,p,χ,e⟩ := t
  obtain ⟨C,hC,c⟩ := compact_row i p
  obtain ⟨U,u,f⟩ := extend_wh (hk.trans_le i) hb hψ lp ls w hC
  have l : k ≤ a+b := by omega
  refine ⟨k,hk,l,j,U,u,V,v,Φ,p,χ,?_⟩
  suffices short l j U V Φ = short i j W V Φ by rwa [this]
  funext s g
  by_cases hg : Φ (lastRow g) = 0
  · simp [short,hg]

  rw [short,← embedUL_embedUL i g (Nat.le_add_right a b),
    f _ (c g hg),sub_nu, short, show s-a/2-m/2 = b/2 + (s-((a+b:ℕ):ℂ)/2-m/2) by
      push_cast; ring, nu_add]
  ring
end OAI.NumberTheory.Langlands.FiniteRS.GCD

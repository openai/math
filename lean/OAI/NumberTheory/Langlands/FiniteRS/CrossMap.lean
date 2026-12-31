module

public import OAI.NumberTheory.Langlands.FiniteRS.CrossCore
import OAI.NumberTheory.Langlands.FiniteRS.CrossRange

/-! # Crossing operator -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open _root_.MeasureTheory Filter BZ MGL
open scoped _root_.Topology TensorProduct

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {a b n : ℕ} {ψ : AddCharacter K}
  {π : SmRep (MGL a K)} {σ : SmRep (MGL b K)}
  [MeasurableSpace K] [BorelSpace K]

abbrev Operator (h : a+b=n) (π : SmRep (MGL a K)) (σ : SmRep (MGL b K)) :=
  (lowerProdAt h π σ).Hom (lowerProdAt (rev h) σ π)

/-- Characterization by evaluation on Whittaker values. -/
def IsCrossMap (h : a+b=n) (ψ : AddCharacter K) (M : Operator h π σ) : Prop :=
  ∀ (L : wh ψ π) (S : wh ψ σ) (f) (g),
    ev (rev h) σ π S.val L.val g (M f) =
    ∫ Y, ev h π σ L.val S.val (cross h Y * g) f ∂rect ψ

variable (h : a+b=n) {M : Operator h π σ}

omit [LocalFld K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K] in
private lemma factors (p : (Blocks.bin a b h).parabolic K) :
    ∃ Y, p.val = rad₂ a b h Y * block₂ a b h (proj₂ a b h p) := by
  let d := proj₂ a b h p
  let q : (Blocks.bin a b h).parabolic K := ⟨block₂ a b h d, block₂_mem_parabolic ..⟩
  have e : proj₂ a b h q = d := proj₂_block₂ ..
  have hu : (p*q⁻¹).val ∈ (Blocks.bin a b h).unipotent K := by
    rw [mem_bin_unipotent_iff_proj₂, map_mul, map_inv, e]
    exact mul_inv_cancel _
  have eq := rad₂_slice h hu

  refine ⟨_, ((congrArg (· * q.val) eq).trans ?_).symm⟩
  exact inv_mul_cancel_right p.val q.val

private lemma lift_one [Analysis] (hp : Generic ψ π) (hs : Generic ψ σ)
    (hc : Converges h ψ π σ) (f : lowerProdAt h π σ) :
    ∃ v : prodAt h π σ, ∀ g, observe ψ π σ (prodEval h π σ g v) =
      moment h ψ ((lowerProdAt h π σ).ρ g f) := by
  choose V hV using fun g => moment_range h hp hs hc ((lowerProdAt h π σ).ρ g f)
  have inj := observe_injective hp hs
  have eq (p : (Blocks.bin a b h).parabolic K) g :
      V (p.val * g) = (deltaHalf (proj₂ a b h p) : ℂ) • (π.outer σ).ρ (proj₂ a b h p) (V g) := by
    apply inj
    obtain ⟨Y,e⟩ := factors h p
    rw [hV, e, mul_assoc, map_mul, Module.End.mul_apply, moment_rad, map_mul, Module.End.mul_apply]
    funext L S d
    rw [moment_block, ← hV]
    exact obs_mul L S d _ _
  have sm : ∀ᶠ k in 𝓝 1, ∀ g, V (g*k) = V g := by
    filter_upwards [(lowerProdAt h π σ).smooth f] with k hk g
    apply inj
    rw [hV, hV, map_mul, Module.End.mul_apply, hk]
  exact ⟨mkInd h (π.outer σ) V eq sm, hV⟩

lemma crossMap_exists [Analysis] (hp : Generic ψ π) (hs : Generic ψ σ)
    (hc : Converges h ψ π σ) : ∃ M : Operator h π σ, IsCrossMap h ψ M := by
  choose F hF using lift_one h hp hs hc
  have inj := observe_injective hp hs
  have add f f' : F (f+f') = F f + F f' := by
    apply prodAt_ext
    intro g
    apply inj
    rw [map_add, map_add, hF, hF, hF, map_add, moment_add h hc]
  have sm (c : ℂ) f : F (c • f) = c • F f := by
    apply prodAt_ext
    intro g
    apply inj
    rw [map_smul, map_smul, hF, hF, map_smul, moment_smul]
  have comm k f : F ((lowerProdAt h π σ).ρ k f) = (prodAt h π σ).ρ k (F f) := by
    apply prodAt_ext
    intro g
    apply inj
    rw [prodEval_ρ, hF, hF, map_mul, Module.End.mul_apply]
  let M : Operator h π σ :=
    ⟨{ toFun := F, map_add' := add, map_smul' := sm }, comm⟩
  refine ⟨M, fun L S f g => ?_⟩
  let x := swap₂ b a (rev h)*g
  rw [ev_eq, lowerEval_eq, tensorEval_comm]
  have eq : obs L S 1 (prodEval h π σ x (F f)) = _ :=
    congrFun (congrFun (congrFun (hF f x) L) S) 1
  rw [obs_eq, map_one, Units.val_one, one_mul, map_one, Module.End.one_apply, moment] at eq
  refine eq.trans (integral_congr_ae (Eventually.of_forall fun Y => ?_))
  dsimp only [x]
  rw [map_one, mul_one, ev_ρ, cross, mul_assoc]

variable {h}

lemma IsCrossMap.upper (hm : IsCrossMap h ψ M)
    (L : wh ψ π) (S : wh ψ σ) (f : lowerProdAt h π σ) (g : MGL n K) :
    tensorEval L.val S.val (prodEval h π σ g (M f)) =
    ∫ Y, ev h π σ L.val S.val (rad₂ a b h Y * g) f ∂rect ψ := by
  have e := hm L S f ((swap₂ b a (rev h))⁻¹ * g)
  rw [ev_eq, lowerEval_eq, tensorEval_comm, mul_inv_cancel_left] at e
  refine e.trans (integral_congr_ae (Eventually.of_forall fun Y => ?_))
  dsimp only
  rw [cross, mul_assoc, mul_inv_cancel_left]

/-- Test sections with a prescribed profile on the open cell.
(M typically computed at `swap₂ a b h`, i.e. upper evaluation at one.) -/
lemma IsCrossMap.upper_test [Analysis] (hp : Generic ψ π) (hs : Generic ψ σ)
    (hm : IsCrossMap h ψ M) (f : lowerProdAt h π σ)
    (Φ : Matrix (Fin a) (Fin b) K → ℂ) (hΦ : ∫ Y, Φ Y ∂rect ψ = 1)
    (v : π.V ⊗[ℂ] σ.V)
    (hf : ∀ Y, lowerEval h π σ (rad₂ a b h Y) f = Φ Y • v) :
    prodEval h π σ 1 (M f) = v := by
  apply observe_injective hp hs
  funext L S d
  have e : tensorEval L.val S.val (prodEval h π σ (block₂ a b h d * 1) (M f)) =
      moment h ψ f L S d := by rw [mul_one]; exact hm.upper L S f _
  rw [prodEval_block, map_smul, smul_eq_mul, moment_obs] at e
  refine e.trans ?_
  simp_rw [hf, map_smul, smul_eq_mul]
  rw [integral_mul_const, hΦ, one_mul]
  rfl

lemma IsCrossMap.lower_test [Analysis] (hp : Generic ψ π) (hs : Generic ψ σ)
    (hm : IsCrossMap h ψ M) (f : lowerProdAt h π σ)
    (Φ : Matrix (Fin a) (Fin b) K → ℂ) (hΦ : ∫ Y, Φ Y ∂rect ψ = 1)
    (v : π.V ⊗[ℂ] σ.V)
    (hf : ∀ Y, lowerEval h π σ (rad₂ a b h Y) f = Φ Y • v) :
    lowerEval (rev h) σ π (swap₂ a b h) (M f) = TensorProduct.comm ℂ π.V σ.V v := by
  rw [lowerEval_eq]
  have e : swap₂ b a (rev h) = (swap₂ a b h (R := K))⁻¹ := (inv_swap₂ K h).symm
  rw [e, inv_mul_cancel, hm.upper_test hp hs f Φ hΦ v hf]
end OAI.NumberTheory.Langlands.FiniteRS

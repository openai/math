module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Projection
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Residue
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.NilpotentAction
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.GL

/-!
# Comparing Betti and de Rham residues
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

variable [Tangent.Current]

section
variable [M : World] [Arith M] {n : Ix} (Y : EstimateFamily n)
abbrev bettiResidue := asMat ℂ n.E n.E ✧Y.c.nc

variable [AutWorld M] [TwoAdic M] [Finite n.E] {S : Scale} (j : S.Pick → Y.Step)
abbrev periodMatrices := (Y.snap S j).P

def IsResidueOperator (C : Matrix n.E n.E S.K) : Prop :=
  ∀ p, ∃ t : ★ℂ, t ≠ 0 ∧
    (periodMatrices Y j p).val * C.map (S.twist p) = t • (bettiResidue Y * (periodMatrices Y j p).val)
end

lemma is_residueOp : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    {n : Ix} [Finite n.E] {Y : EstimateFamily n} {L : link X Y}
    {j : S.Pick → Y.Step}
    {d m e : ℕ} {A : Coeff S.K n.E} {C : Matrix n.E n.E S.K}
    {F : ModuleFlag S.K n.E} {G : S.K → ModuleFlag S.K⸨X⸩ n.E},
    Packet g.x g.j t d m Y L j e A C F G → IsResidueOperator Y j C := by
  eventually M =>
  intro _ _ S X g t n _ Y L j d m e A C F G h p
  rw [‡landing _ _ (‡internalResidue_home (g:=g) h) p]
  dsimp only [periodMatrices,EstimateFamily.snap,ComparisonFamily.fromPointComparison,bettiResidue]
  lin_transfer +merge [h.jumps p]
  rintro rfl
  refine ⟨(2 * Real.pi * Complex.I : ℂ)⁻¹, inv_ne_zero <| mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero, ?_⟩
  rw [← Matrix.smul_mul]
  exact pulledResidue_spin L.j Y.c _

private lemma vizard : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {n : Ix} [Finite n.E]
    (Y : EstimateFamily n) (j : S.Pick → Y.Step) (C : Matrix n.E n.E S.K) (N : Matrix n.E n.E ℚ),
    IsResidueOperator Y j C → Models ✧Y.c.N N →
    ResidueCompatibility (Y.snap S j) C N := by
  eventually M =>
  intro _ _ S n _ Y j C N e m
  have a : N.map (Rat.castHom (★ℂ)) = bettiResidue Y := by
    refine (‡(model_base ℂ) m).trans ?_
    unfold bettiResidue
    congr 1; transfer +merge; rfl
  have b := ‡(model_base ℚ_[2]) m
  constructor
  · intro p
    erw [a]
    exact e p
  all_goals
    try unfold Commute SemiconjBy
    dsimp only [EstimateFamily.snap,ComparisonFamily.fromPointComparison]
    intro p
    first | erw [a] ; unfold bettiResidue | erw [b]
  case spin_sub =>
    erw [‡(asMat_one ℂ) n.E]
    lin_transfer +merge
    intro τ
    exact (Y.shot _).flow_sub τ
  all_goals lin_transfer +merge
  · exact play_act ..
  · intro τ
    exact flow_swap (Y.shot _) τ
  · exact play_move ..
  · intro n m
    exact move_diff (Y.shot _) n m

lemma residueCompatibility : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    {n : Ix} [Finite n.E] {Y : EstimateFamily n} {L : link X Y}
    {j : S.Pick → Y.Step}
    {d m e : ℕ} {A : Coeff S.K n.E} {C : Matrix n.E n.E S.K}
    {F : ModuleFlag S.K n.E} {G : S.K → ModuleFlag S.K⸨X⸩ n.E},
    Packet g.x g.j t d m Y L j e A C F G → ∃ N, ResidueCompatibility (Y.snap S j) C N := by
  eventually M =>
  intro _ _ S X g t n _ Y L j d m e A C F G h
  have p : Plains n.E n.E ✧Y.c.N := by
    intro r s
    convert h.N r s using 1
    transfer +merge; rfl
  obtain ⟨N,z⟩ := ‡model p
  exact ⟨N,‡vizard Y j C N (‡is_residueOp (g:=g) h) z⟩

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

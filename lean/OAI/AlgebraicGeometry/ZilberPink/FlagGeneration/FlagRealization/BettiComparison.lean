module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.ResidueOperator
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.GL

/-!
# Betti comparison for nilpotent residues
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

structure BettiComparison {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] {K T : Type} [Field K] [Field T]
    (σ : K →+* T) (P : GL I T) (N : Matrix I I T) (b : Matrix J I T)
    (C : Matrix I I K) (f : Matrix J I K) : Prop where
  nz : N ≠ 0
  nil : IsNilpotent N
  kill : b * N = 0
  is_residueOp : ∃ t : T, t ≠ 0 ∧ P.val * C.map σ = t • (N * P.val)
  sq : ∃ Q : GL J T, b * P.val = Q.val * f.map σ

lemma BettiComparison.pass {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] {K T : Type} [Field K] [Field T]
    {σ : K →+* T} {P : GL I T} {N b C} {f : Matrix J I K}
    (s : BettiComparison σ P N b C f) :
    f * C = 0 ∧ C ≠ 0 ∧ IsNilpotent C := by
  obtain ⟨t,n,e⟩ := s.is_residueOp
  obtain ⟨Q,q⟩ := s.sq
  refine ⟨?_,?_,?_⟩
  · apply Matrix.map_injective σ.injective
    dsimp only
    rw [Matrix.map_mul]
    suffices Q.val * (f.map σ * C.map σ) = Q.val * (0 : Matrix J I T) from by
      apply_fun ((Q⁻¹).val * ·) at this
      simp only [← Matrix.mul_assoc,Q.inv_mul,Matrix.one_mul] at this
      simpa using this
    rw [← Matrix.mul_assoc,← q, Matrix.mul_assoc, e, Matrix.mul_smul, ← Matrix.mul_assoc,
      s.kill, Matrix.zero_mul, smul_zero, Matrix.mul_zero]
  · rintro rfl
    apply s.nz
    apply P.isUnit.mul_right_cancel
    rw [Matrix.zero_mul, ← smul_eq_zero_iff_right n, ← e]
    simp
  · have c : SemiconjBy P.val (C.map σ) (t • N) := e.trans (Matrix.smul_mul ..).symm
    obtain ⟨a,h⟩ := s.nil.smul t
    use a
    apply Matrix.map_injective σ.injective
    dsimp only
    apply P.isUnit.mul_left_cancel
    rw [Matrix.map_pow,(c.pow_right a).eq,h]
    simp

variable [Tangent.Current]

abbrev bettiProjection [M : World] [Arith M] {n : Ix} {X : InternalSystem} (Y : EstimateFamily n) (L : link X Y) :=
  asMat ℂ X.rank.E n.E ✧(L.π.β.map (algebraMap ℚ ℂ))

lemma bettiComparison : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    {n : Ix} [Finite n.E] {Y : EstimateFamily n} {L : link X Y}
    {j : S.Pick → Y.Step}
    {d m e : ℕ} {A : Coeff S.K n.E} {C : Matrix n.E n.E S.K}
    {F : ModuleFlag S.K n.E} {G : S.K → ModuleFlag S.K⸨X⸩ n.E}
    [Finite X.rank.E] {f : Matrix X.rank.E n.E S.K} (p : S.Pick),
    Packet g.x g.j t d m Y L j e A C F G → RealizesMatrix g (ray Y L) f →
    BettiComparison (S.twist p) (periodMatrices Y j p) (bettiResidue Y) (bettiProjection Y L) C f := by
  eventually M =>
  intro _ _ S X g t n _ Y L j d m e A C F G _ f p h home
  refine ⟨?_,?_,?_,‡is_residueOp (g:=g) h p,?_⟩
  · unfold Ne bettiResidue
    lin_transfer +merge [h.scans]
    intro u hz
    apply u.nz
    apply Matrix.map_injective (algebraMap ℚ ℂ).injective
    simpa [HodgeMetric.BoundaryVariation.nc] using hz
  · have := ‡indexWorld
    use Fintype.card n.E
    unfold bettiResidue
    lin_transfer +merge [IndexWorld.card n]
    rintro rfl
    exact isNilpotent_iff_pow_card.mp (Y.c.nil.map (algebraMap ℚ ℂ).mapMatrix)
  · unfold bettiProjection bettiResidue
    lin_transfer +merge [h.scans]
    intro s
    unfold HodgeMetric.BoundaryVariation.nc
    rw [← Matrix.map_mul,s.kill]; simp
  · rw [‡landing _ _ home p]
    dsimp only [bettiProjection,periodMatrices,EstimateFamily.snap,ComparisonFamily.fromPointComparison]
    lin_transfer +merge [h.jumps p]
    rintro rfl
    exact ⟨_, (L.π.comm _).symm⟩

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.DetectorAction
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.ComparisonMap
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Endomorphisms

/-!
# Horizontal projection and residue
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
variable [M : World] [Arith M] {X : InternalSystem}
variable {n : Ix} (Y : EstimateFamily n) (L : link X Y)

abbrev ray : internalMatrix X X.rank.E n.E := ✧L.π.dR
abbrev internalResidue : internalMatrix X n.E n.E := ✧L.center

end

lemma projection : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    {n : Ix} [Finite n.E] {Y : EstimateFamily n} {L : link X Y}
    {j : S.Pick → Y.Step}
    {d m e : ℕ} {A : Coeff S.K n.E} {C : Matrix n.E n.E S.K}
    {F : ModuleFlag S.K n.E} {G : S.K → ModuleFlag S.K⸨X⸩ n.E}
    {W : ModuleFlag ℚ n.E} [Finite X.rank.E]
    [IndexWorld M] [LocalComparison S.twist] {B : FilteredComparison S.diagram X.rank.E}
    (_ : S.Pick),
    Through g.x t → CompatiblePanel g t (basePanel X) B →
    Packet g.x g.j t d m Y L j e A C F G →
    Acts g t (detectorPanel Y L) (detectorComparison Y j A F W) →
    ∃ f, RealizesMatrix g (ray Y L) f ∧ (detectorComparison Y j A F W).To B f ∧
      (Full g (detectorPanel Y L) (detectorComparison Y j A F W) → (detectorComparison Y j A F W).Out B f) := by
  eventually M =>
  intro _ _ S X g t n _ Y L j d m e A C F G W _ _ _ B p th b h u
  let β : iMat ℚ X.rank.E n.E := ✧L.π.β
  refine (fun z => ?_) (‡link_epi (b := β) (R := ray Y L) p th u b.acts ?_ ?_ ?_)
  · obtain ⟨f,home,q,r⟩ := z
    exact ⟨f,home,q,fun w => r w b.full⟩
  · have s := h.scans
    transfer +zeta +merge [s]
    refine ⟨⟨⟨L.π,rfl,rfl⟩,?_⟩,s.epi⟩
    change _ * Y.c.N = 0 * _
    rw [s.kill,Matrix.zero_mul]
  · intro r s
    convert h.betti r s using 1
    transfer +zeta +merge; rfl
  · intro r s
    convert h.deRham r s using 1
    transfer +merge; rfl

lemma internalResidue_home : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    {n : Ix} [Finite n.E] {Y : EstimateFamily n} {L : link X Y}
    {j : S.Pick → Y.Step}
    {d m e : ℕ} {A : Coeff S.K n.E} {C : Matrix n.E n.E S.K}
    {F : ModuleFlag S.K n.E} {G : S.K → ModuleFlag S.K⸨X⸩ n.E},
    Packet g.x g.j t d m Y L j e A C F G → RealizesMatrix g (internalResidue Y L) C := by
  eventually M =>
  intro _ _ S X g t n _ Y L j d m e A C F G h
  refine h.res.trans ?_
  congr 1; transfer +merge; rfl

lemma internalResidue_horizontal : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    {n : Ix} [Finite n.E] {Y : EstimateFamily n} {L : link X Y}
    {j : S.Pick → Y.Step}
    {d m e : ℕ} {A : Coeff S.K n.E} {C : Matrix n.E n.E S.K}
    {F : ModuleFlag S.K n.E} {G : S.K → ModuleFlag S.K⸨X⸩ n.E} {W : ModuleFlag ℚ n.E},
    Through g.x t → Packet g.x g.j t d m Y L j e A C F G →
    Acts g t (detectorPanel Y L) (detectorComparison Y j A F W) →
    Horizontal A A C := by
  eventually M =>
  intro _ _ S X g t n _ Y L j d m e A C F G W th h u
  let Z := detectorComparison Y j A F W
  have e := ‡internalResidue_home (g := g) h
  refine ‡horiz (B := Z) (C := Z) (U := detectorPanel Y L) (Y := detectorPanel Y L) th u u ?_ e ?_
  · intro r s
    convert h.accept r s using 1
    transfer +merge; rfl
  · transfer +merge
    exact ⟨_,pulledResidue_spin L.j Y.c⟩

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

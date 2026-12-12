module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.BettiTransport
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FullMonodromy
import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Current.OperatorTuples

/-!
# Monodromy span and irreducibility

 The `irreducible_span`/`span_irreducible` proofs adapt
`PeriodBounds.MarkedSystems.Polarizations` (especially `ScalarCoordinate.matrix` in `Mirror`,
`Full.vectors` in `Spectrum`, including code), generalizing
from cage monodromies. We likewise use `OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Current.Model` for Burnside.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

variable {S : Hall} {n : Type} [DecidableEq n] [Fintype n]
local notation "PathQ" => Path.Homotopic.Quotient
local notation "η" => algebraMap ℚ ℂ

section RichAlgebra
variable {α : Type} (ρ : α → Matrix n n ℂ)

lemma irreducible_span
    (h : Submodule.span ℂ (Set.range ρ) = ⊤)
    (M : Submodule ℂ (n → ℂ))
    (m : ∀ (x : α), ∀ v ∈ M, ρ x *ᵥ v ∈ M) :
    M = ⊥ ∨ M = ⊤ := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  obtain ⟨v,mv,e⟩ := (Submodule.ne_bot_iff _).mp hn
  have t : ⊤ ≤ M.comap (LinearMap.applyₗ v ∘ₗ toLin'.toLinearMap) := by
    rw [← h, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact m x _ mv
  have : Nontrivial (n → ℂ) := ⟨_,_,e⟩
  apply top_unique
  rintro w -
  obtain ⟨f,rfl⟩ := IsSimpleModule.toSpanSingleton_surjective (Module.End ℂ (n → ℂ)) e w
  obtain ⟨A,rfl⟩ := toLin'.surjective f
  exact t (Submodule.mem_top (x := A))

open OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Current in
lemma span_irreducible (o : ∃ a, ρ a = 1) (m : ∀ a b, ∃ c, ρ c = ρ a * ρ b)
    (h : ∀ M : Submodule ℂ (n → ℂ),
      (∀ x, ∀ v ∈ M, ρ x *ᵥ v ∈ M) → M = ⊥ ∨ M = ⊤) :
    Submodule.span ℂ (Set.range ρ) = ⊤ := by
  let e := Matrix.toLinAlgEquiv' (R := ℂ) (n := n)
  let M : Model α :=
    ⟨n → ℂ, fun a => e (ρ a)⟩
  have i : M.Irr := fun N s => h N s
  have : FiniteDimensional ℂ M.V := inferInstanceAs (FiniteDimensional ℂ (n → ℂ))
  have word w : ∃ g, M.word w = e (ρ g) := by
    induction w with
    | nil =>
      obtain ⟨a, ha⟩ := o
      refine ⟨a, ?_⟩
      simp [ha]
    | cons a w ih =>
      obtain ⟨g, eq⟩ := ih
      obtain ⟨c, hc⟩ := m a g
      refine ⟨c, ?_⟩
      rw [M.word_cons, eq, hc, map_mul]
  have le : Submodule.span ℂ (Set.range M.word) ≤
      (Submodule.span ℂ (Set.range ρ)).comap e.symm.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    obtain ⟨g, eq⟩ := word w
    change e.symm _ ∈ Submodule.span ℂ (Set.range ρ)
    rw [eq, e.symm_apply_apply]
    exact Submodule.subset_span (Set.mem_range_self _)
  rw [i.word_span] at le
  apply top_unique
  rintro g -
  rw [← e.symm_apply_apply g]
  exact le (Submodule.mem_top (x := e g))

end RichAlgebra

lemma shift_as_betti (V : ArithmeticSystem 2 S n) (x s t : S.Mark) (e : S.loc s = S.loc t) :
    ∃ p, V.betti x x p = V.shift s t e := by
  let p : PathQ x s := .mk (PathConnectedSpace.somePath _ _)
  let q : PathQ t x := .mk (PathConnectedSpace.somePath _ _)
  refine ⟨((p.map S.loc).cast rfl e.symm).trans (q.map S.loc), ?_⟩
  rw [V.betti_trans _ t, V.betti_loc, one_mul]
  exact V.betti_lift _ _ _ p _ e (Path.Homotopic.Quotient.cast_heq ..).symm

lemma rich_betti_iff (V : ArithmeticSystem 2 S n) (x : S.Mark) :
    Rich V ↔ Submodule.span ℂ (Set.range fun p => (V.betti x x p).val.map η) = ⊤ := by
  unfold Rich
  have : Set.range (fun p => (V.betti x x p).val.map η) =
      {M | ∃ s t e, (V.shift s t e).val.map η = M} := by
    ext M
    constructor
    · rintro ⟨p, rfl⟩
      dsimp [ArithmeticSystem.betti]
      exact ⟨_,_,_,rfl⟩
    · rintro ⟨s,t,e,rfl⟩
      obtain ⟨p,hp⟩ := shift_as_betti V x s t e
      exact ⟨p, by rw [← hp]⟩
  rw [this]

lemma rich_betti_irreducible_iff (V : ArithmeticSystem 2 S n) (x : S.Mark) :
    Rich V ↔ ∀ M : Submodule ℂ (n → ℂ),
      (∀ p, ∀ v ∈ M, (V.betti x x p).val.map η *ᵥ v ∈ M) → M = ⊥ ∨ M = ⊤ := by
  rw [rich_betti_iff _ x]
  refine ⟨irreducible_span _, span_irreducible _ ?_ ?_⟩
  · exact ⟨.refl _, by simp⟩
  · intro p q
    exact ⟨q.trans p, by rw [V.betti_trans _ x, Units.val_mul, Matrix.map_mul]⟩

lemma rich_irreducible_iff (V : ArithmeticSystem 2 S n) :
    Rich V ↔ ∀ M : Submodule ℂ (n → ℂ),
      (∀ s t e, ∀ v ∈ M, (V.shift s t e).val.map η *ᵥ v ∈ M) → M = ⊥ ∨ M = ⊤ := by
  rw [rich_betti_irreducible_iff _ S.zero]
  constructor
  · intro h M m
    exact h M (fun _ => m _ _ _)
  · intro h M m
    apply h M
    intro s t e
    obtain ⟨p,hp⟩ := shift_as_betti V S.zero s t e
    rw [← hp]
    exact m p

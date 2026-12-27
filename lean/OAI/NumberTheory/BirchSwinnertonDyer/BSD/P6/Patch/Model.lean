module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.ScreenBasic

/-!
Relative models: matrix presentations of cocycles vanishing at infinity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Function

variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- A model for a Galois representation over a ring: a matrix presentation
of a particular shape, recovering relative cocycles with values in every
finite module.

Over a tight ring it also recovers them on every finitely generated module,
see `Model.rel`. Models specialize to models via any ring map. Models
exist for continuous representations unramified outside S, over any tight
ring equipped with a ℤp-algebra structure with p in S. -/
structure Model (S : Finset Primes) (ρ : RepMat Γ ι R)
    (D : Screen R (Γ × ι)) : Prop where
  size : D.Size (Fintype.card ι)
  finite {M : Type} [AddCommGroup M] [Module R M] [Finite M]
    (z : Γ → ι → M) : D.Accepts (uncurry z) ↔ SmallRel S ρ z

namespace Model

variable {S : Finset Primes} {ρ : RepMat Γ ι R} {D : Screen R (Γ × ι)}

theorem map {A : Type} [CommRing A] (h : Model S ρ D) (f : R →+* A) :
    Model S (pushM f ρ) (D.map f) where
  size := h.size
  finite {M} _ _ _ z := by
    let := Module.compHom M f
    rw [← D.accepts_compHom f, h.finite]
    let : TopologicalSpace M := ⊥
    exact ⟨fun hz => ⟨hz.law,hz.continuous,hz.quiet,hz.arch⟩,
      fun hz => ⟨hz.law,hz.continuous,hz.quiet,hz.arch⟩⟩

section Tight
variable [TopologicalSpace R] [Tight R] {M : Type} [AddCommGroup M]
    [Module R M] [Module.Finite R M] [TopologicalSpace M] [IsModuleTopology R M]

theorem rel (h : Model S ρ D) (z : Γ → ι → M) :
    D.Accepts (uncurry z) ↔ Relative S ρ z := by
  constructor
  · intro hz
    let π := fun n => (Tight.layer R M n).mkQ
    have H (n) : Relative S ρ (fun g => π n ∘ z g) := by
      have := Tight.finite_layer R M n
      have := Tight.discrete_layer R M n
      exact (smallRel_iff.mp ((h.finite _).mp (hz.map (π n))))
    have ext {v w : ι → M} (e : ∀ n, π n ∘ v = π n ∘ w) : v = w :=
      funext fun i => (Tight.layer_embedding R M).injective (funext fun n => congrFun (e n) i)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g g'
      refine ext fun n => ((H n).law _ _).trans ?_
      rw [← map_act]
      exact funext fun _ => (map_add (π n) _ _).symm
    · refine continuous_pi fun i =>
        (Tight.layer_embedding R M).continuous_iff.mpr (continuous_pi fun n => ?_)
      exact (continuous_apply i).comp (H n).continuous
    · intro q hq g hg
      exact ext fun n => ((H n).quiet q hq g hg).trans (funext fun _ => (map_zero (π n)).symm)
    · exact ext fun n => (H n).arch.trans (funext fun _ => (map_zero (π n)).symm)
  · intro hz
    refine D.accepts_separate _ fun x hx => Tight.separate R M ?_
    intro N _ _ _ f
    apply hx
    let : TopologicalSpace N := ⊥
    have : DiscreteTopology N := ⟨rfl⟩
    have := Tight.continuousSMul_finite R N
    exact (h.finite _).mpr (hz.map (IsModuleTopology.continuous_of_linearMap f))

variable [ContinuousAdd M]

variable (M) in
/-- The linear isomorphism recovering relative cocycles from a model, on
finitely generated modules. For the kernel description precompose with
`D.spaceEquiv M`. -/
def spaceEquiv (h : Model S ρ D) :
    D.space M ≃ₗ[R] Relative.space S ρ M where
  toFun z := ⟨curry z.val,(h.rel _).mp z.property⟩
  invFun z := ⟨uncurry z.val,(h.rel _).mpr z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem spaceEquiv_apply (h : Model S ρ D) (z : D.space M) :
    (h.spaceEquiv M z).val = curry z.val := rfl

theorem spaceEquiv_symm_apply (h : Model S ρ D) (z : Relative.space S ρ M) :
    ((h.spaceEquiv M).symm z).val = uncurry z.val := rfl

end Tight

end Model

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianEuler

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

variable {K : Type} [Field K]

/-- Model of H¹(A) = Hom_{ℤℓ}(Tℓ(A), ℂ), with its Galois action. -/
structure TateDual (A : Points K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] where
  V : Type
  [add : AddCommGroup V]
  [moduleC : Module ℂ V]
  [fin : FiniteDimensional ℂ V]
  ρ : Representation ℂ (Galois K) V
  pair : V →ₗ[ℂ] (tate A ℓ →+ ℂ)
  linear (v : V) : IsLinear (pair v)
  perfect (f) : IsLinear f → ∃! v, pair v = f
  galois (σ v x) : pair (ρ σ v) x = pair v (onTate (A.act σ⁻¹) x)

attribute [instance] TateDual.add TateDual.moduleC TateDual.fin

namespace TateDual

variable {A : Points K} {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]

def ofH1 (H : H1 A ℓ) : TateDual A ℓ where
  V := H.V
  ρ := H.ρ
  pair := H.pair
  linear := H.linear
  perfect := H.perfect
  galois := H.galois

/-- Pullback is already determined by precomposition on the Tate module. -/
theorem exists_pull (H : TateDual A ℓ) (u : A.Hom A) :
    ∃ f : Module.End ℂ H.V, ∀ v x, H.pair (f v) x = H.pair v (onTate (u.app _) x) := by
  let t : tate A ℓ →+ tate A ℓ :=
    { toFun := onTate (u.app _)
      map_zero' := by ext n; exact map_zero (u.app _)
      map_add' := by intro x y; ext n; exact map_add (u.app _) _ _ }
  have linear (v : H.V) : IsLinear ((H.pair v).comp t) := by
    intro a x y h
    apply H.linear v a (t x) (t y)
    intro n
    change u.app _ (y.val n) = _ • u.app _ (x.val n)
    rw [h, map_nsmul]
  choose f hf using fun v => (H.perfect _ (linear v)).exists
  have inj : Function.Injective H.pair := fun _ b h =>
    (H.perfect _ (H.linear b)).unique h rfl
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, fun v x => DFunLike.congr_fun (hf v) x⟩
  · intro v w
    apply inj
    rw [hf, map_add, map_add, hf, hf]
    rfl
  · intro a v
    apply inj
    rw [hf, map_smul, RingHom.id_apply, map_smul, hf]
    rfl

def toH1 (H : TateDual A ℓ) : H1 A ℓ where
  V := H.V
  ρ := H.ρ
  pull u := (H.exists_pull u).choose
  pair := H.pair
  linear := H.linear
  perfect := H.perfect
  galois := H.galois
  natural u := (H.exists_pull u).choose_spec

end TateDual

variable [NumberField K]

def IsEulerProduct (A : Points K) (D : EulerProduct K) : Prop :=
  ∀ (v : FinitePrime K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ],
    ¬ ℓ.val ∣ q v → ∀ H : TateDual A ℓ, IsFactor v H.ρ (D v)

theorem isEulerProduct_iff {A : Points K} {D : EulerProduct K} :
    IsEulerProduct A D ↔ IsEuler A D :=
  ⟨fun h v ℓ _ hv H => h v ℓ hv (.ofH1 H), fun h v ℓ _ hv H => h v ℓ hv H.toH1⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

end

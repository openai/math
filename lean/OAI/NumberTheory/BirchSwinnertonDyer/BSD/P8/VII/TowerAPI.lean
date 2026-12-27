module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Room
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SurfaceAPI
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Tower.Doors

/-!
# Field arithmetic for the VII example
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open BSDSpec.P8.VII BSD.Common NumberField Polynomial

/-- Features of the quintic field used in the Selmer calculation. -/
structure Palette (K : Type) [Field K] [NumberField K] (θ : 𝓞 K) : Prop where
  root : (quintic _).eval θ = 0
  degree : Module.finrank ℚ K = 5
  gen : Algebra.adjoin ℚ ({(θ : K)} : Set K) = ⊤
  norm_deriv : Algebra.norm ℚ ((derivative (quintic K)).eval (θ : K)) = 2297
  sig : InfinitePlace.nrRealPlaces K = 1
  pid : IsPrincipalIdealRing (𝓞 K)
  two : Prime (2 : 𝓞 K)

theorem palette : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K), Palette K θ := by
    obtain ⟨K,k,n,⟨m⟩⟩ := Tower.exists_model
    exact ⟨K,k,n,m.theta,m.theta_root,m.degree,m.pb.adjoin_gen_eq_top,
      Tower.norm_deriv m.pb m.minimal,m.signature,m.pid,m.two⟩

theorem quintic_mod_two : Irreducible (quintic (ZMod 2)) := by
    exact Tower.mod_two

theorem square_two (n : ℤ) (h : n % 8 = 1) : IsSquare (n : ℚ_[2]) := by
    exact Tower.dyadic n h

theorem no2 (x : J.pts ℚ_[2]) (hx : (2 : ℕ) • x = 0) : x = 0 := by
    exact Tower.silent_two x hx

theorem branch_perm (σ : Equiv.Perm (Branch (AlgebraicClosure ℚ))) :
    ∃ g : GalAbs ℚ, ∀ b, Branch.map g.toRingEquiv.toRingHom b = σ b := by
    obtain ⟨g,rfl⟩ := Tower.perm_surj σ
    exact ⟨g,fun _ => rfl⟩

theorem story : Story := by
    exact Tower.narrative

theorem totallyReal {F : Type} [Field F] [NumberField F] (h : InTower F) :
    IsTotallyReal F := by
    exact Tower.totally h

theorem room {F : Type} [Field F] [NumberField F] [Places F] [Algebra ℚ F] (h : InTower F) :
    Room J F := by
    exact Tower.access h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

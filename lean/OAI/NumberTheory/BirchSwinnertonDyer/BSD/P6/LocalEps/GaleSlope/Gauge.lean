module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Inertial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Leaves
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Slope.Permutation

/-! # Calibrating the inertial slope -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

open Common Common.Hodge
open Module Filter Topology
variable {p : Nat.Primes}


variable (S : Slope p)

open _root_.Representation Representation

theorem calibrated_inertial :
    ∃ L : (localInertia ℚ_[p] → ℚ) →ₗ[ℚ] ℝ, Calibrated L ∧
      ∀ V : CRep ℚ_[p] (Gp p), ∀ [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V],
        Positive V → Eligible V → ∀ t, (∀ g, smoke V g = (t g : ℚ)) → L t = S.s V := by
  obtain ⟨L,hL⟩ := inertial S
  let u : (localInertia ℚ_[p] → ℚ) →ₗ[ℚ] (localInertia ℚ_[p] → Snow p) :=
    { toFun := fun t g => t g
      map_add' t t' := funext (fun _ => Rat.cast_add ..)
      map_smul' a t := funext (fun g => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_mul,
          RingHom.id_apply, Rat.smul_def]) }
  refine ⟨L.comp u, ?_, ?_⟩
  · intro K
    obtain ⟨e,A,_,_,he,ha,htr,hs⟩ := S.permutation K
    have hn := near_of_finite_range ha
    have hp := hL _ (artin_twist hn 1 one_pos).1 ((Eligible.artin hn).twist 1)
    rw [smoke_twist, hs] at hp
    apply mul_left_cancel₀ (show (e : ℝ) ≠ 0 by positivity)
    rw [← hp, LinearMap.comp_apply, ← nsmul_eq_mul, ← map_nsmul]
    congr 1
    funext g
    rw [smoke_artin hn, ← Representation.character, htr g g.property,
      map_mul, map_natCast, map_natCast, Pi.smul_apply, nsmul_eq_mul]
    exact congrArg (_ * ·) (Rat.cast_natCast _)
  · intro V _ _ hp he t ht
    rw [← hL V hp he, LinearMap.comp_apply]
    exact congrArg L (funext ht).symm

theorem slope_tax
    {V : CRep ℚ_[p] (Gp p)} [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
    (hp : Positive V) (he : Eligible V)
    {k W : Type*} [Field k] [CharZero k] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k (Gp p) W)
    (h : ∀ᶠ g : localInertia ℚ_[p] in 𝓝 1, ρ g = 1)
    (ht : ∀ g, ∃ q : ℚ, smoke V g = (q : Snow p) ∧ ρ.character g = (q : k)) :
    S.s V = tax ρ ∧ MeasureTheory.IntegrableOn (notch ρ) (Set.Ioi (-1)) := by
  obtain ⟨L,hL,hL'⟩ := calibrated_inertial S
  choose t ht ht' using ht
  obtain ⟨a,b⟩ := charge ρ hL h t ht'
  exact ⟨(a.trans (hL' V hp he t ht)).symm,b⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Handoff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusMixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW.Horizontal

/-!
# Comparing through weight two
-/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff

open AlgebraicGeometry CategoryTheory Filter
open BSDSpec BSDSpec.Tariff BSDSpec.Moon BSDSpec.Trace BSDSpec.Abelian
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}

variable {d : ℕ}

private theorem complete_ft (Z : Complete K d) : FiniteTypeZ Z.Z := by
  have : FiniteTypeZ (base K) := (Base.integers K).model.ft
  have := Z.op
  have := FiniteTypeZ.of_open Z.i
  have := Z.proper
  exact FiniteTypeZ.of_morphism Z.z

variable [Places K]
variable (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

private theorem pure_charge {f : X ⟶ base K} {s : Set X}
    {C : Rho (Galois K)} (h : Charge d f s C) :
    IsPure (standard K) ℓ ⊥ 2 (shift ℓ C).dual := by
  have a : IsPure (standard K) ℓ ⊥ 0 C.dual :=
    h.1.dual.isPure fun σ => by rw [Rho.char_dual, h.2]; exact natCast_mem _ _
  have b := a.twist 1
  rw [pow_one] at b
  exact b.iso (Rho.dual_dual _).symm

theorem scene (pic : PicStep)
    (smooth : ∀ (K : Type) [Field K] [NumberField K] [Places K]
      (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ], TraceStep (standard K) ℓ) :
    Scene canonical := by
  intro K _ _ d Y U y Z j k A a s t _ _ _ comm thinY thinZ av compat
  let := choices K
  have := complete_ft Z
  let F := standard K
  obtain ⟨ry, hy⟩ := LW.complement F j thinY
  obtain ⟨rz, hz⟩ := LW.complement F k thinZ
  refine ⟨ry, rz, ?_⟩
  intro ℓ _
  have smoothF : TraceStep F ℓ := smooth K ℓ
  obtain ⟨ae, ah⟩ := smoothF.abelian a av
  obtain ⟨ze, zh⟩ := smoothF.complete Z
  refine ⟨ae 2, ze 2, ?_⟩
  intro HA HZ CY CZ a2 z2 cy cz
  change Feed F _ _ _ _ _
  obtain ⟨TA, a1⟩ := ae 1
  obtain ⟨TZ, z1⟩ := ze 1
  have iso := pic Z a ℓ av compat z1 a1
  obtain ⟨ap, ax, alt⟩ := ah _ _ a1 a2
  obtain ⟨zp, zx, curve⟩ := zh _ _ z1 z2
  refine ⟨⟨a, av⟩, ?_, ?_, alt, curve⟩
  · intro i
    cases i
    · exact ap
    · exact zp
    · exact pure_charge ℓ cy
    · exact pure_charge ℓ cz
  refine ((((hy _ cy).sub (hz _ cz)).add zx).sub ax).congr' ?_ (.of_forall fun _ => rfl)
  have eventually : ∀ᶠ v : F.V in cofinite, cyclo K ℓ (F.frob v) = F.q v := by
    filter_upwards [FPlace.tendsto_p.eventually (eventually_cofinite_ne ℓ)]
      with v hv using cyclo_frob v hv
  filter_upwards [eventually] with v hv
  rw [comm]
  have sh (C) : (shift ℓ C).char (F.frob v)⁻¹ = F.q v * C.char (F.frob v)⁻¹ := by
    rw [shift, Rho.char_dual, inv_inv, Rho.char_twist, hv, Rho.char_dual]
  simp only [expansion, traceW, net, correction, sh, iso.char_eq]
  have hp : (F.q v : ℂ) ≠ 0 := by
    rw [F.q_eq]
    exact_mod_cast (one_lt_q _).ne_zero
  field_simp
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff

module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Parabolic
import OAI.NumberTheory.Transcendence.Groups.Lie.Cochar
import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Lie algebra as substructure

Generalizes `OAI.NumberTheory.Transcendence/IteratedPeriods/Iteration/Window/Adjoint`'s
`isSub_see` computation from the OpenAI Periods release,
allowing a rational group containing the MT group.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups Matrix

open Module

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : Type} [DecidableEq n] [Fintype n]
variable {G G' : Subgroup (GL n ℂ)} {M : MHS n}

@[expose] def tangentVec (G : Subgroup (GL n ℂ)) : Submodule ℂ (n × n → ℂ) :=
  (tangent G).map vectorize.toLinearMap

theorem isSub_tangentVec (hG : DefinedOver ℚ (SetLike.coe G)) (h : M.mt ≤ G) :
    (M.dual.tens M).IsSub (tangentVec G) := by
  rw [MHS.isSub_iff]
  constructor
  · rintro σ hs _ ⟨A, hA, rfl⟩
    change twist σ A.vec ∈ tangentVec G
    rw [twist_vec]
    exact ⟨_, hG.lieOf σ hs hA, rfl⟩
  · rintro t _ ⟨A, hA, rfl⟩
    change _ *ᵥ A.vec ∈ tangentVec G
    rw [MHS.tens_action, MHS.dual_action, glTens_dual_vec]
    exact ⟨_, conj_mem_lieOf (h (M.action_mem_mt t)) hA, rfl⟩

variable (M) (F : ℤ → Submodule ℂ (n → ℂ))

theorem orbitRank_mono (h : G ≤ G') : orbitRank (tangent G) F ≤ orbitRank (tangent G') F :=
  Submodule.finrank_mono (Submodule.map_mono (show tangent G ≤ tangent G' from lieOf_mono h))

variable (G)

theorem orbitRank_add :
    orbitRank (tangent G) F + finrank ℂ ↥(tangent G ⊓ parabolic F) = finrank ℂ (tangent G) := by
  have h :=
    (parabolic F).mkQ.finrank_map_add_finrank_inf_ker (tangent G)
  rw [Submodule.ker_mkQ] at h
  exact h

theorem orbitRank_end :
    orbitRank (tangent G) M.F + finrank ℂ ↥(tangentVec G ⊓ (M.dual.tens M).F 0) =
      finrank ℂ (tangentVec G) := by
  have e : ((M.dual.tens M).F 0).comap vectorize.toLinearMap = parabolic M.F :=
    (Submodule.ext (parabolic_iff M)).symm
  rw [tangentVec, Submodule.map_inf_eq_map_inf_comap, e, vectorize.finrank_map_eq,
    vectorize.finrank_map_eq, orbitRank_add]

end OAI.AlgebraicGeometry.ZilberPink.Period

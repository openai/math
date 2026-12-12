module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.FlagSplit
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Dual
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Convolution

/-!
# Filtered retractions

For a strict mono or epi between well-formed filtrations.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Function OAI.NumberTheory.Transcendence.PeriodBounds
open MarkedSystems.FormalFlags FlagInterpolation

variable {K : Type} [Field K]
variable {i j : Type} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]

open FlagGeneration

omit [Fintype j] [DecidableEq i] [DecidableEq j] in
lemma inj_comap {F : ModuleFlag K i} {G : ModuleFlag K j} {f : Matrix j i K}
    (h : F.Good) (e : G.comap f = F) : Injective f.mulVec := by
  obtain ⟨a,ha⟩ := h.bot
  intro x y hxy
  apply sub_eq_zero.mp
  rw [← Submodule.mem_bot (R := K), ← ha, ← e, ModuleFlag.mem_comap,
    mulVec_sub, hxy, sub_self]
  exact Submodule.zero_mem _

omit [DecidableEq j] in
lemma split_comap {F : ModuleFlag K i} {G : ModuleFlag K j} {f : Matrix j i K}
    (h : F.Good) (g : G.Good) (e : G.comap f = F) :
    ∃ r, Split F G f r := by
  obtain ⟨r,l,m⟩ := ModuleFlag.retract g (inj_comap h e)
  rw [← e]
  exact ⟨r,l,Maps.of_pull,push_le.mp m⟩

omit [DecidableEq i] [DecidableEq j] in
lemma maps_dual {F : ModuleFlag K i} {G : ModuleFlag K j} {f : Matrix j i K} (h : Maps F G f) :
    Maps (dualF G) (dualF F) fᵀ := by
  rw [← push_le]
  change ModuleFlag.map fᵀ _ ≤ _
  rw [← dualF_comap]
  exact fun _ => dotPerp_anti (le_pull.mpr h _)

omit [DecidableEq j] in
lemma Split.dual {F : ModuleFlag K i} {G : ModuleFlag K j} {f : Matrix j i K} {r : Matrix i j K}
    (h : Split F G f r) : Split (dualF F) (dualF G) rᵀ fᵀ :=
  ⟨by rw [← transpose_mul,h.left,transpose_one], maps_dual h.retract, maps_dual h.maps⟩

omit [DecidableEq i] in
lemma split_map {F : ModuleFlag K i} {G : ModuleFlag K j} {f : Matrix j i K}
    (h : F.Good) (g : G.Good) (e : F.map f = G) :
    ∃ r, Split G F r f := by
  obtain ⟨r,k⟩ := split_comap (dualF_good g) (dualF_good h) (f := fᵀ)
    (by rw [← dualF_map,e])
  exact ⟨rᵀ,by simpa only [dualF_dualF,transpose_transpose] using k.dual⟩

end OAI.AlgebraicGeometry.ZilberPink.Availability

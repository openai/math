module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.WaveCfg
public import OAI.NumberTheory.BSD.RADCOM.C12.ZSeq
import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts

/-!
# C10 configurations

Wave choices indexed along an outer ultrafilter, and limiting effective
probe coordinate. No wave widths here; see `CfgPulse` for those.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open scoped Quaternion
open Filter Topology

abbrev Cfg (G : QGroup) (ι : Type*) := WaveCfg (ZSeq G ι) ℍ

namespace Cfg
variable {G : QGroup} {ι κ : Type*}

def value (U : Ultrafilter ι) : Cfg G ι → ℍ :=
  WaveCfg.effect fun q z => q * (z.lim U).s

def actual (i : ι) : Cfg G ι → ℍ :=
  WaveCfg.effect fun q z => q * (z i).s

def comp (x : Cfg G ι) (f : κ → ι) : Cfg G κ := x.map (·.comp f) id

variable (U : Ultrafilter ι)

@[simp] theorem value_blank : value (G := G) U .blank = 0 := rfl

@[simp] theorem value_H (q) : value (G := G) U (.H q) = q := rfl

@[simp] theorem value_V (q) (z : ZSeq G ι) : value U (.V q z) = q * (z.lim U).s := rfl

theorem value_V_one (q) : value (G := G) U (.V q 1) = q := by
  rw [value_V, ZSeq.lim_one, Z.s_one, mul_one]

@[simp] theorem actual_blank (i : ι) : actual (G := G) i .blank = 0 := rfl

@[simp] theorem actual_H (i : ι) (q) : actual (G := G) i (.H q) = q := rfl

@[simp] theorem actual_V (i : ι) (q) (z : ZSeq G ι) :
    actual i (.V q z) = q * (z i).s := rfl

theorem actual_V_one (i : ι) (q) : actual (G := G) i (.V q 1) = q := by
  rw [actual_V, ZSeq.one_apply, Z.s_one, mul_one]

variable (x : Cfg G ι)

theorem tendsto : Tendsto (fun i => x.actual i) U (𝓝 (x.value U)) := by
  cases x with
  | blank | H => exact tendsto_const_nhds
  | V q z => exact tendsto_const_nhds.mul ((Z.continuous_s.tendsto _).comp (z.tendsto U))

theorem actual_compact : ∃ K, IsCompact K ∧ ∀ i, x.actual i ∈ K := by
  cases x with
  | blank => exact ⟨{0}, isCompact_singleton, fun _ => rfl⟩
  | H q => exact ⟨{q}, isCompact_singleton, fun _ => rfl⟩
  | V q z =>
    obtain ⟨K, hK, h⟩ := z.compact
    exact ⟨_, hK.image ((continuous_const (y := q)).mul Z.continuous_s),
      fun i => ⟨_, h i, rfl⟩⟩

theorem actual_bdd : ∃ B, ∀ i, ‖x.actual i‖ ≤ B := by
  obtain ⟨K, hK, h⟩ := x.actual_compact
  obtain ⟨B, hB⟩ := hK.bddAbove_image continuous_norm.continuousOn
  exact ⟨B, fun i => hB ⟨_, h i, rfl⟩⟩

theorem actual_eq_zero (i : ι) : x.actual i = 0 ↔ x.value U = 0 := by
  cases x with
  | blank | H => rfl
  | V q z =>
    simp only [actual_V, value_V, mul_eq_zero, Z.s_ne_zero, or_false]

@[simp] theorem actual_comp (f : κ → ι) (j : κ) :
    (x.comp f).actual j = x.actual (f j) := by
  cases x <;> rfl

@[simp] theorem isV_comp (f : κ → ι) : (x.comp f).IsV ↔ x.IsV := x.isV_map _ _

@[simp] theorem isH_comp (f : κ → ι) : (x.comp f).IsH ↔ x.IsH := x.isH_map _ _

end Cfg
end OAI.NumberTheory.BSD.RADCOM.C10

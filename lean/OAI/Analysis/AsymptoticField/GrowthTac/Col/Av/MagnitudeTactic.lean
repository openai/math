module

public import OAI.Analysis.AsymptoticField.GrowthTac.Col.FieldTactic
public import OAI.Analysis.AsymptoticField.StandardScale.Definition


open OAI.Analysis.AsymptoticField.SequenceGrowth OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

public section

namespace AsymptoticField.GrowthTac.Col.Av

open LossCone

variable [Scale]

section
variable {X X₀ : Type} [NormedAddCommGroup X₀] [Model X (fun _ => X₀)]

theorem limited (x : X) : Limited x ↔ arch.Below (clean (cmag x)) (clean 1) :=
  arch_iff

theorem anear [NormedAddCommGroup X] (x y : X) :
    x ≈ₛ y ↔ ¬ arch.Below (clean 1) (clean (cmag (x-y))) :=
  arch_lt_iff
end

variable {c : LossCone} (hc : colSharp.Refines c)

local notation "ν[" t "]" => c.val (clean t)
local notation "μ[" t "]" => c.val (clean (cmag t))

include hc in
theorem mag_real (a : 𝓡) : Ev i, μ[a] i = ν[a] i := by
  simpa only [cmag_real] using abs_eq (x := a) hc

variable {X : Type} {E : ℕ → Type} [Model X E]
  [∀ i, SeminormedAddCommGroup (E i)]
variable {x y : X}

theorem mag_eq (h : x = y) : Ev i, μ[x] i = μ[y] i :=
  of_eq _ (congrArg cmag h)

variable [∀ i, NormedSpace ℝ (E i)]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]

theorem mag_ne (h : ¬ x = 0) : Ev i, 0 < μ[x] i :=
  of_ne _ (mt cmag_eq_zero.mp h)

theorem mag_ne' (h : ¬ 0 = x) : Ev i, 0 < μ[x] i :=
  mag_ne (Ne.symm h)

theorem mag_zero : Ev i, μ[(0 : X)] i = 0 := by
  rw [cmag_zero]
  exact zero c

theorem mag_neg : Ev i, μ[-x] i = μ[x] i := of_eq _ (cmag_neg _)

section
include hc

theorem mag_smul (a : 𝓡) : Ev i, μ[a • x] i = ν[a] i * μ[x] i := by
  rw [cmag_smul]
  have hm := mul_eq (x := |a|) (y := cmag x) hc
  have ha := abs_eq (x := a) hc
  internal i
  rw [hm, ha]

theorem mag_add :
    Ev i, Trop.Trigger (μ[x+y] i)
      (Triangle (ν[2] i) (μ[x] i) (μ[y] i) (μ[x+y] i)) := by
  apply triangle hc <;> simp only [abs_of_nonneg (cmag_nonneg _)]
  · exact cmag_add_le ..
  · simpa using cmag_add_le (x+y) (-y)
  · rw [add_comm x]; simpa using cmag_add_le (y+x) (-x)

theorem mag_sub :
    Ev i, Trop.Trigger (μ[x-y] i)
      (Triangle (ν[2] i) (μ[x] i) (μ[y] i) (μ[x-y] i)) := by
  rw [sub_eq_add_neg]
  simpa only [cmag_neg] using mag_add (x := x) (y := -y) hc

variable {Y : Type} {F : ℕ → Type} [Model Y F]
  [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F]

theorem mag_prod (z : Y) : Ev i, μ[(x,z)] i = max (μ[x] i) (μ[z] i) := by
  rw [cmag_prod]
  exact max_eq hc (cmag_nonneg _) (cmag_nonneg _)

theorem mag_fst (p : X × Y) : Ev i, μ[p.1] i ≤ μ[p] i :=
  nn_mono hc (cmag_nonneg _) (by rw [cmag_prod]; exact le_max_left ..)

theorem mag_snd (p : X × Y) : Ev i, μ[p.2] i ≤ μ[p] i :=
  nn_mono hc (cmag_nonneg _) (by rw [cmag_prod]; exact le_max_right ..)
end

theorem mag_norm (x : X) : Ev i, fine.val (clean (cmag x)) i = ‖x‖ := by
  simpa only [norm_cmag] using fine_norm (cmag x)

meta section

open Lean

def groups (op : GrowthTac.Op) : List (List Name) :=
  let base := Col.groups op
  if op.head != ``cmag then base else
  let opRules := match op.inner with
    | ``OfNat.ofNat => [``mag_zero]
    | ``Neg.neg => [``mag_neg]
    | ``HSMul.hSMul => [``mag_smul]
    | ``HAdd.hAdd => [``mag_add]
    | ``HSub.hSub => [``mag_sub]
    | ``Prod.mk => [``mag_prod]
    | _ => []
  let proj := match op.inner with
    | ``Prod.fst => [``mag_fst]
    | ``Prod.snd => [``mag_snd]
    | _ => []
  let norm := if op.mode == `fine then [``mag_norm] else []
  (``mag_real :: opRules) :: proj :: norm :: base

def kit : GrowthTac.Kit := { Col.kit with
  bridges := Col.bridges ++ [
    ⟨``Limited, `arch, ``limited⟩,
    ⟨``ANear, `arch, ``anear⟩]
  eqRules := Col.kit.eqRules ++ [``mag_eq]
  neRules := Col.kit.neRules ++ [``mag_ne, ``mag_ne']
  inspectArg := (· == ``cmag)
  matchInstances := true
  rules := groups
  nnRules := fun n => if n == ``cmag then [``cmag_nonneg] else Col.nnRules n
}

elab &"actrop" args:GrowthTac.growthArgs : tactic =>
  kit.tactic `actrop args

end

end AsymptoticField.GrowthTac.Col.Av

end

end OAI.Analysis

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Positive frequency intervals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

/-- A positive-frequency band, specified by its endpoints. -/
@[ext]
structure Band where
  a : ℝ
  b : ℝ
  pos : 0 < a
  lt : a < b

namespace Band

variable (I J : Band)

def mass := 1 / I.a - 1 / I.b

def len := Real.log (I.b / I.a)

def range := Set.Ioo I.a I.b

def inside : Prop := J.a < I.a ∧ I.b < J.b

def sub : Prop := J.a ≤ I.a ∧ I.b ≤ J.b

instance : Inhabited Band := ⟨⟨1, 2, by norm_num, by norm_num⟩⟩

lemma pos_b : 0 < I.b := lt_trans I.pos I.lt

lemma mass_pos : 0 < I.mass := sub_pos.mpr (one_div_lt_one_div_of_lt I.pos I.lt)

lemma len_pos : 0 < I.len := Real.log_pos ((one_lt_div I.pos).mpr I.lt)

/-- Allowable sizes for symmetric perturbation. -/
def interval := Set.Ioo ((I.a - I.b) / 2) I.a

lemma zero_mem : 0 ∈ I.interval := ⟨by linarith [I.lt], I.pos⟩

def grow (x : ℝ) : Band :=
  if hx : x ∈ Set.Ioo ((I.a - I.b) / 2) I.a then
    ⟨I.a - x, I.b + x, by linarith [hx.2], by linarith [hx.1]⟩
  else I

lemma grow_a {x : ℝ} (hx : x ∈ I.interval) : (I.grow x).a = I.a - x := by
  unfold interval at hx
  simp [grow, hx]

lemma grow_b {x : ℝ} (hx : x ∈ I.interval) : (I.grow x).b = I.b + x := by
  unfold interval at hx
  simp [grow, hx]

@[simp] lemma grow_zero : I.grow 0 = I := by ext <;> simp [grow_a, grow_b, zero_mem]

lemma interval_mem : I.interval ∈ nhds 0 := Ioo_mem_nhds I.zero_mem.1 I.zero_mem.2

end Band
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

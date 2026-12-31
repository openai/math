module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Speed
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Fast speeds

Along the speeds with level a positive multiple of 1000, exponential
growth dominates all polynomial-in-level costs.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock
open Filter

def race (m : ℕ) : Speed := ⟨1000*(m+1), by omega⟩
def rush : Filter Speed := map race atTop

instance : rush.NeBot := by unfold rush; infer_instance

def Speed.tick (g : Speed) : ℕ := 2 ^ (g.s / 1000)

lemma Speed.tick_pos (g : Speed) : 0 < g.tick := pow_pos (by decide) _

lemma Speed.tick_le (g : Speed) : g.tick ≤ g.N :=
  Nat.pow_le_pow_right (by decide) (Nat.div_le_self ..)

lemma tick_pow : ∀ᶠ g in rush, g.tick ^ 1000 = g.N := by
  rw [rush,eventually_map]
  apply Eventually.of_forall
  intro m
  simp only [Speed.tick,race,Speed.N,Nat.mul_div_cancel_left _ (show 0 < 1000 by decide),
    ← pow_mul,mul_comm (m+1)]

lemma large (c : ℝ) : ∀ᶠ g in rush, c ≤ g.H := by
  obtain ⟨n,hn⟩ := exists_nat_gt c
  rw [rush,eventually_map]
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hn.le.trans ((Nat.cast_le (α := ℝ) |>.mpr
    (show n ≤ (race m).s by simp only [race]; omega)).trans (le_add_of_nonneg_right zero_le_one))

lemma fast (d : ℕ) : ∀ᶠ g in rush, g.H ^ d ≤ (g.tick:ℝ) := by
  rw [rush,eventually_map]
  have he := (tendsto_pow_const_div_const_pow_of_one_lt (2*d) (show (1:ℝ)<2 by norm_num)).eventually
    (ge_mem_nhds (show (0:ℝ)<1 from zero_lt_one))
  filter_upwards [he,eventually_ge_atTop 3000] with m hm hm'
  have htop : (m:ℝ)^(2*d) ≤ 2^m := by
    have hh : (m:ℝ)^(2*d) ≤ 1 * 2^m := (div_le_iff₀ (by positivity)).mp hm
    rwa [one_mul] at hh
  have hle : (race m).H ≤ (m:ℝ)^2 := by
    simp only [race,Speed.H]; push_cast
    nlinarith only [show (3000:ℝ) ≤ m by exact_mod_cast hm']
  apply (pow_le_pow_left₀ (race m).H_pos.le hle d).trans
  rw [← pow_mul]
  apply htop.trans
  simp only [Speed.tick,race,Nat.mul_div_cancel_left _ (show 0 < 1000 by decide)]
  push_cast
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Nonnegative, polynomial in level (as an estimate). -/
def Cheap (x : Speed → ℝ) : Prop :=
  ∃ d : ℕ, ∀ᶠ g in rush, 0 ≤ x g ∧ x g ≤ g.H ^ d

namespace Cheap

variable {x y : Speed → ℝ}

lemma const {c : ℝ} (hc : 0 ≤ c) : Cheap fun _ => c :=
  ⟨1, (large c).mono fun _ h => ⟨hc, by simpa⟩⟩

lemma H : Cheap Speed.H :=
  ⟨1, Eventually.of_forall fun g => ⟨g.H_pos.le, by simp⟩⟩

lemma add (hx : Cheap x) (hy : Cheap y) : Cheap fun g => x g + y g := by
  obtain ⟨d,hx⟩ := hx
  obtain ⟨e,hy⟩ := hy
  refine ⟨max d e+1,?_⟩
  filter_upwards [hx,hy] with g a b
  refine ⟨add_nonneg a.1 b.1,(add_le_add
    (a.2.trans (pow_le_pow_right₀ g.H_one (le_max_left d e)))
    (b.2.trans (pow_le_pow_right₀ g.H_one (le_max_right d e)))).trans ?_⟩
  rw [pow_succ,← mul_two]
  exact mul_le_mul_of_nonneg_left (le_trans (by norm_num) g.deep') (pow_nonneg g.H_pos.le _)

lemma mul (hx : Cheap x) (hy : Cheap y) : Cheap fun g => x g * y g := by
  obtain ⟨d,hx⟩ := hx
  obtain ⟨e,hy⟩ := hy
  refine ⟨d+e,?_⟩
  filter_upwards [hx,hy] with g a b
  rw [pow_add]
  exact ⟨mul_nonneg a.1 b.1,mul_le_mul a.2 b.2 b.1 (pow_nonneg g.H_pos.le _)⟩

lemma pow (hx : Cheap x) (d : ℕ) : Cheap fun g => x g ^ d := by
  induction d with
  | zero => simp only [pow_zero]; exact const zero_le_one
  | succ d ih => simp only [pow_succ]; exact ih.mul hx

lemma tick (hx : Cheap x) : ∀ᶠ g in rush, x g ≤ g.tick := by
  obtain ⟨d,hx⟩ := hx
  exact (hx.and (fast d)).mono fun _ h => h.1.2.trans h.2

lemma N (hx : Cheap x) : ∀ᶠ g in rush, x g ≤ g.N :=
  hx.tick.mono fun g h => h.trans (Nat.cast_le.mpr g.tick_le)

end Cheap
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock

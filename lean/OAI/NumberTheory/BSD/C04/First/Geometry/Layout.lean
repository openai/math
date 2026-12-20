module
public import OAI.NumberTheory.BSD.C04.Layout
public import OAI.NumberTheory.BSD.C04.First.Chart

/-!
## Residual chart layout, with constant offset
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.First

open Filter Topology BSD.C02

lemma eventually_floor {q : ℚ} (hq : 0 ≤ q) :
    ∀ᶠ (n : ℕ+) in divF, (⌊(n : ℚ) * q⌋₊ : ℚ) = n * q := by
  filter_upwards [eventually_dvd ⟨q.den, q.den_pos⟩] with n hn
  obtain ⟨k, hk⟩ : q.den ∣ (n : ℕ) := PNat.dvd_iff.mp hn
  have e : (n : ℚ) * q = ↑(q.num.toNat * k) := by
    rw [Nat.cast_mul, ← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq), hk,
      Nat.cast_mul, ← Rat.den_mul_eq_num]
    ring
  rw [e, Nat.floor_natCast]

namespace Chart

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] (c : Chart ι)

abbrev spans : ι → ℝ := fun i => c.a i

def d (n : ℕ+) (i : ι) : ℕ := ⌊(n : ℚ) * c.a i⌋₊ - 2

lemma spans_pos (i : ι) : 0 < c.spans i := Rat.cast_pos.mpr (c.pos i)

lemma eventually_d (i : ι) :
    ∀ᶠ (n : ℕ+) in divF, (c.d n i : ℚ) + 2 = n * c.a i := by
  have ht : Tendsto (fun n : ℕ+ => (n : ℚ) * c.a i) divF atTop :=
    (tendsto_natCast_atTop_iff.mpr tendsto_nat).atTop_mul_const (c.pos i)
  filter_upwards [eventually_floor (c.pos i).le, ht.eventually (eventually_ge_atTop 2)] with n h k
  have : 2 ≤ ⌊(n : ℚ) * c.a i⌋₊ := Nat.le_floor (by simpa using k)
  rw [d, Nat.cast_sub this, h]
  norm_num

lemma tendsto_d (i : ι) : Tendsto (fun n : ℕ+ => (c.d n i : ℝ) / n) divF (𝓝 (c.spans i)) := by
  have h := (tendsto_const_nhds (x := c.spans i)).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_real)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [c.eventually_d i] with n hn
  have h' : (c.d n i : ℝ) + 2 = n * c.spans i := by unfold spans; exact_mod_cast hn
  field_simp
  linarith

end

variable {g : GRW} (c : Chart (Fin g.g)) (K : NF)

@[implicit_reducible]
def coord : Coord (g.scale K) :=
  g.ofGrid K c.b c.d c.spans c.tendsto_d

@[implicit_reducible]
def layout : Layout (c.coord K) c.spans :=
  g.gridLayout K c.b c.d c.spans c.tendsto_d c.spans_pos

lemma mult_coord :
    (c.coord K).mult = (c.A.det : ℝ) / (g.W * K.deg * (g.R : ℝ)^g.g) := by
  rw [coord, GRW.mult_ofGrid, c.vol]
  simp [spans]

end Chart
end OAI.NumberTheory.BSD.C04.First

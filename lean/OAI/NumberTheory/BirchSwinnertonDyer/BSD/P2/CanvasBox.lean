module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reference
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TaylorRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SecDefs

/-!
# Product coordinates for the section model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open Filter Topology _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count

namespace Pencil
variable (P : Pencil)

theorem power_posPart (a : ℚ) (k : ℕ) : P.power a⁺ k = P.power a k := by
  rcases le_total 0 a with h|h
  · rw [posPart_of_nonneg h]
  · rw [posPart_of_nonpos h, power, zero_mul, zero_div, Nat.floor_zero,
      power, Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg h (by positivity)) (by positivity))]

theorem tendsto_card_hMon_any (u : Factorial) (a : ℚ) :
    Tendsto (fun n => (Fintype.card (P.HMon (P.power a n.factorial)) : ℝ) / n.factorial)
      u.f (𝓝 (a⁺ : ℚ)) := by
  simpa only [power_posPart] using P.tendsto_card_hMon (posPart_nonneg a) u.tendsto_factorial

theorem eventually_power {a : ℚ} (ha : 0 ≤ a) :
    ∀ᶠ n : ℕ in atTop, (P.power a n.factorial : ℝ) = n.factorial * ((a:ℝ) / P.deg) := by
  filter_upwards [Factorial.eventually_floor (div_nonneg ha (Nat.cast_nonneg P.deg))] with n hn
  rw [mul_comm, power, mul_div_right_comm]
  exact_mod_cast hn

end Pencil

namespace Canvas

theorem rows_of_nonpos {t : ℝ} (h : t ≤ 0) (n : ℕ) : rows t n = 0 :=
  Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)

theorem rows_mono {s t : ℝ} (h : s ≤ t) (n : ℕ) : rows s n ≤ rows t n :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left h (by positivity))

theorem tendsto_rows (u : Factorial) (t : ℝ) :
    Tendsto (fun n => (rows t n : ℝ) / n.factorial) u.f (𝓝 t⁺) := by
  rcases le_total t 0 with h|h
  · rw [posPart_of_nonpos h]
    simp only [rows_of_nonpos h, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  rw [posPart_of_nonneg h]
  have h' : Tendsto (fun n => t - 1 / (n.factorial : ℝ)) u.f (𝓝 t) := by
    simpa only [sub_zero] using tendsto_const_nhds (x := t) |>.sub
      (u.tendsto_factorial_real.const_div_atTop 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h' tendsto_const_nhds <;>
    intro n <;> have hk : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  · rw [le_div_iff₀ hk, sub_mul, div_mul_cancel₀ _ hk.ne', mul_comm, sub_le_iff_le_add]
    exact (Nat.lt_floor_add_one _).le
  · rw [div_le_iff₀ hk, mul_comm]
    exact Nat.floor_le (by positivity)

variable (C : Canvas) {ι : Type} (P : ι → Pencil) (a : ι → ℚ)

theorem eventually_degrees {a : ι → ℚ} [Finite ι] (ha : 0 ≤ a) :
    ∀ᶠ n in atTop, ∀ i, (degrees P a n i : ℝ) =
      n.factorial * ((a i:ℝ) / (P i).deg) :=
  eventually_all.mpr fun i => (P i).eventually_power (ha i)

theorem eventually_degrees_mul {a : ι → ℚ} [Finite ι] (ha : 0 ≤ a) :
    ∀ᶠ n in atTop, ∀ i, (degrees P a n i : ℝ) * (P i).deg =
      n.factorial * (a i:ℝ) := by
  filter_upwards [eventually_degrees P ha] with n hn i
  have hd : ((P i).deg : ℝ) ≠ 0 := by exact_mod_cast (P i).deg_pos.ne'
  rw [hn, mul_assoc, div_mul_cancel₀ _ hd]

theorem degrees_posPart (n) : degrees P a⁺ n = degrees P a n :=
  funext fun i => (P i).power_posPart (a i) _

theorem factor_pos : 0 < C.F.degree * C.c :=
  mul_pos (by exact_mod_cast C.F.degree_pos) C.c_pos

theorem scale_s (ι : Type) (n) :
    (C.scale ι).s n = (n.factorial : ℝ) ^ (Nat.card ι + 1) * (C.F.degree * C.c) :=
  C.u.scale_s _ C.factor_pos n

theorem normalized_tendsto (ι : Type) {m : ℕ → ℕ} {x : ℝ}
    (h : Tendsto (fun n => (m n : ℝ) / (n.factorial : ℝ) ^ Nat.card ι) C.u.f (𝓝 x)) :
    Tendsto (fun n => ((C.scale ι).k n : ℝ) * (m n : ℝ) / (C.scale ι).s n)
      (C.scale ι).f (𝓝 (x / (C.F.degree * C.c))) := by
  apply (h.div_const _).congr
  intro n
  have hk : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [scale_s, pow_succ', mul_assoc, show (C.scale ι).k n = n.factorial from rfl,
    mul_div_mul_left _ _ hk, div_div]

theorem volume_eq_prod [Fintype ι] :
    volume a = ∏ i, (a i : ℝ) := finprod_eq_prod_of_fintype _

theorem volume_nonneg {a : ι → ℚ} (ha : 0 ≤ a) : 0 ≤ volume a :=
  finprod_nonneg fun i => by exact_mod_cast ha i

theorem volume_pos [Finite ι] {a : ι → ℚ} (ha : ∀ i, 0 < a i) : 0 < volume a := by
  cases nonempty_fintype ι
  rw [volume_eq_prod]
  exact Finset.prod_pos fun i _ => by exact_mod_cast ha i

variable [Fintype ι] [DecidableEq ι]

theorem tendsto_card_box (u : Factorial) :
    Tendsto (fun n => (Fintype.card (Box P a n) : ℝ) /
      (n.factorial : ℝ) ^ Nat.card ι) u.f (𝓝 (volume a⁺)) := by
  rw [volume_eq_prod]
  simp only [Fintype.card_pi, Nat.cast_prod, Nat.card_eq_fintype_card]
  simpa only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ] using!
    tendsto_finsetProd Finset.univ fun i _ => (P i).tendsto_card_hMon_any u (a i)

@[instance_reducible] def coords : Coords (C.scale ι) where
  val := Box P a
  fits := Index.fits_of_tendsto (C.normalized_tendsto ι (tendsto_card_box P a C.u))

theorem volume_coords :
    (C.coords P a).volume = volume a⁺ / (C.F.degree * C.c) :=
  Coords.volume_eq _ (C.normalized_tendsto ι (tendsto_card_box P a C.u))

/-- Coordinates for Taylor rows × spectator monomials. -/
abbrev Window (i : ι) (n m : ℕ) :=
  Fin m × Box (fun j : {j // j ≠ i} => P j) (fun j => a j) n

omit [DecidableEq ι] in
theorem card_tail (i : ι) :
    Nat.card ι = 1 + Nat.card {j // j ≠ i} := by
  classical
  have := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  omega

theorem tendsto_card_window (i : ι) (u : Factorial) {m : ℕ → ℕ} {t : ℝ}
    (h : Tendsto (fun n => (m n : ℝ) / n.factorial) u.f (𝓝 t)) :
    Tendsto (fun n => (Fintype.card (Window P a i n (m n)) : ℝ) /
      (n.factorial : ℝ) ^ Nat.card ι) u.f
      (𝓝 (t * volume (fun j : {j // j ≠ i} => a j)⁺)) := by
  apply (h.mul (tendsto_card_box (fun j : {j // j ≠ i} => P j) (fun j => a j) u)).congr
  intro n
  rw [div_mul_div_comm, card_tail i, pow_add, pow_one, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul]

@[instance_reducible] def window (i : ι) {m : ℕ → ℕ} {t : ℝ}
    (h : Tendsto (fun n => (m n : ℝ) / n.factorial) C.u.f (𝓝 t)) :
    Coords (C.scale ι) where
  val n := Window P a i n (m n)
  fits := Index.fits_of_tendsto (C.normalized_tendsto ι (tendsto_card_window P a i C.u h))

theorem volume_window (i : ι) {m : ℕ → ℕ} {t : ℝ}
    (h : Tendsto (fun n => (m n : ℝ) / n.factorial) C.u.f (𝓝 t)) :
    (C.window P a i h).volume =
      t * volume (fun j : {j // j ≠ i} => a j)⁺ / (C.F.degree * C.c) :=
  Coords.volume_eq _ (C.normalized_tendsto ι (tendsto_card_window P a i C.u h))

/-- One factor monomial and the remaining tuple give a box monomial. -/
abbrev split (i : ι) (n : ℕ) :
    Box P a n ≃ (P i).HMon (degrees P a n i) ×
      Box (fun j : {j // j ≠ i} => P j) (fun j => a j) n :=
  Equiv.piSplitAt i (fun j => (P j).HMon (degrees P a n j))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas

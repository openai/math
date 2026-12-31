module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rates
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Run
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rudder.Brush
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Time

/-!
# An amplification trial

We need a seam that's both a skinny stroke (`Slim`)
and admissible for testing solutions. This is one varying edge (`Drive`)
of Gait, using a large scale so all costs are controlled.
Cf. `../../Studio/Rudder/Templates` for the stroke argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Visit.Own

open Filter Studio Gait Scale
open scoped Studio.Slices Studio.RowGrowth

variable {tick : Unit} [Epoch tick]
variable {K : Type} [Group K] [TopologicalSpace K]

open Real (exp)

/-- Plenty deep enough for our suffixes. -/
def grand (k : ℕ → ℕ) : Prop := ∀ᶠ n in uf.f, n ^ 60 ≤ dy (k n)

private def c (n : ℕ) : ℝ := 5 * Real.log n

private def flag (e : Seam K) (D : ℝ) (k : ℕ → ℕ) (n : ℕ) : Label K :=
  let h := D * (n : ℝ)⁻¹ ^ 5
  ⟨(h * exp (c n / 2)) • e.translate (c n), k n, c n, h⟩

private theorem flag_cheap (e : Seam K) (D : ℝ)
    {k} (g : ∀ᶠ n in uf.f, n ^ 80 ≤ dy (k n)) :
    ∃ U C, ∀ᶠ n in uf.f, (flag e D k n).Cheap U C (dy (k n)) := by
  obtain ⟨U, he⟩ := e.exists_level
  have hc : ∀ᶠ n in uf.f, exp |c n| ≤ dy (k n) := by
    growth unfold [c] [g, huge_N]
  have hh : ∀ᶠ n : ℕ in uf.f, D * (n : ℝ)⁻¹ ^ 5 ≤ dy (k n) := by growth [g, huge_N]
  have hw : ∀ᶠ n : ℕ in uf.f,
      |D * (n : ℝ)⁻¹ ^ 5 * exp (c n / 2)| * exp (cone 4 (c n)) ≤ Real.sqrt (dy (k n)) := by
    growth unfold [cone, c] [g, huge_N]
  refine ⟨U, e.weight, ?_⟩
  filter_upwards [hc, hh, hw] with n hc hh hw
  refine ⟨hc, hh, le_rfl, (he.translate _).smul _, fun j => ?_, e.weight_nonneg⟩
  apply (Seam.weight_smul_le _ _ j).trans
  apply le_trans (mul_le_mul_of_nonneg_left (e.weight_translate _ j) (abs_nonneg _))
  rw [← mul_assoc, mul_comm (e.weight j)]
  exact mul_le_mul_of_nonneg_right hw (e.weight_nonneg _)

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
open Rudder

private theorem flag_slim (P : Packets K) (I : Batch)
    {e : Seam K} (he : Brush e 0.03 0.06)
    {m : ℝ} (hm : 0 ≤ m)
    {k} (s : swift k) (g : ∀ᶠ n in uf.f, n ^ 80 ≤ dy (k n)) :
    ∃ l : ℕ → Label K, Drive l k ∧ Slim P (path I l) (HB.const I m) := by
  have hp := brush_flip_pos he
  -- Gives y-end mass 2 m, since turning multiplies the height scale by n^5.
  let D := 2 * m / e.flip.mass
  have hd : 0 ≤ D := by unfold D; positivity
  let h := HB.const I D * HB.invScale ^ 5
  let l := flag e D k
  let E := stroke e slimTime h
  have hs : (0 : HB I) ≤ HB.invScale ^ 5 := by row_growth []
  have hf : Batch.Flat I.all (rows h) := by
    unfold h
    ultra with n i j h
    rfl
  have st : E.Stout P slimTime 0.06 h :=
    he.stout _ P (mul_nonneg (HB.nonneg_const hd) hs)
  have da : Draw E (fun n _ => (l n).e) := by
    unfold E stroke h
    ultra with n i
    rfl
  have ea : path I l = E :=
    ((path_draw I da.seamFit).eq da).mpr (.of_forall fun _ _ => rfl)
  refine ⟨l, ⟨s, by growth [g, huge_N], ?_, flag_cheap e D g⟩, ?_⟩
  · have b : ∀ᶠ n in uf.f,
        10 ^ 8 * exp (c n + 0.1) ≤ ((dy (k n) : ℝ) / 2) ^ 10 := by
      growth unfold [c] [g, huge_N]
    have a := st.dab
    unfold E stroke h at a
    ultra at a
    filter_upwards [a, b] with n ha hb
    exact ⟨ha (I.first n), hb⟩
  · rw [ea]
    refine ⟨_, st, (HB.const_nano_one D).mul_right_one hs, ?_,
      stroke_flat _ (by ultra with n i j h; rfl) hf, hf⟩
    unfold E
    rw [turn_mass_stroke, front_slimTime]
    apply le_of_eq
    unfold h D
    ultra
    have hn : ∀ᶠ n : ℕ in uf.f, 0 < (n : ℝ) := by growth [huge_N]
    filter_upwards [hn] with n hn i
    field_simp

/-- A single Gait test giving a skinny stroke with ample rebate (target m). -/
theorem trial (P : Packets K) (I : Batch) {m : ℝ} (hm : 0 ≤ m) :
    ∃ (l : ℕ → Label K) (k : ℕ → ℕ), Drive l k ∧ grand k ∧ grand (following l k) ∧
      Slim P (path I l) (HB.const I m) := by
  obtain ⟨e, he⟩ := brush K (s := 0.03) (r := 0.06) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨k, s, g⟩ := exists_swift_ge 80
  obtain ⟨l, d, sl⟩ := flag_slim P I he hm s g
  refine ⟨l, k, d, ?_, ?_, sl⟩
  · unfold grand
    growth [g, huge_N]
  · have ge : ∀ᶠ n in uf.f, dy (k n) ≤ 2 * dy (following l k n) :=
      .of_forall fun _ =>
        (Nat.le_mul_of_pos_right _ (dy_pos _)).trans (dy_next_bounds ..).1
    unfold grand
    growth [ge, g, huge_N]

end Visit.Own
end OAI.NumberTheory.Langlands.BlochKato.TP

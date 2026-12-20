module
public import OAI.NumberTheory.BSD.C02.Tape.Base
public import OAI.NumberTheory.BSD.C04.Down.Core
public import OAI.NumberTheory.BSD.C04.GRW
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Coordinate layouts for the finite axis diagrams

In a layout we arrange the tape coordinates as a product of axes of
asymptotic real lengths, with repetitions (auxiliary coordinates).
Each coordinate has an exact midpoint position. Omitting some axes moves
them to the auxiliary factor.

`GRW` determines an initial layout on all axes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology Asymptotics

namespace OAI.NumberTheory.BSD.C04
open C02

structure Layout {s : Scale} (X : Coord s) {ι : Type} (a : ι → ℝ) where
  d : ℕ+ → ι → ℕ
  aux : ℕ+ → Type
  [ft : ∀ n, Fintype (aux n)]
  idx : ∀ n, X n ≃ aux n × ((i : ι) → Fin (d n i))
  pos : ∀ i, 0 < a i
  tendsto : ∀ i, Tendsto (fun n ↦ (d n i : ℝ) / n) divF (𝓝 (a i))

attribute [instance] Layout.ft

namespace Layout
variable {s : Scale} {X : Coord s} {ι : Type} {a : ι → ℝ} (l : Layout X a)

/-- Midpoint position. -/
def y (n : ℕ+) (j : X n) (i : ι) : ℝ :=
  a i * (((l.idx n j).2 i : ℝ) + 1 / 2) / l.d n i

lemma y_mem (n : ℕ+) (j : X n) (i : ι) : l.y n j i ∈ Set.Ioo 0 (a i) := by
  have hj := ((l.idx n j).2 i).isLt
  have hd : (0 : ℝ) < l.d n i := by exact_mod_cast Nat.zero_lt_of_lt hj
  have ha := l.pos i
  unfold y
  refine ⟨by positivity, (div_lt_iff₀ hd).mpr ((mul_lt_mul_iff_right₀ ha).mpr ?_)⟩
  exact lt_of_lt_of_le (add_lt_add_of_le_of_lt le_rfl (show (1 / 2 : ℝ) < 1 by norm_num))
    (by exact_mod_cast hj)

open Classical in
/-- Kronecker product on axes, identity on auxiliaries. -/
def prod [Fintype ι] {R : Type*} [CommMonoidWithZero R]
    (n : ℕ+) (M : (i : ι) → Matrix (Fin (l.d n i)) (Fin (l.d n i)) R) :
    Matrix (X n) (X n) R :=
  Matrix.of fun j k ↦ if (l.idx n j).1 = (l.idx n k).1 then
    ∏ i, M i ((l.idx n j).2 i) ((l.idx n k).2 i) else 0

/-- Annihilation test for a row set using the midpoint positions. -/
def ann {R : Type*} [CommSemiring R] (J : ∀ n, Matrix (X n) (X n) R)
    (D : LowerSet (Age ι)) (u : ℝ) (n : ℕ+) (x : X n → R) : Prop :=
  ∀ j, (u, l.y n j) ∈ D → (J n).mulVec x j = 0

variable [Fintype ι] {κ : Type}

open Equiv Classical in
/-- Keep selected axes, moving the rest to auxiliary coordinates. -/
@[implicit_reducible]
def select (e : κ ↪ ι) : Layout X (fun i ↦ a (e i)) where
  d n i := l.d n (e i)
  aux n := l.aux n × ((i : {i // i ∉ Set.range e}) → Fin (l.d n i))
  idx n :=
    l.idx n |>.trans (prodCongr (.refl _) (
      piEquivPiSubtypeProd (· ∈ Set.range e) _
        |>.trans (prodCongr
          (piCongrLeft (fun i : Set.range e ↦ Fin (l.d n i))
            (ofInjective e e.injective)).symm (.refl _))
        |>.trans (prodComm _ _)))
      |>.trans (prodAssoc ..).symm
  pos i := l.pos (e i)
  tendsto i := l.tendsto (e i)

@[simp] lemma select_y (e : κ ↪ ι) (n : ℕ+) (j : X n) (i : κ) :
    (l.select e).y n j i = l.y n j (e i) := rfl

end Layout

namespace GRW
variable (b : GRW) (K : NF)

def scale : Scale where
  M n := ⟨(b.W * K.deg * b.R ^ b.g) * (n : ℕ) ^ b.g, by
    have := b.W_pos
    have := b.R_pos
    have := K.deg_pos
    positivity⟩
  slow := by
    let C : ℝ := (b.W * K.deg * b.R ^ b.g : ℕ)
    have hC : 0 < C := by
      have := b.W_pos
      have := b.R_pos
      have := K.deg_pos
      unfold C
      positivity
    have hlog : Tendsto (fun n : ℕ+ ↦ Real.log n / n) divF (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_real
    have h := (tendsto_const_nhds (x := Real.log C) |>.div_atTop tendsto_real).add
      (hlog.const_mul (b.g : ℝ))
    rw [mul_zero, add_zero] at h
    refine h.congr' (.of_forall fun n ↦ ?_)
    change _ = Real.log (b.W * K.deg * b.R ^ b.g * (n : ℕ) ^ b.g : ℕ) / n
    rw [Nat.cast_mul, Nat.cast_pow (n : ℕ), Real.log_mul hC.ne' (by positivity), Real.log_pow,
      add_div, mul_div_assoc]

section
variable (m : ℕ) (d : ℕ+ → Fin b.g → ℕ) (a : Fin b.g → ℝ)
  (hd : ∀ i, Tendsto (fun n ↦ (d n i : ℝ) / n) divF (𝓝 (a i)))

include hd in
lemma tendsto_grid :
    Tendsto (fun n ↦ (Fintype.card (Fin m × ((i : Fin b.g) → Fin (d n i))) : ℝ) /
      (b.scale K).M n) divF
      (𝓝 (m * (∏ i, a i) / (b.W * K.deg * (b.R : ℝ) ^ b.g))) := by
  refine (((tendsto_finsetProd _ (fun i _ ↦ hd i)).const_mul _).div_const _).congr'
    (.of_forall fun n ↦ ?_)
  simp [Finset.prod_div_distrib, Fintype.card_pi, scale]
  ring

@[implicit_reducible] def ofGrid : Coord (b.scale K) where
  ix n := Fin m × ((i : Fin b.g) → Fin (d n i))
  bound := by
    refine isBigO_of_div_tendsto_nhds (.of_forall fun n h ↦ ?_) _ (b.tendsto_grid K m d a hd)
    exact False.elim ((show ((b.scale K).M n : ℝ) ≠ 0 by positivity) h)

lemma mult_ofGrid :
    (b.ofGrid K m d a hd).mult = m * (∏ i, a i) / (b.W * K.deg * (b.R : ℝ) ^ b.g) :=
  tendsto_nhds_unique (b.ofGrid K m d a hd).tendsto_mult (b.tendsto_grid K m d a hd)

@[implicit_reducible] def gridLayout (ha : ∀ i, 0 < a i) : Layout (b.ofGrid K m d a hd) a where
  d := d
  aux _ := Fin m
  idx _ := .refl _
  pos := ha
  tendsto := hd

end

abbrev spans : Fin b.g → ℝ := fun _ ↦ b.R

lemma tendsto_spans (i : Fin b.g) :
    Tendsto (fun n : ℕ+ ↦ (((n : ℕ) * b.R : ℕ) : ℝ) / n) divF (𝓝 (b.spans i)) := by
  refine tendsto_const_nhds.congr' (.of_forall fun n ↦ ?_)
  dsimp [spans]
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]

@[implicit_reducible]
def coord : Coord (b.scale K) :=
  b.ofGrid K 1 (fun n _ ↦ n * b.R) b.spans b.tendsto_spans

@[implicit_reducible]
def layout : Layout (b.coord K) b.spans :=
  b.gridLayout K 1 (fun n _ ↦ n * b.R) b.spans b.tendsto_spans
    fun _ ↦ Nat.cast_pos.mpr b.R_pos

lemma mult_coord : (b.coord K).mult = (b.W * (K.deg : ℝ))⁻¹ := by
  rw [coord, mult_ofGrid]
  have h : (0 : ℝ) < b.R := by exact_mod_cast b.R_pos
  simp only [Nat.cast_one, one_mul, spans, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  field_simp

end GRW
end OAI.NumberTheory.BSD.C04

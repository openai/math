module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TaylorRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-!
# Asymptotic lengths at large width
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count _root_.CategoryTheory CategoryTheory Limits SharedCat Module Filter Topology
namespace Canvas

variable {ι : Type} [Fintype ι] [DecidableEq ι] (C : Canvas)
  (P : ι → Pencil) {a : ι → ℚ} (i : ι)

theorem volume_tail (a : ι → ℚ) :
    volume a = (a i : ℝ) * volume (fun j : {j // j ≠ i} => a j) := by
  rw [volume_eq_prod, volume_eq_prod]
  exact Fintype.prod_eq_mul_prod_subtype_ne (fun j => (a j : ℝ)) i

theorem dimVol_rank_matrix (ha : ∀ j, 0 < a j) (x : (P i).Point)
    {m : ℕ → ℕ} {t : ℝ} (hm : C.Rows m t) :
    dimVol (C.scale ι) (fun n => (matrix P a i x n 0 (m n)).rank) =
      volume a * (min (a i : ℝ) t / (a i : ℝ)) / (C.F.degree * C.c) := by
  let I := {j // j ≠ i}
  let b (j : I) := a j
  let M : Mat (C.coords P a) (C.window P a i hm) :=
    fun n => matrix P a i x n 0 (m n)
  have he : volume a * (min (a i : ℝ) t / (a i : ℝ)) =
      volume b⁺ * min (a i : ℝ) t := by
    rw [volume_tail i, posPart_of_nonneg (show 0 ≤ b from fun _ => (ha _).le),
      mul_comm (a i : ℝ), mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast (ha i).ne')]

  rw [he]
  apply tendsto_nhds_unique (tendsto_dimVol_rank M)
  apply C.normalized_tendsto
  apply ((tendsto_card_box (fun j : I => P j) b C.u).mul
    ((P i).tendsto_rank_taylor x (ha i).le C.u.tendsto_factorial hm)).congr
  intro n
  dsimp only [M]
  rw [div_mul_div_comm, matrix, rank_block, Nat.card_eq_fintype_card (α := Box ..),
    Nat.cast_mul, strip_zero, card_tail i, add_comm, pow_succ]
  rfl

variable {C P i} {x : (P i).Point}

theorem jet_length_bound_of_bound [(P i).IsArith] (ha : ∀ j, 0 < a j)
    (hx : (P i).GoodPoint x C.F) {q : Pole} (hq : q.Valid C.F) (hq' : 0 ≤ q)
    {p : Pole} (hp : p.Valid C.F) (t : ℝ)
    (h : t⁺ ≤ (a i : ℝ) → MatBound (C.scale ι) C.F q
      (fun n => matrix P a i x n 0 (rows t n))) :
    max 0 (1 - max t 0 / (a i : ℝ)) * len (C.obj P a p) -
      size ((C.jetScore P a p i x).level t) ∈ Set.Icc 0 (volume a / C.c * q.width) := by
  let r := volume a / C.c
  have hr : 0 ≤ r := div_nonneg (volume_pos ha).le C.c_pos.le
  have hw : 0 ≤ q.width := Pole.width_nonneg hq'
  have hw' := mul_nonneg hr hw
  change _ ∈ Set.Icc 0 (r*q.width)
  have hai : 0 < (a i : ℝ) := by exact_mod_cast ha i
  rcases le_total (a i : ℝ) t with ht | ht
  · have ht' : (C.jetScore P a p i x).level t = ⊥ :=
      bot_unique (((C.jetScore P a p i x).antitone ht).trans (jetScore_end hp hx).le)
    rw [ht', size_bot, max_eq_left (sub_nonpos.mpr ((one_le_div hai).mpr
      (ht.trans (le_max_left _ _)))), zero_mul, sub_zero]
    exact ⟨le_rfl,hw'⟩
  have ht' : t⁺ ≤ (a i : ℝ) := max_le ht hai.le
  rw [show max t 0 = t⁺ from rfl, max_eq_right (sub_nonneg.mpr ((div_le_one hai).mpr ht'))]

  let u := t⁺ / (a i : ℝ)
  have hu : 0 ≤ u := div_nonneg (posPart_nonneg _) hai.le
  have hu' : u ≤ 1 := (div_le_one hai).mpr ht'
  have hm := Rows.rows C t
  let d := C.window P a i hm
  let M : Mat (C.coords P a) d := fun n => matrix P a i x n 0 (rows t n)
  let f := roomMap (C.coords P a) d C.F p (p+q) M
  have hM : MatBound (C.scale ι) C.F (p+q-p) M := by
    rw [add_sub_cancel_left]
    exact h ht'
  have hj : (C.jetScore P a p i x).level t = kernelSubobject f := by
    rw [jetScore_level hp hx]
    exact (jetTest_kernel hp (hp.add hq) hM
      (Eventually.of_forall fun _ _ => vanish_matrix ..)).jetCut hp
  have hd : dimVol (C.scale ι) (fun n => (M n).rank) * C.F.degree = u*r := by
    rw [dimVol_rank_matrix C P i ha x hm, min_eq_right ht',
      mul_comm (C.F.degree : ℝ), ← div_div, div_mul_cancel₀ _ (by
        exact_mod_cast C.F.degree_pos.ne')]
    exact (mul_div_right_comm ..).trans (mul_comm ..)
  have he : (1-u) * len (C.obj P a p) - size ((C.jetScore P a p i x).level t)
      = rk f - u*r*p.width⁺ := by
    have hl : len (C.obj P a p) = r*p.width⁺ := by
      rw [len_obj,posPart_of_nonneg (show 0 ≤ a from fun j => (ha j).le)]
    rw [hj, sub_mul, one_mul, sub_right_comm, ← size_kernel_add_rk f,
      add_sub_cancel_left, size_kernel_add_rk, hl, mul_assoc]

  change (1-u) * _ - _ ∈ _
  rw [he]
  constructor
  · rw [sub_nonneg, ← hd]
    exact le_rk_roomMap hp (hp.add hq) hM
  · apply sub_le_iff_le_add'.mpr
    calc
      rk f ≤ _ := rk_roomMap_le hp (hp.add hq) hM
      _ ≤ u*r*(p.width⁺+q.width) := by
        rw [hd,Pole.width_add]
        exact mul_le_mul_of_nonneg_left
          (max_le (add_le_add (le_posPart _) le_rfl)
            (add_nonneg (posPart_nonneg _) hw)) (mul_nonneg hu hr)
      _ ≤ _ := by rw [mul_add,mul_assoc _ _ q.width]; exact add_le_add le_rfl (mul_le_of_le_one_left hw' hu')

theorem jet_length_bound [(P i).IsArith] (ha : ∀ j, 0 < a j)
    (hx : (P i).GoodPoint x C.F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : Pole, p.Valid C.F → ∀ t,
      max 0 (1 - max t 0 / (a i : ℝ)) * len (C.obj P a p) -
        size ((C.jetScore P a p i x).level t) ∈ Set.Icc 0 B := by
  obtain ⟨q,hq,hq',h⟩ := matrix_bound a hx (a i)
  exact ⟨_,mul_nonneg (div_nonneg (volume_pos ha).le C.c_pos.le) (Pole.width_nonneg hq'),
    fun _ hp _ => jet_length_bound_of_bound ha hx hq hq' hp _
      (fun ht => h (.rows ..) ht (fun _ => 0))⟩

theorem jet_length_exact [(P i).IsArith] (ha : ∀ j, 0 < a j)
    (hx : (P i).GoodPoint x C.F)
    (hbin : ∀ m r, PowerSeries.coeff r ((P i).term x m) ∈ ({0,1} : Set Qbar))
    {p : Pole} (hp : p.Valid C.F) (t : ℝ) :
    size ((C.jetScore P a p i x).level t) =
      max 0 (1 - max t 0 / (a i : ℝ)) * len (C.obj P a p) := by
  have hM : MatBound (C.scale ι) C.F 0 (fun n => matrix P a i x n 0 (rows t n)) := by
    apply (Bound.one (I := fun _ => Unit)).of_range
    refine Eventually.of_forall fun n ⟨j,k⟩ => ?_
    simp only [Pi.one_apply, Set.mem_range, exists_const, eq_comm (a := (1 : Qbar))]
    rcases matrix_entry P a i x n 0 (rows t n) j k with hz|he
    · exact Or.inl hz
    · rw [he]
      exact hbin ..
  have h := jet_length_bound_of_bound ha hx Pole.Valid.zero le_rfl hp t (fun _ => hM)
  symm
  simpa [sub_eq_zero] using h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas

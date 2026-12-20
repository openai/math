module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Tree
import OAI.NumberTheory.HeckeWeil.Money

/-!
A **face** at some axis uses all other axes.
Given an earlier history x and a suffix cell y, we consider the region in these
cell slices and in a shape on the current axis. Its volume is the face-cell volume
times the amount of the shape.

We also give the elementary score bounds: the face credit supports this region
for a probe; full credit supports the central cell.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search
open Set

variable {g n k : ℕ} {i : Axis g}

abbrev Later (i : Axis g) := {j : Axis g // i < j}

lemma Later.ne_zero (j : Later i) : j.val ≠ 0 :=
  (lt_of_le_of_lt (Fin.zero_le _) j.property).ne'

abbrev Face (i : Axis g) := Fin i.val ⊕ Later i

abbrev Tail (k : ℕ) (i : Axis g) := Later i → Fin k

def Tail.first (hk : 0 < k) (i : Axis g) : Tail k i := fun _ => ⟨0,hk⟩

def faceCredit (i : Axis g) (x : Hist k i.val) (y : Tail k i) : ℝ :=
  credit g (Sum.elim x y)

lemma face_credit_mem (i : Axis g) (x : Hist k i.val) (y : Tail k i) :
    faceCredit i x y ∈ Icc (0:ℝ) 1 := credit_mem ..

namespace Face

def axis (i : Axis g) : Face i → Axis g :=
  Sum.elim (Fin.castLE i.isLt.le) Subtype.val

def index (i : Axis g) (j : Axis g) : Option (Face i) :=
  if lt : j < i then some (.inl ⟨j.val,lt⟩)
  else if gt : i < j then some (.inr ⟨j,gt⟩) else none

lemma left_lt (i : Axis g) (a) : axis i (.inl a) < i := a.isLt
lemma right_gt (i : Axis g) (a) : i < axis i (.inr a) := a.property

def optionEquiv (i : Axis g) : Option (Face i) ≃ Axis g where
  toFun a := a.elim i (axis i)
  invFun := index i
  left_inv := by
    rintro (_|a)
    · simp [index]
    · change index i (axis i a) = _
      unfold index
      rcases a with b|b
      · rw [dite_eq_left (left_lt i b)]; rfl
      · rw [dite_eq_right (right_gt i b).not_gt, dite_eq_left (right_gt i b)]; rfl
  right_inv := by
    intro j
    unfold index
    split
    · rfl
    · split
      · rfl
      · exact le_antisymm (le_of_not_gt ‹_›) (le_of_not_gt ‹_›)

lemma sum (i : Axis g) (f : Axis g → ℝ) :
    ∑ j, f j = f i + ∑ a, f (axis i a) := by
  rw [← (optionEquiv i).sum_comp f, Fintype.sum_option]
  rfl

lemma card (i : Axis g) : Fintype.card (Face i) = g := by
  have eq := Fintype.card_congr (optionEquiv i)
  rwa [Fintype.card_option, show Fintype.card (Axis g) = _ from Fintype.card_fin _, add_left_inj] at eq

end Face

lemma Fine.credit_half (h : Fine g k) :
    (1:ℝ)/2 ≤ faceCredit (0 : Axis g) (.start g) (.first h.kpos _) := by
  unfold faceCredit credit
  have eq : Sum.elim (Hist.start g) (Tail.first h.kpos (0 : Axis g)) =
      (fun _ : Face (0 : Axis g) => (⟨0,h.kpos⟩ : Fin k)) := by
    funext a; cases a with
    | inl a => exact Fin.elim0 a
    | inr => rfl
  rw [eq, Finset.sum_const, Finset.card_univ, Face.card, nsmul_eq_mul]
  change 1/2 ≤ max (1 - 2 * (g+1:ℝ) * η k - (g:ℝ) * ((((0:ℕ):ℝ)+1)/k)) 0
  money only [h.axes, h.big]

namespace Layout

variable {L : Type 1} (p : Layout g n k L) (r : Frame g n k)

/-- Suffix cell on the later axes. -/
def rearCell (y : Tail k i) : Set (Coord g n) :=
  {c | ∀ a : Later i, c.u a ∈ Ioc ((p.rule a).tick (y a)) ((p.rule a).tick ((y a) + 1))}

def region (i : Axis g) (x : Hist k i.val) (s : Shape n i) (y : Tail k i) :
    Set (Coord g n) :=
  (p.cell r x ∩ s.event) ∩ p.rearCell y

def volume : ℝ := ∏ i, v n p.j i

def margin (i : Axis g) : ℝ := η k ^ g * p.volume / v n p.j i

lemma ρ_all : p.ρ (g+1) = η k ^ (g+1) * p.volume := by
  unfold ρ volume
  rw [early_all, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    show Fintype.card (Axis g) = _ from Fintype.card_fin _]

lemma region_cell {i x s y c} (mem : c ∈ p.region r i x s y) (a) :
    c ∈ ((p.rule (Face.axis i a)).cell r.bin (Sum.elim x y a)).event := by
  cases a with
  | inl a => exact mem.1.1 (Face.axis i (.inl a)) (Face.left_lt i a)
  | inr a =>
    change c ∈ ((p.rule a).cell r.bin (y a)).event
    rw [Ruler.cell_event _ (Later.ne_zero a)]
    exact mem.2 a

open OAI.NumberTheory.HeckeWeil.AR
variable [RankLat L]

namespace Valid

variable {p} (h : p.Valid)
include h

lemma volume_pos : 0 < p.volume :=
  Finset.prod_pos (fun _ _ => v_pos h.pos _ _)

lemma margin_pos (i) : 0 < p.margin i :=
  div_pos (mul_pos (pow_pos h.ηpos _) h.volume_pos) (v_pos h.pos _ _)

lemma margin_v (i) : p.margin i * v n p.j i = η k ^ g * p.volume :=
  div_mul_cancel₀ _ (v_pos h.pos _ _).ne'

lemma margin_cell (i) : p.margin i * (η k * v n p.j i) = p.ρ (g+1) := by
  rw [mul_left_comm, h.margin_v, p.ρ_all, pow_succ]; ring

lemma margin_split (i) :
    p.margin i = p.ρ i.val * ∏ j ∈ (early g (i.val+1))ᶜ, (η k * v n p.j j) := by
  apply mul_right_cancel₀ (mul_pos h.ηpos (v_pos h.pos p.j i)).ne'
  rw [h.margin_cell, mul_right_comm, ← p.ρ_next, ρ, ρ, early_all, Finset.prod_mul_prod_compl]

lemma box_rear (y : Tail k i) :
    Box (early g (i.val+1))ᶜ (p.rearCell y)
      (∏ j ∈ (early g (i.val+1))ᶜ, (η k * v n p.j j)) := by
  let digit (j : Axis g) := if lt : i < j then y ⟨j,lt⟩ else ⟨0,h.kpos⟩
  let b : Fin n := ⟨0,h.pos⟩
  refine ⟨fun j => (p.rule j).cell b (digit j),
    fun j _ => (h.ready j).cell_ok .., ?_,
    Finset.prod_congr rfl (fun j _ => ((h.ready j).cell_amount ..).symm)⟩
  ext c
  simp only [rearCell, mem_ofPred, Finset.mem_compl, mem_early, not_lt]
  constructor
  · intro mem j lt
    have ne : j ≠ 0 := Later.ne_zero (⟨j,lt⟩ : Later i)
    rw [Ruler.cell_event _ ne, show digit j = _ from dite_eq_left (show i < j from lt)]
    exact mem ⟨j,lt⟩
  · intro mem j
    specialize mem j.val j.property
    rw [Ruler.cell_event _ (Later.ne_zero j), show digit j.val = _ from dite_eq_left j.property] at mem
    exact mem

end Valid

variable {p r}

lemma Setup.region_box (h : p.Setup r)
    (x) {s : Shape n i} (ok : s.Ok) (y) :
    Box Finset.univ (p.region r i x s y) (p.margin i * s.amount) := by
  have b := ((h.node i x).box.next_shape ok).union (h.box_rear y) disjoint_compl_right
  rw [h.margin_split, mul_right_comm]
  simpa [region] using b

namespace Valid

variable (h : p.Valid)
include h

lemma score_atom {c : Coord g n} {b a} (mem : c ∈ ((p.rule i).cell b a).event) :
    c.u i / width n p.j i ≤ ((a.val:ℝ)+1)/k + 2 * η k :=
  (div_le_div_of_nonneg_right mem.2.2 (h.width_pos i).le).trans ((h.ready i).cell_score a)

lemma score_full {x : Cells g k} {c} (mem : c ∈ p.cell r x)
    {t} (pos : 0 < t) (low : t ≤ credit g x) (m : Fin (grids g n)) :
    c ∈ simplex p.j r.bin m t := by
  have atom (i : Axis g) : c ∈ ((p.rule i).cell r.bin (x i)).event := mem i i.isLt
  refine ⟨h.pre_band ((p.rule 0).cell_pre _ _ (atom 0)) m, ?_⟩
  have le := (le_max_iff.mp low).resolve_right pos.not_ge
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.score_atom (atom i))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    show Fintype.card (Axis g) = g+1 from Fintype.card_fin _,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at s
  linarith only [le,s]

lemma score_face {x s y c} (mem : c ∈ p.region r i x s y)
    (start : c.u i ≤ (p.rule i).tick 0)
    {t} (pos : 0 < t) (low : t ≤ faceCredit i x y) :
    t ≤ 1 - ∑ j, c.u j / width n p.j j := by
  rw [Face.sum i]
  have here : c.u i / width n p.j i ≤ 2 * η k :=
    (div_le_div_of_nonneg_right start (h.width_pos i).le).trans (h.ready i).zero_score
  have le := (le_max_iff.mp low).resolve_right pos.not_ge
  have sum := Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => h.score_atom (p.region_cell r mem a))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Face.card,
    nsmul_eq_mul] at sum
  linarith only [le,here,sum]

lemma score_core {x s y} (core : s.event ⊆ (p.rule i).core.event)
    {t} (pos : 0 < t) (low : t ≤ faceCredit i x y) (m : Fin (grids g n)) :
    p.region r i x s y ⊆ simplex p.j r.bin m t := by
  intro c mem
  have cm := core mem.1.2
  refine ⟨?_, h.score_face mem cm.2 pos low⟩
  by_cases z : i = 0
  · subst i
    exact h.pre_band ((h.ready 0).core_pre r.bin 0 cm) m
  · have e := mem.1.1 0 (Fin.pos_of_ne_zero z)
    exact h.pre_band ((p.rule 0).cell_pre _ _ e) m

lemma score_marker (b) (on : r.bin ≤ b)
    {t} (pos : 0 < t) (low : t ≤ 1/2) (m : Fin (grids g n)) :
    p.region r 0 (.start g) ((p.rule 0).mark b) (.first h.kpos 0) ⊆
      simplex p.j r.bin m t :=
  fun _ mem => ⟨(h.mark_band mem.1.2 r.bin m).mpr on,
    h.score_face mem mem.1.2.2 pos (low.trans h.credit_half)⟩

end Valid

open OAI.NumberTheory.ShaFiniteness

lemma Setup.solid [FlagTheory.{1}] (h : p.Setup r) {f : Target g n L}
    (law : ShapeLaw p.A p.j f) (x : Cells g k) (m) :
    (p.win r x).step.Solid (f r.lab r.bin m) (credit g x) :=
  fun _ ht low => Full.high ((h.pane le_rfl x).full (Nat.zero_lt_succ _) (r.agrees_lab _))
    (law.level _ _ _ ht) (fun _ mem => h.score_full mem ht.1 low m)

/-! ### Information normalization -/

def coeff (p : Layout g n k L) (i : Axis g) : ℝ :=
  K n p.j i * (1 - η k)^2 * ((g+2).factorial / (2:ℝ))

def tailSum (i : Axis g) (x : Hist k i.val) : ℝ :=
  η k ^ g * ∑ y, faceCredit i x y ^ 2

def intel (p : Layout g n k L) (i : Axis g) (q : Pos n k i) : ℝ :=
  p.coeff i * tailSum i q.hist * (p.patch i q.hist q.token).amount

omit [RankLat L] in
lemma volume_eq (p : Layout g n k L) : p.volume = mass n p.j * (g+2).factorial :=
  (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).symm

namespace Valid

variable (h : p.Valid)
include h

lemma beta_margin (i) :
    beta n k p.j ^ 2 * p.margin i = 2 * p.coeff i * η k ^ g := by
  have := mass_pos h.pos p.j
  have := v_pos h.pos p.j i
  rw [beta, div_pow, sd_sq h.pos, margin, p.volume_eq, coeff, K]
  field_simp

lemma coeff_nn (i) : 0 ≤ p.coeff i := by
  unfold coeff; have := K_pos h.pos p.j i; positivity

lemma tailSum_nn (i : Axis g) (x : Hist k i.val) : 0 ≤ tailSum i x := by
  unfold tailSum; have := h.ηpos; positivity

lemma tailSum_le (i : Axis g) (x : Hist k i.val) : tailSum i x ≤ 1 := by
  have card : Fintype.card (Tail k i) ≤ k ^ g := by
    have c := Face.card i
    unfold Face at c
    rw [Fintype.card_sum] at c
    unfold Tail
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right h.kpos ((Nat.le_add_left ..).trans c.le)
  have s : ∑ y, faceCredit i x y ^ 2 ≤ (k:ℝ)^g := by
    refine (Finset.sum_le_card_nsmul _ _ 1 (fun y _ => ?_)).trans ?_
    · exact pow_le_one₀ (face_credit_mem i x y).1 (face_credit_mem i x y).2
    · simpa using (Nat.cast_le (α := ℝ)).mpr card
  rw [tailSum, η, one_div, inv_pow]
  exact (inv_mul_le_one₀ (pow_pos (Nat.cast_pos.mpr h.kpos) _)).mpr s

lemma intel_upper (i q) : p.intel i q ≤ T g n ^ (2.5:ℝ) := by
  have patch (x t) : (p.patch i x t).amount ≤ 1 := by
    rcases p.patch_cases i x t with e|e <;> rw [e]
    · exact (h.suitable ..).hi.trans (pow_le_one₀ h.ηpos.le h.ηlt.le)
    · rw [Shape.empty_amount]; exact zero_le_one
  calc
    _ ≤ p.coeff i * tailSum i q.hist :=
        mul_le_of_le_one_right (mul_nonneg (h.coeff_nn _) (h.tailSum_nn ..)) (patch ..)
    _ ≤ p.coeff i := mul_le_of_le_one_right (h.coeff_nn _) (h.tailSum_le ..)
    _ ≤ _ := by
      unfold coeff K
      money only [h.bank, h.N_lo, h.T_lo, h.fact, h.v_lo i]

lemma marker_lower (b) :
    T g n ^ (-0.3:ℝ) ≤
      (1/2)^2 * (p.margin 0 * ((p.rule 0).mark b).amount) := by
  have amt : η k * v n p.j 0 / (n:ℝ)^2 ≤ ((p.rule 0).mark b).amount :=
    (h.ready 0).mark_amount b rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left amt
    (h.margin_pos _).le) (by positivity))
  rw [← mul_div_assoc, h.margin_cell, p.ρ_all, p.volume_eq]
  money only [h.bank, h.mass_lo, Nat.factorial_pos (g+2)]

end Valid
end Layout
end OAI.NumberTheory.BSD.RADCOM.Find.Search

module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Raw
public import OAI.NumberTheory.BSD.RADCOM.Cat.FullScale
public import OAI.NumberTheory.BSD.RADCOM.Cat.Saturation.Defs

import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired

open Filter SF Sheet

/-! The scales. Widths scale by `stretch`, axes by `zoom`.
This choice is tuned to interpolation with spectator saturation:
the sum
`(1 + m²) + (1 + (m²)⁻¹) = (m + m⁻¹)²`
is a square (`m ≠ 0`). -/

def meter (n : ℕ) : ℚ := n + 1
def zoom (n : ℕ) : ℚ := meter n + (meter n)⁻¹
def stretch (n : ℕ) : ℚ := zoom n ^ 2

/-- Constant for gap tests (before averaging). -/
def level : ℝ := (10 ^ 14 : ℝ)⁻¹

lemma level_pos : 0 < level := by unfold level; positivity

/-- The high domain (`>100 I`). -/
def high (p : Finset Pos) : Set (HMat ℕ) :=
  {A | (A - (100:ℚ) • HMat.diagId (marks p)).PD (marks p)}

/-- Rank polynomial on diagonals for a product of pairs. -/
def weight (p : Finset Pos) (A : HMat ℕ) : ℝ :=
  ∏ x ∈ p, (A.diagonal x.b + A.diagonal x.a)

variable {T : Tower} {C : Sheet} [C.Linear KB] [C.Length]

/-- One pencil with correct diagonal. -/
structure High (F : Pen T C) (p : Finset Pos) : Prop where
  ex : F.Ex
  linear : F.Linear
  supp : F.supp = marks p
  dom : F.dom = high p
  diag {A} : A ∈ high p → A.Diagonal → (F.obj A).rk = weight p A

/-- Rank function with scaled argument. -/
def read (F : Pen T C) (p : Finset Pos) (n : ℕ) (W : HMat ℕ) : ℝ :=
  (F.obj (stretch n • (W + base p))).rk

/-- Two pencils meeting the gap conditions. -/
structure Test (F G : Pen T C) (p : Finset Pos) : Prop where
  left : High F p
  right : High G p
  gaps : ∀ᶠ n in atTop,
    Gaps (fun W => read F p n W + read G p n W)
      p (level * (stretch n : ℝ) ^ p.card)

/-- Last scaling and return. -/
class Last : Prop where
  raw [UPTheory] {T : Tower} [T.Laws]
    {C : Sheet} [C.Ab] [C.Linear KB] [C.Tensor] [C.Rectangle] [C.Compatible KB]
    [C.Biexact] [C.Length] [C.ProductLength] [C.FullScale] [C.Sat]
    {F G : Pen T C} {p} : Test F G p → ∃ P : Pen T C, Raw P p (level / 2)

lemma meter_one_le (n : ℕ) : 1 ≤ meter n := by
  exact le_add_of_nonneg_left (by positivity)

lemma meter_pos (n : ℕ) : 0 < meter n := lt_of_lt_of_le zero_lt_one (meter_one_le n)

lemma meter_le_zoom (n : ℕ) : meter n ≤ zoom n :=
  le_add_of_nonneg_right (inv_nonneg.mpr (meter_pos n).le)

lemma zoom_pos (n : ℕ) : 0 < zoom n := (meter_pos n).trans_le (meter_le_zoom n)

lemma stretch_pos (n : ℕ) : 0 < stretch n := pow_pos (zoom_pos n) _

lemma cast_stretch_pos (n : ℕ) : 0 < (stretch n : ℝ) :=
  Rat.cast_pos.mpr (stretch_pos n)

lemma stretch_split (n : ℕ) :
    stretch n = (1 + meter n ^ 2) + (1 + (meter n ^ 2)⁻¹) := by
  have h := meter_pos n
  unfold stretch zoom
  field_simp
  ring

lemma tendsto_zoom : Tendsto zoom atTop atTop :=
  tendsto_atTop_mono (fun n => le_trans (le_add_of_nonneg_right zero_le_one)
    (meter_le_zoom n)) tendsto_natCast_atTop_atTop

lemma tendsto_stretch : Tendsto stretch atTop atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_zoom

open HMat
variable {p : Finset Pos} {A : HMat ℕ}

lemma mem_high : A ∈ high p ↔ (A - (100:ℚ) • diagId (marks p)).PD (marks p) :=
  Iff.rfl

lemma high_pd (h : A ∈ high p) : A.PD (marks p) := by
  simpa using (mem_high.mp h).add
    ((PD.diagId _).rat_smul (by decide : (0:ℚ) < 100))

lemma le_of_high (h : A ∈ high p) : (100:ℚ) • diagId (marks p) ≤ A :=
  sub_nonneg.mp (mem_high.mp h).nonneg

lemma high_domain (p : Finset Pos) : Pen.Domain (marks p) (high p) where
  width h := (high_pd h).width
  upper h hw hle :=
    (mem_high.mp h).of_le (hw.sub ((Width.diagId _).rat_smul 100)) (by gcongr)
  lower h := by
    obtain ⟨q,hq,h'⟩ := (mem_high.mp h).lower
    exact ⟨q, hq, by rwa [mem_high, sub_right_comm]⟩

lemma mem_high_diagId (p : Finset Pos) {r : ℚ} (hr : 100 < r) :
    r • diagId (marks p) ∈ high p := by
  rw [mem_high, ← sub_smul]
  exact (PD.diagId _).rat_smul (sub_pos.mpr hr)

lemma eventually_stretch_mem (h : A.PD (marks p)) :
    ∀ᶠ n in atTop, stretch n • A ∈ high p := by
  have he : (101:ℚ) • diagId (marks p) ∈ high p := mem_high_diagId _ (by decide)
  obtain ⟨q,_,hle⟩ := h.exists_le_rat_smul (high_pd he).on
  filter_upwards [tendsto_stretch.eventually (eventually_ge_atTop q)] with n hn
  exact (high_domain p).upper he (h.width.rat_smul _)
    (hle.trans (smul_le_smul_of_nonneg_right hn h.nonneg))

lemma weight_rat_smul (p : Finset Pos) (A : HMat ℕ) (q : ℚ) :
    weight p (q • A) = (q:ℝ) ^ p.card * weight p A := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  simp only [weight, diagonal_smul, ← mul_add, Finset.prod_mul_distrib, Finset.prod_const]

end OAI.NumberTheory.BSD.RADCOM.Paired

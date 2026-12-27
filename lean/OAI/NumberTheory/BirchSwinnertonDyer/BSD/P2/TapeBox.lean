module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- An interval `x` to `y` in log frequency, of bandwidth at most `0.54`, with a constant
thickness `h`. Frequencies themselves range from `exp x` to `exp y`. -/
@[ext] structure FreqBox where
  x : ℝ
  y : ℝ
  h : ℝ
  xy : x < y
  len_le : y - x ≤ 0.54
  pos : 0 < h

namespace FreqBox

open Real Set

variable (B : FreqBox)

def len := B.y - B.x

lemma len_pos : 0 < B.len := sub_pos.mpr B.xy

lemma len_le' : B.len ≤ 0.54 := B.len_le

def μ := B.h * B.len

def ν := B.h * (exp B.y - exp B.x)

lemma μ_pos : 0 < B.μ := mul_pos B.pos B.len_pos

lemma ν_pos : 0 < B.ν := mul_pos B.pos <| sub_pos.mpr <| exp_lt_exp.mpr B.xy

lemma μ_mul_exp_le_ν : B.μ * exp B.x ≤ B.ν := by
  rw [μ, ν, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ B.pos.le
  rw [le_sub_iff_add_le, ← add_one_mul, ← le_div_iff₀ (exp_pos _), ← exp_sub]
  exact add_one_le_exp B.len

lemma ν_le_μ_mul_exp : B.ν ≤ B.μ * exp B.y := by
  rw [ν, μ, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ B.pos.le
  have he := add_one_le_exp (B.x - B.y)
  rw [exp_sub, le_div_iff₀ (exp_pos _)] at he
  unfold len
  linarith only [he]

lemma log_two : (0.54 : ℝ) < log 2 := by
  rw [← exp_lt_exp, exp_log (by norm_num : (0:ℝ) < 2)]
  rw [show (0.54:ℝ) = 0.27 + 0.27 by norm_num, exp_add]
  have h := exp_bound_div_one_sub_of_interval (x := 0.27) (by norm_num) (by norm_num)
  exact lt_of_le_of_lt (mul_self_le_mul_self (exp_pos _).le h) (by norm_num)

lemma exp_lt : exp B.y < 2 * exp B.x := by
  have h := exp_lt_exp.mpr (B.len_le.trans_lt log_two)
  rwa [exp_log (by norm_num : (0:ℝ) < 2), exp_sub, div_lt_iff₀ (exp_pos _)] at h

/-- Log frequency band. Half-open, like pole cells. -/
def band := Ico B.x B.y

lemma band_nonempty : B.band.Nonempty := nonempty_Ico.mpr B.xy

variable {B C : FreqBox}

lemma band_subset : B.band ⊆ C.band ↔ C.x ≤ B.x ∧ B.y ≤ C.y :=
  Ico_subset_Ico_iff B.xy

lemma band_eq : B.band = C.band ↔ B.x = C.x ∧ B.y = C.y := by
  simp only [Subset.antisymm_iff, band_subset]
  exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨c.antisymm a,b.antisymm d⟩, fun ⟨a,b⟩ => by simp [a,b]⟩

lemma band_disjoint : Disjoint B.band C.band ↔ B.y ≤ C.x ∨ C.y ≤ B.x := by
  simp [band, Ico_disjoint_Ico, or_comm, B.xy.not_ge, C.xy.not_ge]

instance : PartialOrder FreqBox where
  le B C := B.band ⊆ C.band ∧ B.h ≤ C.h
  le_refl _ := ⟨Subset.rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, h.2.trans g.2⟩
  le_antisymm _ _ h g :=
    let e := band_eq.mp (h.1.antisymm g.1)
    FreqBox.ext e.1 e.2 (h.2.antisymm g.2)

lemma le_iff : B ≤ C ↔ B.band ⊆ C.band ∧ B.h ≤ C.h := Iff.rfl

lemma len_mono (h : B.band ⊆ C.band) : B.len ≤ C.len :=
  sub_le_sub (band_subset.mp h).2 (band_subset.mp h).1

lemma μ_mono (h : B ≤ C) : B.μ ≤ C.μ :=
  mul_le_mul h.2 (len_mono h.1) B.len_pos.le C.pos.le

variable (B)

def trans (t : ℝ) : FreqBox where
  x := B.x + t
  y := B.y + t
  h := B.h
  xy := by simpa using B.xy
  len_le := by simpa using B.len_le
  pos := B.pos

@[simp] lemma trans_x (t : ℝ) : (B.trans t).x = B.x + t := rfl
@[simp] lemma trans_y (t : ℝ) : (B.trans t).y = B.y + t := rfl
@[simp] lemma trans_h (t : ℝ) : (B.trans t).h = B.h := rfl

lemma mem_trans_band (t z : ℝ) : z ∈ (B.trans t).band ↔ z - t ∈ B.band := by
  simp [band, le_sub_iff_add_le, sub_lt_iff_lt_add]

@[simp] lemma trans_zero : B.trans 0 = B := by ext <;> simp

lemma trans_trans (s t : ℝ) : (B.trans s).trans t = B.trans (s+t) := by
  ext <;> simp [add_assoc]

@[simp] lemma trans_len (t : ℝ) : (B.trans t).len = B.len := by simp [len]
@[simp] lemma trans_μ (t : ℝ) : (B.trans t).μ = B.μ := by simp [μ]

@[simp] lemma trans_ν (t : ℝ) : (B.trans t).ν = B.ν * exp t := by
  rw [ν, ν, trans_h, trans_y, trans_x, exp_add, exp_add]
  ring

def resize (h' : ℝ) (hh : 0 < h') : FreqBox := { B with h := h', pos := hh }

section
variable {h' : ℝ} (hh : 0 < h')
@[simp] lemma resize_x : (B.resize h' hh).x = B.x := rfl
@[simp] lemma resize_y : (B.resize h' hh).y = B.y := rfl
@[simp] lemma resize_h : (B.resize h' hh).h = h' := rfl
@[simp] lemma resize_len : (B.resize h' hh).len = B.len := rfl
@[simp] lemma resize_band : (B.resize h' hh).band = B.band := rfl
@[simp] lemma resize_le_self : B.resize h' hh ≤ B ↔ h' ≤ B.h := by simp [le_iff]
@[simp] lemma le_resize_self : B ≤ B.resize h' hh ↔ B.h ≤ h' := by simp [le_iff]
end

def ofLen (x len h : ℝ) (lpos : 0 < len) (llen : len ≤ 0.54) (pos : 0 < h) : FreqBox where
  x := x
  y := x + len
  h := h
  xy := by simpa
  len_le := by simpa
  pos := pos

section
variable (x l h : ℝ) (lp : 0 < l) (ll : l ≤ 0.54) (hp : 0 < h)
@[simp] lemma ofLen_x : (ofLen x l h lp ll hp).x = x := rfl
@[simp] lemma ofLen_y : (ofLen x l h lp ll hp).y = x + l := rfl
@[simp] lemma ofLen_h : (ofLen x l h lp ll hp).h = h := rfl
@[simp] lemma ofLen_len : (ofLen x l h lp ll hp).len = l := by simp [len]
end

instance : Nonempty FreqBox := ⟨ofLen 0 _ 1 (by norm_num) le_rfl zero_lt_one⟩

end FreqBox
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

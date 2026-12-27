module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Mail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.IIDBlock
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Scales and slots in calibration

* `Tile` is the data of one macroscopic scale and finite band. The integer `m`
  tends to infinity, the band limits in units `m` stay fixed.
* `j` controls the mode-scale factor `eta`. Eventually we ask for `eta` tending
  to zero *after* the `m` limit.
* `spine` fixes our internal (replica) price scales `lam`, tending to zero with `m`
  and `j` still fixed.
* `Tile.board` is the gate slot, with factors mode, main and external. Main and
  external are copies of the same register of labels, joined (`bundle`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

open Filter Topology H.Row

structure Tile where
  l : ℕ
  h : ℕ
  m : ℕ
deriving Inhabited

def eta (j : ℕ) : ℝ := 1 / (j + 1 : ℝ)

lemma eta_pos (j : ℕ) : 0 < eta j := by unfold eta; positivity

lemma eta_le_one (j : ℕ) : eta j ≤ 1 :=
  (div_le_one (by positivity : 0 < (j+1 : ℝ))).mpr (by simp)

lemma tendsto_eta : Tendsto eta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def spine : Place where
  u := hyperfilter ℕ
  lam i := ((2 : ℝ)^i)⁻¹
  pos _ := by positivity
  tendsto := tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).mono_left Nat.hyperfilter_le_atTop)

lemma spine_le_atTop : spine.u.toFilter ≤ atTop := Nat.hyperfilter_le_atTop

namespace Tile

variable (T : Tile)

def k : ℕ := 2 ^ T.m
def r : ℝ := max 1 (Real.log T.k)
def R : ℝ := T.k * Real.sqrt T.r

lemma k_pos : 0 < T.k := by unfold k; positivity
lemma k_pos' : (0:ℝ) < T.k := Nat.cast_pos.mpr T.k_pos
lemma k_one : (1:ℝ) ≤ T.k := Nat.one_le_cast.mpr T.k_pos

lemma log_k : Real.log T.k = T.m * Real.log 2 := by simp [k, Real.log_pow]

lemma one_le_r : 1 ≤ T.r := le_max_left _ _
lemma r_pos : 0 < T.r := lt_of_lt_of_le zero_lt_one T.one_le_r

lemma R_pos : 0 < T.R := mul_pos T.k_pos' (Real.sqrt_pos.mpr T.r_pos)

lemma R_sq : T.R ^ 2 = (T.k:ℝ)^2 * T.r := by
  rw [R, mul_pow, Real.sq_sqrt T.r_pos.le]

def d (j : ℕ) : ℝ := eta j * Real.sqrt T.r

lemma d_pos (j : ℕ) : 0 < T.d j := mul_pos (eta_pos _) (Real.sqrt_pos.mpr T.r_pos)

lemma k_d (j : ℕ) : T.k * T.d j = eta j * T.R := by unfold d R; ring

lemma k_d_le (j : ℕ) : T.k * T.d j ≤ T.R := by
  rw [k_d]
  exact mul_le_of_le_one_left T.R_pos.le (eta_le_one _)

section Limits

variable {ι : Type*} {u : Filter ι} {t : ι → Tile}

lemma tendsto_k (h : Tendsto (fun i => (t i).m) u atTop) :
    Tendsto (fun i => (t i).k) u atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide)).comp h

lemma tendsto_r (h : Tendsto (fun i => (t i).m) u atTop) :
    Tendsto (fun i => (t i).r) u atTop :=
  tendsto_atTop_mono (fun _ => le_max_right _ _) (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_k h)))

lemma eventually_r (h : Tendsto (fun i => (t i).m) u atTop) :
    ∀ᶠ i in u, (t i).r = (t i).m * Real.log 2 := by
  filter_upwards [(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_k h))).eventually_ge_atTop (1:ℝ)]
    with i hi
  exact (max_eq_right hi).trans (t i).log_k

end Limits

/-! ## Modes -/

def q (j i : ℕ) : ℕ := ⌈T.d j / spine.lam i⌉₊

lemma q_pos (j i : ℕ) : 0 < T.q j i :=
  Nat.ceil_pos.mpr (div_pos (T.d_pos _) (spine.pos _))

instance (j i : ℕ) : NeZero (T.q j i) := ⟨(T.q_pos _ _).ne'⟩

lemma q_le (j i : ℕ) : T.d j ≤ spine.lam i * (T.q j i : ℝ) :=
  (div_le_iff₀' (spine.pos i)).mp (Nat.le_ceil _)

lemma q_lt (j i : ℕ) : spine.lam i * (T.q j i : ℝ) < T.d j + spine.lam i := by
  rw [← lt_div_iff₀' (spine.pos i), add_div, div_self (spine.pos i).ne']
  exact Nat.ceil_lt_add_one (div_pos (T.d_pos _) (spine.pos _)).le

lemma tendsto_lam_q (j : ℕ) :
    Tendsto (fun i => spine.lam i * (T.q j i : ℝ)) spine.u (𝓝 (T.d j)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _ => T.d j)
    (h:=fun i => T.d j + spine.lam i) tendsto_const_nhds
    (by simpa using spine.tendsto.const_add (T.d j))
    (T.q_le j) (fun i => (T.q_lt j i).le)

lemma tendsto_q (j : ℕ) : Tendsto (T.q j) spine.u atTop := by
  apply tendsto_atTop.2
  intro n
  have h : Tendsto (fun i => spine.lam i * n) spine.u (𝓝 0) := by
    simpa using spine.tendsto.mul_const (n:ℝ)
  filter_upwards [h.eventually_le_const (T.d_pos j)] with i hi
  exact_mod_cast (mul_le_mul_iff_right₀ (spine.pos i)).mp (hi.trans (T.q_le _ _))

lemma tendsto_lam_log_q (j : ℕ) :
    Tendsto (fun i => spine.lam i * Real.log (T.q j i)) spine.u (𝓝 0) := by
  have h : Tendsto (fun i => Real.log (T.q j i) / (T.q j i)) spine.u (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.comp (T.tendsto_q j))
  have ht := (T.tendsto_lam_q j).mul h
  rw [mul_zero] at ht
  refine ht.congr fun i => ?_
  rw [mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast (T.q_pos j i).ne')]

/-- Definitionally `mode (T.q j)`. -/
abbrev Mode (j : ℕ) : Slot := Shape.of fun i => Fin (T.q j i)

@[simp] lemma card_Mode (j i : ℕ) : (T.Mode j).card i = T.q j i :=
  Fintype.card_fin _

instance (j : ℕ) : Live (T.Mode j) := live_iff.mpr fun i => by
  rw [T.card_Mode]
  exact T.q_pos _ _

/-! ## Register slots -/

abbrev B : Band := band T.l T.h T.m
abbrev mail (ι : Type) := Mail T.B.width ι
abbrev bundle (ι : Type) [Finite ι] : Slot := spine.reg (T.mail ι × T.mail ι)
abbrev board (ι : Type) [Finite ι] (j : ℕ) : Slot := T.Mode j * T.bundle ι

variable {ι : Type} [Finite ι]

def button (e : Equiv.Perm (T.mail ι × T.mail ι)) : Reindex (T.bundle ι) (T.bundle ι) :=
  Block.letters spine.lam e

lemma button_apply (e : Equiv.Perm (T.mail ι × T.mail ι)) (i : ℕ)
    (x : T.bundle ι i) (a : spine.Copy i) : T.button e i x a = e (x a) := rfl

@[simp] lemma button_symm (e : Equiv.Perm (T.mail ι × T.mail ι)) :
    (T.button e).symm = T.button e.symm := rfl

def pin (j : ℕ) (e : Equiv.Perm (T.mail ι × T.mail ι)) :
    Reindex (T.board ι j) (T.board ι j) :=
  (Reindex.refl _).mul (T.button e)

lemma pin_apply (j : ℕ) (e : Equiv.Perm (T.mail ι × T.mail ι)) (i : ℕ)
    (x : T.board ι j i) : T.pin j e i x = (x.1, T.button e i x.2) := rfl

@[simp] lemma pin_symm (j : ℕ) (e : Equiv.Perm (T.mail ι × T.mail ι)) :
    (T.pin j e).symm = T.pin j e.symm := rfl

lemma pin_one (j : ℕ) : T.pin (ι:=ι) j 1 = Reindex.refl _ := rfl

lemma pin_mul (j : ℕ) (e f : Equiv.Perm (T.mail ι × T.mail ι)) :
    T.pin j (e * f) = (T.pin j f).trans (T.pin j e) := rfl

def sticker (j : ℕ) (e : Equiv.Perm (T.mail ι × T.mail ι)) :
    BasisChange (T.board ι j) (T.board ι j) :=
  .perm (T.pin j e)

lemma sticker_mat (j : ℕ) (e : Equiv.Perm (T.mail ι × T.mail ι)) :
    (T.sticker j e).mat = (T.pin j e).mat ℂ := rfl

lemma sticker_kron (j : ℕ) (e : Equiv.Perm (T.mail ι × T.mail ι)) :
    T.sticker j e = (BasisChange.refl _).kron (.perm (T.button e)) := by
  apply BasisChange.ext
  simp [sticker_mat, pin]

@[simp] lemma sticker_symm (j : ℕ) (e : Equiv.Perm (T.mail ι × T.mail ι)) :
    (T.sticker j e).symm = T.sticker j e.symm := rfl

lemma sticker_one (j : ℕ) : T.sticker (ι:=ι) j 1 = BasisChange.refl _ := by
  apply BasisChange.ext
  simp [sticker_mat, pin_one]

lemma sticker_mul (j : ℕ) (e f : Equiv.Perm (T.mail ι × T.mail ι)) :
    T.sticker j (e * f) = (T.sticker j e).mul (T.sticker j f) := by
  apply BasisChange.ext
  simp [sticker_mat, pin_mul]

/-! ## Bit rates -/

lemma mail_card : Nat.card (T.mail ι) = (T.k ^ (T.l + T.h)) ^ (Nat.card ι * 2) := by
  rw [mail, Mail, Nat.card_fun, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]
  rw [B, band_width, mul_comm _ T.m, pow_mul _ T.m]
  rfl

lemma log_mail_card :
    Real.log (Nat.card (T.mail ι)) =
      (Nat.card ι : ℝ) * 2 * (T.l + (T.h : ℝ)) * Real.log T.k := by
  rw [mail_card]
  simp [Real.log_pow, mul_assoc]

lemma log_mail_card_le :
    Real.log (Nat.card (T.mail ι)) ≤
      (Nat.card ι : ℝ) * 2 * (T.l + (T.h : ℝ)) * T.r := by
  rw [log_mail_card]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)

lemma bundle_card (i : ℕ) :
    (T.bundle ι).card i = (Nat.card (T.mail ι)) ^ (2 * (2^i)^2) := by
  rw [bundle, Place.reg, Block.card_reg, Nat.card_prod, ← pow_two, ← pow_mul,
    show spine.lam i = ((2 : ℝ)^i)⁻¹ from rfl, Block.card_copy_exact]

lemma log_bundle_card (i : ℕ) :
    spine.lam i ^ 2 * Real.log ((T.bundle ι).card i) = 2 * Real.log (Nat.card (T.mail ι)) := by
  rw [bundle_card, Nat.cast_pow, Real.log_pow]
  rw [show spine.lam i = ((2 : ℝ)^i)⁻¹ from rfl]
  push_cast
  field_simp

lemma log_board_card (j i : ℕ) :
    spine.lam i ^ 2 * Real.log ((T.board ι j).card i) =
      spine.lam i * (spine.lam i * Real.log (T.q j i)) +
        2 * Real.log (Nat.card (T.mail ι)) := by
  have h1 := T.q_pos j i
  have h2 : 0 < (T.bundle ι).card i := Live.pos i
  rw [board, Shape.card_mul, card_Mode, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    mul_add, log_bundle_card, pow_two, mul_assoc]

lemma tendsto_board_card (j : ℕ) :
    Tendsto (fun i => spine.lam i ^ 2 * Real.log ((T.board ι j).card i)) spine.u
      (𝓝 (2 * Real.log (Nat.card (T.mail ι)))) := by
  simp_rw [log_board_card]
  convert (spine.tendsto.mul (T.tendsto_lam_log_q j)).add_const _ using 2
  simp

end Tile

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

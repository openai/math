module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Scale

/-!
# Depth scheduling

Instead of increasing depth by one at each charge use reserve =
(per-step toll) × work. This pays even for subdivision one
increment at a time, including the fine tests. A strict transport
to another root at a tiny test can use the common minimum sending
depth. The reference-time drop gives enough room regardless of
the reserve, above a threshold still polynomial.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open Real

namespace Deck

variable (D : Deck) (toll : ℝ)

def reserve := D.work * toll

/-- Maximum loss to any charge. -/
def loss := D.chargeCap * D.reserve toll

/-- A buffer covering the costs on both sides of a root switch. -/
def buffer := D.loss toll + 2 * D.reserve toll + toll + 2

def threshold := 32 * D.buffer toll / D.δ

variable {toll}

lemma reserve_nonneg (h : 0 ≤ toll) : 0 ≤ D.reserve toll :=
  mul_nonneg (Slow.work.nonneg D) h

lemma loss_nonneg (h : 0 ≤ toll) : 0 ≤ D.loss toll :=
  mul_nonneg (Slow.chargeCap.nonneg D) (D.reserve_nonneg h)

lemma buffer_ge (h : 0 ≤ toll) : 1 ≤ D.buffer toll := by
  unfold buffer
  linarith [D.loss_nonneg h,D.reserve_nonneg h]

lemma threshold_ge (h : 0 ≤ toll) : 0 ≤ D.threshold toll :=
  div_nonneg (by linarith [D.buffer_ge h]) D.δ_pos.le

end Deck

lemma Slow.threshold {toll : Deck → ℝ} (h : Slow toll) :
    Slow (fun D => D.threshold (toll D)) := by
  have r := work.mul h
  have b : Slow (fun D => D.buffer (toll D)) :=
    (((chargeCap.mul r).add ((const (by norm_num)).mul r)).add h).add
      (const (by norm_num))
  exact ((const (by norm_num)).mul b).div δ_inv

namespace Pack

variable {D : Deck} (A : Pack D) (toll z : ℝ)

/-- Base depth at the root. -/
def high := z * exp (-A.offset)

def rd (c : ℕ) := A.high z - c * D.reserve toll

/-- Common sending depth. -/
def send := A.high z - D.loss toll

/-- Detection depth at tiny receiving tests. -/
def listen := A.high z + D.reserve toll

lemma squash :
    1/2 ≤ exp (-A.offset) ∧ exp (-A.offset) ≤ 1 := by
  rw [exp_le_one_iff]
  constructor <;> linarith [A.offset_lb,A.offset_ub,D.scales,add_one_le_exp (-A.offset)]

variable {toll z}

lemma high_bounds (hz : 0 ≤ z) : z / 2 ≤ A.high z ∧ A.high z ≤ z := by
  rw [high,div_eq_mul_one_div]
  exact ⟨mul_le_mul_of_nonneg_left A.squash.1 hz, mul_le_of_le_one_right hz A.squash.2⟩

lemma high_buffer (ht : 0 ≤ toll) (hz : D.threshold toll ≤ z) :
    D.buffer toll ≤ A.high z * (D.δ / 16) := by
  have hu := (div_le_iff₀ D.δ_pos).mp hz
  have hl := (A.high_bounds ((D.threshold_ge ht).trans hz)).1
  linarith [mul_le_mul_of_nonneg_right hl D.δ_pos.le]

lemma send_ge (ht : 0 ≤ toll) (hz : D.threshold toll ≤ z) :
    toll ≤ A.send toll z := by
  have hz' := (D.threshold_ge ht).trans hz
  have h : 0 ≤ A.high z := by linarith [(A.high_bounds hz').1]
  have hb := (A.high_buffer ht hz).trans (mul_le_of_le_one_right h (by linarith [D.scales]))
  unfold Deck.buffer at hb
  unfold send
  linarith [D.reserve_nonneg ht]

lemma send_le (ht : 0 ≤ toll) {c : ℕ} (hc : (c : ℝ) ≤ D.chargeCap) :
    A.send toll z ≤ A.rd toll z c :=
  sub_le_sub_left (mul_le_mul_of_nonneg_right hc (D.reserve_nonneg ht)) _

lemma rd_le (ht : 0 ≤ toll) (z : ℝ) (c : ℕ) :
    A.rd toll z c ≤ A.high z :=
  sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (D.reserve_nonneg ht))

lemma listen_ge (ht : 0 ≤ toll) (hz : D.threshold toll ≤ z) :
    toll ≤ A.listen toll z :=
  (A.send_ge ht hz).trans ((sub_le_self _ (D.loss_nonneg ht)).trans
    (le_add_of_nonneg_right (D.reserve_nonneg ht)))

private lemma exp_gap {x : ℝ} (hx : D.δ / 4 ≤ x) :
    exp (-x) ≤ 1 - D.δ / 16 := by
  rw [exp_neg,inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  have h : 0 ≤ 1 - D.δ/16 := by linarith [D.scales]
  exact (show 1 ≤ (1-D.δ/16) * (1+D.δ/4) by nlinarith [D.scales]).trans
    (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp x]) h)

variable {A}

/-- Charge-free common sending depth pays to transport to the
deepest tiny tests, even in the neighboring stage. -/
lemma guard {C : Pack D} {z' : ℝ} {t : Times}
    (ht : 0 ≤ toll) (hz : D.threshold toll ≤ z) (hz' : z' ≤ z + 1)
    (hd : D.δ / 4 ≤ C.refTime t - A.refTime t) :
    exp (t A.r - t C.r) * A.listen toll z' + toll ≤ C.send toll z := by
  let r := exp (t A.r - t C.r)
  have hr : 0 ≤ r := (exp_pos _).le
  have e : r * exp (-A.offset) =
      exp (-C.offset) * exp (-(C.refTime t - A.refTime t)) := by
    unfold r refTime
    rw [← exp_add,← exp_add]
    congr 1; ring
  have hr2 : r ≤ 2 := by
    have h : exp (-(C.refTime t - A.refTime t)) ≤ 1 := (exp_gap hd).trans (by linarith [D.δ_pos])
    have h' := (mul_le_mul_of_nonneg_left A.squash.1 hr).trans
      (e.le.trans (mul_le_of_le_one_left (exp_pos _).le C.squash.2))
    linarith
  have hh : r * A.high z ≤ C.high z * (1 - D.δ/16) := by
    rw [high, mul_left_comm, e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_gap hd)
      (mul_nonneg ((D.threshold_ge ht).trans hz) (exp_pos _).le)
  have hn : A.high z' ≤ A.high z + 1 := by
    unfold high
    linarith [mul_le_mul_of_nonneg_right hz' (exp_pos (-A.offset)).le,A.squash]
  have hb := C.high_buffer ht hz
  unfold Deck.buffer at hb
  unfold listen send
  change r * _ + _ ≤ _
  linarith [mul_le_mul_of_nonneg_left hn hr,
    mul_le_mul_of_nonneg_right hr2 (D.reserve_nonneg ht)]

variable (A)

def read (toll : ℝ) (z : WithTop ℝ) (c : ℕ) :=
  z.map (fun u => A.rd toll u c)

@[simp] lemma read_top (c : ℕ) : A.read toll ⊤ c = ⊤ := rfl
@[simp] lemma read_coe (c : ℕ) : A.read toll z c = ↑(A.rd toll z c) := rfl
@[simp] lemma read_eq_top (z : WithTop ℝ) (c : ℕ) :
    A.read toll z c = ⊤ ↔ z = ⊤ := by cases z <;> simp

lemma read_mono (c : ℕ) : Monotone (fun z => A.read toll z c) := by
  intro z z' h
  cases z <;> cases z' <;> simp_all
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right h (exp_pos _).le) _

lemma read_anti (ht : 0 ≤ toll) (z : WithTop ℝ) : Antitone (A.read toll z) := by
  intro c d h
  cases z with
  | top => exact le_rfl
  | coe z => exact WithTop.coe_le_coe.mpr (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (D.reserve_nonneg ht)) _)

lemma read_step (ht : 0 ≤ toll) (z : WithTop ℝ) {c d : ℕ} (h : c < d) :
    A.read toll z d + ↑(D.reserve toll) ≤ A.read toll z c := by
  cases z with
  | top => simp
  | coe z =>
    rw [read_coe,read_coe, ← WithTop.coe_add, WithTop.coe_le_coe]
    have h' : (c:ℝ)+1 ≤ d := by exact_mod_cast h
    unfold rd
    linarith [mul_le_mul_of_nonneg_right h' (D.reserve_nonneg ht)]

lemma read_ge (ht : 0 ≤ toll) {z : WithTop ℝ} (hz : ↑(D.threshold toll) ≤ z) {c : ℕ}
    (hc : z ≠ ⊤ → (c : ℝ) ≤ D.chargeCap) :
    ↑toll ≤ A.read toll z c := by
  cases z with
  | top => simp
  | coe z =>
    exact WithTop.coe_le_coe.mpr
      ((A.send_ge ht (WithTop.coe_le_coe.mp hz)).trans (A.send_le ht (hc (by simp))))

lemma read_cofinal (c : ℕ) (u : ℝ) :
    ∃ z : ℝ, ↑u ≤ A.read toll z c :=
  ⟨(u + c * D.reserve toll)/exp (-A.offset), by
    rw [read_coe, WithTop.coe_le_coe, rd, high, div_mul_cancel₀ _ (exp_pos _).ne',
      add_sub_cancel_right]⟩

end Pack

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello

module
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Model
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.CarryPull
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.BoxAPI
import OAI.NumberTheory.HeckeWeil.AR.Shift

/-!
# The local tape branch kernel
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil AR Ent OAI.NumberTheory.RankCircuits
open Witt hiding shift

lemma Op.radix_bound {M : WeightPlan} {F : Type} [Field F] [NumberField F]
    {d : Dim M} (p : Nat.Primes) {s : ℝ} (hs : 0 ≤ s) :
    (Op.scalar F d (radix p s).val).Bound s :=
  Op.scalar_bound (by simpa only [width_radix p hs] using (radix p s).growth)

namespace Model

variable {p : Nat.Primes} {M : WeightPlan} [MapAPI]
variable {G : Geo M.scale} [GroupLaw G] [EA G]
variable (m : Model p G)
variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
variable (σ : FinEmb F p) (d : Dim M) (N : Modulus)
variable [BoxAPI] {s t b : ℝ}


variable {B : Box}

omit [MapAPI] [BoxAPI] in
private lemma b_nonneg (ht : 0 ≤ t) (hb : Precise p b B t) : 0 ≤ b :=
  le_trans (add_nonneg (mul_nonneg B.h_nonneg (lg_pos p).le)
    (div_nonneg ht B.nuLo_pos.le)) hb.le

private lemma change {b' : ℝ} (ht : 0 ≤ t) (hb : Precise p b B t) (h : b ≤ b') :
    Ent.pull 0 (digit F d N p b) (m.send (box σ d b B t)) =
      Ent.pull 0 (digit F d N p b') (m.send (box σ d b' B t)) := by
  rw [← m.congr (BoxAPI.pull_box_change σ d ht hb h), m.pull]
  exact ((Op.id F d).pull_reduce (Op.id F d)
    (eventually_radix_dvd p (b_nonneg ht hb) h) N 0 _).symm

lemma beta_eq (ht : 0 ≤ t) (hb : Precise p b B t) :
    m.beta σ d N B t =
      Ent.pull 0 (digit F d N p b) (m.send (box σ d b B t)) := by
  let b₀ := B.h * lg p + t / B.nuLo + 1
  have hb₀ : Precise p b₀ B t := lt_add_one _
  rcases le_total b₀ b with h | h
  · exact change m σ d N ht hb₀ h
  · exact (change m σ d N ht hb h).symm


omit [BoxAPI] [IsGalois ℚ F] in
lemma beta_nonneg (B : Box) (t : ℝ) : 0 ≤ m.beta σ d N B t := by
  rw [← anchor_zero]
  exact (quasi_digit ..).pull_lower _ _

omit [BoxAPI] [EA G] in
lemma send_scalar (D : Digit p M) {t : ℝ} (ht : 0 ≤ t) :
    m.send (PosLat.shift (⊥ : D.Pos) t) = anchor t := by
  rw [m.shift _ ht, m.bot]; rfl

lemma beta_le (B : Box) (ht : 0 ≤ t) : m.beta σ d N B t ≤ anchor t :=
  (quasi_digit ..).pull_upper ht ((m.mono (BoxAPI.box_le σ d _ B ht)).trans_eq
    (m.send_scalar _ ht))

lemma beta_mono {A : Box} (hAB : A ≤ B) (hs : 0 ≤ s) (hst : s ≤ t) :
    m.beta σ d N A s ≤ m.beta σ d N B t := by
  have : ∃ b, Precise p b A s ∧ Precise p b B t := by
    simp only [Precise, ← max_lt_iff]; exact exists_gt _
  obtain ⟨b,hA,hB⟩ := this
  rw [m.beta_eq _ _ _ hs hA, m.beta_eq _ _ _ (hs.trans hst) hB]
  exact (quasi_digit ..).pull_mono 0 (m.mono (BoxAPI.box_mono σ d b hAB hs hst))

lemma beta_zero (B : Box) : m.beta σ d N B 0 = 0 :=
  le_antisymm ((m.beta_le σ d N B le_rfl).trans_eq anchor_zero) (m.beta_nonneg ..)


lemma beta_suffix (B : Box) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    m.beta σ d N B (s+t) ⊔ anchor s = AR.shift (m.beta σ d N B t) s := by
  have : ∃ b, Precise p b B (s+t) ∧ Precise p b B t := by
    simp only [Precise, ← max_lt_iff]; exact exists_gt _
  obtain ⟨b,hb,hb'⟩ := this
  rw [m.beta_eq _ _ _ (add_nonneg hs ht) hb, m.beta_eq _ _ _ ht hb']
  have h := m.congr (BoxAPI.box_suffix σ d hs ht hb)
  rw [m.sup, m.send_scalar _ hs, m.shift _ hs] at h
  have hq := quasi_digit (F := F) (d := d) N p b
  have h' := congrArg (Ent.pull s (digit F d N p b)) h
  rw [hq.pull_sup, hq.pull_anchor, sup_eq_left.mpr (hq.pull_lower ..), hq.pull_shift,
    sub_self] at h'
  rwa [hq.pull_raise hs]

lemma len_beta_le (B : Box) (ht : 0 ≤ t) :
    AR.len (m.beta σ d N B t) ≤ t * (d.ratio * B.mass) := by
  obtain ⟨b,hb⟩ : ∃ b, Precise p b B t := exists_gt _
  rw [m.beta_eq σ d N ht hb]
  exact ((quasi_digit ..).len_pull_zero (m.nonneg (box σ d b B t))).trans_eq
    ((m.len_send (box σ d b B t)).trans (BoxAPI.len_box σ d ht hb))


variable {N} {N' : Modulus}
variable {K : Type} [Field K] [NumberField K] {e : Dim M}

/-- Compute a bounded pull on β at any precision. -/
lemma pull_beta {A : Op K e F d} {a : ℝ} (h : A.Bound a)
    (hw : N.width + a ≤ N'.width) (ht : 0 ≤ t) (hb : Precise p b B t) :
    Ent.pull 0 (A.eval N N') (m.beta σ d N' B t) =
      Ent.pull 0 (digit K e N p b) (m.send (Digit.Pos.pull (tapeDigit p K e b)
        (A.reduce (radix p b) (radix p b)) (box σ d b B t))) := by
  rw [m.beta_eq σ d _ ht hb, m.pull]
  exact h.pull_digit hw ..

omit [BoxAPI] [IsGalois ℚ F] in
lemma pull_id_beta (hw : N.width ≤ N'.width) (B : Box) (t : ℝ) :
    Ent.pull 0 ((Op.id F d).eval N N') (m.beta σ d N' B t) = m.beta σ d N B t :=
  (Op.id_bound (F := F) (d := d)).pull_eval ((add_zero _).le.trans hw) (Op.id F d) 0 _

lemma pull_other_beta {q : Nat.Primes} (h : p ≠ q)
    (hs : 0 ≤ s) (hw : N.width + s ≤ N'.width) (B : Box) (ht : 0 ≤ t) :
    Ent.pull 0 ((Op.scalar F d (radix q s).val).eval N N') (m.beta σ d N' B t) =
      m.beta σ d N B t := by
  obtain ⟨b,hb⟩ : ∃ b, Precise p b B t := exists_gt _
  rw [m.pull_beta σ d (Op.radix_bound q hs) hw ht hb,
    m.congr (BoxAPI.pull_box_other σ d b h s B t)]
  exact (m.beta_eq σ d N ht hb).symm

lemma len_pull_radix_beta (hs : 0 ≤ s) (hw : N.width + s ≤ N'.width) (ht : 0 ≤ t)
    (ht' : (s + B.h * lg p) * B.nuHi < t) :
    AR.len (Ent.pull 0 ((Op.scalar F d (radix p s).val).eval N N')
      (m.beta σ d N' B t)) ≤ t * (d.ratio * B.mass) - s * (d.ratio * B.vol) := by
  obtain ⟨b,hb⟩ : ∃ b, Precise p b B t := exists_gt _
  rw [m.pull_beta σ d (Op.radix_bound p hs) hw ht hb,
    ← BoxAPI.len_pull_box σ d hs ht' hb, ← m.len_send]
  exact (quasi_digit ..).len_pull_zero (m.nonneg (Digit.Pos.pull (tapeDigit p F d b) ..))

end Model
end OAI.NumberTheory.BSD.RADCOM.Tape

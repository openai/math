module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.MeasureTheory.Langlands.FiniteHaarProbability

/-!
# Single-color narrow bars

Bridge to the Part 4 box convention. Also existence of wide literal widths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame Digit

namespace Bin

open MeasureTheory.Langlands

variable {F : GField} (b : Bin F)

def box : Box 0.54 :=
  ⟨⟨b.x, b.y, b.xy, b.narrow⟩, b.h, b.h_pos⟩

theorem ℓ_pos : 0 < b.ℓ := b.box.band.len_pos

theorem μ_pos : 0 < b.μ := b.box.mass_pos

theorem ω_pos : 0 < b.ω := b.box.moment_pos

theorem ν_pos : 0 < b.ν := b.box.band.moment_pos

theorem profile_eq :
    b.profile = b.box.bar (measurableSet_singleton b.g) := rfl

theorem apply {z} :
    b.profile z =
      (TimeGroup.rect b.x b.y {b.g}).indicator (fun _ => b.h) z := by
  simp [profile, Profile.colored, Profile.coe_bar, max_eq_left b.h_pos.le]

theorem mass : F.d * b.profile.mass = b.μ := by
  rw [profile_eq, Box.mass_bar, haarProb_real_singleton, ← F.card_G,
    mul_comm _ (_⁻¹), ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Nat.card_pos.ne'), one_mul]
  rfl

theorem moment : F.d * b.profile.moment = b.ω := by
  rw [profile_eq, Box.moment_bar, haarProb_real_singleton, ← F.card_G,
    mul_comm _ (_⁻¹), ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Nat.card_pos.ne'), one_mul]
  rfl

theorem word_eq {p : Nat.Primes} (ι : F →+* Cp p) (n : ℕ) (u : ℝ) :
    word ι (rollN b.profile p u n.factorial) =
      ∏ k ∈ hits p u b.x b.y, seed ι (k,b.g) ^ b.q n := by
  simp [profile, word_bar ι _ _ _ _ b.h_pos.le, q]

theorem hit {p : Nat.Primes} (ι : F →+* Cp p) (n : ℕ)
    {u : ℝ} {k : ℤ} (hk : k ∈ hits p u b.x b.y) :
    word ι (rollN b.profile p u n.factorial) =
      seed ι (k,b.g) ^ b.q n := by
  simp [b.word_eq ι, hit_only (b.length_bound p) hk]

theorem miss {p : Nat.Primes} (ι : F →+* Cp p) (n : ℕ) {u : ℝ}
    (hk : hits p u b.x b.y = ∅) :
    word ι (rollN b.profile p u n.factorial) = 1 := by
  simp [b.word_eq ι, hk]

theorem active_pos (p : Nat.Primes) : 0 < b.active p :=
  mul_pos b.h_pos (logP_pos p)

variable (o : OrdFrame) in
def huge (d : ℕ+) : Width o where
  L n := d ^ b.q n
  w := b.h * Real.log d
  tends := by
    apply ((o.tendsto_ceil b.h_pos.le).mul_const (Real.log d)).congr
    intro n
    simp only [q, PNat.pow_coe, Nat.cast_pow, Real.log_pow, div_mul_eq_mul_div]

end Bin

open Filter Topology

theorem exists_wide {o : OrdFrame} (c : Case o) {E : Set Nat.Primes} (hE : E.Finite) (w : ℝ) :
    ∃ U : Width o, w < U.w ∧ Case.Wide { c with W := U } E := by
  obtain ⟨a,ha⟩ := exists_nat_gt (Real.exp (w / c.b.h))
  have ha' : 0 < a := by exact_mod_cast (Real.exp_pos _).trans ha
  let P := ∏ p ∈ hE.toFinset, p.val
  have hP : 0 < P := Finset.prod_pos fun p _ => p.2.pos
  let d : ℕ+ := ⟨(a+1)*P, by positivity⟩
  refine ⟨c.b.huge o d, ?_, ?_⟩
  · change w < c.b.h * Real.log (d : ℕ)
    rw [← div_lt_iff₀' c.b.h_pos, ← Real.exp_lt_exp, Real.exp_log (by positivity)]
    exact ha.trans_le (by exact_mod_cast (show a ≤ d.val from
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hP)))
  · intro p hp
    have hdvd : p.val ∣ P :=
      Finset.dvd_prod_of_mem _ (hE.mem_toFinset.mpr hp)
    constructor
    · change _ < c.b.h * Real.log (d : ℕ)
      apply mul_lt_mul_of_pos_left _ c.b.h_pos
      refine Real.log_lt_log (by exact_mod_cast p.2.pos) ?_
      have hd : P < d.val := by
        change P < (a+1)*P
        rw [add_mul, one_mul]
        exact lt_add_of_pos_left _ (Nat.mul_pos ha' hP)
      exact_mod_cast (Nat.le_of_dvd hP hdvd).trans_lt hd
    · intro n
      exact pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right hdvd (a+1)) _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

/-!
## Crossings before truncation

An ideal-level comparison at a duration is instrumental at any
precision, not only at reciprocal precisions of a given width.
This applies also to Bin covers and singleton bars.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands
open Digit OrdFrame Filter

variable {F : GField} {p : Nat.Primes} (o : OrdFrame) (ι : F →+* Cp p)
local notation "T" => AinfOrder p F

/-- Compare horizontal slots at duration H. -/
def Sees (X Y : Profile F.G) (H : ℝ) : Prop :=
  ∀ᶠ n in o.U.f, ∀ u, slotIdeal ι Y 0 H n u ≤ slotIdeal ι X 0 H n u

theorem sees_of_le {X Y : Profile F.G} (h : X ≤ Y) (H : ℝ) :
    Sees o ι X Y H :=
  Eventually.of_forall fun _ _ =>
    slice_anti (mul_dvd_mul_left _ (word_dvd ι (rollN_mono _ _ _ h))) le_rfl

theorem sees_of_ping {x y h h' K H : ℝ} {j : ℤ} {A B : Set F.G}
    (hw : y - x ≤ logP p) (hh : 0 ≤ h) (hle : h ≤ h') (hK : 0 ≤ K)
    (hH : H < (h'-h) * (Real.exp x * K))
    (ping : ∀ k : ℤ, ∃ r : ℚ, (p.val:ℝ)^k * K ≤ r * logP p ∧
      bud ι (k+j) B ∈ boxSlice p (bud ι k A) r) :
    Sees o ι (.colored x y A h) (.colored (x + j*logP p) (y + j*logP p) B h') H := by
  have ht := ((o.trend_ceil p (hh.trans hle)).sub (o.trend_ceil p hh)).right
    (Real.exp x * K / logP p)
  rw [← sub_mul, mul_assoc, mul_div_cancel₀ _ (logP_pos p).ne'] at ht
  filter_upwards [ht.depth_lt hH] with n hn u
  simp only [slotIdeal, Pi.zero_apply, pow_zero, one_mul, word_bar _ _ _ _ _ hh,
    word_bar _ _ _ _ _ (hh.trans hle)]
  rcases (hits p u x y).eq_empty_or_nonempty with he|⟨k,hk⟩
  · rw [he, Finset.prod_empty]
    simp [boxSlice, boxPair_one_left]
  rw [hit_only hw hk, hit_only (by simpa using hw) ((mem_hits_add (j := j)).mpr hk),
    Finset.prod_singleton, Finset.prod_singleton]
  obtain ⟨r,hr,hb⟩ := ping k
  refine (boxPair_le _).mpr ⟨power_hit _ _ _ _ ?_ hb ?_, boxPair_right _ _⟩
  · have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
    exact_mod_cast nonneg_of_mul_nonneg_left
      ((mul_nonneg (zpow_nonneg hp.le k) hK).trans hr) (logP_pos p)
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    apply le_of_mul_le_mul_left _ (Real.exp_pos u)
    rw [mul_left_comm (Real.exp u) _ (r:ℝ)]
    refine (hn u).le.trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · rw [div_le_iff₀ (logP_pos p), mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hits_pow hk).1.le hK).trans
        ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left hr (Real.exp_pos u).le))
    · apply sub_nonneg.mpr
      exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_left hle (by positivity))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

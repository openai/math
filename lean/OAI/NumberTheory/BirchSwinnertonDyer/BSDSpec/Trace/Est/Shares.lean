module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est.Obstruction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est.Law

/-!
# Wage allocation in a band

The responses produced by dual tests, in absolute value, are described by
a moment model up to lower order leakage. Apply the budget obstruction with

* one group (mass bound)
* two groups (gain from spread).

A group always gives two real responses worth (one complex or two real).
The second group has extra cost proportional to the smallness exponent
of the scaled spread δ; allocate unequal wages accordingly.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est

open scoped ContDiff
open Sums Real MeasureTheory Filter

open Classical
variable {ι : Type}

/-- Effective signal in row k, degree j. -/
def signal (E : Expectation) (real : Prop) (k j : ℕ) (u : C(ℝ, ℝ)) : ℝ :=
  if (real → j%2 = k%2) then |E (Law.X ^ j * u)| else 0

/-- What dual test construction supplies. -/
structure Dual (D : Data) (s : Scale ι) (E : ι → Expectation)
    (Y M : ι → ℝ) (a m leak : ℝ) : Prop where
  pos : 0 < a
  small : a < 1
  za : D.Z * a < 1
  law : ∀ᶠ i in s.l, Law (E i)
  freq : s.Level Y a
  mass : s.Level M m
  test (k : ℕ) (u : ι → C(ℝ, ℝ)) :
    (∀ᶠ i in s.l, E i (u i ^ 2) ≤ 2) →
    ∃ ψ : ι → ℝ → ℂ,
      (∀ n : ℕ, ∃ C > (0:ℝ), ∀ᶠ i in s.l, Ready D.real n C (Y i) (ψ i)) ∧
      ∀ j : ℕ, s.Up (fun i =>
        abs (‖tilt D.c (s.X i) (ψ i) j‖ - Y i ^ j * M i * signal (E i) D.real k j (u i)))
        (leak + j * a)

variable {D : Data} {s : Scale ι} {E : ι → Expectation}
    {Y M : ι → ℝ} {a m leak : ℝ}

namespace Dual
variable (d : Dual D s E Y M a m leak)
include d

lemma loud {k : ℕ} {w b : ℝ} {δ : ι → ℝ} (hδ : s.Level δ b)
    (h : ∀ᶠ i in s.l, ∃ u, Law.Charges (E i) D.real k (δ i) u)
    (hgap : leak < m + b) (hw : D.α - 1/2 + a/2 + w < m + b) :
    Loud D s a k w := by
  let u i := epsilon (Law.Charges (E i) D.real k (δ i))
  have hu : ∀ᶠ i in s.l, Law.Charges (E i) D.real k (δ i) (u i) :=
    h.mono fun _ hi => epsilon_spec hi
  obtain ⟨ψ,hr,he⟩ := d.test k u (hu.mono fun _ hi => hi.norm)
  let power (j : ℕ) i := Y i ^ j * M i
  let val (j : ℕ) i := signal (E i) D.real k j (u i)
  have hpower j : s.Level (power j) (a*j + m) := (d.freq.pow j).mul d.mass
  refine ⟨⟨ψ,m+b,m+b-leak, sub_pos.mpr hgap, ?_, ?_, ?_, ?_⟩, hw⟩
  · intro n c hc
    obtain ⟨C,hC,hready⟩ := hr n
    refine ⟨C,hC, ?_⟩
    filter_upwards [hready, d.freq.down.nonneg, d.freq.up hc] with i hi hi' hi''
    exact hi.mono hC.le le_rfl hi' hi''
  · intro j
    have hv : s.Up (val j) b := by
      refine (hδ.up.const_mul (show 0 ≤ 2 * (4:ℝ)^j by positivity)).mono ?_
      filter_upwards [hu, hδ.down.nonneg] with i hi hp
      unfold val signal
      split
      · exact hi.upper _ ‹_›
      · positivity
    have up : s.Up (fun i => power j i * val j i) (m+b + j*a) :=
      ((hpower j).mul_up hv).weaken (by linarith)
    refine (up.add ((he j).weaken (by linarith))).mono ?_
    exact Eventually.of_forall fun _ => (sub_le_iff_le_add'.mp (le_abs_self _))
  · intro j hj
    rw [show m+b + j*a - (m+b-leak) = leak + j*a by ring]
    refine (he j).mono ?_
    filter_upwards [hu] with i hi
    have : signal (E i) D.real k j (u i) = 0 := by
      unfold signal
      split
      · rw [hi.below _ ‹_› hj, abs_zero]
      · rfl
    rw [this, mul_zero, sub_zero]
    exact le_abs_self _
  · have hv : s.Down (val k) b := by
      refine hδ.down.mono (hu.mono fun i hi => ?_)
      unfold val signal
      rw [_root_.ite_eq_left (fun _ => rfl)]
      exact hi.high.trans (le_abs_self _)
    have lo : s.Down (fun i => power k i * val k i) (m+b + k*a) :=
      ((hpower k).down.mul hv).weaken (by linarith)
    refine (lo.sub (he k) (by linarith)).mono ?_
    exact Eventually.of_forall fun i =>
      (show ∀ x y : ℝ, x - |y-x| ≤ y by intro x y; linarith [neg_le_abs (y-x)]) _ _

lemma first (hgap : leak < m)
    {w : ℝ} (hw : D.α - 1/2 + a/2 + w < m)
    {k : ℕ} (hk : k = 0 ∨ D.real ∧ k = 1) :
    Loud D s a k w := by
  exact d.loud (s.level_const zero_lt_one)
    (d.law.mono fun _ h => ⟨_,h.plain hk⟩)
    (by simpa) (by simpa using hw)

/-- Mass bound from one group. -/
theorem one_group (hgap : leak < m) :
    m ≤ D.α - 1/2 + a/2 + D.Z * a / 2 := by
  by_contra! hw
  have pos : 0 ≤ D.Z * a / 2 := by have := D.Z_nonneg; have := d.pos; positivity
  by_cases hr : D.real
  · refine obstruction D s d.pos d.small d.za (n := 2) (by decide)
      (fun _ => D.Z * a / 2) (fun _ => pos) ?_ ?_
    · rw [Fin.sum_univ_two, D.d_one hr]; ring
    · intro i; apply d.first hgap hw
      exact (show i.val = 0 ∨ i.val = 1 by omega).imp_right (And.intro hr)
  · refine obstruction D s d.pos d.small d.za (n := 1) (by decide)
      (fun _ => D.Z * a / 2) (fun _ => pos) ?_ ?_
    · rw [Fin.sum_univ_one, D.d_two hr]; ring
    · intro i; exact d.first hgap hw (.inl (by omega))

/-- Improved mass bound with a second group worth of responses, when δ
is sufficiently big. -/
theorem two_groups (δ : ι → ℝ)
    (hv : ∀ᶠ i in s.l, Law.var (E i) = δ i ^ 2)
    {ζ : ℝ} (hz : 0 ≤ ζ) (hz' : ζ ≤ D.Z * a / 2) (hδ : s.Level δ (-ζ))
    (hgap : leak < m + -ζ) :
    m ≤ D.α - 1/2 + a/2 + (D.Z * a / 4 + ζ/2) := by
  by_contra! hw
  let w := D.Z * a / 4 + ζ/2
  let t := D.Z * a / 4 - ζ/2
  have wpos : 0 ≤ w := by unfold w; linarith
  have tpos : 0 ≤ t := by unfold t; linarith
  have f {k} (hk : k = 0 ∨ D.real ∧ k = 1) : Loud D s a k w :=
    d.first (by linarith) hw hk
  have g {k} (hk : k = 1 ∨ D.real ∧ (k = 2 ∨ k = 3)) : Loud D s a k t := by
    refine d.loud hδ ?_ hgap (by unfold t; linarith)
    filter_upwards [d.law, hv, hδ.down.pos] with i hi vi pi
    exact hi.second pi vi hk
  by_cases hr : D.real
  · refine obstruction D s d.pos d.small d.za (n := 4) (by decide)
      (fun i => if i.val < 2 then w else t) ?_ ?_ ?_
    · intro i; split <;> assumption
    · rw [Fin.sum_univ_four, D.d_one hr]
      norm_num
      unfold w t
      ring
    · intro i; split
      · exact f ((show i.val = 0 ∨ i.val = 1 by omega).imp_right (And.intro hr))
      · exact g (.inr ⟨hr, by omega⟩)
  · refine obstruction D s d.pos d.small d.za (n := 2) (by decide)
      (fun i => if i.val = 0 then w else t) ?_ ?_ ?_
    · intro i; split <;> assumption
    · rw [Fin.sum_univ_two, D.d_two hr]
      norm_num
      unfold w t
      ring
    · intro i; split
      · exact f (.inl (by omega))
      · exact g (.inl (by omega))

/-- Taxed mass bound, up to a small error η. This form only needs
a bound on the leakage relative to taxed mass. -/
theorem taxed
    (δ T : ι → ℝ)
    (hv : ∀ᶠ i in s.l, Law.var (E i) = δ i ^ 2)
    (hT : ∀ᶠ i in s.l, T i ^ 2 = 1 + Y i ^ maxBeta D.Z * δ i)
    {c η : ℝ} (level : s.Level T c) (hc : c ≤ maxBeta D.Z * a / 2)
    (he : 0 < η) (he' : η < a/2) (hgap : leak ≤ m + c + η - a) :
    m + c ≤ D.α - 1/2 + a * B D.Z + η := by
  let β := maxBeta D.Z
  have ha : β * a ≤ a := mul_le_of_le_one_left d.pos.le (min_le_right ..)
  have hz : β * a ≤ D.Z * a / 2 := by
    have := mul_le_mul_of_nonneg_right (show β ≤ D.Z / 2 from min_le_left ..) d.pos.le
    linarith
  change c ≤ β * a / 2 at hc
  unfold B
  by_cases h : c ≤ η
  · linarith [d.one_group (by linarith)]
  -- Spread is in play: compute its exponent -ζ.
  have cp : 0 < c := by linarith
  let ζ := β * a - 2*c
  have lδ : s.Level δ (-ζ) := by
    have sq : s.Level (fun i => T i ^ 2) (2*c) := by
      rw [mul_comm]; simpa using level.pow 2
    have diff : s.Level (fun i => T i ^ 2 - 1) (2*c) :=
      ⟨sq.up.mono (Eventually.of_forall fun _ => sub_le_self _ zero_le_one),
       sq.down.sub (s.up_const 1) (by positivity)⟩
    rw [show -ζ = 2*c - a*β by unfold ζ; ring]
    refine (diff.div (d.freq.rpow β)).congr ?_
    filter_upwards [hT, d.freq.down.pos] with i hi hp
    rw [hi, add_sub_cancel_left]
    exact mul_div_cancel_left₀ _ (rpow_pos_of_pos hp β).ne'
  have := d.two_groups δ hv (by unfold ζ; linarith) (by unfold ζ; linarith)
    lδ (by unfold ζ; linarith)
  unfold ζ at this
  linarith

end Dual
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est

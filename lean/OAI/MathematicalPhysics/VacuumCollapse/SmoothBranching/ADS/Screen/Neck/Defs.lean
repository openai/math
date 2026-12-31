module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Laurent necks

Vocabulary for separation of scales in ADS. The scales are
`x` and `y = e/x` and we only ask for an expansion germ where **both**
have strictly positive valuation (not where one scale is comparable
to a unit). The expansion is exact in `K`. Its log coefficients are
allowed to be in the Tate algebra, i.e., uniform limits of polynomials
on the closed unit disk; this lets us take limits through iterations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

/-- Allowed neck parameter, including `e = 0` for an expansion at a single end. -/
def Gap (e : K) : Prop := 0 ≤ e ∧ High 0 e

theorem Gap.zero : Gap 0 := ⟨le_rfl, High.zero⟩

/-- Common end, on which we use both radii. -/
def belt (e : K) : Set K := {x | 0 < x ∧ High 0 x ∧ High 0 (e / x)}

theorem mem_belt {e x : K} :
    x ∈ belt e ↔ 0 < x ∧ High 0 x ∧ High 0 (e / x) := Iff.rfl

theorem mem_belt_zero {x : K} : x ∈ belt 0 ↔ 0 < x ∧ High 0 x := by
  rw [mem_belt, zero_div, and_iff_left High.zero]

theorem belt_subset_zero (e : K) : belt e ⊆ belt 0 :=
  fun _ hx => mem_belt_zero.mpr ⟨hx.1, hx.2.1⟩

/-- At negative orders use positive powers of the other radius. -/
def monom (e x : K) (j : ℤ) : K :=
  if 0 ≤ j then x ^ j.toNat else (e / x) ^ (-j).toNat

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A]

/-- Uniformly polynomial approximable on the closed unit disk.
Like the expansion class below, this only places a condition on the values
of the function on the indicated set. -/
def Tate (g : K → A) : Prop :=
  ∀ p : ℝ, ∃ (n : ℕ) (a : ℕ → A),
    ∀ z : K, Price 0 z → Price p (g z - ∑ k ∈ Finset.range n, z ^ k • a k)

theorem Tate.congr {f g : K → A} (h : Tate f)
    (he : ∀ z : K, Price 0 z → f z = g z) : Tate g :=
  fun p =>
    let ⟨n, a, hg⟩ := h p
    ⟨n, a, fun z hz => he z hz ▸ hg z hz⟩

/-- Coefficient table, not necessarily normalized. -/
structure Table (a : ℤ → K → A) : Prop where
  tate (j : ℤ) : Tate (a j)
  bound : ∃ p : ℝ, ∀ (j : ℤ) (z : K), Price 0 z → Price p (a j z)

/-- Laurent partial sum, orders strictly between `-n` and `n`. -/
def trunc (e : K) (a : ℤ → K → A) (n : ℕ) (x : K) : A :=
  ∑ j ∈ Finset.Ioo (-(n : ℤ)) n, monom e x j • a j (K.log x)

/-- Laurent series synthesis in the common end, given by
`∑ j, monom e x j • a j (K.log x)`. -/
@[no_expose] def synth (e : K) (a : ℤ → K → A) (x : K) : A :=
  Classical.epsilon (Convs (fun n => trunc e a n x))

theorem synth_spec {e x : K} {a : ℤ → K → A}
    (h : ∃ c, Convs (fun n => trunc e a n x) c) :
    Convs (fun n => trunc e a n x) (synth e a x) :=
  Classical.epsilon_spec h

/-- Has a bounded Laurent-log expansion on the common end (`belt e`).
Only poses a condition on values there. -/
structure Both (e : K) (f : K → A) : Prop where
  gap : Gap e
  expansion : ∃ a, Table a ∧ Set.EqOn (synth e a) f (belt e)

/-- Expansion at a single end. -/
abbrev End (f : K → A) := Both 0 f

theorem Both.congr {e : K} {f g : K → A} (h : Both e f)
    (he : Set.EqOn f g (belt e)) : Both e g :=
  let ⟨a, ht, hf⟩ := h.expansion
  ⟨h.gap, a, ht, hf.trans he⟩

theorem Table.both {e : K} {a : ℤ → K → A} (h : Table a) (he : Gap e) :
    Both e (synth e a) :=
  ⟨he, a, h, fun _ _ => rfl⟩

open Classical in
/-- Canonical log coefficient in order `j`.
Used when `Both e f`. We set this to zero for the missing negative orders
if `e` is zero, and outside the closed unit disk of log arguments `z`. -/
@[no_expose] def coeff (e : K) (f : K → A) (j : ℤ) (z : K) : A :=
  if Price 0 z ∧ (0 ≤ j ∨ e ≠ 0) then
    Classical.epsilon (fun a => Table a ∧ Set.EqOn (synth e a) f (belt e)) j z
  else 0

theorem coeff_spec {e : K} {f : K → A} (h : Both e f) :
    ∃ a, Table a ∧ Set.EqOn (synth e a) f (belt e) ∧
      ∀ (j : ℤ) (z : K), Price 0 z → (0 ≤ j ∨ e ≠ 0) → coeff e f j z = a j z :=
  let h' := Classical.epsilon_spec h.expansion
  ⟨_, h'.1, h'.2, fun _ _ hz hj => ite_eq_left ⟨hz, hj⟩⟩

theorem coeff_off {e : K} {f : K → A} {j : ℤ} {z : K} (hz : ¬ Price 0 z) :
    coeff e f j z = 0 :=
  ite_eq_right fun h => hz h.1

theorem coeff_neg_zero {f : K → A} {j : ℤ} (hj : j < 0) : coeff 0 f j = 0 :=
  funext fun _ => ite_eq_right fun h => h.2.elim (not_le.mpr hj) (· rfl)

/-- Negative tail of the expansion, converging whenever
`High 0 (e/x)`. -/
def innerTail (e : K) (f : K → A) : K → A :=
  synth e (fun j => if 0 ≤ j then 0 else coeff e f j)

open Classical in
/-- Outer profile, removing the negative tail. Defined by synthesis
on the full outer end (`belt 0`); where `x>0`, `High 0 (e/x)` this
agrees with subtracting the tail from the physical function. -/
def outer (e : K) (f : K → A) (x : K) : A :=
  if High 0 x then synth 0 (coeff e f) x else f x - innerTail e f x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck

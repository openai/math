module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Arithmetic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Nano

/-!
# Comparing scales on probe batches

Helpers for applying growth comparisons to sliced row inequalities.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

variable {I : ℕ → Type}

/-- Check a row condition along every choice. -/
lemma along_rows [∀ n, Nonempty (I n)] {p : ∀ n, I n → Prop}
    (h : ∀ i : ∀ n, I n, ∀ᶠ n in uf.f, p n (i n)) :
    ∀ᶠ n in uf.f, ∀ i, p n i := by
  classical
  have hx (n) : ∃ i, p n i → ∀ j, p n j := by
    by_cases hp : ∀ j, p n j
    · exact ⟨Classical.ofNonempty, fun _ => hp⟩
    · obtain ⟨i, hi⟩ := not_forall.mp hp
      exact ⟨i, fun h => (hi h).elim⟩
  choose i hi using hx
  exact (h i).mono hi

lemma along_pick (i : ∀ n, I n) {p : ∀ n, I n → Prop}
    (h : ∀ᶠ n in uf.f, ∀ j, p n j) : ∀ᶠ n in uf.f, p n (i n) :=
  h.mono fun _ hn => hn _

lemma pico_via_mul {x y : HB I} (h : ∀ n : ℕ, (n : HB I) * x ≤ y) : x ≪ₚ y :=
  ⟨fun n => by rw [nsmul_eq_mul]; exact h n⟩

lemma Nano.nat_bound {x y : HB I} (h : x ≪ₙ y) : ∃ n : ℕ, x ≤ (n : HB I) * y := by
  simpa only [nsmul_eq_mul] using h.bound

namespace RowGrowth

/-- Apply growth comparison after slicing. Goal and listed [facts] should ultra
to row propositions. Second [facts] optional external facts, e.g. bounds on
standard constants. Always includes `huge_N`. Needs all rows nonempty; use
`open scoped OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Slices` to enable row rules. -/
scoped syntax &"row_growth" " [" term,* "]" (" [" term,* "]")? : tactic

open Lean in
macro_rules | `(tactic| row_growth [$hs,*] $[[$ext,*]]?) => do
  let pick ← `(ident|choice)
  let mut facts := #[← `(term| Scale.huge_N)]
  let mut tac := #[← `(tactic| ultra), ← `(tactic| apply along_rows), ← `(tactic| intro $pick:ident)]
  for h in hs.getElems do
    let name ← withFreshMacroScope `(ident|witness)
    tac := tac.push (← `(tactic| have $name:ident := $h))
    tac := tac.push (← `(tactic| ultra at $name))
    facts := facts.push (← `(term| along_pick $pick $name))
  if let some e := ext then
    facts := facts ++ e.getElems
  tac := tac.push (← `(tactic| growth [$facts,*]))
  `(tactic| ($tac:tactic*))

end RowGrowth

namespace HB

lemma mono_const : Monotone (const I) := by
  intro x y h
  ultra with n i
  exact h

lemma nonneg_const {r : ℝ} (hr : 0 ≤ r) : 0 ≤ const I r :=
  (map_zero _).ge.trans (mono_const hr)

lemma nano_const {s : ℝ} (r : ℝ) (hs : 0 < s) : const I r ≪ₙ const I s :=
  (nano_arch r hs).map _ mono_const

lemma const_nano_one (r : ℝ) : const I r ≪ₙ 1 := by
  simpa only [map_one] using nano_const (I := I) r zero_lt_one

variable [∀ n, Nonempty (I n)]

open scoped Studio.RowGrowth

lemma one_pico_logScale : (1 : HB I) ≪ₚ logScale := by
  apply pico_via_mul
  intro n
  row_growth []

lemma logScale_pico_natScale : (logScale : HB I) ≪ₚ natScale := by
  apply pico_via_mul
  intro n
  row_growth []

lemma cubeFee_pico_invScale : (cubeFee : HB I) ≪ₚ invScale := by
  apply pico_via_mul
  intro n
  row_growth []

lemma invScale_pico_one : (invScale : HB I) ≪ₚ 1 := by
  apply pico_via_mul
  intro n
  row_growth []

example (x : HB I) (r : ℝ) (hr : 1 ≤ r) (hx : x ≪ₙ logScale)
    (hx' : 0 ≤ x) : x ^ 10 ≤ const I r * natScale := by
  obtain ⟨_, h⟩ := hx.nat_bound
  row_growth [hx', h] [hr]

lemma logScale_pow_pico_natScale (k : ℕ) : (logScale : HB I) ^ k ≪ₚ natScale := by
  apply pico_via_mul
  intro n
  row_growth []

lemma cubeFee_pico_invScale_pow (k : ℕ) : (cubeFee : HB I) ≪ₚ invScale ^ k := by
  apply pico_via_mul
  intro n
  row_growth []

lemma one_pico_natScale : (1 : HB I) ≪ₚ natScale :=
  one_pico_logScale.trans logScale_pico_natScale

lemma cubeFee_pico_one : (cubeFee : HB I) ≪ₚ 1 :=
  cubeFee_pico_invScale.trans invScale_pico_one

lemma pico_natScale_mul_cubeFee (k : ℕ) :
    natScale ^ k * (cubeFee : HB I) ≪ₚ 1 := by
  apply pico_via_mul
  intro n
  row_growth []

end HB

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

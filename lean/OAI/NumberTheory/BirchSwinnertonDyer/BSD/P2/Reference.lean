module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Arith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Factorial.Factorial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.HMon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Term


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count Filter
open scoped ENNReal

/-- Parameters of the literal section model. One canvas serves different
pencils/widths/poles; c is an optional normalization. -/
structure Canvas where
  u : Factorial
  F : Level
  c : ℝ
  c_pos : 0 < c

namespace Canvas

def scale (C : Canvas) (ι : Type) : Scale :=
  C.u.scale (Nat.card ι) (C.F.degree * C.c)

variable (C : Canvas) {ι : Type} (P : ι → Pencil) (a : ι → ℚ)

/-- (Product of) widths. -/
def volume (a : ι → ℚ) : ℝ := ∏ᶠ i, (a i : ℝ)

/-- Product monomial basis in multidegree d. -/
abbrev Frame (d : ι → ℕ) := ∀ i, (P i).HMon (d i)

def degrees (n : ℕ) (i : ι) : ℕ :=
  (P i).power (a i) n.factorial

abbrev Box (n : ℕ) := Frame P (degrees P a n)

open Classical in
/-- Vanishing of the first r Taylor coefficients in the i-th factor. -/
def Vanish (d : ι → ℕ) (i : ι) (x : (P i).Point) (r : ℕ)
    (z : Frame P d → Qbar) : Prop :=
  ∀ m : Frame P d, ((P i).taylor x (d i) r).mulVec (fun b => z (Function.update m i b)) = 0

def rows (t : ℝ) (n : ℕ) : ℕ :=
  ⌊(n.factorial : ℝ) * t⌋₊

variable (p : Pole) (I : Index)

open Classical in
def leaf : Marker P → ℝ → Lists I (Box P a) → Prop
  | .pin d, t, x =>
    if d.IsPin ∧ 0 < d then
      ∃ y, cost (C.scale ι) (x-y) = 0 ∧ BB (C.scale ι) C.F (p - t⁺ • d) y
    else t ≤ 0 ∨ cost (C.scale ι) x = 0
  | .jet i b, t, x =>
    ∃ y, cost (C.scale ι) (x-y) = 0 ∧ BB (C.scale ι) C.F p y ∧
      ∀ᶠ n in C.u.f, ∀ j, Vanish P (degrees P a n) i b (rows t n) (y n j)

/-- Weak level test. Apply only to lists bounded at p. -/
def level : Term (Marker P) → ℝ → Lists I (Box P a) → Prop
  | .atom m, t, x => C.leaf P a p I m t x
  | .const c, t, x => t ≤ c ∨ cost (C.scale ι) x = 0
  | .shift e c, t, x => level e (t-c) x
  | .scale e c, t, x =>
    if 0 < c then level e (t/c) x else t ≤ 0 ∨ cost (C.scale ι) x = 0
  | .inf e f, t, x => level e t x ∧ level f t x
  | .add e f, t, x =>
    ∀ r s : ℝ, r+s < t →
      ∃ y z, cost (C.scale ι) (y+z-x) = 0 ∧
        BB (C.scale ι) C.F p y ∧ BB (C.scale ι) C.F p z ∧
        level e r y ∧ level f s z

def levelLength (e : Term (Marker P)) (t : ℝ) : ℝ :=
  (⨆ (I : Index) (x : Lists I (Box P a))
    (_ : BB (C.scale ι) C.F p x) (_ : C.level P a p I e t x), cost (C.scale ι) x).toReal

end Canvas

def reference {ι : Type} (u : Factorial) (P : ι → Pencil) (a : ι → ℚ)
    (w : ℝ) (e : Term (Marker P)) (t : ℝ) : ℝ :=
  (limUnder atTop fun F : Level =>
    (⟨u,F,1,zero_lt_one⟩ : Canvas).levelLength P a (w • Pole.H) e t) / Canvas.volume a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Canon
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tower

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open OAI.NumberTheory.HeckeWeil.AR Sheet

variable {C : Sheet}

/-- Stack of identical copies. -/
abbrev row (A : C.Ob) (D : ℕ) := stack (fun _ : Fin D => A)

/-- Repeated row. -/
abbrev rows (A : C.Ob) (k D : ℕ) := row (row A D).total k

/-- Repetition of a cut in direct sum (D columns, k rows). -/
abbrev rowRepeat (A : C.Ob) (k D : ℕ) (U : C.Cut) : C.Cut :=
  (rows A k D).box (fun _ => U)

/-- Mixer arrow on the repeated row. -/
def rowMix (A : C.Ob) {k D : ℕ} (g : Mixer k D) : C.Arr :=
  (rows A k D).mat (rows A k D) fun i j =>
    (row A D).mat (row A D) fun a b =>
      A.id.qsmul (g (Pi.single (j, b) 1) (i, a))

/-- Squared distance for two flags on a uniform grid with mesh δ,
expressed using the levels at all but the bottom grid point. -/
def distSq {L : Type*} [ValLat L] {n : ℕ} (δ : ℝ) (x y : Fin n → L) : ℝ :=
  δ ^ 2 * ∑ i, ∑ j, (len (x i ⊓ x j) + len (y i ⊓ y j) -
    len (x i ⊓ y j) - len (y i ⊓ x j))

-- Keep the potentially large natural out of definitional-equality checking.
def steps (p : ℕ) := (show ∃ n : ℕ, n = 40000 * (p + 1) from ⟨_, rfl⟩).choose

lemma steps_eq (p : ℕ) : steps p = 40000 * (p + 1) :=
  (show ∃ n : ℕ, n = 40000 * (p + 1) from ⟨_, rfl⟩).choose_spec

def mesh (p : ℕ) : ℝ := eps p / 1000

abbrev Request.ix (r : Request) := Fin (steps r.p)

section

variable [C.Length]

/-- Normalized displacement of the repeated flag (base length one). -/
def catDispl (r : Request) (A : C.Ob) (x : r.ix → C.Cut)
    (k : ℕ) (g : Mixer k r.D) : ℝ :=
  let u := fun i => rowRepeat A k r.D (x i)
  √(distSq (mesh r.p) u (fun i => (rowMix A g).map (u i)) / (k * r.D))

structure CatMeets (r : Request) (A : C.Ob) (x : r.ix → C.Cut) : Prop where
  one : len A.full = 1
  onRow (i) : x i ≤ (row A r.D).total.full
  anti : Antitone x
  upper (i) : catDispl r A x (r.tests i).k (r.tests i).g ≤
      2 * eps r.p + fee r.D (r.tests i).k
  lower : 0.01 ≤ catDispl r A x r.D (transpose r.D)

end

/-- Separating flags (#2.16) in a (rational-linear) Sheet. -/
def CatSep (D₀ : ℕ → ℕ) (C : Sheet) [C.Length] : Prop :=
  ∀ r : Request, D₀ r.p ≤ r.D →
    ∃ (A : C.Ob) (x : r.ix → C.Cut), CatMeets r A x

end OAI.NumberTheory.BSD.RADCOM.Sep

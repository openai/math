module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Ring.Periodic

/-!
# Table format and path calculation
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Table

/-- Properties of the cusp integral needed here. -/
structure Symbols (M : ℚ → ℂ) : Prop where
  odd (x) : M (-x) = - M x
  periodic : Function.Periodic M 1
  hecke (x : ℚ) : M (2*x) + M (x/2) + M ((x+1)/2) = -2 * M x
  edge (a b c d t : ℤ) (ht : t ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (he : a*d-b*c = 1) (h : c ≡ t*d [ZMOD 389]) :
      M (a/c) - M (b/d) = M (1/t)

def weight : ℕ → ℤ
  | 0 => 2
  | 1 => -1
  | 2 => 0
  | 3 => 1
  | _ => -2

abbrev Slot := Fin 194

section
variable {A : Type*} [Zero A] [Neg A] (w : Slot → A)

/-- Odd extension mod 389; slot i stores the symbol at 1/(i+1). -/
def token (r : ℕ) : A :=
  let t := r%389
  if t == 0 then 0 else
  if t.ble 194 then w (Fin.ofNat 194 (t-1)) else -(w (Fin.ofNat 194 (388-t)))

def link (c d : ℕ) : A := token w (c * (d%389)^387)

noncomputable def run [Add A] (fuel c d : ℕ) : A :=
  Nat.rec (motive := fun _ => ℕ → ℕ → A)
    (fun _ _ => 0)
    (fun _ rec c d => if d == 0 then 0 else link w c d + -(rec d (c % d)))
    fuel c d
end

/-- Read in hexadecimal from right to left; subtract eight from each digit. -/
def table (i : Slot) : ℤ :=
  let w := 0x8a887867766768656878776a797889999786988a98aa89ca9a8a8899baa9ba9aaaa9a98a9a797a989b99aa9887889889a88a9bcab9aaa9a8a9888868677676669888a9aa7797789797995677778899988775677987798787797896788797888a88
  (((w >>> (4*i.val)) % 16 : ℕ) : ℤ) - 8

/-- To evaluate at a/c with a*d≡1 mod c. -/
noncomputable def path (c d : ℕ) : ℤ := run table c c d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Table

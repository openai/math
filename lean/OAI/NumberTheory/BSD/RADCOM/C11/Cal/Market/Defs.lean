module

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL
open Filter

abbrev Axis := Fin 2 → ℝ
abbrev Dir := Fin 3

def test : Dir → Axis :=
  Fin.cases (Pi.single 0 1) (Fin.cases (Pi.single 1 1) (fun _ => 1))

/-- Coordinate functions for a binary quadratic form,
in the basis x², y², (x+y)². -/
def coord (f : Axis → ℝ) : Dir → ℝ :=
  let u := f (test 0)
  let v := f (test 1)
  let z := (f (test 2) - u - v) / 2
  Fin.cases (u-z) (Fin.cases (v-z) (fun _ => z))

abbrev Mode := Option Dir
abbrev Spot := Mode × Bool
abbrev Time := Spot → ℝ

def Live (s : Spot) : Prop := s.2 = true ∨ s.1 = none

/-- Exposure aggregation. -/
def bill (t : Time) (f : Spot → ℝ) : ℝ := ∑ s, t s * f s

structure Lot where
  ι : Type
  [finite : Fintype ι]
  w : ι → ℝ
  g : Bool → Axis → ι → ℝ

attribute [instance] Lot.finite

abbrev Menu := Spot → Lot

namespace Lot

variable (l : Lot)

def avg (f : l.ι → ℝ) : ℝ := ∑ a, l.w a * f a

def gram (i j) (x y) := l.avg (fun a => l.g i x a * l.g j y a)

def fourth (x) := l.avg (fun a => l.g false x a ^ 4)

def c (r : Dir) (a : l.ι) : ℝ := coord (fun x => l.g true x a) r

structure Valid : Prop where
  nonneg (a) : 0 ≤ l.w a
  sum : ∑ a, l.w a = 1
  mean (i x) : l.avg (l.g i x) = 0

/-- Exposures after taking one step. -/
def pay (t : Time) (b : l.ι → Spot) (q : ℝ) : Time :=
  fun s => t s + q^4 * l.avg (fun a => if b a = s then 1 else 0)

def Adds (m : Menu) (b : l.ι → Spot) (q : ℝ) (l' : Lot) : Prop :=
  ∃ e : (Σ a, (m (b a)).ι) ≃ l'.ι,
    (∀ a h, l'.w (e ⟨a,h⟩) = l.w a * (m (b a)).w h) ∧
    (∀ i x a h, l'.g i x (e ⟨a,h⟩) = l.g i x a + q^2 * (m (b a)).g i x h)

end Lot

namespace Menu

variable (m : Menu)

structure Valid : Prop where
  lot (s) : (m s).Valid
  safe (p x a) : (m (p,false)).g true x a = 0
  quiet (r b x a) : (m (some r,b)).g false x a = 0
  dir (r r' a) : r ≠ r' → (m (some r,true)).c r' a = 0

structure Bounds (C δ : ℝ) : Prop where
  upper (b i k) : (m (none,b)).gram i i (test k) (test k) ≤ C
  lower (r) : δ ≤ (m (some r,true)).gram true true (test 2) (test 2)

structure Open (P : Lot → Time → Prop) : Prop where
  start : ∃ l, P l 0 ∧ l.Valid ∧ ∀ i x a, l.g i x a = 0
  append {l t} : P l t →
    ∀ (p) (b : l.ι → Bool) (q : ℚ), 0 < q →
    ∃ l', P l' (l.pay t (fun a => (p,b a)) q) ∧ l.Adds m (fun a => (p,b a)) q l'

end Menu

namespace Market
open scoped Topology

structure Input (f : Filter ℕ) (m : ℕ → Menu) : Prop where
  valid (n) : (m n).Valid
  bounds : ∃ C, ∃ δ > 0, ∀ᶠ n in f, (m n).Bounds C δ

structure Sale (f : Filter ℕ) (m : ℕ → Menu) (a : ℝ) (K : ℕ) (l : ℕ → Lot)
    (t : ℕ → Time) : Prop where
  valid (n) : (l n).Valid
  gram (n i j x y) : (l n).gram i j x y = bill (t n) (fun s => (m n s).gram i j x y)
  nonneg (n s) : 0 ≤ t n s
  time : Tendsto (fun n => t n (none,true)) f (𝓝 a)
  bounded (s) : Live s → ∃ C, ∀ᶠ n in f, t n s ≤ C
  fourth (r) : ∃ C, ∀ᶠ n in f, (l n).fourth (test r) ≤ C
  cube (n r i) : |(l n).c r i| ≤ K
  corners (r) : Tendsto (fun n => (l n).avg fun i => (K - |(l n).c r i|)^2) f (𝓝 0)

class Closing : Prop where
  sell {f : Filter ℕ} {m : ℕ → Menu} {P : ℕ → Lot → Time → Prop} {a : ℝ} :
    f ≤ atTop → Input f m → (∀ n, (m n).Open (P n)) → 0 < a →
    ∃ K l t, (∀ n, P n (l n) (t n)) ∧ Sale f m a K l t

end Market
end OAI.NumberTheory.BSD.RADCOM.C11.CAL

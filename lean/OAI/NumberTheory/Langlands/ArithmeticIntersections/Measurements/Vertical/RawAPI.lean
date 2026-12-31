module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.RawModel

/-!
# Assembling raw laws

Stage-wise laws for the proof of Assembly.Law.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

/-- Additional reading laws: addition and sufficiency for copying bits. -/
class PlusLaw (D : Stage p N κ) : Prop where
  read_add {w : World D} {x z y b} : w.Compact x → w.Compact z →
    w.Read y x b → w.Read y z b → w.Read y (x+z) b
  conditional {w : World D} {y e} (he : w.Holds y e) {x z : Raw p Ls}
    (hx : ∃ r s, w.Compact r ∧ w.Compact s ∧ x = r + s * Raw.bit κ e)
    (hz : ∃ r s, w.Compact r ∧ w.Compact s ∧ z = r + s * Raw.bit κ e)
    {b} (hr : w.Read y x b) (hs : w.Read y z b) :
    w.Read y (x+z) b
  copy {w : World D} {t e} (he : w.Holds (0,t) e) (y : Book N)
    (h : ∀ b : ℝ, 0 < b → ∀ r : ℝ, 0 < r →
      ∃ v, w.Cost v r ∧ v.Live t (Raw.bit κ e) ∧ ∃ x : Raw p Ls,
        v.Compact x ∧ v.Val t (x - Raw.bit κ e) b ∧ v.Read y x 0) :
    w.Holds y e

/-- Apartment split. -/
class SplitLaw (D : Stage p N κ) : Prop where
  split {w : World D} {x} (hx : w.Compact x) (a) {h : Assembly.Price}
    (hd : h.1 ≠ 0) (hb : 0 < h.2) :
    ∃ v, w.Cost v 0 ∧ ∃ y, v.Compact y ∧ v.Ray a y h ∧ v.Ray a (x - y) (-h)

/-- Raw law in all stages. -/
class RawLaw : Prop where
  law {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
      [Nontrivial N] [Finite L] [∀ n, Finite (Ls n)] (D : Stage p N κ) :
    Assembly.Law D.rawData

attribute [instance] RawLaw.law

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

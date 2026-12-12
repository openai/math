module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Rounding
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Region

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard

abbrev Band [M : World] := ★ Region

namespace Band

section
variable [M : World]

@[implicit_reducible] def lo (J : Band) : ★ ℤ := ☆(J.lo)
@[implicit_reducible] def hi (J : Band) : ★ ℤ := ☆(J.hi)
@[implicit_reducible] def len (J : Band) : ★ ℕ := ☆(J.len)
@[implicit_reducible] def low (J : Band) (c : ★ ℤ) : Band := ☆(J.low c)
@[implicit_reducible] def high (J : Band) (c : ★ ℤ) : Band := ☆(J.high c)
@[implicit_reducible] def shift (J : Band) (c : ★ ℤ) : Band := ☆(J.shift c)

/-- Cut J into K,L. -/
@[implicit_reducible] def Split (J K L : Band) : Prop :=
  J.lo = K.lo ∧ K.hi = L.lo ∧ L.hi = J.hi

end

class BaseKit (M : World) : Prop extends HasPartialOrder M Region where
  le (J : Band) : J.lo ≤ J.hi
  le_iff {J K : Band} : J ≤ K ↔ K.lo ≤ J.lo ∧ J.hi ≤ K.hi
  ext {J K : Band} : J.lo = K.lo → J.hi = K.hi → J = K
  exists_mk {a b : ★ ℤ} : a ≤ b → ∃ J : Band, J.lo = a ∧ J.hi = b
  len_int (J : Band) : (J.len : ★ ℤ) = J.hi - J.lo
  len_mono {J K : Band} : J ≤ K → J.len ≤ K.len
  cut (J : Band) (c : ★ ℤ) : J.Split (J.low c) (J.high c)
  lo_low (J : Band) (c : ★ ℤ) : (J.low c).lo = J.lo
  hi_low (J : Band) (c : ★ ℤ) : (J.low c).hi = max J.lo (min J.hi c)
  lo_high (J : Band) (c : ★ ℤ) : (J.high c).lo = max J.lo (min J.hi c)
  hi_high (J : Band) (c : ★ ℤ) : (J.high c).hi = J.hi
  lo_shift (J : Band) (c : ★ ℤ) : (J.shift c).lo = J.lo + c
  hi_shift (J : Band) (c : ★ ℤ) : (J.shift c).hi = J.hi + c
  len_shift (J : Band) (c : ★ ℤ) : (J.shift c).len = J.len
  split_len {J K L : Band} : J.Split K L → J.len = K.len + L.len
  lo_sup (J K : Band) : (J ⊔ K).lo = min J.lo K.lo
  hi_sup (J K : Band) : (J ⊔ K).hi = max J.hi K.hi

theorem BaseKit.event : ∀ᵂ M, BaseKit M := by
  eventually M =>
  refine' { toHasPartialOrder := ‡(HasPartialOrder.event Region), .. }
  all_goals transfer
  · exact Region.le
  · exact fun {_ _} => Region.le_iff ..
  · exact Region.ext
  · exact fun {a b} h => ⟨⟨a,b,h⟩,rfl,rfl⟩
  · exact Region.len_int
  · exact fun {_ _} h => Region.len_mono h
  · exact fun _ _ => ⟨rfl,rfl,rfl⟩
  all_goals try (intros; rfl)
  · exact Region.len_shift
  · rintro J K L ⟨a,b,c⟩
    exact (J.parts K L a b c).1

export BaseKit (
  le le_iff ext exists_mk len_int len_mono cut lo_low hi_low lo_high hi_high lo_shift
  hi_shift len_shift split_len lo_sup hi_sup)

attribute [simp] lo_low lo_high hi_low hi_high lo_shift hi_shift len_shift lo_sup hi_sup
attribute [ext] ext

variable [M : World] [Arith M] [BaseKit M] {J K L : Band}

instance : SemilatticeSup Band where
  sup := (· ⊔ ·)
  le_sup_left J K := le_iff.mpr (by simp)
  le_sup_right J K := le_iff.mpr (by simp)
  sup_le J K L := by simp only [le_iff,lo_sup,hi_sup,le_min_iff,max_le_iff]; tauto

omit [Arith M] in
theorem lo_anti (h : J ≤ K) : K.lo ≤ J.lo := (le_iff.mp h).1
omit [Arith M] in
theorem hi_mono (h : J ≤ K) : J.hi ≤ K.hi := (le_iff.mp h).2

theorem Split.left (h : J.Split K L) : K ≤ J :=
  le_iff.mpr ⟨h.1.le,by rw [h.2.1,← h.2.2]; exact L.le⟩

theorem Split.right (h : J.Split K L) : L ≤ J :=
  le_iff.mpr ⟨by rw [h.1,← h.2.1]; exact K.le,h.2.2.le⟩

omit [Arith M] in
theorem Split.len (h : J.Split K L) : J.len = K.len + L.len := split_len h

theorem low_le (J : Band) (c : ★ ℤ) : J.low c ≤ J := (J.cut c).left
theorem high_le (J : Band) (c : ★ ℤ) : J.high c ≤ J := (J.cut c).right

theorem finish (h : K ≤ J) : (J.high K.lo).Split K (J.high K.hi) := by
  have a := lo_anti h; have b := K.le; have c := hi_mono h
  simp [Split,min_eq_right (b.trans c),min_eq_right c,max_eq_right a,max_eq_right (a.trans b)]

end Band

end OAI.AlgebraicGeometry.ZilberPink.Grid

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Program
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Printed
import OAI.NumberTheory.Langlands.Union

/-! Stamp splitting. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Shutter

variable {B : Base} [Venue B] {A : B.R.Bundle}

namespace Rosette
variable {p : Nat.Primes} {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → A.Cut}
    (h : Rosette (B.prime p) A x)
include h

lemma indep : iSupIndep x := by
  apply iSupIndep_of_sum_le
  rw [top_unique (h.covers _ (le_iSup x)),Sb.rk_top]
  change _ ≤ A.rank
  simp [h.rank,Nat.card_eq_fintype_card]
  field_simp
  exact le_rfl

def faces : Facets A.gen ι where
  tab i := {
    lit := x i
    dim := ⨆ j, ⨆ (_ : j ≠ i), x j
    split := ⟨h.indep i,codisjoint_iff_le_sup.mpr <| h.covers _ fun j => by
      by_cases e : j = i
      · subst j; exact le_sup_left
      exact le_trans (le_iSup₂_of_le j e le_rfl) le_sup_right⟩
  }
  apart i _ e := le_iSup₂_of_le i e le_rfl
  full := top_unique (h.covers _ (le_iSup x))

lemma painted : Painted h.faces p := by
  rintro ⟨_,a,b⟩ rfl i
  apply persists_of_sup
  refine top_unique (h.window a b _ (fun j => ?_))
  by_cases e : j = i
  · subst j; exact le_sup_left
  exact le_trans ((B.prime _).canSpec.sp_mono _ _ _ (h.faces.apart e)) le_sup_right

end Rosette
end OAI.NumberTheory.Langlands.FundamentalCurve.Comp

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Program
open ArithmeticIntersections Arith FundamentalCurve.Toric

variable {B : Base} [Venue B] {G : Type} [Fintype G] {s : Spin}

structure Proper (P : Program s B G) (p : Nat.Primes) : Prop where
  law : P.H.Law
  at_places : HB.Local B P.H
  twist : ∀ c, P.H.Translation P.S c
  odd : p.val ≠ 2
  away : p ≠ P.S.r

variable {P : Program s B G} {p : Nat.Primes}

lemma apos (P : Program s B G) : 0 < (s.A : ℝ) := zero_lt_two.trans_le P.ok.A

variable [B.Regular] [GroupingKit B.R]

lemma Proper.splits (h : P.Proper p) : Rosette (B.prime p) P.Z (s.stamp P.H) :=
  shelf_stamp P.apos h.law h.at_places h.twist h.odd h.away _

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Program

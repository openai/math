module

public import OAI.NumberTheory.Langlands.AF.AFAdd

/-! # Transmitting mixed relations between different ways to view the circuit -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open scoped Ac
open RelA

variable {C D : Ac} [Abel C] [Abel D]
variable {X Y Z : C} {X' Y' Z' : D}

/-- Compatibility of a relation with a second one after passing through F. -/
def Sends (F : AF C D) (x : IsoA (F X) X') (y : IsoA (F Y) Y')
    (r : RelA X Y) (s : RelA X' Y') : Prop :=
  F.relMap r ≫ᵣ y.hom.asRel = x.hom.asRel ≫ᵣ s

def sendsCut (F : AF C D) (x : IsoA (F X) X') (p : Sb X) : Sb X' :=
  x.hom.push (F.sub p)

namespace Sends

variable {F : AF C D} {x : IsoA (F X) X'} {y : IsoA (F Y) Y'} {z : IsoA (F Z) Z'}
variable {r : RelA X Y} {s : RelA X' Y'}

theorem eq (h : Sends F x y r s) :
    F.relMap r ≫ᵣ y.hom.asRel = x.hom.asRel ≫ᵣ s := h

theorem graph {a : Mor X Y} {b : Mor X' Y'}
    (h : F.map a ≫ₐ y.hom = x.hom ≫ₐ b) : Sends F x y a.asRel b.asRel := by
  rw [Sends, AF.relMap_asRel, ← seq_asRel, ← seq_asRel, h]

variable (hf : F.Exact)
include hf

theorem seq (h : Sends F x y r s) {t : RelA Y Z} {u : RelA Y' Z'} (k : Sends F y z t u) :
    Sends F x z (r ≫ᵣ t) (s ≫ᵣ u) := by
  rw [Sends, hf.relMap_seq, RelA.seq_assoc, k.eq, ← RelA.seq_assoc, h.eq, RelA.seq_assoc]

theorem sum {ι : Type} [Fintype ι] {a : ι → RelA X Y} {b : ι → RelA X' Y'}
    (h : ∀ i, Sends F x y (a i) (b i)) : Sends F x y (∑ i, a i) (∑ i, b i) := by
  rw [Sends, hf.relMap_sum, sum_seq_asRel, asRel_seq_sum]
  exact Finset.sum_congr rfl fun i _ => h i

theorem range (h : Sends F x y r s) : sendsCut F y r.range = s.range := by
  rw [sendsCut, hf.sub_rel_range, ← asRel_push, ← range_seq, h.eq, range_seq, range_asRel,
    x.hom_epic.range, push_top]

theorem ker (h : Sends F x y r s) : sendsCut F x r.ker = s.ker := by
  rw [sendsCut, hf.sub_rel_ker]
  have k := congrArg RelA.ker h.eq
  rw [ker_seq, ker_asRel, y.hom_monic.ker, pull_bot, ker_seq, asRel_pull] at k
  rw [k, x.hom_epic.push_pull]

theorem inf (p q : Sb X) : sendsCut F x (p ⊓ q) = sendsCut F x p ⊓ sendsCut F x q := by
  rw [sendsCut, hf.sub_inf, x.hom_monic.push_inf]
  rfl

end Sends
end OAI.NumberTheory.Langlands.ED.Mix

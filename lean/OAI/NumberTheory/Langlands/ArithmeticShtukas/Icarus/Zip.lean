module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Porch.Voucher

/-!
# Zipping rims

In the Era AA′ price argument, two rims q (assembly receipt) and
p (base of Voucher) identify the *same subquotient*.
For D, we want an actual commuting square across their identification.
In the EP concordance argument, only a weaker compatibility of ratios
is needed, now after posting p along an AF.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Porch
open scoped Ac

variable {C D : Ac} [Abel C] [Abel D]
variable {X X' Y Y' Z Z' : C}

def Zip (q : Sq X Y) (p : Sq X Z) : Prop := ∀ b, q.rim b = p.rim b

namespace Zip

variable {q : Sq X Y} {p : Sq X Z}
variable {q' : Sq X' Y'} {p' : Sq X' Z'}

variable (z : Zip q p) (z' : Zip q' p')
variable {f : Mor X X'} {o : Mor Y Y'} {g : Mor Z Z'} {i : Mor X X} {l : Mor Z Z}
include z

lemma matchesOver : q.MatchesOver p (.refl _) := by
  intro b
  change (aid _).push _ = _
  rw [z b]
  simp

abbrev iso := z.matchesOver.iso

lemma hom : q.Square p (aid _) z.iso.hom :=
  z.matchesOver.square

lemma inv : p.Square q (aid _) z.iso.inv :=
  z.matchesOver.square_inv

include z'

lemma nat (h : q.Square q' f o) (k : p.Square p' f g) :
    o ≫ₐ z'.iso.hom = z.iso.hom ≫ₐ g :=
  (h.seq z'.hom).unique (by simpa using z.hom.seq k)

lemma across (h : q.Square q' f o) :
    p.Square p' f (z.iso.inv ≫ₐ o ≫ₐ z'.iso.hom) := by
  simpa using z.inv.seq (h.seq z'.hom)

lemma frac (h : q.Square q' f o) (k : p.Square p i l)
    (m : p.Square p' (i ≫ₐ f) g) :
    l ≫ₐ z.iso.inv ≫ₐ o ≫ₐ z'.iso.hom = g :=
  (k.seq (z.across z' h)).unique m

end Zip

variable {q : Sq X Y} {p : Sq X Z}
variable {q' : Sq X' Y'} {p' : Sq X' Z'}
variable {F : AF C D} {U U' V V' : D}

def Bit (q : Sq X Y) (q' : Sq X' Y')
    (u : Voucher F p U) (u' : Voucher F p' U')
    (o : Mor Y Y') (l : Mor U U) (g : Mor U U') :=
  ∃ i f, u.Shows u i l ∧ u.Shows u' (i ≫ₐ f) g ∧ q.Square q' f o

variable (z : Zip q p) (z' : Zip q' p')
include z z'
variable {u : Voucher F p U} {u' : Voucher F p' U'}
variable {o : Mor Y Y'} {l : Mor U U} {g : Mor U U'}

lemma Bit.ratio (h : Bit q q' u u' o l g) :
    ∃ d f, l ≫ₐ d = g ∧ u.Shows u' f d ∧
      p.Square p' f (z.iso.inv ≫ₐ o ≫ₐ z'.iso.hom) := by
  obtain ⟨_,_,h,k,r⟩ := h
  have a := z.across z' r
  obtain ⟨d,b⟩ := u.exists_show u' a.carries
  exact ⟨_,_,(h.seq b).unique k,b,a⟩

variable {v : Voucher F p V} {v' : Voucher F p' V'}
variable {l' : Mor V V} {g' : Mor V V'}

lemma Zip.concord (h : Bit q q' u u' o l g) (k : Bit q q' v v' o l' g') :
    ∃ d a, l ≫ₐ d = g ∧ l' ≫ₐ a = g' ∧
      d ≫ₐ (u'.iso v').hom = (u.iso v).hom ≫ₐ a := by
  obtain ⟨_,_,e,b,c⟩ := h.ratio z z'
  obtain ⟨_,_,e',b',c'⟩ := k.ratio z z'
  exact ⟨_,_,e,e',b.natural b' ((c.diff_clear_low c').mp rfl)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

module

import OAI.NumberTheory.Langlands.AcProjectors

public import OAI.NumberTheory.Langlands.AR.Register
public import OAI.NumberTheory.Langlands.AR.Basic
public import OAI.NumberTheory.Langlands.Panel.Law.CanonicalLaw
import OAI.NumberTheory.Langlands.Book.BookPairs
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Opposite cuts in a flat register and their prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Register

open Filter Topology

variable {I Ω : Type} {n : I → ℝ} {T : AR n} {P : T.C} (r : Register Ω P)
variable {ι : Type} [Fintype ι] (p : Page Ω ι)

def plus (x : ι → ℝ) (s : ℝ) : Sb (T.gen P) :=
  (r.book (p.point x)).ge s

def minus (x : ι → ℝ) (s : ℝ) : Sb (T.gen P) :=
  (r.book (p.point (-x))).gt (-s)

theorem plus_lower {κ : Type} [Fintype κ] (q : Page Ω κ) {x y} (h : p.point x = q.point y)
    {s t} (hst : s ≤ t) : r.plus p x t ≤ r.plus q y s := by
  rw [plus, plus, h]
  exact Score.ge_antitone _ hst

theorem isCompl (x s) : IsCompl (r.plus p x s) (r.minus p x s) :=
  r.book.isCompl p x s

theorem split_plus (x y s t) :
    (r.plus p y t ⊓ r.plus p x s) ⊔ (r.plus p y t ⊓ r.minus p x s) = r.plus p y t :=
  r.book.split_ge p x y s t

theorem split_minus (x y s t) :
    (r.minus p y t ⊓ r.plus p x s) ⊔ (r.minus p y t ⊓ r.minus p x s) = r.minus p y t :=
  r.book.split_gt p x (-y) s (-t)

theorem gate_plus (e x s) :
    (T.gen.map (r.gate e).hom).push (r.plus p x s) = r.plus (p.comap e) x s := by
  rw [plus, r.gate_book, plus, Page.point_comap]

theorem gate_minus (e x s) :
    (T.gen.map (r.gate e).hom).push (r.minus p x s) = r.minus (p.comap e) x s := by
  rw [minus, minus, Page.point_comap]
  simp_rw [Score.gt, (T.gen.map (r.gate e).hom).gc.l_iSup, r.gate_book]

theorem d_plus (x s) : T.d P (r.plus p x s) = 0 := r.d_zero ..

theorem d_minus (h : T.Flat) (x s) : T.d P (r.minus p x s) = 0 := by
  refine le_antisymm (h.d_nonpos ..) ?_
  change 0 ≤ T.degree P _
  exact ((T.degree P).usc.isClosed_preimage 0).mem_of_tendsto
    (Score.tendsto_ge_right _ _) (.of_forall fun _ => (r.d_zero _ _).ge)

abbrev canonical : Panel.Law Ω := .canonical Ω r.book.rate

theorem price (x s) :
    rk (r.plus p x s) = (p.gauss r.canonical.rate x).real (Set.Ici s) := by
  rw [canonical, Panel.Law.canonical_rate r.book.rate_nonneg, ← r.law, Score.law_real_Ici]
  rfl

theorem price_pair (x y s t) :
    rk (r.plus p x s ⊓ r.plus p y t) =
      (r.canonical.pair p x y).real (Set.Ici s ×ˢ Set.Ici t) := by
  rw [canonical, r.book.canonical_pair p (by rw [Sb.rk_top, r.unit]) (r.law p),
      Score.pairLaw_real_Ici_prod_Ici]
  rfl

open scoped Ac in
theorem isCompl_pair (x y s t) :
    IsCompl (r.plus p x s ⊓ r.plus p y t) (r.minus p x s ⊔ r.minus p y t) := by
  obtain ⟨e, he, er, ek⟩ := Sb.exists_projector (r.isCompl p x s)
  obtain ⟨f, hf, fr, fk⟩ := Sb.exists_projector (r.isCompl p y t)
  have hc : e ≫ₐ f = f ≫ₐ e := by
    rw [he.intertwiners he, hf.invariant, hf.invariant, er, ek, fr, fk]
    exact ⟨r.split_plus .., r.split_minus ..⟩
  rw [← er, ← fr, ← ek, ← fk, ← he.range_seq hf hc, ← he.ker_seq hf hc]
  exact (he.seq hf hc).isCompl

end OAI.NumberTheory.Langlands.AR.Register

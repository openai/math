module

public import OAI.NumberTheory.Langlands.Probe.CurryAPI
public import OAI.NumberTheory.Langlands.Probe.Show
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Facet
public import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

public section

noncomputable section

/-! Slice technology for Gamma: facet bounds and passing slice
displays through postprocessing squares of probes. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph

open _root_.CategoryTheory DG Probe Probe.AxisSum

variable {ι κ : Type} {d : ι → ℕ} {e : κ → ℕ}
  {C D A B : DGCat.{0}}

/-- Left slice at the fixed right-coordinate zero, as a DMap. -/
abbrev sl (f : C ⟶ cat ℚ (Sum.elim d e) A) :
    C ⟶ cat ℚ d A :=
  f ≫ (resL d e 0 A).arr

theorem sl_square {f : C ⟶ cat ℚ (Sum.elim d e) A}
    {g : D ⟶ cat ℚ (Sum.elim d e) B} {i : C ⟶ D} {j : A ⟶ B}
    (sq : i ≫ g = f ≫ j.diag _) :
    i ≫ sl g = sl f ≫ j.diag _ := by
  unfold sl resL
  rw [← Category.assoc,sq,Category.assoc,DMap.diag_pull,Category.assoc]

variable [Stable A] [Stable B] [Stable C] [Stable D]
  [Fintype ι] [PricingAPI]

theorem resL_bound [Fintype κ]
    (d : ι → ℕ) (e : κ → ℕ) (y : κ → ℚ)
    (Q : {p : Price A.triCat // p.Complete})
    {u : ι ⊕ κ → ℂ} {v : ι → ℂ}
    (hu : u ∈ upper) (hv : v ∈ upper) :
    (price (Sum.elim d e) Q u).MapBounded (price d Q v)
      (resL d e y A).h := by
  exact facet_bound (model _ Q).toView (model _ Q)
    (fun x => ⟨_, eval_resL d e y A x⟩) hu hv

variable {f : C ⟶ cat ℚ (Sum.elim d e) A}
  {g : D ⟶ cat ℚ (Sum.elim d e) B}
  {P : Price C.triCat} {R : Price D.triCat}
  {Q : {p : Price A.triCat // p.Complete}}
  {S : {p : Price B.triCat // p.Complete}}
  {v : ι → ℂ}

theorem sl_bound [Fintype κ] {P₀ : Price C.triCat}
    (c : ∃ r, P.Close P₀ r) {u : ι ⊕ κ → ℂ}
    (hu : u ∈ upper) (hv : v ∈ upper)
    (display : f.Shows P₀ (price _ Q u) 1) :
    P.MapBounded (price d Q v) (sl f).h := by
  obtain ⟨_,c⟩ := c
  have h : P.MapBounded (price (Sum.elim d e) Q u) f.h := c.mapBounded.trans
    (DMap.shows_one.mp display).mapBounded
  exact (h.trans ((resL_bound d e 0 Q hu hv).of_iso
    (Strict.hArr _).symm)).of_iso (DMap.hComp _ _).symm

theorem sl_down [ComparisonAPI] {i : C ⟶ D} {j : A ⟶ B}
    (sq : i ≫ g = f ≫ j.diag _)
    (hi : i.Shows P R 1) (hj : j.Shows Q.val S.val 1)
    (hv : v ∈ upper) (s : (sl g).Shows R (price d S v) 1) :
    (sl f).Shows P (price d Q v) 1 := by
  apply DMap.shows_of_trans (shows_diag (d:=d) Q.property S.property hj hv)
  rw [← sl_square sq]
  exact hi.trans s

omit [Stable D] in
theorem sl_across [ComparisonAPI] {i : C ⟶ D} {j : A ⟶ B}
    (sq : i ≫ g = f ≫ j.diag _)
    (hj : j.Shows Q.val S.val 1)
    (hv : v ∈ upper) (s : (sl f).Shows P (price d Q v) 1) :
    (i ≫ sl g).Shows P (price d S v) 1 := by
  rw [sl_square sq]
  simpa only [mul_one] using
    s.trans (shows_diag (d:=d) Q.property S.property hj hv)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph

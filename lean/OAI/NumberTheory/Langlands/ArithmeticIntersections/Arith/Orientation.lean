module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalWindowCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalShift

/-!
# Reversal of the two errors

Paper 1, Proposition amb:orientation, using the general reversal toolkit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

theorem Place.spRat_ker {A B : R.Bundle} (v : R.Place) (a b : ℝ) {f : Mor A.obj B.obj}
    (hf : f.Epic) :
    v.spRat a b A (A.map B f).ker = ((v.reduce a b).map f).ker := by
  rw [spRat, Bundle.sat_ker]
  exact (v.reduce_rightExact a b f.exact_ker hf).1.range

private theorem iso_aux {C : Ac} [Abel C] {T X Y : C}
    (Z : Sb X) (i : Mor Y T) (hi : i.Monic) (f : Mor X T)
    (hf : f.ker = Z) (hr : f.range = i.range) :
    ∃ e : IsoA Z.quot Y, Z.proj ≫ₐ e.hom ≫ₐ i = f := by
  obtain ⟨g, hg⟩ := hi.exists_lift f hr.le
  subst f
  rw [hi.ker_seq] at hf
  have ep : g.Epic := by
    apply Mor.epic_iff_range.mpr
    apply hi.push_injective
    rw [← Mor.range_seq, Mor.push_top, hr]
  refine ⟨Z.proj_epic.iso ep (by rw [Sb.ker_proj, hf]), ?_⟩
  rw [← Mor.seq_assoc, Mor.Epic.iso_hom]

namespace Reversal
variable (r : Reversal R S) (A B : R.Bundle)

theorem d_cut_toReal {X : A.Cut} (hx : A.Rational X) :
    ((r.bundle A).d (r.cut X)).toReal = (A.d X).toReal - A.deg := by
  rw [d_cut, hx.d_eq, ← EReal.coe_sub]
  simp only [EReal.toReal_coe]

def loss (f : Mor A.obj B.obj) : ℝ :=
    (B.d (A.map B f).range).toReal + (A.d (A.map B f).ker).toReal - A.deg

theorem loss_map (f : Mor A.obj B.obj) :
    loss (r.bundle B) (r.bundle A) (r.map A B f) = loss A B f := by
  rw [loss, loss, map_map, ← cut_range, ← cut_ker,
    d_cut_toReal _ _ (A.rational_ker B f), d_cut_toReal _ _ (A.rational_range B f), deg_bundle]
  ring

def surplus (X Y : A.Cut) : ℝ :=
    (A.d (X ⊔ Y)).toReal + (A.d (X ⊓ Y)).toReal - (A.d X).toReal - (A.d Y).toReal

theorem surplus_cut {X Y : A.Cut} (hx : A.Rational X) (hy : A.Rational Y) :
    surplus (r.bundle A) (r.cut X) (r.cut Y) = surplus A X Y := by
  rw [surplus, surplus, ← cut_inf, ← cut_sup, d_cut_toReal _ _ hx, d_cut_toReal _ _ hy,
    d_cut_toReal _ _ (hx.sup hy), d_cut_toReal _ _ (hx.inf hy)]
  ring

end Reversal

namespace Reversal.Reflects

variable {r : Reversal R S} {v : R.Place} {w : S.Place} (h : r.Reflects v w)
  {a b c d : ℝ} (had : a + d = 0) (hbc : b + c = 0)
  (A B : R.Bundle)

theorem windowCut_ker (f : Mor A.obj B.obj) :
    h.windowCut had hbc A (((v.reduce a b).map f).ker) =
      ((w.reduce c d).map (r.map A B f)).range := by
  rw [← Mor.pull_bot, h.windowCut_pull had hbc B A, windowCut_bot, Mor.push_top]

theorem windowCut_range (f : Mor A.obj B.obj) :
    h.windowCut had hbc B (((v.reduce a b).map f).range) =
      ((w.reduce c d).map (r.map A B f)).ker := by
  rw [← Mor.push_top, h.windowCut_push had hbc A B, windowCut_top, Mor.pull_bot]

theorem windowCut_spRat {X : A.Cut} (hx : A.Rational X) :
    h.windowCut had hbc A (v.spRat a b A X) =
      w.spRat c d (r.bundle A) (r.cut X) := by
  have he := (r.epic_map hx.subbundle A (A.sat X).incl).mpr hx.satMono_incl
  rw [show v.spRat a b A X = ((v.reduce a b).map (A.sat X).incl).range from rfl,
      h.windowCut_range had hbc hx.subbundle A, ← Place.spRat_ker w c d he,
      map_map, ← cut_range, hx.subbundle_map, Sb.range_incl]

/-- `X/Y` reverses to `X'/Y'` under the window identification. -/
def Swaps (X Y : Sb (v.reduce a b A.obj)) (X' Y' : Sb (w.reduce c d (r.bundle A).obj)) : Prop :=
  h.windowCut had hbc A Y = X' ∧ h.windowCut had hbc A X = Y' ∧
    w.len (X'.incl.pull Y').quot = v.len (X.incl.pull Y).quot ∧
    ∃ e : IsoA (X'.incl.pull Y').quot (r.tor (X.incl.pull Y).quot),
      (X'.incl.pull Y').proj ≫ₐ e.hom ≫ₐ r.tmap (X.incl.pull Y).proj =
        X'.incl ≫ₐ (h.reduceIso had hbc A).hom ≫ₐ r.tmap X.incl


theorem swaps {X Y : Sb (v.reduce a b A.obj)} {X' Y' : Sb (w.reduce c d (r.bundle A).obj)}
    (h₁ : h.windowCut had hbc A Y = X') (h₂ : h.windowCut had hbc A X = Y') :
    h.Swaps had hbc A X Y X' Y' := by
  obtain ⟨e, he⟩ := iso_aux (X'.incl.pull Y') (r.tmap (X.incl.pull Y).proj)
    (r.monic_tmap.mpr (Sb.proj_epic _))
    (X'.incl ≫ₐ (h.reduceIso had hbc A).hom ≫ₐ r.tmap X.incl)
    (by rw [Mor.ker_seq, ← h₂, windowCut_eq_ker])
    (by
      rw [Mor.range_seq, Mor.seq_push, Sb.range_incl, ← h₁, windowCut,
        (h.reduceIso had hbc A).hom_epic.push_pull, ← torCut_pull]
      rfl)
  exact ⟨h₁, h₂, (w.len_iso e).trans (h.len_tor _), e, he⟩


/-- Swapping arrow errors (Paper 1, amb:orientation). -/
theorem swaps_arrow (f : Mor A.obj B.obj) :
    let K := (A.map B f).ker
    let Y := (A.map B f).range
    let f' := r.map A B f
    let K' := ((r.bundle B).map (r.bundle A) f').ker
    let Y' := ((r.bundle B).map (r.bundle A) f').range
    let u := (v.reduce a b).map f
    let u' := (w.reduce c d).map f'
    h.Swaps had hbc A u.ker (v.spRat a b A K) (w.spRat c d (r.bundle A) Y') u'.range ∧
    h.Swaps had hbc B (v.spRat a b B Y) u.range u'.ker (w.spRat c d (r.bundle B) K') := by
  dsimp only
  rw [map_map, ← cut_ker, ← cut_range]
  exact ⟨h.swaps had hbc A (h.windowCut_spRat had hbc A (A.rational_ker B f))
      (h.windowCut_ker had hbc A B f),
    h.swaps had hbc B (h.windowCut_range had hbc A B f)
      (h.windowCut_spRat had hbc B (A.rational_range B f))⟩

/-- Swapping pair errors. -/
theorem swaps_pair {X Y : A.Cut} (hx : A.Rational X) (hy : A.Rational Y) :
    let X' := r.cut X
    let Y' := r.cut Y
    let sp := v.spRat a b A
    let sp' := w.spRat c d (r.bundle A)
    h.Swaps had hbc A (sp X ⊓ sp Y) (sp (X ⊓ Y)) (sp' (X' ⊔ Y')) (sp' X' ⊔ sp' Y') ∧
    h.Swaps had hbc A (sp (X ⊔ Y)) (sp X ⊔ sp Y) (sp' X' ⊓ sp' Y') (sp' (X' ⊓ Y')) := by
  dsimp only
  rw [← cut_inf, ← cut_sup]
  refine ⟨h.swaps had hbc A (h.windowCut_spRat had hbc A (hx.inf hy)) ?_,
    h.swaps had hbc A ?_ (h.windowCut_spRat had hbc A (hx.sup hy))⟩
  · rw [windowCut_inf, h.windowCut_spRat had hbc A hx, h.windowCut_spRat had hbc A hy]
  · rw [windowCut_sup, h.windowCut_spRat had hbc A hx, h.windowCut_spRat had hbc A hy]

end Reversal.Reflects

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

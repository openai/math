module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Data.Fintype.Order

/-! # Filtered colimits of algebras -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.AlgebraColim

open CategoryTheory CategoryTheory.Limits

variable {k : Type} [CommRing k]
variable {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
variable {A : ι ⥤ CommAlgCat.{0} k} {c : Cocone A}

private noncomputable abbrev under (k : Type) [CommRing k] :=
  (commAlgCatEquivUnder (CommRingCat.of k)).functor

lemma lift (hc : IsColimit c) (x : c.pt) : ∃ i y, c.ι.app i y = x :=
  Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget CommRingCat)
      (isColimitOfPreserves (Under.forget _) (isColimitOfPreserves (under k) hc))) x

lemma eq_stage (hc : IsColimit c) {i : ι} {x y : A.obj i}
    (h : c.ι.app i x = c.ι.app i y) :
    ∃ (j : ι) (a : i ≤ j), A.map (homOfLE a) x = A.map (homOfLE a) y := by
  obtain ⟨j, f, _, e⟩ := (Types.FilteredColimit.isColimit_eq_iff _
    (isColimitOfPreserves (forget CommRingCat)
      (isColimitOfPreserves (Under.forget _) (isColimitOfPreserves (under k) hc)))
    (i := i) (j := i) (xi := x) (xj := y)).mp h
  exact ⟨j, leOfHom f, e⟩

variable {B : CommAlgCat.{0} k}

private lemma fp [Algebra.FinitePresentation k B] :
    PreservesColimit (A ⋙ under k) (coyoneda.obj (.op ((under k).obj B))) := by
  apply CommRingCat.preservesColimit_coyoneda_of_finitePresentation
  change (algebraMap k B).FinitePresentation
  exact RingHom.finitePresentation_algebraMap.mpr inferInstance

lemma lift_hom (hc : IsColimit c) [Algebra.FinitePresentation k B] (f : B ⟶ c.pt) :
    ∃ (i : ι) (g : B ⟶ A.obj i), g ≫ c.ι.app i = f := by
  have := fp (A := A) (B := B)
  obtain ⟨i, g, h⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (coyoneda.obj (.op ((under k).obj B)))
      (isColimitOfPreserves (under k) hc)) ((under k).map f)
  exact ⟨i, (under k).preimage g, (under k).map_injective
    (by rw [Functor.map_comp, Functor.map_preimage]; exact h)⟩

lemma eq_hom (hc : IsColimit c) [Algebra.FinitePresentation k B]
    {i : ι} {f g : B ⟶ A.obj i}
    (e : f ≫ c.ι.app i = g ≫ c.ι.app i) :
    ∃ (j : ι) (a : i ≤ j), f ≫ A.map (homOfLE a) = g ≫ A.map (homOfLE a) := by
  have := fp (A := A) (B := B)
  have e' := congrArg (under k).map e
  rw [Functor.map_comp, Functor.map_comp] at e'
  obtain ⟨j, a, _, h⟩ := (Types.FilteredColimit.isColimit_eq_iff _
    (isColimitOfPreserves (coyoneda.obj (.op ((under k).obj B)))
      (isColimitOfPreserves (under k) hc))
    (i := i) (j := i) (xi := (under k).map f) (xj := (under k).map g)).mp e'
  exact ⟨j, leOfHom a, (under k).map_injective
    (by rw [Functor.map_comp, Functor.map_comp]; exact h)⟩

omit [Nonempty ι] [IsDirectedOrder ι] in
lemma w_apply {i j : ι} (a : i ≤ j) (x : A.obj i) :
    c.ι.app j (A.map (homOfLE a) x) = c.ι.app i x :=
  ConcreteCategory.congr_hom (c.w (homOfLE a)) x

lemma lift_family (hc : IsColimit c) (i : ι) {t : Type*} [Finite t] (x : t → c.pt) :
    ∃ (j : ι) (_ : i ≤ j) (y : t → A.obj j), ∀ u, c.ι.app j (y u) = x u := by
  choose l y hy using fun u => lift hc (x u)
  obtain ⟨b, hb⟩ := Finite.exists_le l
  obtain ⟨j, hij, hbj⟩ := exists_ge_ge i b
  exact ⟨j, hij, fun u => A.map (homOfLE ((hb u).trans hbj)) (y u),
    fun u => (w_apply ((hb u).trans hbj) _).trans (hy u)⟩

lemma span (hc : IsColimit c) {i : ι} (s : Set (A.obj i))
    (h : 1 ∈ Ideal.span (c.ι.app i '' s)) :
    ∃ (j : ι) (a : i ≤ j), 1 ∈ Ideal.span (A.map (homOfLE a) '' s) := by
  obtain ⟨t, ht, x, hx⟩ := (Submodule.mem_span_image_iff_exists_fun _).mp h
  obtain ⟨j, a, y, hy⟩ := lift_family hc i x
  have e : c.ι.app j (∑ u, y u • A.map (homOfLE a) u) = c.ι.app j 1 := by
    simp only [smul_eq_mul, map_sum, map_mul, w_apply, hy, map_one]
    exact hx
  obtain ⟨l, b, hl⟩ := eq_stage hc e
  refine ⟨l, a.trans b, (Submodule.mem_span_image_iff_exists_fun _).mpr
    ⟨t, ht, fun u => A.map (homOfLE b) (y u), ?_⟩⟩
  rw [map_one, map_sum] at hl
  refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) hl
  rw [smul_eq_mul, smul_eq_mul, map_mul]
  congr 1
  exact ConcreteCategory.congr_hom (A.map_comp (homOfLE a) (homOfLE b)) _

open PrimeSpectrum

lemma lands_open (hc : IsColimit c) {i : ι} {s : Set (PrimeSpectrum (A.obj i))} (hs : IsOpen s)
    (h : comap (c.ι.app i).hom.toRingHom ⁻¹' s = Set.univ) :
    ∃ (j : ι) (a : i ≤ j), comap (A.map (homOfLE a)).hom.toRingHom ⁻¹' s = Set.univ := by
  let t := (vanishingIdeal sᶜ : Set (A.obj i))
  have ht : zeroLocus t = sᶜ := (zeroLocus_vanishingIdeal_eq_closure _).trans
    hs.isClosed_compl.closure_eq
  have iff (R : CommAlgCat.{0} k) (f : A.obj i ⟶ R) :
      comap f.hom.toRingHom ⁻¹' s = Set.univ ↔ 1 ∈ Ideal.span (f '' t) := by
    rw [← compl_injective.eq_iff, Set.compl_univ, ← Set.preimage_compl, ← ht,
      preimage_comap_zeroLocus, ← zeroLocus_span, zeroLocus_empty_iff_eq_top, Ideal.eq_top_iff_one]
    rfl
  obtain ⟨j, a, e⟩ := span hc t ((iff _ _).mp h)
  exact ⟨j, a, (iff _ _).mpr e⟩

end OAI.NumberTheory.Langlands.AG.AlgebraColim

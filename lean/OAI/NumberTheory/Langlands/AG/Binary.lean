module

public import OAI.NumberTheory.Langlands.AG.ProperDescent
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Nonvanishing
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Binary proper descent of sections -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Set Function Filter _root_.CategoryTheory Space QC TopologicalSpace

variable {k : Type} [CommRing k] {X Y : Space k}

variable {Z : Space k}

lemma UniversallyClosed.pair {A : Space k} {f : X ⟶ A} (g : Y ⟶ X) (p : Z ⟶ X)
    (hg : UniversallyClosed (g ≫ f)) (hp : UniversallyClosed (p ≫ f))
    (h : ∀ x, x ∈ range (ptMap g) ∨ x ∈ range (ptMap p)) :
    UniversallyClosed f := by
  intro _ T i b j sq S hS
  have g' := hg ((pb.isPullback g i).paste_vert sq) _
    (hS.preimage (continuous_ptMap (pb.snd _ _)))
  have p' := hp ((pb.isPullback p i).paste_vert sq) _
    (hS.preimage (continuous_ptMap (pb.snd _ _)))
  have := g'.union p'
  rw [ptMap_comp', ptMap_comp', image_comp, image_comp, ← image_union,
      image_preimage_eq_inter_range, image_preimage_eq_inter_range,
      (pb.isPullback g i).flip.range_ptMap, (pb.isPullback p i).flip.range_ptMap,
      ← inter_union_distrib_left, ← preimage_union,
      eq_univ_of_forall (s := range (ptMap g) ∪ range (ptMap p)) h,
      preimage_univ, inter_univ] at this
  exact this

namespace Binary

private def pair (Y Z : Space k) : Space k where
  obj A := Y A ⊕ Z A
  map φ := Sum.map (Y.map φ) (Z.map φ)
  map_id x := by cases x <;> simp
  map_comp _ _ x := by cases x <;> simp

private def fst : Y ⟶ pair Y Z where
  app := Sum.inl
  naturality _ _ := rfl

private def snd : Z ⟶ pair Y Z where
  app := Sum.inr
  naturality _ _ := rfl

private def fold (i : Y ⟶ X) (j : Z ⟶ X) : pair Y Z ⟶ X where
  app := Sum.elim i.app j.app
  naturality φ x := by
    cases x with
    | inl y => exact i.naturality φ y
    | inr z => exact j.naturality φ z

private theorem reduced (hy : Reduced Y) (hz : Reduced Z) : Reduced (pair Y Z) := by
  intro _ y
  cases y with
  | inl y => exact map_mem_red fst (mapsTo_univ _ _) (hy y)
  | inr z => exact map_mem_red snd (mapsTo_univ _ _) (hz z)

variable {i : Y ⟶ X} {j : Z ⟶ X} {M : QC X}

private def extend (j : Z ⟶ X) (s : ((pull i).obj M).Sec) :
    ((pull (fold i j)).obj M).Sec where
  eval
    | .inl y => s.eval y
    | .inr _ => 0
  naturality := by
    rintro _ _ y _ φ rfl
    cases y with
    | inl y => exact s.naturality φ (x := y) rfl
    | inr z => exact QC.map_zero' _ _ _

lemma extend_zero [ProperDescent k] (hx : PerfectPresentation X)
    (hi : UniversallyClosed i) (hy : Reduced Y)
    (hj : UniversallyClosed j) (hz : Reduced Z)
    (cover : ∀ x, x ∈ range (ptMap i) ∨ x ∈ range (ptMap j))
    (hm : M.IsBundle) (s : ((pull i).obj M).Sec)
    (overlap : ∀ A : CommAlgCat.{0} k, IsField A → ∀ (y z : Y A) (e : i.app y = i.app z),
      M.move e (s.eval y) = s.eval z)
    (hs : MapsTo (ptMap i) s.nonvanishing (range (ptMap j))ᶜ) :
    ∃ t : M.Sec, t.pull i = s ∧ t.pull j = 0 := by
  have hu : UniversallyClosed (fold i j) := by
    refine .pair fst snd hi hj ?_
    rintro ⟨A, y|z, p⟩
    · exact .inl ⟨point y p, rfl⟩
    · exact .inr ⟨point z p, rfl⟩
  have ho : Surjective (ptMap (fold i j)) := by
    intro x
    rcases cover x with (⟨y, rfl⟩|⟨z, rfl⟩)
    · exact ⟨ptMap fst y, (ptMap_comp ..).symm⟩
    · exact ⟨ptMap snd z, (ptMap_comp ..).symm⟩
  obtain ⟨t, et⟩ := ProperDescent.sec hx hu ho (reduced hy hz) hm (extend j s) (by
    intro A hA
    have := hA.isDomain
    have zero (y : Y A) (z : Z A) (e : i.app y = j.app z) : s.eval y = 0 := by
      by_contra hn
      exact hs ((s.point_mem_nonvanishing_bot (hm.pull i) y).mpr hn)
        ⟨point z ⊥, by rw [ptMap_point, ptMap_point, e]⟩
    rintro (a|a) (b|b) e
    · exact overlap A hA a b e
    · exact (congrArg (M.move e) (zero a b e)).trans (M.move_zero _)
    · exact (M.move_zero _).trans (zero b a e.symm).symm
    · exact M.move_zero _)

  exact ⟨t, congrArg (Sec.pull fst) et, congrArg (Sec.pull snd) et⟩

lemma glue_zero [ProperDescent k] (hx : PerfectPresentation X)
    [Mono i] (hi : UniversallyClosed i) (hy : Reduced Y)
    (hj : UniversallyClosed j) (hz : Reduced Z)
    (cover : ∀ x, x ∈ range (ptMap i) ∨ x ∈ range (ptMap j))
    (hm : M.IsBundle) (s : ((pull i).obj M).Sec)
    (hs : MapsTo (ptMap i) s.nonvanishing (range (ptMap j))ᶜ) :
    ∃ t : M.Sec, t.pull i = s ∧ t.nonvanishing ⊆ range (ptMap i) := by
  obtain ⟨t,e₁,e₂⟩ := extend_zero hx hi hy hj hz cover hm s (by
    intro A _ y z e
    obtain rfl := app_injective i e
    rfl) hs
  refine ⟨t, e₁, ?_⟩
  intro x hx
  rcases cover x with h | ⟨z, rfl⟩
  · exact h
  · have : z ∈ (t.pull j).nonvanishing := by rw [t.nonvanishing_pull hm]; exact hx
    rw [e₂, Sec.nonvanishing_zero] at this
    exact this.elim

end Binary
end OAI.NumberTheory.Langlands.AG

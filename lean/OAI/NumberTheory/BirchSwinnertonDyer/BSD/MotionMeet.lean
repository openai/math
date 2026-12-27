module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Monic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Lens

/-!
# Unary motions: intersection of fees

In a binary system, if a motion admits two shifts, it admits their meet.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits P2 Rect SharedCat P3

variable {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Flexible P]
variable {C : Type*} [Category* C] [Preadditive C]
  {V W : P ⥤ C}

namespace P2.Rect.Binary

variable (hW : Binary 0 W)
include hW

lemma monic : Sat.Monic W where
  mono {_ _} f := by
    have := Lens.go_splitMono hW f.le
    change Mono (W.go f.le)
    infer_instance


omit hW in
private lemma exists_lens (x y : P) (hy : 0 ≤ y) :
    ∃ S : Lens P, S.depth = y ∧ S.Matches x := by
  rcases le_total (mass x) (mass y) with h|h
  · obtain ⟨p, hp, mp, dp⟩ := Flexible.fresh y hy _ (sub_nonneg.mpr h)
    refine ⟨⟨x + p, y, hy, by rw [map_add, mp, add_sub_cancel]⟩, rfl, ?_, ?_⟩
    · exact Lens.fits_of_le (le_add_of_nonneg_right hp)
    · change ((x+p)-x)⁺ ⊓ y = 0
      rw [add_sub_cancel_left, posPart_eq_self.mpr hp, inf_comm, dp]
  · obtain ⟨p, hp, mp, dp⟩ := Flexible.fresh y hy _ (sub_nonneg.mpr h)
    refine ⟨⟨x - p, y, hy, by rw [map_sub, mp, sub_sub_cancel]⟩, rfl, ?_, ?_⟩
    · change (x-(x-p))⁺ ⊓ y = 0
      rw [sub_sub_cancel, posPart_eq_self.mpr hp, inf_comm, dp]
    · rw [posPart_eq_zero.mpr (sub_nonpos.mpr (sub_le_self _ hp)), inf_eq_left.mpr hy]


private lemma through_lens {S : Lens P} {x z : P} (m : S.Matches x)
    {A : C} {f : A ⟶ W.obj x} (h : f ≫ S.read W x = 0)
    (hz : z = x - S.depth) (hz' : z ≤ x) :
    ∃ e, e ≫ W.go hz' = f := by
  subst hz
  rcases le_total (mass x) (mass S.depth) with hx|hx
  · have := Lens.read_splitMono hW m hx
    refine ⟨0, ?_⟩
    rw [← cancel_mono (S.read W x), zero_comp, zero_comp, h]
  · obtain ⟨j,p,v⟩ := Lens.read_ses hW m hx
    refine ⟨f ≫ p, ?_⟩
    conv_rhs => rw [← Category.comp_id f, ← v.total, Preadditive.comp_add]
    rw [← Category.assoc f (S.read W x), h, zero_comp, add_zero, Category.assoc]

lemma descend_inf {x y : P} {A : C} {f : A ⟶ W.obj x} {g : A ⟶ W.obj y}
    (h : f ≫ W.go le_sup_left = g ≫ W.go le_sup_right) :
    ∃ e : A ⟶ W.obj (x ⊓ y), e ≫ W.go inf_le_left = f := by
  obtain ⟨S, d, m⟩ := exists_lens (x ⊔ y) (x ⊔ y - y) (sub_nonneg.mpr le_sup_right)
  have disj : (x ⊔ y - x) ⊓ S.depth = 0 := by
    rw [d, ← sub_sup, sub_self]
  have mx := m.sub (sub_nonneg.mpr le_sup_left) disj
  rw [sub_sub_cancel] at mx
  have blind : S.Blind y := by
    rw [Lens.Blind, d, add_sub_cancel]
    exact m.fits
  refine through_lens hW mx ?_ ?_ inf_le_left
  · rw [← Lens.go_read hW m.fits le_sup_left, ← Category.assoc, h,
      Category.assoc, Lens.go_read hW m.fits, Lens.read_zero hW blind, comp_zero]
  · rw [d, sup_sub, sub_self, sub_sup, sub_zero, sub_sub_cancel, inf_comm]

end P2.Rect.Binary

lemma SharedCat.Motion.Admits.inf {d e : P} {m : Motion V W}
    (hd : m.Admits d) (he : m.Admits e) (hW : Binary 0 W) :
    m.Admits (d ⊓ e) := by
  have := hW.monic
  obtain ⟨f,rfl⟩ := hd
  obtain ⟨g,h⟩ := he
  apply Sat.admits_of_factor _ inf_le_left
  intro x
  have := hW.descend_inf (f := f.app x _ le_rfl) (g := g.app x _ le_rfl) (by
    unfold Functor.go
    rw [Sat.post, Sat.post]
    exact Sat.app_eq_of_motion h.symm _ _)
  obtain ⟨i, hi⟩ := this
  refine ⟨i ≫ W.go (add_inf d e x).ge, ?_⟩
  change (_ ≫ _) ≫ W.go _ = _
  rw [Category.assoc, W.go_go, hi]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD

module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.CorrectedIdeal

/-! # Effectivity: vanishing gives an embedded lift -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open _root_.AlgebraicGeometry.Scheme Hom IdealSheafData

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

lemma liftable_of_ker {B A : Type} [CommRing B] [CommRing A]
    {q : B →+* A} [IsClosedImmersion (Sp.map q)]
    {X : SchFT A} {Y W : SchFT B}
    {i : X.X ⟶ Y.X} [IsClosedImmersion i] (sq : i ≫ Y.π = X.π ≫ Sp.map q)
    (j : W ⟶ Y) [IsClosedImmersion j.hom] [Flat W.π]
    (h : i.ker = j.hom.ker ⊔ (Sp.map q).ker.comap Y.π) :
    Liftable q i := by
  let f := IsClosedImmersion.lift j.hom i (h.symm ▸ le_sup_left)
  have e : f ≫ j.hom = i := IsClosedImmersion.lift_fac ..
  refine ⟨W, j, ⟨f, ?_⟩, e, inferInstance, inferInstance⟩
  refine IsPullback.mk' ?_ ?_ ?_
  · rw [← j.over, ← Category.assoc, e, sq]
  · intro T a b hab _
    rw [← cancel_mono i, ← e, ← Category.assoc, hab, Category.assoc]
  · intro T a b eq
    have le : i.ker ≤ (a ≫ j.hom).ker := by
      rw [h]
      refine sup_le (le_ker_comp _ _) ?_
      rw [← comap_eq_bot_iff, ← comap_comp, Category.assoc, j.over, eq, comap_eq_bot_iff]
      apply le_ker_comp
    refine ⟨IsClosedImmersion.lift i _ le, ?_, ?_⟩
    · rw [← cancel_mono j.hom, Category.assoc, e, IsClosedImmersion.lift_fac]
    · rw [← cancel_mono (Sp.map q), ← eq, Category.assoc, ← sq, ← Category.assoc,
        IsClosedImmersion.lift_fac, Category.assoc, j.over]

namespace Emb

variable {B A k : Type} [CommRing B] [CommRing A] [Field k]
  [IsLocalRing B] [IsArtinianRing B] [IsLocalRing A] [IsArtinianRing A]
variable {s : Step B A k} {d : Emb s}

lemma Correction.liftable (c : d.Correction) : Liftable s.q d.i := by
  obtain ⟨L, onZ, offZ⟩ := c.ideal
  have smooth : Smooth (L.subschemeι ≫ d.Y.π) := by
    apply smooth_iff_forall_smoothAt.mpr
    intro x
    let y := L.subschemeι x
    have m : y ∈ Set.range d.j := by
      have : y ∈ (L.support : Set d.Y.X) := L.range_subschemeι ▸ Set.mem_range_self x
      exact by_contra fun n => L.mem_support_iff_stalk_ne_top.mp this (offZ y n)
    obtain ⟨z,e⟩ := m
    specialize onZ z
    rw [e] at onZ
    obtain ⟨ι,t,eq,h⟩ := onZ
    exact eq.coord.closed (L.subschemeι.fpAt x) (by rw [L.ker_subschemeι]; exact h)
  have : IsSFT L.subschemeι := {}
  let W : SchFT B := ⟨L.subscheme, L.subschemeι ≫ d.Y.π⟩
  let j : W ⟶ d.Y := ⟨L.subschemeι, rfl⟩
  have : IsClosedImmersion j.hom := inferInstanceAs (IsClosedImmersion L.subschemeι)
  have : Smooth W.π := smooth
  apply liftable_of_ker d.sq j
  rw [show j.hom.ker = L from L.ker_subschemeι]
  apply ext_stalk
  intro y
  rw [stalk_sup]
  by_cases m : y ∈ Set.range d.j
  · obtain ⟨z,rfl⟩ := m
    obtain ⟨ι,t,eq,h⟩ := onZ z
    rw [h, eq.cut, stalk_comap_spKer, s.ker, Ideal.map_span, Set.image_singleton]
    rfl
  · rw [d.off m, offZ y m, top_sup_eq]

end Emb

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

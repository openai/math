module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Fast13.DelayedTransfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.StationExists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Aligned
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.TintCells


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v u
variable {ι G : Type} [Group G]
variable {b : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat

variable [LinearOrder ι] {X : Subtype b.Valid ⥤ C} {ℓ : ℝ} {bw : ι → ℝ}

section

attribute [local instance] Abelian.hasFiniteBiproducts

variable [Abelian C]

open ComplexShape HomologicalComplex DerivedCategory
universe w

theorem Tests13.largeIso_derived [HasDerivedCategory.{w} C]
    (h : Tests13 X ℓ bw) (A : Sample b.Valid)
    (d k : ℤ) (size : k - d + 2 ≤ A.block.card) :
    LargeIso A ℓ bw d ((embeddingUpIntLE k).truncLEFunctor C ⋙ Q) X := by
  intro B j large
  obtain ⟨R⟩ := j.hasView (.long b) h.toSubdivision
  refine ⟨R, (isIso_Q_map_iff_quasiIso C (CochainComplex.truncLEMap (R.source d) k)).mpr
    ((CochainComplex.quasiIso_truncLEMap_iff ..).mpr (fun i hi => ?_))⟩
  exact (quasiIsoAt_iff_isIso_homologyMap ..).mpr (R.source_iso large h d i (by omega))

theorem Tests13.derived [HasDerivedCategory.{w} C]
    (h : Tests13 X ℓ bw) (A : Sample b.Valid) (firm : A.test.val.Firm ℓ bw)
    (d k : ℤ) (size : k - d + 2 ≤ A.block.card) :
    Nonempty (Splitting (Sample.tower d X ⋙ (embeddingUpIntLE k).truncLEFunctor C ⋙ Q) A) := by
  obtain ⟨σ⟩ := Station.nonempty_long A firm
  exact ⟨σ.split (h.largeIso_derived A d k size)⟩

theorem Tests13.first
    (h : Tests13 X ℓ bw) (A : Sample b.Valid) (firm : A.test.val.Firm ℓ bw)
    (d : ℤ) (size : 3 ≤ A.block.card) :
    ∃ s : Splitting (Sample.tower d X ⋙ homologyFunctor C _ (1 + d)) A, s.run A = 𝟙 _ := by
  obtain ⟨σ⟩ := Station.nonempty_long A firm
  exact ⟨σ.split (h.largeIso (.long b) _ _ (by omega)), σ.transfer_self d _ h.insert (by omega)⟩

private lemma vertex_edge_mono (h : Tests13 X ℓ bw)
    (A : Sample b.Valid) (firm : A.test.val.Firm ℓ bw)
    {x z : FaceIx A.block} (le : x ≤ z) (hx : x.val.card = 1)
    (i : ι) (hi : i ∉ x.val) (hz : z.val = insert i x.val) :
    Mono ((A.stars ⋙ X).map (homOfLE le)) := by
  obtain ⟨σ⟩ := Station.nonempty_long A firm
  obtain ⟨_, j, -, large, -, al⟩ := σ.aligned
  let t : Subsets (A.block \ x.val) := ⟨{i}, Finset.singleton_subset_iff.mpr
    (Finset.mem_sdiff.mpr ⟨z.property.1 (by rw [hz]; simp), hi⟩)⟩
  obtain ⟨r, hr⟩ := al x t hx (Finset.card_singleton _)
  have e : Mix.fold (show A.block ⊆ A.block from le_rfl) le_rfl (Mix.row A.block x t) = z :=
    Subtype.ext (show {i} ∪ x.val = z.val by rw [hz, Finset.singleton_union])
  rw [e] at hr
  have : Mono ((A.stars ⋙ X).map (homOfLE le) ≫ X.map (homOfLE hr)) := by
    erw [Functor.comp_map, ← X.map_comp]
    exact Join.View.tape_mono (j.tape x) (large x) h.insert i t.property r
      (leOfHom (A.stars.map (homOfLE le) ≫ homOfLE hr))
  exact mono_of_mono _ (X.map (homOfLE hr))

theorem Tests13.first_mono (h : Tests13 X ℓ bw)
    (A : Sample b.Valid) (firm : A.test.val.Firm ℓ bw)
    (d : ℤ) (y : FaceIx A.block) (hy : y.val.card = 1) :
    IsIso (((A.cochain d).obj X).homologyπ (1 + d)) ∧
    Mono (((A.cochain d).obj X).iCycles (1 + d) ≫ A.π d X (1 + d) y) := by
  classical
  let K := (A.cochain d).obj X
  constructor
  · have hz : IsZero (K.X d) := by
      rw [IsZero.iff_id_eq_zero]
      exact A.π_ext d X (fun s hs => by have := Finset.card_pos.mpr s.property.2; omega)
    exact K.isIso_homologyπ d _ (by simp) (hz.eq_of_src ..)
  refine Preadditive.mono_of_cancel_zero _ (fun {T} f hf => ?_)
  let g := f ≫ K.iCycles (1 + d)
  erw [← Category.assoc] at hf
  erw [← cancel_mono (K.iCycles (1 + d)), zero_comp]
  refine A.π_ext d X (fun x hx => ?_)
  erw [zero_comp]
  rcases eq_or_ne x y with rfl|hne
  · exact hf
  have hx' : x.val.card = 1 := by omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hy
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hx'
  have ne : i ≠ k := by rintro rfl; exact hne (Subtype.ext (hk.trans hi.symm))
  have hi' : i ∉ x.val := by simpa [hk]
  let z : FaceIx A.block := ⟨Insert.insert i x.val,
    Finset.insert_subset (y.property.1 (by simp [hi])) x.property.1, by simp⟩
  have le : x ≤ z := Finset.subset_insert ..
  have hz : z.val = {i, k} := congrArg (Insert.insert i) hk
  have subset : (simplex A.block).faces z ⊆ {x, y} := by
    intro s m
    rw [Cell.mem_faces] at m
    have a : s.val ⊆ z.val := show s ≤ z from Cell.le _ m
    have b := Cell.step _ m
    change (s.val.card : ℤ) + 1 = z.val.card at b
    rw [hz, Finset.card_pair ne] at b
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show s.val.card = 1 by omega)
    rw [hz, hj, Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton] at a
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases a with rfl|rfl
    · exact .inr (Subtype.ext (hj.trans hi.symm))
    · exact .inl (Subtype.ext (hj.trans hk.symm))
  have sign : (simplex A.block).inc x z = Cube.sign i x.val := Cube.inc_insert _ _ hi'
  have := vertex_edge_mono h A firm le hx' i hi' rfl
  have c : (simplex A.block).δ (A.stars ⋙ X) (fun a => g ≫ A.π d X (1 + d) a) z = 0 := by
    unfold g
    erw [← Cell.comp_δ, ← A.d_π, Category.assoc, ← Category.assoc (K.iCycles _),
      K.iCycles_d, zero_comp, comp_zero]
  erw [Cell.δ_eq_sum _ _ _ _ _ subset, Finset.sum_pair hne, hf, zero_comp, add_zero,
    Cell.edge_of_le _ _ le, sign, Preadditive.comp_zsmul] at c
  erw [← cancel_mono ((A.stars ⋙ X).map (homOfLE le)), zero_comp]
  simpa only [smul_smul, Cube.sign_sq, one_smul, smul_zero]
    using! congrArg (Cube.sign i x.val • ·) c

end

attribute [local instance] HasFastSums.hasFiniteBiproducts

theorem Fast13.delayed [Preadditive C] [FDel C] [HasFastSums C] [HasFastSplitting C]
    (h : Fast13 X ℓ bw) (A : Sample b.Valid) (firm : A.test.val.Firm ℓ bw)
    (d k : ℤ) (size : k - d + 2 ≤ A.block.card) :
    ∃ s : Splitting (Sample.tower d X ⋙ HPartial.of k) A,
      (∀ (B : Sample b.Valid) r, ∃ f : PMor k ((A.cochain d).obj X) ((B.cochain d).obj X),
        f.classOf = s.run B ∧ f.Delayed r) ∧
      (∀ r, ∃ p : PMor k ((A.cochain d).obj X) ((A.cochain d).obj X),
        p.classOf = s.run A ∧ p.Delayed r ∧ PMor.DelEq r (p.comp p) p) := by
  obtain ⟨s, hs⟩ := h.split A firm d k size
  refine ⟨s, hs, fun r => ?_⟩
  obtain ⟨f, e, hf⟩ := hs A 1
  have id : f.classOf ≫ f.classOf = f.classOf := by rw [e]; exact s.idem
  obtain ⟨n, hn, hp⟩ := PMor.powering hf zero_lt_one id
    (((simplex A.block).offset d).finite_support_cochain (A.stars ⋙ X)) r
  exact ⟨_, (f.class_iter id hn).trans e, hp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

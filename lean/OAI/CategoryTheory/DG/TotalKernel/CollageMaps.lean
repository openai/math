import OAI.CategoryTheory.DG.DGCat.HomVectors
import OAI.CategoryTheory.DG.DiagonalKernel
import OAI.CategoryTheory.DG.LocalizationModels
import OAI.CategoryTheory.DG.LocalizeSplitDiagrams
import OAI.CategoryTheory.DG.MatchingAcyclicity
import OAI.CategoryTheory.DG.SiftedTensor

/-!
A fiberwise quasi-isomorphism into a diagonal kernel presents the original kernel by pullback along
the two maps of bases.
-/

/-! ## Frame kernels and partial localization -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory
open Function GrassmannH
open _root_.OAI.CategoryTheory.DG.DGCat TotalKernel

attribute [local instance] DGCat.relativeDK

variable {C D : DG.DGCat}

namespace GrassmannH

variable {b a : C.Obj} {x : GrassmannHomH C b a}

abbrev IsPure.support (p : IsPure 0 x) : HomogeneousClass C :=
  ⟨b, a, 0, Grassmann.coeff ∅ x, p.1⟩

lemma IsPure.invertible_support (p : IsPure 0 x) :
    p.support.Invertible ↔ IsInvertibleClass x := by
  conv_rhs => rw [← p.rest]
  exact (invertibleClass_pure_iff p.1).symm

lemma IsPure.map_support (p : IsPure 0 x) (g : C ⟶ D) :
    p.support.map g = (p.via g).support :=
  rfl

open BigradedDG

lemma IsPure.local_support (p : IsPure 0 x) (b' : C.Obj)
    (h : Bijective (fun y : GrassmannHomH C b' b => x ⋄ₕ y)) :
    let Y := DGModule.corep (A := C) b'
    Bijective ((Y.act b a).H.e p.support.cls) := by
  rw [← p.rest] at h
  simp_rw [GrassmannH.mul, post_pure_left _ p.1] at h
  exact (map_bij _).mp h

end GrassmannH

namespace TotalKernel

variable {X : TotalKernel} {a : X.base.1.Obj} {b : X.base.2.Obj} {m : X.EnvelopeFiberH a b}
    {f : X ⟶ diag.obj C}

private lemma Biuniversal.mapEnvelopeH_plain (h : X.Biuniversal m) (f : X ⟶ diag.obj C) :
    IsPure 0 (mapEnvelopeH f m) :=
  h.pure.arrow _

abbrev Biuniversal.denominator (h : X.Biuniversal m) (f : X ⟶ diag.obj C) : HomogeneousClass C :=
  IsPure.support (h.mapEnvelopeH_plain f)

def universalDenominators (f : X ⟶ diag.obj C) : Denominators C :=
  { d | ∃ a b, ∃ (m : X.EnvelopeFiberH a b), ∃ h : X.Biuniversal m, h.denominator f = d }

lemma Biuniversal.mem_universalDenominators (h : X.Biuniversal m) (f : X ⟶ diag.obj C) :
    h.denominator f ∈ universalDenominators f :=
  ⟨_, _, _, h, rfl⟩

lemma image_universalDenominators (f : X ⟶ diag.obj C) (g : C ⟶ D) :
    (universalDenominators f).image g ⊆ universalDenominators (f ≫ diag.map g) := by
  rintro _ ⟨_, ⟨a, b, m, h, rfl⟩, rfl⟩
  refine ⟨_, _, _, h, ?_⟩
  rw [Biuniversal.denominator, Biuniversal.denominator, IsPure.map_support]
  congr 1
  rw [mapEnvelopeH_comp]
  exact mapEnvelopeH_diag g _

lemma universalDenominators_pre {W : TotalKernel} {k : W ⟶ X} (h : PreservesBiuniversal k)
    (f : X ⟶ diag.obj C) :
    universalDenominators (k ≫ f) ⊆ universalDenominators f := by
  rintro _ ⟨a, b, m, h₁, rfl⟩
  refine ⟨_, _, _, h h₁, ?_⟩
  rw [Biuniversal.denominator, Biuniversal.denominator]
  congr 1
  exact (mapEnvelopeH_comp ..).symm

lemma inverts_universalDenominators (f : X ⟶ diag.obj C) (g : C ⟶ D) :
    InvertsClasses (universalDenominators f) g ↔ PreservesBiuniversal (f ≫ diag.map g) := by
  constructor
  · intro i a b m h
    rw [mapEnvelopeH_comp, mapEnvelopeH_diag, biuniversal_diag]
    have := i _ (h.mem_universalDenominators f)
    rwa [Biuniversal.denominator, IsPure.map_support, IsPure.invertible_support] at this
  · intro k
    rintro _ ⟨a, b, m, h, rfl⟩
    rw [Biuniversal.denominator, IsPure.map_support, IsPure.invertible_support]
    have := k h
    rwa [mapEnvelopeH_comp, mapEnvelopeH_diag, biuniversal_diag] at this

open TotalRepOver

structure CollageMap (f : X ⟶ diag.obj C) : Prop where
  quasi : FiberQuasi f
  right_qff : QuasiFullyFaithful f.base.2
  joint (c : C.Obj) :
    (∃ a, C.bundled.Isomorphic (f.base.1.obj a) c) ∨
      (∃ b, C.bundled.Isomorphic (f.base.2.obj b) c)

namespace CollageMap

lemma bij (j : CollageMap f) (a b) :
    Bijective (fun m : X.EnvelopeFiberH a b => mapEnvelopeH f m) :=
  (arrow_bij (fiberHom f a b)).mpr (j.quasi (a, b))

private lemma bij_congr {A B : Type} {g h : A → B} (b : Bijective g)
    (e : ∀ y, g y = h y) : Bijective h := funext e ▸ b

lemma local_right_qff (j : CollageMap f) (b' : X.base.2.Obj) :
    (DGModule.corep (A := C) (f.base.2.obj b')).InvertsDenominators (universalDenominators f) := by
  rintro _ ⟨a, b, m, h, rfl⟩
  apply IsPure.local_support
  rw [← ((qff_via_iff f.base.2).mp j.right_qff b b').of_comp_iff]
  refine bij_congr ((j.bij a b').comp (h.right b')) (fun y => ?_)
  exact (mapEnvelopeH_right f y m).trans (right_diag (A := C) _ _)

lemma left_qff (j : CollageMap f) (s : X.Birepresentable) (k : PreservesBiuniversal f) :
    QuasiFullyFaithful f.base.1 := by
  apply (qff_via_iff f.base.1).mpr
  intro a a'
  obtain ⟨b, m, h⟩ := s.left a
  rw [← ((k h).left (f.base.1.obj a')).of_comp_iff']
  simp_rw [Function.comp_def, ← mapEnvelopeH_left]
  exact (j.bij a' b).comp (h.left a')

lemma dkEquivalence (j : CollageMap f) (s : X.Birepresentable) (k : PreservesBiuniversal f) :
    TotalKernel.DKEquivalence f := by
  have link {a b} {m : X.EnvelopeFiberH a b} (h : X.Biuniversal m) :
      C.bundled.Isomorphic (f.base.2.obj b) (f.base.1.obj a) :=
    (isomorphicH₀_iff_exists_invertibleClass ..).mpr ⟨_, biuniversal_diag.mp (k h)⟩
  refine ⟨⟨j.left_qff s k, fun c => ?_⟩, ⟨j.right_qff, fun c => ?_⟩, j.quasi⟩
  · rcases j.joint c with h | ⟨b,hb⟩
    · exact h
    · obtain ⟨a, m, h⟩ := s.right b
      exact ⟨a, (link h).symm.trans hb⟩
  · rcases j.joint c with ⟨a,ha⟩ | ⟨b,hb⟩
    · obtain ⟨b, m, h⟩ := s.left a
      exact ⟨b, isomorphicH₀_opp ((link h).trans ha)⟩
    · exact ⟨b, isomorphicH₀_opp hb⟩

lemma post (j : CollageMap f) {g : C ⟶ D} (e : EssSurjH₀ g)
    (h : ∀ b c, (g.map (f.base.2.obj b) c).QuasiIso) :
    CollageMap (f ≫ diag.map g) where
  joint d := by
    obtain ⟨c, l⟩ := e d
    rcases j.joint c with ⟨a,p⟩ | ⟨b,p⟩
    · exact .inl ⟨a, (p.map (quasiFunctor g)).trans l⟩
    · exact .inr ⟨b, (p.map (quasiFunctor g)).trans l⟩
  right_qff b b' := by
    exact WeakEq.comp (C := BigradedDG.Cochain) (f := Grassmann.viaHom f.base.2 b b')
      (g := Grassmann.viaHom g _ _) (j.right_qff b b') (h b' _)
  quasi := by
    rintro ⟨a, b⟩
    change WeakEq (fiberHom _ a b)
    rw [fiberHom_comp]
    exact WeakEq.comp (j.quasi (a, b)) (h b _)

variable {S : Denominators C} {g : C ⟶ D}

lemma post_cell (j : CollageMap f) (h : LocalizingCell S g) (p : S ⊆ universalDenominators f) :
    CollageMap (f ≫ diag.map g) := by
  apply j.post
  · intro d
    obtain ⟨c, rfl⟩ := h.bijective.2 d
    exact ⟨c, .refl _ _⟩
  · intro b
    exact (h.localizesModules.representable_iff _).mpr ((j.local_right_qff b).mono p)

lemma post_loc (j : CollageMap f) (h : Localizes S (ho g)) (p : S ⊆ universalDenominators f) :
    CollageMap (f ≫ diag.map g) := by
  obtain ⟨v, rfl⟩ := S.localizingCell_invert.extend g (invertsDerived_ho.mp h.inverts)
  have w : WeakEq v :=
    CofCategory.sat v (S.localizes_invert.isIso_of_fac h (ho_comp ..).symm)
  rw [Functor.map_comp, ← Category.assoc]
  exact (j.post_cell S.localizingCell_invert p).post w.2 (fun _ => w.1 _)

lemma dkEquivalence_loc (j : CollageMap f) (s : X.Birepresentable)
    (h : Localizes (universalDenominators f) (ho g)) :
    TotalKernel.DKEquivalence (f ≫ diag.map g) :=
  (j.post_loc h (by rfl)).dkEquivalence s ((inverts_universalDenominators f g).mp
      (invertsDerived_ho.mp h.inverts))

theorem criterion (j : CollageMap f) (s : X.Birepresentable) :
    Localizes (universalDenominators f) (ho g) ↔ TotalKernel.DKEquivalence (f ≫ diag.map g) := by
  refine ⟨j.dkEquivalence_loc s, fun p => ?_⟩
  obtain ⟨v, rfl⟩ :=
    (universalDenominators f).localizingCell_invert.extend g
      ((inverts_universalDenominators _ _).mpr p.preservesBiuniversal)
  have w := j.dkEquivalence_loc s (universalDenominators f).localizes_invert
  rw [Functor.map_comp, ← Category.assoc] at p
  have wv : WeakEq v := (WeakEq.right ((weakEq_dk _).mpr w.fst)).mp p.fst
  rw [ho_comp]
  have := wv.isIso
  exact (universalDenominators f).localizes_invert.post _

end CollageMap

end TotalKernel

open MonoidalCategory

namespace TotalKernel
open TotalRepOver

lemma DKEquivalence.comp {X Y Z : TotalKernel} {f : X ⟶ Y} {g : Y ⟶ Z}
    (p : TotalKernel.DKEquivalence f) (q : TotalKernel.DKEquivalence g) : TotalKernel.DKEquivalence
      (f ≫ g) :=
  ⟨WeakEq.comp ((weakEq_dk _).mpr p.fst) ((weakEq_dk _).mpr q.fst),
    WeakEq.comp ((weakEq_dk _).mpr p.snd) ((weakEq_dk _).mpr q.snd), FiberQuasi.comp p.quasi q.quasi⟩

lemma DKEquivalence.tensor {X Y Z W : TotalKernel} {f : X ⟶ Y} {g : Z ⟶ W}
    (p : TotalKernel.DKEquivalence f) (q : TotalKernel.DKEquivalence g) : TotalKernel.DKEquivalence
      (f ⊗ₘ g) :=
  ⟨WeakEq.tensor ((weakEq_dk _).mpr p.fst) ((weakEq_dk _).mpr q.fst),
    WeakEq.tensor ((weakEq_dk _).mpr p.snd) ((weakEq_dk _).mpr q.snd), FiberQuasi.tensor p.quasi q.quasi⟩

end TotalKernel

variable {J : Type} [SmallCategory J] [HasProjections J]
  {K : SplitDiagram J TotalKernel} {A B : SplitDiagram J DG.DGCat}

namespace TotalKernel

abbrev PointwiseCollageMap (f : K ⟶ (SplitDiagram.post J diag).obj A) : Prop :=
  ∀ x, CollageMap (f.app x)

abbrev DkSplit (K : SplitDiagram J TotalKernel) : Prop :=
  ∀ ⦃x y z : J⦄ ⦃p : x ⟶ y⦄ ⦃q : x ⟶ z⦄ (c : Cuts p q),
    TotalKernel.DKEquivalence (K.split c)

open Functor.OplaxMonoidal

private lemma dkEquivalence_of_split (f : K ⟶ (SplitDiagram.post J diag).obj A)
    {x y z : J} {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q)
    {g : A.obj y ⟶ C} {h : A.obj z ⟶ D}
    (s : TotalKernel.DKEquivalence (K.split c))
    (t : TotalKernel.DKEquivalence (f.app y ≫ diag.map g))
    (u : TotalKernel.DKEquivalence (f.app z ≫ diag.map h)) :
    TotalKernel.DKEquivalence (f.app x ≫ diag.map (A.split c ≫ (g ⊗ₘ h))) := by
  have law := f.split c
  rw [SplitDiagram.post_obj_split] at law
  have v := (s.comp (t.tensor u)).comp (dkEquivalence_iso (inv (δ diag C D)))
  rw [← tensorHom_comp_tensorHom, ← Category.assoc (K.split c),
      ← law, Category.assoc, Category.assoc, Category.assoc, δ_natural_assoc,
      IsIso.hom_inv_id, Category.comp_id] at v
  rw [Functor.map_comp]
  exact v

theorem PointwiseCollageMap.admits {f : K ⟶ (SplitDiagram.post J diag).obj A}
    (j : PointwiseCollageMap f) (s : BirepresentableDiagram K) (t : DkSplit K) :
    A.AdmitsLoc (fun x => universalDenominators (f.app x)) where
  blank {x} e := by
    have : IsIso (f.app x) := by
      have : IsIso (f.app x ≫ (((SplitDiagram.post J diag).obj A).unit e).hom) := by
        rw [f.unit]
        infer_instance
      exact IsIso.of_isIso_comp_right _ (((SplitDiagram.post J diag).obj A).unit e).hom
    rintro _ ⟨a, b, m, h, rfl⟩
    rw [Biuniversal.denominator, IsPure.invertible_support]
    exact biuniversal_diag.mp ((dkEquivalence_iso (f.app x)).preservesBiuniversal h)
  active {x y _} hu := by
    let S := universalDenominators (f.app y)
    refine ⟨_, _, S.localizes_invert, ?_⟩
    rw [inverts_universalDenominators, Functor.map_comp]
    have r := f.natural hu
    rw [SplitDiagram.post_obj_map] at r
    rw [← Category.assoc, ← r, Category.assoc]
    exact (s.preservesBiuniversal hu).comp ((j y).dkEquivalence_loc (s.birepresentable _)
        S.localizes_invert).preservesBiuniversal
  split {x y z _ _} c := by
    let S := universalDenominators (f.app y)
    let T := universalDenominators (f.app z)
    exact ⟨_, _, _, _, S.localizes_invert, T.localizes_invert,
      ((j x).criterion (s.birepresentable x)).mpr (dkEquivalence_of_split f c (t c)
        ((j y).dkEquivalence_loc (s.birepresentable _) S.localizes_invert)
        ((j z).dkEquivalence_loc (s.birepresentable _) T.localizes_invert))⟩

theorem PointwiseCollageMap.diagonalize {f : K ⟶ (SplitDiagram.post J diag).obj A}
    (j : PointwiseCollageMap f) (s : BirepresentableDiagram K) (t : DkSplit K) :
    ∃ (T : SplitDiagram J DG.DGCat) (k : K ⟶ T.diagonal.total), ∀ x, TotalKernel.DKEquivalence
      (k.app x) := by
  let : Limits.PreservesColimitsOfShape ℕ (tensor DG.DGCat) := sifted_tensor ..
  obtain ⟨T, g, _, p⟩ := (j.admits s t).realize
  exact ⟨T, SplitDiagram.asDiagonal (f ≫ (SplitDiagram.post J diag).map g),
    fun x => (j x).dkEquivalence_loc (s.birepresentable _) (p x)⟩

end TotalKernel

namespace KernelDiagram

lemma commonModel_of_equiv {X Y : KernelDiagram A B} (g : Y ⟶ X) (h : ∀ x, WeakEq (g.app x))
    {T : SplitDiagram J DG.DGCat} (f : Y.total ⟶ T.diagonal.total) (k : ∀ x,
        TotalKernel.DKEquivalence (f.app x)) :
    Nonempty X.CommonModel := by
  let p : A.zip B ⟶ T.zip T.opp := RepDiagram.baseDiagramMap f
  exact ⟨{
    T := T
    leftMap := p.fst
    rightMap := p.snd.transposeOpp
    weakEq_leftMap := fun x => (k x).fst
    weakEq_rightMap := (SplitDiagram.weakEq_transposeOpp _).mpr fun x => (k x).snd
    resolution := Y
    toOriginal := g
    toDiagonal := RepDiagram.packHom f
    toOriginal_quasi := h
    toDiagonal_quasi := fun x => (k x).quasi
  }⟩

end KernelDiagram

end

end OAI.CategoryTheory.DG

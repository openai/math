module

public import OAI.NumberTheory.Langlands.AG.Separated

/-! # Universally closed morphisms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

variable {A B : CommAlgCat.{0} k} {f : X ⟶ Y} {g : Y ⟶ Z}

instance : BaseStable (k := k) UniversallyClosed where
  base h sq := Relative.base h sq

lemma UniversallyClosed.base {f : X ⟶ Z} (h : UniversallyClosed f)
    {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (sq : IsPullback a b f g) : UniversallyClosed b :=
  BaseStable.base (P := UniversallyClosed) h sq

lemma UniversallyClosed.pb_snd {f : X ⟶ Z} (h : UniversallyClosed f) (g : Y ⟶ Z) :
    UniversallyClosed (pb.snd f g) :=
  h.base (pb.isPullback f g)

lemma UniversallyClosed.pb_fst {f : X ⟶ Z} (h : UniversallyClosed f) (g : Y ⟶ Z) :
    UniversallyClosed (pb.fst g f) :=
  h.base (pb.isPullback g f).flip


lemma HoldsFpqc.isClosedMap (h : HoldsFpqc UniversallyClosed f) : IsClosedMap (ptMap f) := by
  intro S hS
  apply isOpen_compl_iff.mp
  refine h.isOpen ?_
  intro A y hy
  rw [Set.preimage_compl, ← (pb.isPullback ..).flip.pt_image_preimage]
  exact (hy.here _ (hS.preimage (continuous_ptMap _))).isOpen_compl

lemma UniversallyClosed.isClosedMap (h : UniversallyClosed f) : IsClosedMap (ptMap f) :=
  HoldsFpqc.isClosedMap (fun _ _ => FLocal.of_forall fun _ => h.pb_snd _)

lemma UniversallyClosed.isClosed_range (h : UniversallyClosed f) :
    IsClosed (Set.range (ptMap f)) :=
  h.isClosedMap.isClosed_range

lemma HoldsFpqc.base {P : MorProp k} [BaseStable P] {T : Space k} {i : T ⟶ X} {t : T ⟶ Z} {j : Z ⟶ Y}
    (h : HoldsFpqc P f) (sq : IsPullback i t f j) : HoldsFpqc P t := by
  intro A z
  refine (h (j.app z)).mono fun φ hh => ?_
  rw [← j.naturality, ← ofPoint_comp] at hh
  exact BaseStable.factor P (pb.isPullback ..) hh
    ((pb.isPullback ..).paste_horiz sq) (𝟙 _) (Category.id_comp _)

lemma UniversallyClosed.of_local (h : HoldsFpqc UniversallyClosed f) :
    UniversallyClosed f :=
  fun _ _ _ _ _ sq => (h.base sq).isClosedMap

instance : FpqcLocal (k := k) UniversallyClosed where
  mk_local _ := UniversallyClosed.of_local

instance : TargetLocal (k := k) UniversallyClosed where
  mk_local _ h := UniversallyClosed.of_local (fun _ y => (h y).fpqc)

private lemma closed_comp {t : X ⟶ Z} (hf : IsClosedMap (ptMap f))
    (hg : IsClosedMap (ptMap g)) (e : f ≫ g = t) : IsClosedMap (ptMap t) := by
  rw [← e, show ptMap (f ≫ g) = ptMap g ∘ ptMap f from funext (ptMap_comp f g)]
  exact hg.comp hf

lemma UniversallyClosed.comp (hf : UniversallyClosed f) (hg : UniversallyClosed g) :
    UniversallyClosed (f ≫ g) := by
  intro A T i b j sq
  exact closed_comp ((hf.base (sq.of_bot' (pb.isPullback g j))).isClosedMap)
    (hg.test j) ((pb.isPullback g j).lift_snd ..)

private lemma closed_of_comp {t : X ⟶ Z} (ht : IsClosedMap (ptMap t))
    (hf : Function.Surjective (ptMap f)) (e : f ≫ g = t) : IsClosedMap (ptMap g) := by
  intro S hS
  have := ht _ (hS.preimage (continuous_ptMap f))
  rwa [← e, show ptMap (f ≫ g) = ptMap g ∘ ptMap f from funext (ptMap_comp f g),
    Set.image_comp, Set.image_preimage_eq _ hf] at this

lemma UniversallyClosed.of_surjective (h : UniversallyClosed (f ≫ g))
    (hf : Function.Surjective (ptMap f)) : UniversallyClosed g := by
  intro A T i b j sq
  refine closed_of_comp (h ((pb.isPullback f i).paste_vert sq)) (f := pb.snd f i) ?_ rfl
  intro t
  change t ∈ Set.range _
  rw [(pb.isPullback f i).flip.range_ptMap]
  exact hf _

lemma closed_ptMap_spec (φ : A ⟶ B) :
    IsClosedMap (ptMap (Spec.map φ)) ↔ IsClosedMap (primeMap φ) := by
  constructor
  · intro h
    rw [show primeMap φ = ptSpec A ∘ ptMap (Spec.map φ) ∘ (ptSpec B).symm by
      ext1; simp [ptSpec_ptMap]]
    exact (ptSpec A).isClosedMap.comp (h.comp (ptSpec B).symm.isClosedMap)
  · intro h
    rw [show ptMap (Spec.map φ) = (ptSpec A).symm ∘ primeMap φ ∘ ptSpec B by
      ext1; apply (ptSpec A).injective; simp [ptSpec_ptMap]]
    exact (ptSpec A).symm.isClosedMap.comp (h.comp (ptSpec B).isClosedMap)

lemma IntegralMap.universallyClosed (h : IntegralMap f) : UniversallyClosed f := by
  intro A T i b j sq
  obtain ⟨B, ⟨e⟩⟩ := h.affine sq
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (e.hom ≫ b)
  have hi : IntegralMap (Spec.map φ) := hφ.symm ▸
    (show IntegralMap e.hom from .of_isIso _).comp (h.base sq)
  exact closed_of_comp ((closed_ptMap_spec φ).mpr
    (PrimeSpectrum.isClosedMap_comap_of_isIntegral _ hi.spec))
    (fun p => ⟨ptMap e.inv p, ptMap_hom_inv _ _⟩) hφ.symm

lemma FiniteMap.universallyClosed (h : FiniteMap f) : UniversallyClosed f :=
  h.integralMap.universallyClosed

lemma ClosedImm.universallyClosed (h : ClosedImm f) : UniversallyClosed f :=
  h.finiteMap.universallyClosed

instance : CompStable (k := k) UniversallyClosed where
  id _ := ClosedImm.universallyClosed (.of_isIso _)
  comp := UniversallyClosed.comp

lemma UniversallyClosed.of_comp (h : UniversallyClosed (f ≫ g)) (hg : Separated g) :
    UniversallyClosed f :=
  Diag.cancel UniversallyClosed h hg.diagonal.universallyClosed

lemma ClosedImm.mono (h : ClosedImm f) : Mono f := by
  rw [Space.mono_iff_injective]
  intro A x y e
  let j := ofPoint (f.app x)
  obtain ⟨B, φ, i, sq⟩ := h.affine.exists_sq j
  obtain ⟨a, ha, ha'⟩ := sq.exists_app x (𝟙 A) (ofPoint_id _).symm
  obtain ⟨b, hb, hb'⟩ := sq.exists_app y (𝟙 A) (e.symm.trans (ofPoint_id _).symm)
  have e' : φ ≫ a = φ ≫ b := ha'.trans hb'.symm
  have : a = b := by
    apply CommAlgCat.hom_ext
    ext t
    obtain ⟨r, rfl⟩ := h.ring sq t
    exact congrArg (fun g : A ⟶ A => g r) e'
  rw [← ha, ← hb, this]

lemma ClosedImm.pt (h : ClosedImm f) : Topology.IsClosedEmbedding (ptMap f) := by
  have := h.mono
  exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_ptMap f) (injective_ptMap f) h.universallyClosed.isClosedMap

end OAI.NumberTheory.Langlands.AG

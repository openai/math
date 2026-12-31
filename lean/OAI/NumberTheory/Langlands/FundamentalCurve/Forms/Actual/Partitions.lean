module

public import OAI.NumberTheory.Langlands.AG.Partition

/-!
# Finite partitions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG Space

variable {k : Type} [CommRing k] {R : CommAlgCat.{0} k}
  {ι : Type} {S : ι → CommAlgCat.{0} k} (f : ∀ i, R ⟶ S i)

lemma point_bij (X : Space k) [Zariski X]
    (h : OpenPartition (fun i => Spec.map (f i))) :
    Function.Bijective (fun x => fun i => X.map (f i) x) := by
  constructor
  · intro x y he
    apply (pointEquiv X R).injective
    refine h.joint.hom_ext fun i => ?_
    change _ ≫ ofPoint x = _ ≫ ofPoint y
    rw [← ofPoint_map, ← ofPoint_map, show X.map _ x = X.map (f i) y from congrFun he i]
  · intro y
    obtain ⟨t, ht⟩ := h.exists_desc (fun i => ofPoint (y i))
    refine ⟨t.app (𝟙 _), ?_⟩
    funext i
    apply (pointEquiv X (S i)).injective
    change ofPoint (X.map _ _) = ofPoint _
    rw [ofPoint_map, ofPoint_app_id, ht]

open OpenPartition

def piHom : R ⟶ piAlg S := CommAlgCat.ofHom (AlgHom.pi (fun i => (f i).hom))

lemma ring_bij (h : OpenPartition (fun i => Spec.map (f i))) :
    Function.Bijective (fun r : R => fun i => f i r) := by
  obtain ⟨g, hg⟩ := (point_bij f (Spec (piAlg S)) h).2 (eval S)
  change piAlg S ⟶ R at g
  have hf (i) : g ≫ f i = eval S i := congrFun hg i
  have hid : piHom f ≫ g = 𝟙 _ := by
    apply (point_bij f (Spec R) h).1
    funext i
    change (_ ≫ g) ≫ f i = 𝟙 _ ≫ f i
    rw [Category.assoc, hf]
    rfl
  change Function.Bijective (piHom f)
  refine Function.bijective_iff_has_inverse.mpr ⟨g, ?_, ?_⟩
  · intro r
    exact ConcreteCategory.congr_hom hid r
  · intro s
    exact funext fun i => ConcreteCategory.congr_hom (hf i) s

lemma point_bij_of_ring [Finite ι] (X : Space k) [Zariski X]
    (h : Function.Bijective (fun r : R => fun i => f i r)) :
    Function.Bijective (fun x => fun i => X.map (f i) x) := by
  have : IsIso (piHom f) := by
    let e := AlgEquiv.ofBijective (piHom f).hom h
    refine ⟨CommAlgCat.ofHom e.symm.toAlgHom, ?_, ?_⟩
    · exact CommAlgCat.hom_ext (AlgHom.ext (fun x => e.symm_apply_apply x))
    · exact CommAlgCat.hom_ext (AlgHom.ext (fun x => e.apply_symm_apply x))
  have u : Function.Bijective (X.map (piHom f)) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨X.map (inv (piHom f)), fun x => ?_, fun y => ?_⟩ <;> simp [← map_comp]
  have p := (point_bij _ X (specPi S)).comp u
  have eq : (fun x => fun i => X.map (f i) x) =
      (fun y => fun i => X.map (eval S i) y) ∘ X.map (piHom f) := by
    funext x i
    exact X.map_comp (piHom f) (eval S i) x
  rwa [eq]

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.Extra
public import OAI.NumberTheory.Langlands.AG.Smooth
public import OAI.NumberTheory.Langlands.AG.IntegralChart

/-!
# Single affine étale covers for Rooms
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Dormant.Sleep

open Space

variable {k : Type} [Field k]
variable {X Y : Space k} {A B : CommAlgCat.{0} k}

variable (k) in
class AtlasInput : Prop where
  affine (U : Space k) [QcSepScheme U] :
    ∃ (A : CommAlgCat.{0} k) (a : Spec A ⟶ U), Etale a ∧ FpqcSurj a
  through {X : Space k} {A B : CommAlgCat.{0} k} {x : X A} {y : X B}
    (hx : Flat (ofPoint x)) (h : FpqcSurj (ofPoint x)) (hy : Flat (ofPoint y)) :
    ∃ c : FlatCover B, ∀ i, ∃ φ : A ⟶ c.B i,
      φ.hom.toRingHom.Flat ∧ X.map φ x = X.map (c.f i) y

/-- A single affine atlas which is étale, reduced, and charted. -/
structure Moon (x : X A) : Prop where
  et : Etale (ofPoint x)
  surj : FpqcSurj (ofPoint x)
  chart : Charted (Spec A)

variable {x : X A}

lemma Moon.flat (h : Moon x) : Flat (ofPoint x) := h.et.smooth.flat

lemma Moon.dense (h : Moon x) {s : Set X.Pt} (d : Dense s) :
    Dense (point x ⁻¹' s) := by
  apply d.preimage
  have e : point x = ptMap (ofPoint x) ∘ (ptSpec A).symm := by
    funext p
    rw [Function.comp_apply,ptMap_ofPoint,Homeomorph.apply_symm_apply]
  rw [e]
  exact (h.flat.isOpenMap h.et.smooth.locallyFinitePresentation).comp
    (ptSpec A).symm.isOpenMap

lemma fpqcSurj {f : X ⟶ Y} (e : Etale f) (s : Function.Surjective (ptMap f)) :
    FpqcSurj f := by
  have h : FpqcJoint (fun _ : Unit => f) :=
    .of_flat_lfp (fun _ => e.smooth.flat) (fun _ => e.smooth.locallyFinitePresentation)
      (fun p => ⟨(),s p⟩)
  intro A y
  apply (h y).mono
  rintro _ _ ⟨_,x,eq⟩
  exact ⟨x,eq⟩

variable [ChartedAPI k]

lemma Moon.reduced (h : Moon x) : IsReduced A :=
  reduced_spec_iff.mp h.chart.reduced

variable [AtlasInput k] [ChartedExtra k]

lemma moon (h : Charted X) : ∃ A, ∃ x : X A, Moon x := by
  obtain ⟨U,a,c,s⟩ := h.atlas
  have := c.domain.qcSepScheme
  obtain ⟨A,i,e,w⟩ := AtlasInput.affine U
  refine ⟨_, (i ≫ a).app (𝟙 A), ⟨?_,?_,?_⟩⟩
  · rw [ofPoint_app_id]; exact e.comp c.etale
  · rw [ofPoint_app_id]; exact w.comp (fpqcSurj c.etale s)
  · exact (c.domain.etale_affine e (IsAffine.spec _)).charted

lemma moon_over (h : Charted X) (d : Charted Y) (f : X ⟶ Y)
    {y : Y A} (m : Moon y) :
    ∃ B, ∃ x : X B, Moon x ∧ ∃ φ : A ⟶ B, Y.map φ y = f.app x := by
  obtain ⟨_,z,r⟩ := moon (h.pb m.chart d f (ofPoint y))
  have q := (pb.isPullback f (ofPoint y)).flip
  exact ⟨_,(pb.fst ..).app z,⟨r.et.comp (m.et.base q),r.surj.comp (m.surj.base q),r.chart⟩,
    z.1.2,z.2.symm⟩

end OAI.NumberTheory.Langlands.AG.Dormant.Sleep

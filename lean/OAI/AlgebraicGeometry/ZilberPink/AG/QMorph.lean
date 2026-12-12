module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Morph

/-!
# Morphisms on qbar forms
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y Z : Type} [Var X] [Var Y] [Var Z] [QForm X] [QForm Y] [QForm Z]

lemma qpoints_val (x : X) : (qpoints X x).val = (qcart X).hom.pt (points X x).val := rfl

lemma qpoints_qconj (σ : QGal) (x : X) :
    (qpoints X (qconj σ x)).val = (qpoints X x).val.map σ.toAlgHom.toRingHom := by
  simp only [qconj, Equiv.apply_symm_apply]
  rfl

@[simp] lemma qconj_one (x : X) : qconj 1 x = x := by
  apply (qpoints X).injective
  exact Subtype.ext ((qpoints_qconj 1 x).trans (Scheme.pt.map_id _))

lemma qconj_mul (σ τ : QGal) (x : X) : qconj (σ * τ) x = qconj σ (qconj τ x) := by
  apply (qpoints X).injective
  apply Subtype.ext
  rw [qpoints_qconj, qpoints_qconj, qpoints_qconj, Scheme.pt.map_map]
  rfl

@[simp] lemma qconj_inv_qconj (σ : QGal) (x : X) : qconj σ⁻¹ (qconj σ x) = x := by
  rw [← qconj_mul, inv_mul_cancel, qconj_one]

@[simp] lemma qconj_qconj_inv (σ : QGal) (x : X) : qconj σ (qconj σ⁻¹ x) = x := by
  rw [← qconj_mul, mul_inv_cancel, qconj_one]

def qconjEquiv (σ : QGal) : X ≃ X :=
  ⟨qconj σ, qconj σ⁻¹, qconj_inv_qconj σ, qconj_qconj_inv σ⟩

lemma qconj_bijective (σ : QGal) : Function.Bijective (qconj (X := X) σ) :=
  (qconjEquiv σ).bijective

/-- Point map of a `qmodel` morphism. -/
def qonPts (a : qmodel X ⟶ qmodel Y) (x : X) : Y :=
  (qpoints Y).symm (a.pt (qpoints X x))

lemma pt_qpoints (a : qmodel X ⟶ qmodel Y) (x : X) :
    a.pt (qpoints X x) = qpoints Y (qonPts a x) :=
  ((qpoints Y).apply_symm_apply _).symm

@[fun_prop] lemma qmorph_qonPts (a : qmodel X ⟶ qmodel Y) : QMorph (qonPts a) :=
  ⟨a, pt_qpoints a⟩

@[simp] lemma qonPts_id (x : X) : qonPts (𝟙 _) x = x := by simp [qonPts]

@[simp] lemma qonPts_comp (a : qmodel X ⟶ qmodel Y) (b : qmodel Y ⟶ qmodel Z) (x : X) :
    qonPts (a ≫ b) x = qonPts b (qonPts a x) := by simp [qonPts]

lemma pt_qpoints_comm {a : model X ⟶ model Y} {b : qmodel X ⟶ qmodel Y}
    (h : (qcart X).Comm (qcart Y) a b) (x : X) :
    b.pt (qpoints X x) = qpoints Y (onPts a x) := by
  simpa only [pt_points,qpoints,Equiv.trans_apply] using (h.rat_pt (points X x)).symm

lemma qonPts_comm {a : model X ⟶ model Y} {b : qmodel X ⟶ qmodel Y}
    (h : (qcart X).Comm (qcart Y) a b) :
    qonPts b = onPts a :=
  funext fun x => (qpoints Y).injective (by rw [← pt_qpoints, pt_qpoints_comm h])

variable {f : X → Y} {g : Y → Z}

namespace QMorph

def arrow (h : QMorph f) : qmodel X ⟶ qmodel Y := h.choose

@[simp] lemma arrow_qpoints (h : QMorph f) (x : X) :
    h.arrow.pt (qpoints X x) = qpoints Y (f x) := h.choose_spec x

@[simp] lemma qonPts_arrow (h : QMorph f) : qonPts h.arrow = f := by ext; simp [qonPts]

lemma congr (h : QMorph f) {f' : X → Y} (he : ∀ x, f x = f' x) : QMorph f' :=
  funext he ▸ h

lemma morph (h : QMorph f) : Morph f := by
  rw [← h.qonPts_arrow, qonPts_comm ((qcart X).comm_liftMap (qcart Y) _)]
  exact morph_onPts _

lemma comm (h : QMorph f) :
    (qcart X).Comm (qcart Y) h.morph.arrow h.arrow := by
  have k := (qcart X).comm_liftMap (qcart Y) h.arrow
  rwa [show h.morph.arrow = (qcart X).liftMap (qcart Y) h.arrow from
    onPts_injective (by rw [Morph.onPts_arrow, ← qonPts_comm k, qonPts_arrow])]

lemma qconj_apply (h : QMorph f) (σ : QGal) (x : X) : qconj σ (f x) = f (qconj σ x) := by
  apply (qpoints Y).injective
  apply Subtype.ext
  rw [qpoints_qconj, ← h.arrow_qpoints, ← h.arrow_qpoints, SFT.pt_val, SFT.pt_val,
    qpoints_qconj, Scheme.pt.pt_map]

lemma map_qpt (h : QMorph f) {x : X} (hx : QPt x) : QPt (f x) :=
  fun σ => by rw [h.qconj_apply, hx]

@[fun_prop] lemma id : QMorph (fun x : X => x) := ⟨𝟙 _, fun _ => SFT.pt_id _⟩

@[fun_prop] lemma comp (hg : QMorph g) (hf : QMorph f) : QMorph (fun x => g (f x)) :=
  ⟨hf.arrow ≫ hg.arrow, fun _ => by rw [SFT.pt_comp, arrow_qpoints, arrow_qpoints]⟩

end QMorph

variable {ι : Sort*} {s s₁ s₂ : Set X} {t : Set Y}

lemma Defined.qconj_mem_iff (h : Defined s) (σ : QGal) {x : X} :
    qconj σ x ∈ s ↔ x ∈ s :=
  ⟨fun a => by simpa using h (σ⁻¹) a, fun a => h σ a⟩

lemma Defined.qconj_image (h : Defined s) (σ : QGal) : qconj σ '' s = s :=
  le_antisymm (image_subset_iff.mpr (h σ))
    (fun x hx => ⟨_, h _ hx, qconj_qconj_inv σ x⟩)

lemma Defined.preimage (ht : Defined t) (hf : QMorph f) : Defined (f ⁻¹' t) := by
  intro σ x hx
  rwa [mem_preimage, ← hf.qconj_apply, ht.qconj_mem_iff]

lemma Defined.image (hs : Defined s) (hf : QMorph f) : Defined (f '' s) := by
  rintro σ _ ⟨x,hx,rfl⟩
  exact ⟨_, hs σ hx, (hf.qconj_apply σ x).symm⟩

lemma defined_empty : Defined (∅ : Set X) := fun _ => mapsTo_empty _ _

lemma defined_univ : Defined (univ : Set X) := fun _ => mapsTo_univ _ _

lemma Defined.union (h₁ : Defined s₁) (h₂ : Defined s₂) : Defined (s₁ ∪ s₂) :=
  fun σ => (h₁ σ).union_union (h₂ σ)

lemma Defined.inter (h₁ : Defined s₁) (h₂ : Defined s₂) : Defined (s₁ ∩ s₂) :=
  fun σ => (h₁ σ).inter_inter (h₂ σ)

lemma Defined.compl (h : Defined s) : Defined sᶜ :=
  fun σ _ hx hx' => hx ((h.qconj_mem_iff σ).mp hx')

lemma Defined.sdiff (h₁ : Defined s₁) (h₂ : Defined s₂) : Defined (s₁ \ s₂) :=
  h₁.inter h₂.compl

lemma defined_iUnion {g : ι → Set X} (h : ∀ i, Defined (g i)) : Defined (⋃ i, g i) :=
  fun σ _ hx => mem_iUnion.mpr (by obtain ⟨i,hi⟩ := mem_iUnion.mp hx; exact ⟨i,h i σ hi⟩)

lemma defined_iInter {g : ι → Set X} (h : ∀ i, Defined (g i)) : Defined (⋂ i, g i) :=
  fun σ _ hx => mem_iInter.mpr fun i => h i σ (mem_iInter.mp hx i)

lemma defined_singleton {x : X} : Defined ({x} : Set X) ↔ QPt x :=
  ⟨fun h σ => h σ (mem_singleton x), fun h σ y hy => show qconj σ y = x by rw [mem_singleton_iff.mp hy, h]⟩

end OAI.AlgebraicGeometry.ZilberPink.AG

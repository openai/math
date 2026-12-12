module

public import OAI.AlgebraicGeometry.ZilberPink.AG.AffineEmbed
public import OAI.AlgebraicGeometry.ZilberPink.AG.Scalar

/-!
# Principal opens and equations on affine varieties
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X : Type} [Var X] {s : Set X} {x : X}

def nz (f : X → ℂ) : Set X := {x | f x ≠ 0}

omit [Var X] in
@[simp] lemma mem_nz {f : X → ℂ} : x ∈ nz f ↔ f x ≠ 0 := Iff.rfl

lemma Morph.zo_nz {f : X → ℂ} (hf : Morph f) : ZO (nz f) :=
  zc_singleton.compl.preimage hf

lemma QMorph.defined_nz [QForm X] {f : X → ℂ} (hf : QMorph f) : Defined (nz f) :=
  (defined_singleton.mpr (show QPt (0 : ℂ) by intro; simp)).compl.preimage hf

lemma ZO.exists_nz [IsAffine (model X).X] (hs : ZO s) (hx : x ∈ s) :
    ∃ f, Morph f ∧ x ∈ nz f ∧ nz f ⊆ s := by
  obtain ⟨U,hU,rfl⟩ := hs
  let V : (model X).X.Opens := ⟨U,hU⟩
  obtain ⟨r,hr,hx'⟩ := (isAffineOpen_top _).exists_basicOpen_le
    (⟨supp x,hx⟩ : V) trivial
  exact ⟨_,morph_valΓ r,(supp_mem_basicOpen ..).mp hx',
    fun _ hy => hr ((supp_mem_basicOpen ..).mpr hy)⟩

variable [QForm X] in
@[simp] lemma qsupp_mem_basicOpen (s : Γ((qmodel X).X, ⊤)) (x : X) :
    qsupp x ∈ (qmodel X).X.basicOpen s ↔ qvalΓ x s ≠ 0 :=
  ((qpoints X x).val.support_basicOpen_iff_evalΓ s).trans isUnit_iff_ne_zero

lemma ZO.exists_nz_q [QForm X] [IsAffine (qmodel X).X] (hs : ZO s) (d : Defined s)
    (hx : x ∈ s) : ∃ f, QMorph f ∧ x ∈ nz f ∧ nz f ⊆ s := by
  let V : (qmodel X).X.Opens := ⟨_,hs.qsch_open d⟩
  obtain ⟨r,hr,hx'⟩ := (isAffineOpen_top _).exists_basicOpen_le
    (⟨qsupp x,d.mem_qsch.mpr hx⟩ : V) trivial
  exact ⟨_,qmorph_qvalΓ r,(qsupp_mem_basicOpen ..).mp hx',
    fun _ hy => d.mem_qsch.mp (hr ((qsupp_mem_basicOpen ..).mpr hy))⟩

section
attribute [local instance high] zar

lemma finite_equations {I : Type*} (f : I → X → ℂ) (hf : ∀ i, Morph (f i))
    (h : ∀ x ∉ s, ∃ i, f i x ≠ 0 ∧ ∀ y ∈ s, f i y = 0) :
    ∃ S : Finset I, s = {x | ∀ i ∈ S, f i x = 0} := by
  classical
  let a := {i : I | ∀ y ∈ s, f i y = 0}
  obtain ⟨t,ht⟩ := (TopologicalSpace.NoetherianSpace.isCompact sᶜ).elim_finite_subcover
    (fun i : a => nz (f i)) (fun i => (hf _).zo_nz)
    (fun x hx => mem_iUnion.mpr (by
      obtain ⟨i,hx,hi⟩ := h x hx; exact ⟨⟨i,hi⟩,hx⟩))
  refine ⟨t.image Subtype.val, Set.ext (fun x => ⟨?_,?_⟩)⟩
  · intro hx i hi
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hi
    exact i.property x hx
  · intro hx
    by_contra hn
    obtain ⟨i,hi,hix⟩ := mem_iUnion₂.mp (ht hn)
    exact hix (hx i (Finset.mem_image_of_mem _ hi))

end

variable {ι : Type} [Finite ι] {f : X → ι → ℂ}

lemma Imm.sep_poly (i : Imm f) (hs : ZC s) (hx : x ∉ s) :
    ∃ p : MvPolynomial ι ℂ, MvPolynomial.eval (f x) p ≠ 0 ∧ ∀ y ∈ s, MvPolynomial.eval (f y) p = 0 := by
  have hfx : f x ∈ (zcl (f '' s))ᶜ := by
    rw [mem_compl_iff, ← mem_preimage, i.preimage_zcl_image, hs.zcl_eq]
    exact hx
  obtain ⟨g,hg,hx,h⟩ := zc_zcl.compl.exists_nz hfx
  obtain ⟨p,hp⟩ := hg.exists_poly (f := fun z => z) ClosedImm.id
  exact ⟨p,by rw [hp]; exact hx, fun y hy => by
    rw [hp]; by_contra hn; exact h hn (subset_zcl ⟨_,hy,rfl⟩)⟩

lemma ZC.equations (hs : ZC s) (i : Imm f) :
    ∃ P : Finset (MvPolynomial ι ℂ), s = {x | ∀ p ∈ P, MvPolynomial.eval (f x) p = 0} :=
  finite_equations _ (fun p => Morph.mvPolynomial_eval i.morph.apply p) (fun _ => i.sep_poly hs)

lemma zc_eqns {P : Set (MvPolynomial ι ℂ)} (hf : Morph f) :
    ZC {x | ∀ p ∈ P, MvPolynomial.eval (f x) p = 0} := by
  simp_rw [ofPred_forall]
  exact zc_iInter (fun p => zc_iInter (fun _ =>
    zc_singleton.preimage (Morph.mvPolynomial_eval hf.apply p)))

variable [QForm X]

lemma Imm.sep_poly_q (i : Imm f) (hf : QMorph f) (hs : ZC s) (d : Defined s) (hx : x ∉ s) :
    ∃ p : MvPolynomial ι qbar, MvPolynomial.aeval (f x) p ≠ 0 ∧ ∀ y ∈ s, MvPolynomial.aeval (f y) p = 0 := by
  have hfx : f x ∈ (zcl (f '' s))ᶜ := by
    rw [mem_compl_iff, ← mem_preimage, i.preimage_zcl_image, hs.zcl_eq]
    exact hx
  obtain ⟨g,hg,hx,h⟩ := zc_zcl.compl.exists_nz_q (d.image hf).zcl.compl hfx
  obtain ⟨p,hp⟩ := hg.exists_poly (f := fun z => z) QMorph.id ClosedImm.id
  exact ⟨p,by rw [hp]; exact hx, fun y hy => by
    rw [hp]; by_contra hn; exact h hn (subset_zcl ⟨_,hy,rfl⟩)⟩

lemma ZC.equations_q (hs : ZC s) (d : Defined s) (i : Imm f) (hf : QMorph f) :
    ∃ P : Finset (MvPolynomial ι qbar), s = {x | ∀ p ∈ P, MvPolynomial.aeval (f x) p = 0} :=
  finite_equations _ (fun p => Morph.aeval i.morph.apply p) (fun _ => i.sep_poly_q hf hs d)

lemma defined_eqns {P : Set (MvPolynomial ι qbar)} (hf : QMorph f) :
    Defined {x | ∀ p ∈ P, MvPolynomial.aeval (f x) p = 0} := by
  simp_rw [ofPred_forall]
  have d := defined_singleton.mpr (show QPt (0 : ℂ) by intro; simp)
  exact defined_iInter (fun p => defined_iInter (fun _ => d.preimage (QMorph.aeval hf.apply p)))

end OAI.AlgebraicGeometry.ZilberPink.AG

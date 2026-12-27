module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Zoom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.FiberWindow

/-!
Ribbons (lands finite over a relative projective line)
and lifting from geometric fibers, locally on the base, of
roots in Pic and clopens.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Moon
open Land

/-! ### Clopens -/

namespace RibbonAux

open Set TopologicalSpace

variable {X : Scheme.{0}}

lemma clopen_basic {s : Γ(X, ⊤)} (h : IsIdempotentElem s) :
    IsClopen (X.basicOpen s : Set X) := by
  have h₁ : X.basicOpen s ⊓ X.basicOpen (1-s) = ⊥ := by
    rw [← Scheme.basicOpen_mul, mul_sub, mul_one, h.eq, sub_self, Scheme.basicOpen_zero]
  have h₂ : ⊤ ≤ X.basicOpen s ⊔ X.basicOpen (1-s) := by
    simpa using X.basicOpen_add_le s (1-s)
  have hc : (X.basicOpen s : Set X)ᶜ = X.basicOpen (1-s) := by
    ext x
    constructor
    · exact fun hx => (show _ ∨ _ from h₂ (show x ∈ (⊤ : X.Opens) from trivial)).resolve_left hx
    · intro hx hx'
      exact (show x ∈ (⊥ : X.Opens) from h₁ ▸ ⟨hx', hx⟩)
  exact ⟨isOpen_compl_iff.mp (hc ▸ (X.basicOpen (1-s)).isOpen), (X.basicOpen s).isOpen⟩

lemma exists_idem {U : Set X} (h : IsClopen U) :
    ∃ s : Γ(X, ⊤), IsIdempotentElem s ∧ (X.basicOpen s : Set X) = U := by
  let O : Bool → X.Opens := fun b =>
    cond b ⟨U, h.isOpen⟩ ⟨Uᶜ, h.compl.isOpen⟩
  have hO : (⊤ : X.Opens) ≤ ⨆ b, O b := by
    intro x _
    by_cases hx : x ∈ U
    · exact le_iSup O true hx
    · exact le_iSup O false hx
  let i (b) : O b ⟶ ⊤ := homOfLE le_top
  let v (b) : Γ(X, O b) := cond b 1 0
  have hh : TopCat.Presheaf.IsCompatible X.presheaf O v := by
    intro a b
    by_cases he : a = b
    · subst b; rfl
    have hi : O a ⊓ O b = ⊥ := by
      cases a <;> cases b <;> simp [O] at *
    have : Subsingleton Γ(X, O a ⊓ O b) := by rw [hi]; infer_instance
    exact Subsingleton.elim ..
  obtain ⟨s, hs, huniq⟩ := X.sheaf.existsUnique_gluing' O ⊤ i hO v hh
  change Γ(X, ⊤) at s
  change ∀ b, X.presheaf.map (i b).op s = v b at hs
  refine ⟨s, huniq _ ?_, ?_⟩
  · intro b
    change X.presheaf.map (i b).op (s*s) = v b
    rw [map_mul, hs]
    cases b <;> simp [v]
  · have eqn (b) : O b ⊓ X.basicOpen s = X.basicOpen (v b) := by
      rw [← hs, Scheme.basicOpen_res]
    ext x
    constructor
    · intro hx
      by_contra hn
      have h' : x ∈ O false ⊓ X.basicOpen s := ⟨hn, hx⟩
      rw [eqn, show v false = 0 from rfl, Scheme.basicOpen_zero] at h'
      exact h'
    · intro hx
      have h' : x ∈ O true ⊓ X.basicOpen s := by
        rw [eqn, show v true = 1 from rfl, Scheme.basicOpen_one]
        exact hx
      exact h'.2

end RibbonAux

/-! ### Ribbons

"Ribbon" here is just our shorthand for this class of relative curves.
Not the specialized sense of a double structure on a curve.
-/

variable {X Y Z W : Land} {f : X ⟶ Y}

/-- Finite over a relative projective line. -/
def Ribbon (f : X ⟶ Y) : Prop :=
  ∃ (Z : Land) (i : X ⟶ Z) (g : Z ⟶ Y), FinMap i ∧ IsP g ∧ i ≫ g = f

lemma IsP.ribbon (h : IsP f) : Ribbon f :=
  ⟨X, 𝟙 X, f, FinMap.id _, h, rfl⟩

namespace Ribbon

lemma proper (h : Ribbon f) : Proper f := by
  obtain ⟨_, _, _, hi, hg, rfl⟩ := h
  exact hi.proper.comp hg.proper

lemma ft (h : Ribbon f) : Ft f := h.proper.ft

lemma bc (h : Ribbon f) {a : Z ⟶ X} {b : Z ⟶ W} {x : W ⟶ Y}
    (hp : PB a b f x) : Ribbon b := by
  obtain ⟨_, i, g, hi, hg, rfl⟩ := h
  obtain ⟨V, c, g₁, h₁⟩ := hg.ft.pb x
  obtain ⟨d, hd, rfl⟩ := h₁.exists_lift (a ≫ i) b (by rw [Category.assoc, hp.w])
  exact ⟨V, d, g₁, hi.bc (PB.of_bot hp hd.symm h₁), hg.bc h₁, rfl⟩

lemma finiteP {R : Type} [CommRing R] [IsNoetherianRing R] [Countable R]
    {f : X ⟶ spec R} (h : Ribbon f) : f.view.FiniteP := by
  obtain ⟨_, i, g, hi, ⟨z, hz⟩, e⟩ := h
  have fi := (prop_viewMap (@IsFinite) i e).mpr hi
  have zi := (Common.Sch.isIso_scheme_iff _).mpr hz.zoom_iso
  refine ⟨i.viewMap e ≫ g.zoom z, ?_⟩
  rw [Common.Sch.scheme_comp, Over.comp_left]
  infer_instance

variable {k : Type} [Field k] [Countable k]

/-- Locate a point in an affine spec open. -/
lemma aff (x : spec k ⟶ Y) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsNoetherianRing R) (_ : Countable R)
      (b : spec R ⟶ Y) (d : spec k ⟶ spec R), Op b ∧ d ≫ b = x := by
  obtain ⟨U, hx, hU, hcnt⟩ := Y.modest (x.scm (IsLocalRing.closedPoint k))
  let b := hU.isoSpec.inv ≫ U.ι
  have : IsOpenImmersion b := by unfold b; infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian b
  have : IsNoetherianRing Γ(Y.scm, U) :=
    (isLocallyNoetherian_Spec (R := .of _)).mp this
  have hmem : Set.range x.scm ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    have : t = IsLocalRing.closedPoint k :=
      @Subsingleton.elim (Spec (.of k)) _ _ _
    rwa [this]
  let d := IsOpenImmersion.lift U.ι x.scm hmem ≫ hU.isoSpec.hom
  refine ⟨_, _, this, hcnt, arrow b, arrow d, ?_, arrow_ext ?_⟩
  · unfold Op; rw [arrow_scm]; exact ‹IsOpenImmersion b›
  rw [comp_scm, arrow_scm, arrow_scm]
  unfold b d
  rw [Category.assoc, Iso.hom_inv_id_assoc, IsOpenImmersion.lift_fac]

variable [IsAlgClosed k] {i : Z ⟶ X} {g : Z ⟶ spec k} {x : spec k ⟶ Y}

/-- Lift a given root in Pic to an étale neighborhood. -/
lemma root (h : Ribbon f) (hp : PB i g f x) (m : ℕ) (hm : IsUnit (m : k))
    (L : X.Pic) (N : Z.Pic) (he : m • N = i.pic L) :
    ∃ (Y₁ X₁ : Land) (a : X₁ ⟶ X) (f₁ : X₁ ⟶ Y₁) (b : Y₁ ⟶ Y)
      (d : spec k ⟶ Y₁) (r : Z ⟶ X₁), Et b ∧ PB a f₁ f b ∧ PB r g f₁ d ∧
      d ≫ b = x ∧ r ≫ a = i ∧
      ∃ M : X₁.Pic, m • M = a.pic L ∧ r.pic M = N := by
  obtain ⟨R, _, _, _, b, d, hb, rfl⟩ := aff x
  obtain ⟨_, a, _, _, h₁, h₂, rfl⟩ := AffineLift.factor hp d b rfl hb.et
  obtain ⟨_, _, a', _, b', _, _, hb', h₁', h₂', rfl, rfl, M, hM, e⟩ :=
    AffineLift.root (h.bc h₁).finiteP h₂ m hm (a.pic L) N (by rw [pic_pic, he])
  exact ⟨_, _, a' ≫ a, _, b' ≫ b, _, _, hb'.comp hb.et, h₁'.paste_horiz h₁, h₂',
    rfl, rfl, M, by rw [hM, pic_pic], e⟩

lemma idem (h : Ribbon f) (hp : PB i g f x) (s : Z.Sec) (hs : IsIdempotentElem s) :
    ∃ (Y₁ X₁ : Land) (a : X₁ ⟶ X) (f₁ : X₁ ⟶ Y₁) (b : Y₁ ⟶ Y)
      (d : spec k ⟶ Y₁) (r : Z ⟶ X₁), Et b ∧ PB a f₁ f b ∧ PB r g f₁ d ∧
      d ≫ b = x ∧ r ≫ a = i ∧
      ∃ t : X₁.Sec, IsIdempotentElem t ∧ r.res t = s := by
  obtain ⟨R, _, _, _, b, d, hb, rfl⟩ := aff x
  obtain ⟨_, a, _, _, h₁, h₂, rfl⟩ := AffineLift.factor hp d b rfl hb.et
  obtain ⟨_, _, a', _, b', _, _, hb', h₁', h₂', rfl, rfl, t⟩ :=
    AffineLift.idem (h.bc h₁).finiteP h₂ s hs
  exact ⟨_, _, a' ≫ a, _, b' ≫ b, _, _, hb'.comp hb.et, h₁'.paste_horiz h₁, h₂', rfl, rfl, t⟩

/-- Spread out a clopen to an étale neighborhood. -/
lemma clopen (h : Ribbon f) (hp : PB i g f x) (U : Set Z.scm) (hU : IsClopen U) :
    ∃ (Y₁ X₁ : Land) (a : X₁ ⟶ X) (f₁ : X₁ ⟶ Y₁) (b : Y₁ ⟶ Y)
      (d : spec k ⟶ Y₁) (r : Z ⟶ X₁), Et b ∧ PB a f₁ f b ∧ PB r g f₁ d ∧
      d ≫ b = x ∧ r ≫ a = i ∧
      ∃ V : Set X₁.scm, IsClopen V ∧ r.scm ⁻¹' V = U := by
  obtain ⟨s, hs, rfl⟩ := RibbonAux.exists_idem hU
  obtain ⟨_, _, _, _, _, _, r, hb, h₁, h₂, e, e', t, ht, rfl⟩ := h.idem hp s hs
  exact ⟨_, _, _, _, _, _, r, hb, h₁, h₂, e, e', _, RibbonAux.clopen_basic ht,
    congrArg (fun V : Z.scm.Opens => (V : Set Z.scm)) (Scheme.preimage_basicOpen_top r.scm t)⟩

lemma unit {f : X ⟶ spec k} (h : Ribbon f) (m : ℕ) (hm : IsUnit (m : k))
    (s : X.Secˣ) : ∃ t, t ^ m = s := by
  let E := Units.mapEquiv f.viewFunc.toMulEquiv
  obtain ⟨t, ht⟩ := Common.Sch.loom.unit h.finiteP m hm (E s)
  exact ⟨E.symm t, by rw [← map_pow, ht, MulEquiv.symm_apply_apply]⟩

end Ribbon
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer

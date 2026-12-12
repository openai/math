module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Spread.Model
import OAI.NumberTheory.Transcendence.Geo.RET.Spread
import OAI.NumberTheory.Transcendence.Geo.Limit.Local

/-!
# Spreading covers

We give a morphism of models finite étale on underlying schemes.
It need not be cartesian: it will be a composition with a change-of-field
projection.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Model
open OAI.NumberTheory.Transcendence Spread Filter _root_.AlgebraicGeometry CategoryTheory Fieldlet

variable {k l : Fieldlet} {X Y : SchFT qbar} (M : Model X k)

@[expose] public section

/-- Complex points of the model. -/
def ar : C(X.pt pinTop, M.V.X.pt ℂ) where
  toFun x := M.cart.hom.pt x.val
  continuous_toFun := M.cart.hom.continuous_pt.comp continuous_subtype_val

def arEquiv : X.pt pinTop ≃ M.V.pt k.pin :=
  M.cart.ptEquiv' top_pin

lemma arEquiv_val (x : X.pt pinTop) : (M.arEquiv x).val = M.ar x := rfl

lemma ar_over (x : X.pt pinTop) : M.V.π.pt (M.ar x) = k.pin :=
  (M.arEquiv x).property

lemma ar_injective : Function.Injective M.ar :=
  fun _ _ h => M.arEquiv.injective (Subtype.ext h)

lemma mem_range_ar {x : M.V.X.pt ℂ} : x ∈ Set.range M.ar ↔ M.V.π.pt x = k.pin :=
  ⟨by rintro ⟨y,rfl⟩; exact ar_over .., fun h =>
    let z : M.V.pt k.pin := ⟨x,h⟩
    ⟨_,congrArg Subtype.val (M.arEquiv.apply_symm_apply z)⟩⟩

lemma raise_ar (h : k ≤ l) (x : X.pt pinTop) :
    (M.V.cart (forget h)).hom.pt ((M.raise h).ar x) = M.ar x := by
  change Scheme.Hom.pt _ ((M.raise h).cart.hom.pt _) = _
  erw [← Scheme.pt.pt_comp, M.raise_cart]
  rfl

lemma ar_comm {N : Model Y k} {f : X ⟶ Y} {g : M.V ⟶ N.V}
    (h : M.cart.Comm N.cart f g) (x : X.pt pinTop) :
    g.hom.pt (M.ar x) = N.ar (f.pt x) :=
  congrArg Subtype.val (h.pt x).symm

end

set_option backward.isDefEq.respectTransparency false in
public lemma cover (f : Y ⟶ X) [IsFinite f.hom] [Etale f.hom] :
    ∃ (l : Fieldlet) (N : Model Y l) (g : N.V.X ⟶ M.V.X), IsFinite g ∧ Etale g ∧
      ∀ y : Y.pt pinTop, g.pt (N.ar y) = M.ar (f.pt y) := by
  have := spreads_finite
  obtain ⟨k',⟨N⟩⟩ := (eventually_model Y).exists
  obtain ⟨l,⟨a,b⟩,H⟩ := (((eventually_ge_atTop k').and (eventually_ge_atTop k)).and
    (N.descend M f (@IsFinite ⊓ @Etale) ⟨inferInstance,inferInstance⟩)).exists
  obtain ⟨g,hg,fin,et⟩ := H a b
  change IsFinite g.hom at fin
  change Etale g.hom at et
  let p : SFT.Cart (Fieldlet.forget b) (M.raise b).V M.V := M.V.cart (forget b)
  have := MorphismProperty.of_isPullback (P := @IsFinite) p.pb.flip inferInstance
  have := MorphismProperty.of_isPullback (P := @Etale) p.pb.flip inferInstance
  exact ⟨_,N.raise a,g.hom ≫ p.hom, inferInstance, inferInstance, fun y => by
    rw [Scheme.pt.pt_comp, ar_comm _ hg y]; exact M.raise_ar ..⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Model

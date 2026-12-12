module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.BaseChange
import OAI.AlgebraicGeometry.ZilberPink.AG.QPt

/-!
# Descending maps at spots
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Model

open OAI.NumberTheory.Transcendence AG CategoryTheory _root_.AlgebraicGeometry Fieldlet Filter

variable {X Y : Type} [Var X] [QForm X] [Var Y] [QForm Y] {k l m : Fieldlet}
variable (M : Model (qmodel X) k) (N : Model (qmodel Y) l)

lemma spot_def (x) : M.spot x = M.cart.hom.pt (qpoints X x).val := rfl

lemma range_spot (x) : x ∈ Set.range M.spot ↔ M.V.π.pt x = k.pin := by
  change _ ∈ Set.range (M.ar ∘ qpoints X) ↔ _
  rw [Set.range_comp, (qpoints X).surjective.range_eq,Set.image_univ,mem_range_ar]

abbrev cas (h : k ≤ m) : (M.raise h).V.X ⟶ M.V.X := (M.V.cart (Fieldlet.forget h)).hom

lemma cas_spot (h : k ≤ m) (x) : (M.cas h).pt ((M.raise h).spot x) = M.spot x := by
  rw [spot_def,spot_def,← Scheme.pt.pt_comp,cas,raise_cart]

lemma pass {f : X → Y} (hf : QMorph f) :
    ∀ᶠ b : Fieldlet in atTop, ∀ (h : k ≤ b) (i : l ≤ b),
      ∃ g : (M.raise h).V ⟶ (N.raise i).V,
        ∀ x, g.hom.pt ((M.raise h).spot x) = (N.raise i).spot (f x) := by
  filter_upwards [M.descend_map N hf.arrow] with b hb
  intro h i
  obtain ⟨g,hg⟩ := hb h i
  refine ⟨g,fun x => ?_⟩
  rw [spot_def,spot_def,← hf.arrow_qpoints,SFT.pt_val]
  exact (hg.pb.pt_comm _)

lemma drop {f : X → Y} (hf : QMorph f) :
    ∀ᶠ b : Fieldlet in atTop, ∀ h : k ≤ b,
      ∃ g : (M.raise h).V.X ⟶ N.V.X, ∀ x, g.pt ((M.raise h).spot x) = N.spot (f x) := by
  filter_upwards [M.pass N hf, eventually_ge_atTop l] with b hb i h
  obtain ⟨g,hg⟩ := hb h i
  exact ⟨g.hom ≫ N.cas i, fun x => by rw [Scheme.pt.pt_comp,hg,cas_spot]⟩

lemma sec {x : X} (hx : QPt x) :
    ∀ᶠ b : Fieldlet in atTop, ∀ h : k ≤ b,
      ∃ s : Sp b.E ⟶ (M.raise h).V.X, s.pt b.pin = (M.raise h).spot x := by
  let B : Model (SFT.base (Sp qbar)) k := ⟨_,SFT.Cart.base _⟩
  filter_upwards [B.descend_map M ((qmodel X).ratEquiv hx.rat)] with b hb h
  obtain ⟨s,hs⟩ := hb h h
  have : IsIso (B.raise h).V.π :=
    (B.V.cart (Fieldlet.forget h)).pb.isIso_snd_of_isIso
      (inferInstanceAs (IsIso (𝟙 _)))
  refine ⟨inv (B.raise h).V.π ≫ s.hom, ?_⟩
  rw [Scheme.pt.pt_comp]
  have q := hs.pb.pt_comm (SFT.basePt pinTop).val
  have e := SFT.ratEquiv_pt hx.rat (SFT.basePt pinTop)
  rw [hx.rat_qpoints] at e
  rw [spot_def, ← e, SFT.pt_val, ← q, ← (B.raise h).ar_over (SFT.basePt pinTop),
    ← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, IsIso.hom_inv_id_assoc]
  rfl

lemma _root_.OAI.AlgebraicGeometry.ZilberPink.Jacobi.Fieldlet.ext_pin {Z : Scheme.{0}}
    {s t : Sp k.E ⟶ Z} (h : s.pt k.pin = t.pt k.pin) : s = t :=
  congrArg Scheme.pt.hom
    (Scheme.pt.map_field_injective (algebraMap k.E ℂ)
      (show (Scheme.pt.mk s).map _ = (Scheme.pt.mk t).map _ from h))

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Model

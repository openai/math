module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Receipt.Attain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Saturation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum.BinSum

/-!
# Arithmetic category limit: representing bundles, lifting an arrow
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Receipt

open SharedCat P2.H
open _root_.CategoryTheory CategoryTheory Limits

section
variable {C : Type*} [Category* C] [Abelian C]
    {U U' V W W' : C} {f : U ⟶ V} {g : V ⟶ W}

private lemma left_iso {f' : U' ⟶ V} (h : IsSES f g) (k : IsSES f' g) :
    ∃ e : U ≅ U', e.hom ≫ f' = f := by
  have := h.mono
  have := k.mono
  refine ⟨⟨k.lift _ h.zero, h.lift _ k.zero, ?_, ?_⟩, k.lift_f ..⟩
  · rw [← cancel_mono f, Category.assoc, h.lift_f, k.lift_f, Category.id_comp]
  · rw [← cancel_mono f', Category.assoc, k.lift_f, h.lift_f, Category.id_comp]

private lemma right_iso {g' : V ⟶ W'} (h : IsSES f g) (k : IsSES f g') :
    ∃ e : W ≅ W', g ≫ e.hom = g' := by
  obtain ⟨e, he⟩ := left_iso k.op h.op
  exact ⟨e.unop, Quiver.Hom.op_inj he⟩

end

universe v
variable {I : Type v} {A : I → Arith.{v}} {u : Ultrafilter I}
  [CountablyIncomplete u] [∀ i, FrameCompat (A i)] (r : Receipt A u)
  {X : Fam A u} {U V : r.arith.C}

lemma represent_ses [Bundle V] {f : U ⟶ r.F.obj X} {g : r.F.obj X ⟶ V}
    (h : IsSES f g) :
    ∃ (Y Z : Fam A u) (a : Y ⟶ X) (b : X ⟶ Z)
      (i : r.F.obj Y ≅ U) (p : r.F.obj Z ≅ V),
      r.F.map a = i.hom ≫ f ∧ r.F.map b ≫ p.hom = g := by
  obtain ⟨Y, Z, a, b, k, e⟩ := presented (saturated_kernel g)
  have m : IsSES (r.F.map a) g := ⟨imker.mpr e, k.mono, h.epi⟩
  obtain ⟨i, hi⟩ := left_iso m h
  obtain ⟨p, hp⟩ := right_iso k m
  exact ⟨Y, Z, a, b, i, p, hi.symm, hp⟩

lemma represent (B : r.arith.C) [Bundle B] :
    ∃ X, Nonempty (r.F.obj X ≅ B) := by
  obtain ⟨X, M, i, p, _, _, _⟩ := r.span B
  obtain ⟨Y, _, _, _, e, _, _⟩ := r.represent_ses (.cokernel i)
  obtain ⟨_, Z, _, _, _, k, _⟩ := r.represent_ses (.kernel (e.hom ≫ p))
  exact ⟨Z, ⟨k⟩⟩

/-- Can represent an outgoing arrow exactly, if free to choose
a representative of the target bundle. -/
lemma represent_out [Bundle V] (f : r.F.obj X ⟶ V) :
    ∃ (Y : Fam A u) (a : X ⟶ Y) (e : r.F.obj Y ≅ V), r.F.map a ≫ e.hom = f := by
  obtain ⟨T, ⟨i⟩⟩ := r.represent V
  let s := BinSum.std X T
  let t := s.image r.F
  have : Epi (t.inr ≫ t.desc f i.hom) := by rw [t.inr_desc]; infer_instance
  have := epi_of_epi t.inr (t.desc f i.hom)
  obtain ⟨_, Y, _, b, _, e, _, h⟩ := r.represent_ses (.kernel (t.desc f i.hom))
  exact ⟨Y, s.inl ≫ b, e, by rw [r.F.map_comp, Category.assoc, h]; exact t.inl_desc ..⟩

private lemma split {B : Arith} {C D : B.C} [Bundle D] {f : C ⟶ D} (g : D ⟶ C)
    (h : f ≫ g = 𝟙 _) : Mono f ∧ Bundle (cokernel f) := by
  let k := cokernel.desc f (𝟙 D - g ≫ f) (by rw [Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, h, Category.id_comp, sub_self])
  have hk : k ≫ cokernel.π f = 𝟙 _ := by
    rw [← cancel_epi (cokernel.π f)]
    simp [k]
  have : Mono (k ≫ cokernel.π f) := by rw [hk]; infer_instance
  have : Mono (f ≫ g) := by rw [h]; infer_instance
  have := mono_of_mono k (cokernel.π f)
  exact ⟨mono_of_mono f g, Bundle.of_mono k inferInstance⟩

lemma represent_in [Bundle U] (f : U ⟶ r.F.obj X) :
    ∃ (Y : Fam A u) (a : Y ⟶ X) (e : r.F.obj Y ≅ U), r.F.map a = e.hom ≫ f := by
  obtain ⟨T, ⟨i⟩⟩ := r.represent U
  let s := BinSum.std X T
  let t := s.image r.F
  have : Bundle t.pt := inferInstanceAs (Bundle (r.F.obj s.pt))
  obtain ⟨_, _⟩ := split (t.snd ≫ i.hom) (f := t.lift f i.inv) (by simp)
  obtain ⟨Y, _, a, _, e, _, h, _⟩ := r.represent_ses (.cokernel (t.lift f i.inv))
  exact ⟨Y, a ≫ s.fst, e, by rw [r.F.map_comp, h, Category.assoc, ← s.image_fst, t.lift_fst]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Receipt

module

public import OAI.NumberTheory.Langlands.AG.ExactAPI

/-!
# Rearranging exact sequences

Elementary pullback, kernel of a composite of epis, dually.
-/

public section

namespace OAI.NumberTheory.Langlands.AG.SEPair

open CategoryTheory CategoryTheory.Limits

set_option autoImplicit false

variable {C : Type*} [Category* C] [Abelian C] {X Y Z A B D : C}

lemma exists_on_pullback {i : A ⟶ X} {f : X ⟶ Z} (h : SEPair i f)
    {a : B ⟶ X} {b : B ⟶ Y} {g : Y ⟶ Z} (sq : IsPullback a b f g) :
    ∃ j : A ⟶ B, SEPair j b := by
  obtain ⟨j,hi,hj⟩ := sq.exists_lift i 0 (by rw [h.zero,zero_comp])
  have := h.epi_g
  have := h.mono_f
  have : Mono (j ≫ a) := by rw [hi]; infer_instance
  refine ⟨j,⟨hj,?_⟩,mono_of_mono _ a, Abelian.epi_snd_of_isLimit f g sq.isLimit⟩
  have e : (kernel.ι b ≫ a) ≫ f = 0 := by
    rw [Category.assoc, sq.w, kernel.condition_assoc,zero_comp]
  have e' : kernel.ι b = h.lift _ e ≫ j := sq.hom_ext
    (by rw [Category.assoc,hi,h.lift_f])
    (by rw [kernel.condition, Category.assoc,hj,comp_zero])
  apply (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).mpr
  change kernel.ι b ≫ cokernel.π j = 0
  rw [e', Category.assoc,cokernel.condition,comp_zero]

lemma kernel_composite {i : A ⟶ X} {j : B ⟶ Y} {k : D ⟶ X}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hi : SEPair i f) (hj : SEPair j g)
    (hk : SEPair k (f ≫ g)) :
    ∃ (a : A ⟶ D) (b : D ⟶ B), SEPair a b := by
  have := hj.mono_f
  have := hk.mono_f
  let b := hj.lift (k ≫ f) (by rw [Category.assoc,hk.zero])
  have w : k ≫ f = b ≫ j := (hj.lift_f ..).symm
  have e (s : PullbackCone f j) : s.fst ≫ f ≫ g = 0 := by
    rw [← Category.assoc,s.condition,Category.assoc,hj.zero,comp_zero]
  have sq : IsPullback k b f j := by
    refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => hk.lift _ (e s)) ?_ ?_ ?_⟩⟩
    · exact fun s => hk.lift_f ..
    · intro s; rw [← cancel_mono j,Category.assoc,← w,← Category.assoc,hk.lift_f,s.condition]
    · intro s m hm _; rw [← cancel_mono k, hm,hk.lift_f]
  obtain ⟨a,h⟩ := hi.exists_on_pullback sq
  exact ⟨a,b,h⟩

lemma cokernel_composite {i : Y ⟶ A} {j : Z ⟶ B} {k : Z ⟶ D}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hi : SEPair f i) (hj : SEPair g j)
    (hk : SEPair (f ≫ g) k) :
    ∃ (a : A ⟶ D) (b : D ⟶ B), SEPair a b := by
  have s : SEPair k.op (g.op ≫ f.op) := SEPair.of hk.shortExact.op
  obtain ⟨a,b,h⟩ := kernel_composite (SEPair.of hj.shortExact.op)
    (SEPair.of hi.shortExact.op) s
  exact ⟨b.unop,a.unop,SEPair.of h.shortExact.unop⟩

end OAI.NumberTheory.Langlands.AG.SEPair

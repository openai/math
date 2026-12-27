module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Binary

/-!
# Products of cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
open scoped ZeroObject

universe u
variable {A : Arith.{u}} {X Y Z : A.C}

open Functor.LaxMonoidal

theorem tensorCut_eq_push (U : Cut X) (V : Cut Y) :
    U ⊗ₖ V = (U.tensor V).push (μ A.η X Y) :=
  Subobject.image_comp _ _

@[gcongr] theorem tensorCut_mono {U U' : Cut X} {V V' : Cut Y}
    (hu : U ≤ U') (hv : V ≤ V') : U ⊗ₖ V ≤ U' ⊗ₖ V' := by
  simpa only [tensorCut_eq_push] using
    Subobject.push_mono (μ A.η X Y) (Subobject.tensor_mono hu hv)

@[simp] theorem size_tensorCut (U : Cut X) (V : Cut Y) :
    size (U ⊗ₖ V) = size U * size V := by
  rw [tensorCut, imageSubobject_mono, size_mk]
  exact len_tensor _ _

@[simp] theorem tensorCut_bot (U : Cut X) (Y : A.C) : U ⊗ₖ (⊥ : Cut Y) = ⊥ := by
  rw [tensorCut_eq_push, Subobject.tensor_bot, Subobject.push_bot]

@[simp] theorem bot_tensorCut (X : A.C) (V : Cut Y) : (⊥ : Cut X) ⊗ₖ V = ⊥ := by
  rw [tensorCut_eq_push, Subobject.bot_tensor, Subobject.push_bot]

@[simp] theorem tensorCut_top_top (X Y : A.C) : (⊤ : Cut X) ⊗ₖ (⊤ : Cut Y) = ⊤ := by
  rw [tensorCut_eq_push, Subobject.tensor_top_top, Subobject.push_top,
      Subobject.image_eq_top_iff]
  infer_instance

theorem tensorCut_inf_inf (U U' : Cut X) (V V' : Cut Y) :
    (U ⊓ U') ⊗ₖ (V ⊓ V') = U ⊗ₖ V ⊓ U' ⊗ₖ V' := by
  simp only [tensorCut_eq_push, Subobject.tensor_inf_inf, Subobject.push_inf]

theorem tensorCut_eq_inf (U : Cut X) (V : Cut Y) :
    U ⊗ₖ V = U ⊗ₖ ⊤ ⊓ ⊤ ⊗ₖ V := by
  rw [← tensorCut_inf_inf, inf_top_eq, top_inf_eq]

theorem tensorCut_inf (U : Cut X) (V V' : Cut Y) :
    U ⊗ₖ (V ⊓ V') = U ⊗ₖ V ⊓ U ⊗ₖ V' := by
  rw [← tensorCut_inf_inf, inf_idem]

theorem inf_tensorCut (U U' : Cut X) (V : Cut Y) :
    (U ⊓ U') ⊗ₖ V = U ⊗ₖ V ⊓ U' ⊗ₖ V := by
  rw [← tensorCut_inf_inf, inf_idem]

theorem tensorCut_sup (U : Cut X) (V V' : Cut Y) :
    U ⊗ₖ (V ⊔ V') = U ⊗ₖ V ⊔ U ⊗ₖ V' := by
  simp only [tensorCut_eq_push, Subobject.tensor_sup, Subobject.push_sup]

theorem sup_tensorCut (U U' : Cut X) (V : Cut Y) :
    (U ⊔ U') ⊗ₖ V = U ⊗ₖ V ⊔ U' ⊗ₖ V := by
  simp only [tensorCut_eq_push, Subobject.sup_tensor, Subobject.push_sup]

theorem liftCut_tensor (S : Subobject X) (T : Subobject Y) :
    liftCut (S.tensor T) = liftCut S ⊗ₖ liftCut T :=
  (S.fmap_tensor A.η T).trans (tensorCut_eq_push _ _).symm

theorem Rational.tensor {U : Cut X} {V : Cut Y} (hu : Rational U) (hv : Rational V) :
    Rational (U ⊗ₖ V) := by
  obtain ⟨S,rfl⟩ := hu; obtain ⟨T,rfl⟩ := hv
  exact ⟨_, liftCut_tensor S T⟩

variable {X' Y' : A.C}

theorem pushCut_tensor (f : X ⟶ X') (g : Y ⟶ Y') (U : Cut X) (V : Cut Y) :
    pushCut (f ⊗ₘ g) (U ⊗ₖ V) = pushCut f U ⊗ₖ pushCut g V := by
  rw [tensorCut_eq_push, tensorCut_eq_push, pushCut, ← Subobject.push_comp,
    ← μ_natural, Subobject.push_comp, Subobject.push_tensor]

theorem pushCut_whiskerRight (f : X ⟶ X') (U : Cut X) (V : Cut Y) :
    pushCut (f ▷ Y) (U ⊗ₖ V) = pushCut f U ⊗ₖ V := by
  rw [← tensorHom_id, pushCut_tensor, pushCut_id]

theorem pushCut_whiskerLeft (g : Y ⟶ Y') (U : Cut X) (V : Cut Y) :
    pushCut (X ◁ g) (U ⊗ₖ V) = U ⊗ₖ pushCut g V := by
  rw [← id_tensorHom, pushCut_tensor, pushCut_id]

theorem pushCut_braiding (U : Cut X) (V : Cut Y) :
    pushCut (β_ X Y).hom (U ⊗ₖ V) = V ⊗ₖ U := by
  rw [tensorCut_eq_push, tensorCut_eq_push, pushCut, ← Subobject.push_comp,
    Functor.Braided.braided, Subobject.push_comp, Subobject.push_tensor_braiding]

theorem pushCut_associator (U : Cut X) (V : Cut Y) (W : Cut Z) :
    pushCut (α_ X Y Z).hom ((U ⊗ₖ V) ⊗ₖ W) = U ⊗ₖ (V ⊗ₖ W) := by
  simp only [tensorCut_eq_push]
  rw [pushCut, ← Subobject.push_tensor_whiskerRight, ← Subobject.push_comp,
      ← Subobject.push_comp, associativity, Subobject.push_comp,
      Subobject.push_tensor_associator, Subobject.push_comp,
      Subobject.push_tensor_whiskerLeft]

private theorem ε_push_top : Subobject.push (ε A.η) ⊤ = ⊤ := by
  rw [Subobject.push_top, Subobject.image_eq_top_iff]; infer_instance

theorem pushCut_leftUnitor (U : Cut X) :
    pushCut (λ_ X).hom (⊤ ⊗ₖ U) = U := by
  rw [tensorCut_eq_push, ← ε_push_top, ← Subobject.push_tensor_whiskerRight, pushCut,
    ← Subobject.push_comp, ← Subobject.push_comp, ← left_unitality]
  exact Subobject.push_top_tensor_leftUnitor U

theorem pushCut_rightUnitor (U : Cut X) :
    pushCut (ρ_ X).hom (U ⊗ₖ ⊤) = U := by
  rw [tensorCut_eq_push, ← ε_push_top, ← Subobject.push_tensor_whiskerLeft, pushCut,
    ← Subobject.push_comp, ← Subobject.push_comp, ← right_unitality]
  exact Subobject.push_tensor_top_rightUnitor U

private theorem pull_eq {e : X ≅ Y} {U : Cut X} {V : Cut Y}
    (h : pushCut e.hom U = V) : pullCut e.hom V = U := by
  rw [← h, pullCut_pushCut_of_mono]

private theorem inv_push_eq {e : X ≅ Y} {U : Cut X} {V : Cut Y}
    (h : pushCut e.hom U = V) : pushCut e.inv V = U :=
  (pullCut_iso _ _).symm.trans (pull_eq h)

private theorem inv_pull_eq {e : X ≅ Y} {U : Cut X} {V : Cut Y}
    (h : pushCut e.hom U = V) : pullCut e.inv U = V :=
  (pushCut_iso _ _).symm.trans h

theorem pullCut_braiding (U : Cut X) (V : Cut Y) :
    pullCut (β_ X Y).hom (V ⊗ₖ U) = U ⊗ₖ V :=
  pull_eq (pushCut_braiding U V)

theorem pushCut_braiding_inv (U : Cut X) (V : Cut Y) :
    pushCut (β_ X Y).inv (V ⊗ₖ U) = U ⊗ₖ V :=
  inv_push_eq (pushCut_braiding U V)

theorem pullCut_braiding_inv (U : Cut X) (V : Cut Y) :
    pullCut (β_ X Y).inv (U ⊗ₖ V) = V ⊗ₖ U :=
  inv_pull_eq (pushCut_braiding U V)

theorem pullCut_associator (U : Cut X) (V : Cut Y) (W : Cut Z) :
    pullCut (α_ X Y Z).hom (U ⊗ₖ V ⊗ₖ W) = (U ⊗ₖ V) ⊗ₖ W :=
  pull_eq (pushCut_associator U V W)

theorem pushCut_associator_inv (U : Cut X) (V : Cut Y) (W : Cut Z) :
    pushCut (α_ X Y Z).inv (U ⊗ₖ V ⊗ₖ W) = (U ⊗ₖ V) ⊗ₖ W :=
  inv_push_eq (pushCut_associator U V W)

theorem pullCut_associator_inv (U : Cut X) (V : Cut Y) (W : Cut Z) :
    pullCut (α_ X Y Z).inv ((U ⊗ₖ V) ⊗ₖ W) = U ⊗ₖ V ⊗ₖ W :=
  inv_pull_eq (pushCut_associator U V W)

theorem pullCut_leftUnitor (U : Cut X) :
    pullCut (λ_ X).hom U = ⊤ ⊗ₖ U :=
  pull_eq (pushCut_leftUnitor U)

theorem pushCut_leftUnitor_inv (U : Cut X) :
    pushCut (λ_ X).inv U = ⊤ ⊗ₖ U :=
  inv_push_eq (pushCut_leftUnitor U)

theorem pullCut_leftUnitor_inv (U : Cut X) :
    pullCut (λ_ X).inv (⊤ ⊗ₖ U) = U :=
  inv_pull_eq (pushCut_leftUnitor U)

theorem pullCut_rightUnitor (U : Cut X) :
    pullCut (ρ_ X).hom U = U ⊗ₖ ⊤ :=
  pull_eq (pushCut_rightUnitor U)

theorem pushCut_rightUnitor_inv (U : Cut X) :
    pushCut (ρ_ X).inv U = U ⊗ₖ ⊤ :=
  inv_push_eq (pushCut_rightUnitor U)

theorem pullCut_rightUnitor_inv (U : Cut X) :
    pullCut (ρ_ X).inv (U ⊗ₖ ⊤) = U :=
  inv_pull_eq (pushCut_rightUnitor U)

theorem pullCut_tensor_bot (f : X ⟶ X') (g : Y ⟶ Y') :
    pullCut (f ⊗ₘ g) ⊥ =
      pullCut f ⊥ ⊗ₖ ⊤ ⊔ ⊤ ⊗ₖ pullCut g ⊥ := by
  rw [tensorCut_eq_push, tensorCut_eq_push, ← Subobject.push_sup]
  apply Subobject.pull_injective (μ A.η X Y)
  rw [Subobject.pull_push_of_mono, pullCut, ← Subobject.pull_comp, ← μ_natural,
      Subobject.pull_comp, Subobject.pull_bot,
      Subobject.kernel_eq_bot_iff.mpr inferInstance, Subobject.pull_bot,
      Subobject.kernel_tensor]
  rw [pullCut, pullCut, Subobject.pull_bot, Subobject.pull_bot]

theorem pullCut_tensor (f : X ⟶ X') (g : Y ⟶ Y') (U : Cut X') (V : Cut Y') :
    pullCut (f ⊗ₘ g) (U ⊗ₖ V) =
      pullCut (f ⊗ₘ g) ⊥ ⊔ pullCut f U ⊗ₖ pullCut g V := by
  rw [← pullCut_pushCut, pushCut_tensor, pushCut_pullCut, pushCut_pullCut,
      tensorCut_inf_inf, ← pushCut_tensor, tensorCut_top_top, ← pushCut_pullCut,
      pullCut_pushCut, sup_eq_right.mpr (pullCut_mono _ bot_le)]

theorem mono_tensor_generic (f : X ⟶ X') (g : Y ⟶ Y')
    [Mono (A.η.map f)] [Mono (A.η.map g)] :
    Mono (A.η.map (f ⊗ₘ g)) := by
  rw [← Subobject.kernel_eq_bot_iff, ← Subobject.pull_bot]
  change pullCut _ ⊥ = ⊥
  rw [pullCut_tensor_bot, pullCut_bot_of_mono f, pullCut_bot_of_mono g,
    tensorCut_bot _ Y, bot_tensorCut, sup_bot_eq]

theorem epi_tensor_generic (f : X ⟶ X') (g : Y ⟶ Y')
    [Epi (A.η.map f)] [Epi (A.η.map g)] :
    Epi (A.η.map (f ⊗ₘ g)) := by
  rw [← Subobject.image_eq_top_iff, ← Subobject.push_top]
  change pushCut _ ⊤ = ⊤
  rw [← tensorCut_top_top X Y, pushCut_tensor,
    pushCut_top_of_epi f, pushCut_top_of_epi g, tensorCut_top_top]

theorem pullCut_tensor_mono (f : X ⟶ X') (g : Y ⟶ Y')
    [Mono (A.η.map f)] [Mono (A.η.map g)] (U : Cut X') (V : Cut Y') :
    pullCut (f ⊗ₘ g) (U ⊗ₖ V) = pullCut f U ⊗ₖ pullCut g V := by
  have := mono_tensor_generic f g
  rw [pullCut_tensor, pullCut_bot_of_mono, bot_sup_eq]

theorem pullCut_whiskerRight (f : X ⟶ X') (U : Cut X') (Y : A.C) :
    pullCut (f ▷ Y) (U ⊗ₖ ⊤) = pullCut f U ⊗ₖ ⊤ := by
  rw [← tensorHom_id, pullCut_tensor, pullCut_tensor_bot, pullCut_id,
      tensorCut_bot, sup_bot_eq, pullCut_id]
  exact sup_eq_right.mpr (tensorCut_mono (pullCut_mono f bot_le) le_rfl)

theorem pullCut_whiskerLeft (X : A.C) (g : Y ⟶ Y') (V : Cut Y') :
    pullCut (X ◁ g) (⊤ ⊗ₖ V) = ⊤ ⊗ₖ pullCut g V := by
  rw [← id_tensorHom, pullCut_tensor, pullCut_tensor_bot, pullCut_id,
      bot_tensorCut, bot_sup_eq, pullCut_id]
  exact sup_eq_right.mpr (tensorCut_mono le_rfl (pullCut_mono g bot_le))

theorem pullCut_whiskerRight_mono (f : X ⟶ X') [Mono (A.η.map f)]
    (U : Cut X') (V : Cut Y) :
    pullCut (f ▷ Y) (U ⊗ₖ V) = pullCut f U ⊗ₖ V := by
  rw [← tensorHom_id, pullCut_tensor_mono, pullCut_id]

theorem pullCut_whiskerLeft_mono (g : Y ⟶ Y') [Mono (A.η.map g)]
    (U : Cut X) (V : Cut Y') :
    pullCut (X ◁ g) (U ⊗ₖ V) = U ⊗ₖ pullCut g V := by
  rw [← id_tensorHom, pullCut_tensor_mono, pullCut_id]

theorem dirDist_tensorCut_left (U : Cut X) (V V' : Cut Y) :
    dirDist (U ⊗ₖ V) (U ⊗ₖ V') = size U * dirDist V V' := by
  rw [dirDist, ← tensorCut_inf, size_tensorCut, size_tensorCut, dirDist, mul_sub]

theorem dirDist_tensorCut_right (U U' : Cut X) (V : Cut Y) :
    dirDist (U ⊗ₖ V) (U' ⊗ₖ V) = dirDist U U' * size V := by
  rw [dirDist, ← inf_tensorCut, size_tensorCut, size_tensorCut, dirDist, sub_mul]

theorem dist_tensorCut_left (U : Cut X) (V V' : Cut Y) :
    dist (U ⊗ₖ V) (U ⊗ₖ V') = size U * dist V V' := by
  rw [dist_eq_dirDist_add, dirDist_tensorCut_left, dirDist_tensorCut_left,
    dist_eq_dirDist_add, mul_add]

theorem dist_tensorCut_right (U U' : Cut X) (V : Cut Y) :
    dist (U ⊗ₖ V) (U' ⊗ₖ V) = dist U U' * size V := by
  rw [dist_eq_dirDist_add, dirDist_tensorCut_right, dirDist_tensorCut_right,
    dist_eq_dirDist_add, add_mul]

theorem dist_tensorCut_le (U U' : Cut X) (V V' : Cut Y) :
    dist (U ⊗ₖ V) (U' ⊗ₖ V') ≤ dist U U' * size V + size U' * dist V V' := by
  rw [← dist_tensorCut_left, ← dist_tensorCut_right]
  exact dist_triangle _ _ _

theorem lipschitz_tensorCut_left (U : Cut X) (Y : A.C) :
    LipschitzWith ⟨size U, size_nonneg _⟩ (fun V : Cut Y => U ⊗ₖ V) :=
  .of_dist_le_mul (fun _ _ => (dist_tensorCut_left ..).le)

theorem lipschitz_tensorCut_right (X : A.C) (V : Cut Y) :
    LipschitzWith ⟨size V, size_nonneg _⟩ (fun U : Cut X => U ⊗ₖ V) :=
  .of_dist_le_mul (fun U U' => by rw [mul_comm, dist_tensorCut_right]; exact le_rfl)

theorem lipschitz_tensorCut (X Y : A.C) :
    LipschitzWith (⟨mass Y, mass_nonneg _⟩ + ⟨mass X, mass_nonneg _⟩)
      (fun p : Cut X × Cut Y => p.1 ⊗ₖ p.2) :=
  .uncurry (f := tensorCut)
    (fun V => (lipschitz_tensorCut_right X V).weaken (size_cut_le _))
    (fun U => (lipschitz_tensorCut_left U Y).weaken (size_cut_le _))

@[fun_prop] theorem continuous_tensorCut :
    Continuous (fun p : Cut X × Cut Y => p.1 ⊗ₖ p.2) :=
  (lipschitz_tensorCut X Y).continuous

section Joins
variable {L M : Type*} [CompleteLattice L] [TopologicalSpace L]
  [CompleteLattice M] [TopologicalSpace M] [OrderClosedTopology M]
  {f : L → M} {ι : Sort*}

/-- A useful criterion for preserving nonempty joins. -/
theorem map_iSup_of_sup_of_continuous [SupConvergenceClass L] [Nonempty ι]
    (hs : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (hc : Continuous f) (g : ι → L) :
    f (⨆ i, g i) = ⨆ i, f (g i) := by
  let s := {x | f x ≤ ⨆ i, f (g i)}
  have hm : Monotone f := by
    intro x y h
    rw [← sup_eq_right, ← hs, sup_eq_right.mpr h]
  have hd : Directed (· ≤ ·) (fun x : s => (x : L)) := by
    intro x y
    refine ⟨⟨x.1 ⊔ y.1, ?_⟩, le_sup_left, le_sup_right⟩
    exact (hs _ _).le.trans (sup_le x.2 y.2)
  have hx (i : ι) : g i ∈ s := le_iSup (fun j => f (g j)) i
  have : Nonempty s := ⟨⟨_, hx (Classical.arbitrary ι)⟩⟩
  apply le_antisymm _ hm.le_map_iSup
  calc
    _ ≤ f (⨆ x : s, (x : L)) :=
      hm (iSup_le fun i => le_iSup (fun x : s => (x : L)) ⟨_, hx i⟩)
    _ = ⨆ x : s, f x := BSD.SharedCat.map_iSup_directed hm hc hd
    _ ≤ _ := iSup_le fun x => x.2

theorem map_iInf_of_inf_of_continuous [InfConvergenceClass L] [Nonempty ι]
    (hs : ∀ x y, f (x ⊓ y) = f x ⊓ f y) (hc : Continuous f) (g : ι → L) :
    f (⨅ i, g i) = ⨅ i, f (g i) :=
  map_iSup_of_sup_of_continuous (L := Lᵒᵈ) (M := Mᵒᵈ) hs hc g

theorem tensorCut_iSup (U : Cut X) (V : ι → Cut Y) :
    U ⊗ₖ (⨆ i, V i) = ⨆ i, U ⊗ₖ V i := by
  cases isEmpty_or_nonempty ι
  · simp
  exact map_iSup_of_sup_of_continuous (tensorCut_sup U)
    (lipschitz_tensorCut_left U Y).continuous V

theorem iSup_tensorCut (U : ι → Cut X) (V : Cut Y) :
    (⨆ i, U i) ⊗ₖ V = ⨆ i, U i ⊗ₖ V := by
  cases isEmpty_or_nonempty ι
  · simp
  exact map_iSup_of_sup_of_continuous (fun x y => sup_tensorCut x y V)
    (lipschitz_tensorCut_right X V).continuous U

theorem tensorCut_iInf [Nonempty ι] (U : Cut X) (V : ι → Cut Y) :
    U ⊗ₖ (⨅ i, V i) = ⨅ i, U ⊗ₖ V i :=
  map_iInf_of_inf_of_continuous (tensorCut_inf U)
    (lipschitz_tensorCut_left U Y).continuous V

theorem iInf_tensorCut [Nonempty ι] (U : ι → Cut X) (V : Cut Y) :
    (⨅ i, U i) ⊗ₖ V = ⨅ i, U i ⊗ₖ V :=
  map_iInf_of_inf_of_continuous (fun x y => inf_tensorCut x y V)
    (lipschitz_tensorCut_right X V).continuous U

theorem tensorCut_iInf_iInf (U : ι → Cut X) (V : ι → Cut Y) :
    (⨅ i, U i) ⊗ₖ (⨅ i, V i) = ⨅ i, U i ⊗ₖ V i := by
  cases isEmpty_or_nonempty ι
  · simp
  rw [tensorCut_eq_inf, iInf_tensorCut, tensorCut_iInf, ← iInf_inf_eq]
  exact iInf_congr fun i => (tensorCut_eq_inf _ _).symm

end Joins

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

module
public import OAI.NumberTheory.BirchSwinnertonDyer.Trivial
public import OAI.NumberTheory.BirchSwinnertonDyer.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

/-!
Betti transport in a fiber bundle. Characterized by classes on the bundle
over a path. Natural on all squares of bundles.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Sing PathSys TopologicalSpace Set Function

public noncomputable section

variable {X B Y C T : Type} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace Y] [TopologicalSpace C] [TopologicalSpace T]
  {p : X → B} {q : Y → C}
  {M N : Type} [AddCommGroup M] [AddCommGroup N]

@[expose] section

namespace TopPB

def into (p : X → B) (f : T → B) (t : T) (x : p ⁻¹' {f t}) : Obj p f :=
  ⟨(x,t),x.2⟩

omit [TopologicalSpace B] in
theorem continuous_into (p : X → B) (f : T → B) (t : T) :
    _root_.Continuous (into p f t) :=
  (continuous_subtype_val.prodMk continuous_const).subtype_mk _

end TopPB

end

open TopPB

private def good (p : X → B) (f : T → B)
    (s : ∀ t, Betti (p ⁻¹' {f t}) M) : Prop :=
  ∃ a, ∀ t, bPull (continuous_into p f t) M a = s t


namespace Sing

theorem bPull_homeo (e : X ≃ₜ Y) (M : Type) [AddCommGroup M] :
    Bijective (bPull e.continuous M) :=
  pull_qi_homeomorph e _

end Sing

theorem IsProduct.fiber_bijective [ContractibleSpace B]
    (hp : IsProduct p) (b : B) (M : Type) [AddCommGroup M] :
    Bijective (bRes (p ⁻¹' {b}) M) := by
  obtain ⟨e,_,h⟩ := hp.exists_trivialization b
  have g := continuous_snd.comp e.continuous
  have u : Bijective (bPull g M) := by
    rw [bPull_comp continuous_snd e.continuous]
    exact (bPull_homeo e _).comp (pull_qi_snd ..)
  have : LeftInverse (bRes (p ⁻¹' {b}) M) (bPull g M) := by
    intro x
    rw [bPull_bPull, bPull_congr (g.comp (continuous_subtype_val (p := (· ∈ p ⁻¹' {b}))))
      continuous_id _ (fun y ↦ congrArg Prod.snd (h y)),
      bPull_id]
    rfl
  exact ⟨(this.rightInverse_of_surjective u.surjective).injective, this.surjective⟩

namespace IsBundle

theorem fiber_bijective [MetrizableSpace B] [ContractibleSpace B]
    (hp : IsBundle p) (b : B) (M : Type) [AddCommGroup M] :
    Bijective (bRes (p ⁻¹' {b}) M) :=
  hp.isProduct.fiber_bijective b M

theorem into_bijective [MetrizableSpace T] [ContractibleSpace T]
    (hp : IsBundle p) {f : T → B} (hf : Continuous f) (t : T)
    (M : Type) [AddCommGroup M] :
    Bijective (bPull (continuous_into p f t) M) := by
  have h := obj hp.continuous hf
  let e := (h.fiber t).symm
  rw [bPull_congr _ (continuous_subtype_val.comp e.continuous) M,
    bPull_comp continuous_subtype_val e.continuous]
  · exact (bPull_homeo e M).comp ((hp.pull h).fiber_bijective ..)
  · intro x
    exact h.ext (congrArg Subtype.val ((h.fiber t).apply_symm_apply x)).symm
      (e x).property.symm

private def plots (hp : IsBundle p) (M : Type) [AddCommGroup M] :
    Plots (fun b ↦ Betti (p ⁻¹' {b}) M) where
  good f _ := good p f
  pull {A T _ _ f} _ _ {g} hs hg := by
    obtain ⟨a,h⟩ := hs
    let u (x : Obj p (f ∘ g)) : Obj p f := ⟨(x.1.1,g x.1.2),x.2⟩
    have hu : Continuous u := by unfold u; fun_prop
    exact ⟨bPull hu M a, fun t ↦ (bPull_bPull ..).trans (h (g t))⟩
  through f hf t x := by
    obtain ⟨a,rfl⟩ := (hp.into_bijective hf t M).surjective x
    refine ⟨fun t ↦ bPull (continuous_into p f t) M a, ⟨⟨a, fun _ ↦ rfl⟩, rfl⟩, ?_⟩
    rintro s ⟨⟨b,h⟩,e⟩
    obtain rfl := (hp.into_bijective hf t M).injective ((h t).trans e)
    exact funext fun t ↦ (h t).symm

/-- Betti system of the fibers of a bundle. -/
def hSys (hp : IsBundle p) (M : Type) [AddCommGroup M] :
    PathSys (fun b ↦ Betti (p ⁻¹' {b}) M) :=
  (plots hp M).pathSys

variable (hp : IsBundle p)

theorem flat_into {f : T → B} (hf : Continuous f) (a : Betti (Obj p f) M) :
    ((hp.hSys M).comap hf).Flat (fun t ↦ bPull (continuous_into p f t) M a) :=
  (hp.plots M).flat ⟨a, fun _ ↦ rfl⟩

theorem flat_bRes (a : Betti X M) :
    (hp.hSys M).Flat (fun b ↦ bRes (p ⁻¹' {b}) M a) := by
  rw [← PathSys.comap_id (hp.hSys M)]
  apply (hp.plots M).flat
  exact ⟨bPull (obj hp.continuous continuous_id).continuous_fst M a,
    fun _ ↦ bPull_bPull ..⟩

theorem maps_pull (hq : IsBundle q) {g : B → C} (hg : Continuous g)
    {f : X → Y} (hf : Continuous f)
    {r : ∀ b, p ⁻¹' {b} → q ⁻¹' {g b}} (hr : ∀ b, Continuous (r b))
    (hw : ∀ b x, f x.val = (r b x).val)
    (M : Type) [AddCommGroup M] :
    ((hq.hSys M).comap hg).Maps (hp.hSys M)
      (fun b ↦ bPull (hr b) M) := by
  intro b b' γ
  induction γ using path_induction with
  | step l hl =>
    let u (x : Obj p l) : Obj q (g ∘ l) := ⟨(f x.1.1,x.1.2), by
      have w := hw (l x.1.2) ⟨x.1.1,x.2⟩
      exact (congrArg q w).trans (r _ _).property⟩
    have hu : Continuous u := by unfold u; fun_prop
    intro a
    obtain ⟨a,rfl⟩ := (hq.into_bijective (hg.comp hl) 0 M).surjective a
    have e t :
        bPull (hr (l t)) M (bPull (continuous_into q (g ∘ l) t) M a) =
          bPull (continuous_into p l t) M (bPull hu M a) := by
      erw [bPull_bPull, bPull_bPull]
      erw [bPull_congr ((continuous_into q (g ∘ l) t).comp (hr _))
        (hu.comp (continuous_into p l t)) M
        (fun x ↦ Subtype.ext (Prod.ext (hw _ x).symm rfl))]
    have h := hq.flat_into (hg.comp hl) a unitPath
    rw [PathSys.comap_along] at h
    dsimp only at h ⊢
    erw [PathSys.comap_along, ← PathQ.push_comp, h, e, e]
    exact (hp.flat_into hl _ unitPath).symm

theorem maps_topPB {g : B → C} {f : X → Y} (h : TopPB f p q g)
    (hq : IsBundle q) (M : Type) [AddCommGroup M] :
    ((hq.hSys M).comap h.continuous_bottom).Maps (hp.hSys M)
      (fun b ↦ bPull (h.fiber b).continuous M) :=
  hp.maps_pull hq _ h.continuous_fst _ (fun _ _ ↦ rfl) M

variable {b b' : B}

/-- Along any path, transport is pullback by some homeomorphism of fibers,
uniformly for all coefficients. -/
theorem exists_homeo (γ : PathQ b b') :
    ∃ e : (p ⁻¹' {b'}) ≃ₜ (p ⁻¹' {b}), ∀ (M : Type) (_ : AddCommGroup M) a,
      (hp.hSys M).along γ a = bPull e.continuous M a := by
  induction γ using path_induction with
  | step l hl =>
    have h := obj hp.continuous hl
    obtain ⟨F,_,g,hg⟩ := (hp.pull h).isProduct.exists_topPB
    let e t := ((h.fiber t).symm.trans (hg.flip.fiber t))
    refine ⟨(e 1).trans (e 0).symm, ?_⟩
    let G (u : Obj p l) := (e 0).symm ⟨g u, rfl⟩
    have hG : Continuous G := (e 0).symm.continuous.comp
      (hg.continuous_snd.subtype_mk _)
    have he t x : G (into p l t x) = (e 0).symm (e t x) := by
      have : into p l t x = ((h.fiber t).symm x).val :=
        h.ext (congrArg Subtype.val ((h.fiber t).apply_symm_apply x)).symm
          ((h.fiber t).symm x).property.symm
      rw [this]
      rfl
    intro M _ a
    have H := hp.flat_into hl (bPull hG M a) unitPath
    dsimp only at H
    rw [PathSys.comap_along, bPull_bPull, bPull_bPull,
      bPull_congr (hG.comp (continuous_into p l 0)) continuous_id M
        (fun x ↦ (he _ _).trans ((e 0).symm_apply_apply x))] at H
    rw [bPull_id,
      bPull_congr (hG.comp (continuous_into p l 1)) ((e 1).trans (e 0).symm).continuous M
        (he 1)] at H
    exact H

theorem hSys_isLinear (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (hp.hSys M).IsLinear R where
  map_add γ x y := by
    obtain ⟨e,h⟩ := hp.exists_homeo γ
    rw [h, h, h, map_add]
  map_smul γ r x := by
    obtain ⟨e,h⟩ := hp.exists_homeo γ
    rw [h, h]
    exact bPull_linear _ _ _ _ _

theorem hSys_coeff (γ : PathQ b b') (u : M →+ N) (a) :
    (hp.hSys N).along γ (bCoeff _ u a) = bCoeff _ u ((hp.hSys M).along γ a) := by
  obtain ⟨e,h⟩ := hp.exists_homeo γ
  rw [h, h, bPull_bCoeff]

theorem hSys_part (γ : PathQ b b') (i) (a) :
    (hp.hSys M).along γ ((Betti _ M).part i a) =
      (Betti _ M).part i ((hp.hSys M).along γ a) := by
  obtain ⟨e,h⟩ := hp.exists_homeo γ
  rw [h, h, DG.Hom.part_apply₀]

@[expose] def hAlong (M : Type) [AddCommGroup M] (γ : PathQ b b') :
    (Betti (p ⁻¹' {b}) M).Hom (Betti (p ⁻¹' {b'}) M) :=
  .mkZero {
    toFun := (hp.hSys M).along γ
    map_zero' := (hp.hSys_isLinear M ℤ).map_zero γ
    map_add' := (hp.hSys_isLinear M ℤ).map_add γ }
    (.of_part fun i a ↦ (hp.hSys_part γ i a).symm)
    (by simp [(hp.hSys_isLinear M ℤ).map_zero])

theorem hAlong_apply (γ : PathQ b b') (a) :
    hp.hAlong M γ a = (hp.hSys M).along γ a := rfl

theorem hAlong_linear (M R : Type) [AddCommGroup M] [CommRing R] [Module R M]
    (γ : PathQ b b') :
    (hp.hAlong M γ).Linear R :=
  (hp.hSys_isLinear M R).map_smul γ

end IsBundle

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

module

public import OAI.AlgebraicGeometry.Langlands.Betti.Colors
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Opposed filtrations
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Pair of opposed filtrations of effective weight k. -/
structure Opposed (k : ℕ) (F G : ℤ → Submodule ℂ V) : Prop where
  anti₁ : Antitone F
  anti₂ : Antitone G
  zero₁ : F 0 = ⊤
  zero₂ : G 0 = ⊤
  compl (a) : IsCompl (F a) (G (k+1-a))

namespace Opposed

variable {F G : ℤ → Submodule ℂ V} {k : ℕ} (h : Opposed k F G) {a : ℤ} {x : V}


include h in
lemma swap : Opposed k G F :=
  ⟨h.anti₂, h.anti₁, h.zero₂, h.zero₁, fun a => by simpa using (h.compl (k+1-a)).symm⟩

def cut (h : Opposed k F G) (a : ℤ) : Module.End ℂ V :=
  (F a).projection _ (h.compl a)

lemma cut_left (hx : x ∈ F a) : h.cut a x = x :=
  Submodule.projection_apply_left _ ⟨_,hx⟩

lemma cut_right (hx : x ∈ G (k+1-a)) : h.cut a x = 0 :=
  Submodule.projection_apply_right _ ⟨_,hx⟩

lemma cut_mem (a) (x : V) : h.cut a x ∈ F a :=
  Submodule.projection_apply_mem _ _

lemma sub_cut_mem (a) (x : V) : x - h.cut a x ∈ G (k+1-a) :=
  Submodule.sub_projection_mem _ _

lemma band_mem (a) (x : V) :
    h.cut a x - h.cut (a+1) x ∈ F a ⊓ G (k-a) := by
  refine ⟨sub_mem (h.cut_mem ..) (h.anti₁ (by omega : a ≤ a+1) (h.cut_mem ..)), ?_⟩
  rw [← sub_sub_sub_cancel_left _ _ x]
  exact sub_mem (h.anti₂ (by omega : (k:ℤ)-a ≤ k+1-(a+1)) (h.sub_cut_mem ..))
    (h.anti₂ (by omega : (k:ℤ)-a ≤ k+1-a) (h.sub_cut_mem ..))


lemma band (hx : x ∈ F a ⊓ G (k-a)) (b) :
    h.cut b x - h.cut (b+1) x = if b = a then x else 0 := by
  have H c : h.cut c x = if c ≤ a then x else 0 := by
    split
    · exact h.cut_left (h.anti₁ ‹_› hx.1)
    · exact h.cut_right (h.anti₂ (by omega : (k:ℤ)+1-c ≤ k-a) hx.2)
  rw [H,H]
  split_ifs <;> first | omega | simp

lemma cut_bottom (ha : a ≤ 0) (x : V) : h.cut a x = x :=
  h.cut_left (h.anti₁ ha (by rw [h.zero₁]; trivial))

lemma cut_top (ha : k < a) (x : V) : h.cut a x = 0 :=
  h.cut_right (h.anti₂ (by omega : (k:ℤ)+1-a ≤ 0) (by rw [h.zero₂]; trivial))

/-- Weight-space colors. -/
def colors (h : Opposed k F G) : Colors k V where
  p a := h.cut a - h.cut (a+1)
  out a ha x := by
    simp only [Finset.mem_Icc] at ha
    rw [LinearMap.sub_apply]
    by_cases h₀ : a < 0
    · rw [h.cut_bottom h₀.le,h.cut_bottom (by omega),sub_self]
    · rw [h.cut_top (by omega),h.cut_top (by omega),sub_self]
  orth a b x := h.band (h.band_mem b x) a
  total x := by
    have e : Finset.Icc 0 (k:ℤ) = (Finset.range (k+1)).image (fun n : ℕ => (n:ℤ)) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]

      exact ⟨fun _ => ⟨a.toNat,by omega,by omega⟩, by rintro ⟨n,_,rfl⟩; omega⟩
    rw [e, Finset.sum_image (by intro a _ b _ e; simp only at e; exact_mod_cast e)]
    simpa [h.cut_bottom le_rfl,h.cut_top (by omega : (k:ℤ) < k+1)] using
      Finset.sum_range_sub' (fun a => h.cut a x) (k+1)

lemma sector (a) : h.colors.sector a = F a ⊓ G (k-a) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact h.band_mem a y
  · intro hx
    refine ⟨x, ?_⟩
    exact (h.band hx a).trans (ite_eq_left rfl)


/-- Direct-sum decomposition if the dual annihilators are disjoint. -/
lemma isCompl_of_dual (pair : W →ₗ[ℂ] Module.Dual ℂ V)
    (surj : Function.Surjective pair)
    {U U' : Submodule ℂ V} (h : ∀ x ∈ U, x ∈ U' → x = 0)
    (h' : ∀ y, (∀ x ∈ U, pair y x = 0) → (∀ x ∈ U', pair y x = 0) → y = 0) :
    IsCompl U U' := by
  refine ⟨Submodule.disjoint_def.mpr h, ?_⟩
  rw [codisjoint_iff_le_sup, top_le_iff, ← Submodule.dualAnnihilator_eq_bot_iff]
  refine bot_unique ?_
  intro φ hφ
  obtain ⟨y,rfl⟩ := surj φ
  rw [Submodule.mem_dualAnnihilator] at hφ
  have hy := h' y
    (fun _ hx => hφ _ (Submodule.mem_sup_left hx))
    (fun _ hx => hφ _ (Submodule.mem_sup_right hx))
  rw [hy, map_zero]
  exact zero_mem _

lemma isCompl_of_pieces {ι : Type*} {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (f : V →ₗ[ℂ] ∀ i, W i) (hf : Function.Bijective f)
    {U U' : Submodule ℂ V} {S T : ∀ i, Submodule ℂ (W i)}
    (hS : ∀ x, x ∈ U ↔ ∀ i, f x i ∈ S i)
    (hT : ∀ x, x ∈ U' ↔ ∀ i, f x i ∈ T i)
    (h : ∀ i, IsCompl (S i) (T i)) :
    IsCompl U U' := by
  constructor

  · rw [Submodule.disjoint_def]
    intro x hx hx'
    apply hf.1
    rw [map_zero]
    funext i
    exact Submodule.disjoint_def.mp (h i).disjoint _ ((hS x).mp hx i) ((hT x).mp hx' i)
  · rw [codisjoint_iff_le_sup]
    intro x _
    choose y hy z hz e using fun i => Submodule.mem_sup.mp
      (show f x i ∈ S i ⊔ T i from by rw [(h i).sup_eq_top]; trivial)
    obtain ⟨a,rfl⟩ := hf.2 y
    obtain ⟨b,rfl⟩ := hf.2 z
    exact Submodule.mem_sup.mpr
      ⟨a,(hS a).mpr hy,b,(hT b).mpr hz,hf.1 ((map_add f ..).trans (funext e))⟩

end Opposed
end OAI.AlgebraicGeometry.Langlands.Betti

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Scroll

/-!
# Stacks of row tests
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Digit Mist Filter BLine Study TensorProduct
open scoped ENNReal Topology

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {D : Type} [AddCommGroup D]

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
  [Module (AinfC p) M] [Module (AinfC p) N]
variable {L : Type} [CommRing L] [Algebra (AinfC p) L]

lemma ream_ι (c : D →+ L ⊗[A] M) (s : L) (x : D) :
    ream c (s ⊗ₜ[A] DA.ι p x) = s • c x := by
  rw [ream, LinearMap.liftBaseChange_tmul, DA.extend_ι]

@[elab_as_elim]
private lemma ream_induct {motive : L ⊗[A] DA p D → Prop}
    (x : L ⊗[A] DA p D) (basic : ∀ s d, motive (s ⊗ₜ[A] DA.ι p d))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  induction x with
  | add _ _ i j => exact add _ _ i j
  | tmul s m =>
    induction m using DA.induction_on with
    | smul => rw [← smul_tmul]; exact basic ..
    | add _ _ i j => rw [tmul_add]; exact add _ _ i j

lemma ream_range (c : D →+ L ⊗[A] M) :
    (ream c).range = Submodule.span L (Set.range c) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    induction x using ream_induct with
    | basic => rw [ream_ι]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
    | add _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨_, (ream_ι c 1 x).trans (one_smul _ _)⟩

lemma extend_range (c : D →+ M) :
    (DA.extend p c).range = Submodule.span A (Set.range c) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    induction x using DA.induction_on with
    | smul =>
      rw [map_smul, DA.extend_ι]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
    | add _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨_, DA.extend_ι ..⟩

def stitch (c : D →+ L ⊗[A] M) (d : D →+ L ⊗[A] N) : D →+ L ⊗[A] (M × N) :=
  ((LinearMap.inl A M N).baseChange L).toAddMonoidHom.comp c +
    ((LinearMap.inr A M N).baseChange L).toAddMonoidHom.comp d

variable (c : D →+ L ⊗[AinfC p] M) (e : D →+ L ⊗[AinfC p] N)

lemma stitch_apply (x : D) : stitch c e x =
    (LinearMap.inl A M N).baseChange L (c x) +
    (LinearMap.inr A M N).baseChange L (e x) := rfl

private lemma ream_stitch (x : L ⊗[A] DA p D) : ream (stitch c e) x =
    (LinearMap.inl A M N).baseChange L (ream c x) +
    (LinearMap.inr A M N).baseChange L (ream e x) := by
  induction x using ream_induct with
  | basic => simp only [ream_ι, stitch_apply, map_smul, smul_add]
  | add _ _ i j =>
    simp only [map_add, i, j]
    exact add_add_add_comm ..

private lemma inls (m : L ⊗[A] M) :
    (LinearMap.fst A M N).baseChange L ((LinearMap.inl A M N).baseChange L m) = m ∧
    (LinearMap.snd A M N).baseChange L ((LinearMap.inl A M N).baseChange L m) = 0 := by
  induction m with
  | add _ _ i j => simp only [map_add, i, j, add_zero, true_and]
  | tmul => simp

private lemma inrs (n : L ⊗[A] N) :
    (LinearMap.fst A M N).baseChange L ((LinearMap.inr A M N).baseChange L n) = 0 ∧
    (LinearMap.snd A M N).baseChange L ((LinearMap.inr A M N).baseChange L n) = n := by
  induction n with
  | add _ _ i j => simp only [map_add, i, j, add_zero, true_and]
  | tmul => simp

lemma ker_ream_stitch :
    (ream (stitch c e)).ker = (ream c).ker ⊓ (ream e).ker := by
  refine Submodule.ext fun x => ?_
  rw [LinearMap.mem_ker, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, ream_stitch]
  constructor
  · intro h
    have h₁ := congrArg ((LinearMap.fst A M N).baseChange L) h
    have h₂ := congrArg ((LinearMap.snd A M N).baseChange L) h
    rw [map_add, (inls _).1, (inrs _).1, add_zero, map_zero] at h₁
    rw [map_add, (inls _).2, (inrs _).2, zero_add, map_zero] at h₂
    exact ⟨h₁,h₂⟩
  · rintro ⟨hc,he⟩
    rw [hc, he, map_zero, map_zero, add_zero]

variable {S : Type} [CommRing S] [Algebra (AinfC p) S]

/-- Row test induced in extension via σ. -/
def relay (σ : L →ₐ[A] S) (c : D →+ L ⊗[A] M) :=
  ream ((spout σ).toAddMonoidHom.comp c)

/-- Row test induced in base. -/
def flush (τ : L →ₐ[A] A) (c : D →+ L ⊗[A] M) :=
  DA.extend p ((soak τ).toAddMonoidHom.comp c)

lemma ker_relay (σ : L →ₐ[A] S) :
    (relay σ (stitch c e)).ker = (relay σ c).ker ⊓ (relay σ e).ker := by
  unfold relay
  have h : (spout σ).toAddMonoidHom.comp (stitch c e) =
      stitch ((spout σ).toAddMonoidHom.comp c) ((spout σ).toAddMonoidHom.comp e) := by
    refine AddMonoidHom.ext fun x => ?_
    change spout σ (stitch c e x) = _
    rw [stitch_apply, map_add, spout_natural, spout_natural]
    rfl
  rw [h, ker_ream_stitch]

lemma ker_flush (τ : L →ₐ[A] A) :
    (flush τ (stitch c e)).ker = (flush τ c).ker ⊓ (flush τ e).ker := by
  have h : flush τ (stitch c e) = (flush τ c).prod (flush τ e) := by
    apply DA.ext
    intro x
    simp only [flush, LinearMap.prod_apply, Function.prod, DA.extend_ι]
    change soak τ (stitch c e x) = _
    rw [stitch_apply, map_add, soak_natural, soak_natural]
    change (_,0) + (0,_) = _
    rw [Prod.mk_add_mk, add_zero, zero_add]
    rfl
  rw [h, LinearMap.ker_prod]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

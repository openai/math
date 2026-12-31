module

import Mathlib.Algebra.Order.BigOperators.Group.Finset

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length

/-!
# Subquotient comparisons with a loss in length

`E.Monor X Y ε`: there's a span of linear maps `X ← W → Y` projecting
onto `X`, with ambiguity in `X` of length at most `ε`.
Thus `X` modulo a submodule of length ≤ `ε` is a subquotient of `Y`.
-/

@[expose] public section

open scoped ENNReal
open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

variable (E : Point)

def Monor (X Y : Type) [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
    (ε : ℝ≥0∞) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module E.R W)
    (f : W →ₗ[E.R] X) (g : W →ₗ[E.R] Y),
    Surjective f ∧ E.length (g.ker.map f) ≤ ε

variable {X Y Z W : Type} [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
  [AddCommGroup Z] [Module E.R Z] [AddCommGroup W] [Module E.R W] {ε δ : ℝ≥0∞}

theorem monor (f : W →ₗ[E.R] X) (g : W →ₗ[E.R] Y)
    (hf : Surjective f) (h : E.length (g.ker.map f) ≤ ε) :
    E.Monor X Y ε :=
  ⟨W, inferInstance, inferInstance, f, g, hf, h⟩

theorem monor_ker (f : W →ₗ[E.R] X) (g : W →ₗ[E.R] Y)
    (hf : Surjective f) (h : ∀ w, g w = 0 → f w = 0) :
    E.Monor X Y 0 := by
  refine E.monor f g hf ?_
  rw [E.length_map]
  exact le_of_eq ((E.stable_submodule g.ker).h_subset h)

theorem monor_of_ker (f : X →ₗ[E.R] Y) (h : E.length f.ker ≤ ε) :
    E.Monor X Y ε :=
  E.monor LinearMap.id f (fun x => ⟨x,rfl⟩) ((E.length_map_le _ _).trans h)

theorem monor_of_injective (f : X →ₗ[E.R] Y) (hf : Injective f) : E.Monor X Y 0 :=
  E.monor_ker LinearMap.id f (fun x => ⟨x,rfl⟩) (fun _ h => hf (h.trans (map_zero _).symm))

theorem monor_of_surjective (f : X →ₗ[E.R] Y) (hf : Surjective f) : E.Monor Y X 0 :=
  E.monor_ker f LinearMap.id hf (by simp)

theorem monor_of_equiv (e : X ≃ₗ[E.R] Y) : E.Monor X Y 0 :=
  E.monor_of_injective e e.injective

theorem monor_top : E.Monor X Y ⊤ :=
  E.monor_of_ker 0 le_top

namespace Monor

variable {E}

theorem mono (h : E.Monor X Y ε) (hle : ε ≤ δ) : E.Monor X Y δ :=
  let ⟨_, _, _, f, g, hf, hg⟩ := h
  E.monor f g hf (hg.trans hle)

theorem refl : E.Monor X X ε :=
  (E.monor_of_surjective LinearMap.id (fun x => ⟨x,rfl⟩)).mono zero_le

theorem length (h : E.Monor X Y ε) : E.length X ≤ E.length Y + ε := by
  obtain ⟨_, _, _, f, g, hf, hg⟩ := h
  rw [← E.length_top, ← LinearMap.range_eq_top.mpr hf, E.length_range]
  refine (stable_univ.h_triangle g.ker _).trans (add_le_add ?_ ?_)
  · rw [← E.length_range]
    exact E.length_submodule_le _
  · rwa [← E.length_map]

private theorem loss (f : W →ₗ[E.R] X) (g : W →ₗ[E.R] Y) (w : Z →ₗ[E.R] W) :
    E.h ((g.comp w).ker : Set Z) (f.comp w).ker ≤ E.length (g.ker.map f) := by
  rw [E.length_map]
  exact (E.equivar_linearMap w).h_preimage_le g.ker f.ker

theorem trans (h : E.Monor X Y ε) (j : E.Monor Y Z δ) : E.Monor X Z (ε + δ) := by
  obtain ⟨A, _, _, f, g, hf, hg⟩ := h
  obtain ⟨B, _, _, p, q, hp, hq⟩ := j
  let a₀ := LinearMap.fst E.R A B
  let b₀ := LinearMap.snd E.R A B
  let W := (g.comp a₀ - p.comp b₀).ker
  let a := a₀.comp W.subtype
  let b := b₀.comp W.subtype
  have e : g.comp a = p.comp b :=
    LinearMap.ext fun w => sub_eq_zero.mp w.property
  refine E.monor (f.comp a) (q.comp b) ?_ ?_
  · intro x
    obtain ⟨x',hx⟩ := hf x
    obtain ⟨y',hy⟩ := hp (g x')
    exact ⟨⟨(x',y'),sub_eq_zero.mpr hy.symm⟩, hx⟩
  · rw [E.length_map, add_comm]
    refine ((E.stable_submodule _).h_triangle (g.comp a).ker _).trans (add_le_add ?_ ?_)
    · rw [e]
      exact (loss p q b).trans hq
    · exact (loss f g a).trans hg

theorem trans_zero (h : E.Monor X Y ε) (j : E.Monor Y Z 0) : E.Monor X Z ε := by
  simpa using h.trans j

theorem zero_trans (h : E.Monor X Y 0) (j : E.Monor Y Z ε) : E.Monor X Z ε := by
  simpa using h.trans j

theorem pi {ι : Type} [Fintype ι] {X Y : ι → Type} [∀ i, AddCommGroup (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module E.R (X i)] [∀ i, Module E.R (Y i)]
    {ε : ι → ℝ≥0∞} (h : ∀ i, E.Monor (X i) (Y i) (ε i)) :
    E.Monor (∀ i, X i) (∀ i, Y i) (∑ i, ε i) := by
  unfold Monor at h
  choose A a b f g hf hg using h
  refine E.monor (LinearMap.piMap f) (LinearMap.piMap g) ?_ ?_
  · intro x
    choose y hy using fun i => hf i (x i)
    exact ⟨y, funext hy⟩
  · let P i := (g i).ker.map (f i)
    let v := LinearMap.piMap fun i => (P i).subtype
    calc
      _ ≤ E.length v.range := by
        apply E.length_mono
        rintro _ ⟨y,h,rfl⟩
        have h' i : g i (y i) = 0 := congrFun (show LinearMap.piMap g y = 0 from h) i
        exact ⟨fun i => ⟨_, y i, h' i, rfl⟩, rfl⟩
      _ ≤ E.length (∀ i, P i) := E.length_le_of_surjective _ v.surjective_rangeRestrict
      _ ≤ _ := (E.length_pi _).le.trans (Finset.sum_le_sum (fun i _ => hg i))

end Monor
end OAI.NumberTheory.Langlands.BlochKato.TP.Point

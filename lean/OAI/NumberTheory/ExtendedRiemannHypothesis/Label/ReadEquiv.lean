module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Read

/-!
# Changes of labels for reads

Pulling back a signal, swapping two reads, adding an independent
context, and subtracting an available share decomposition.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Shares

variable {E F G H : Type} [AddCommGroup G] [AddCommGroup H]

/-- Same shares, changing the base label. -/
def mapBase {ι : Type} (f : F → E) {x : E → G} :
    Shares ι (x ∘ f) → Shares ι x :=
  fun a => ⟨f a.base, a.part, a.sum_part⟩

@[simp] lemma mapBase_base {ι : Type} (f : F → E) {x : E → G} (a : Shares ι (x ∘ f)) :
    (mapBase f a).base = f a.base := rfl

@[simp] lemma mapBase_part {ι : Type} (f : F → E) {x : E → G} (a : Shares ι (x ∘ f)) :
    (mapBase f a).part = a.part := rfl

lemma mapBase_surjective {ι : Type} {f : F → E} (hf : Function.Surjective f) (x : E → G) :
    Function.Surjective (mapBase f : _ → Shares ι x) := by
  rintro ⟨e, p, hp⟩
  obtain ⟨a, rfl⟩ := hf e
  exact ⟨⟨a, p, hp⟩, rfl⟩

/-- Swap reads along two signals of the same base label. -/
def swap (ι κ : Type) (x : E → G) (y : E → H) :
    Shares κ (fun a : Shares ι x => y a.base) ≃
      Shares ι (fun a : Shares κ y => x a.base) where
  toFun a := ⟨⟨a.base.base, a.part, a.sum_part⟩, a.base.part, a.base.sum_part⟩
  invFun b := ⟨⟨b.base.base, b.part, b.sum_part⟩, b.base.part, b.base.sum_part⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Read the first of two independent factors. -/
def prod (ι : Type) (x : E → G) (F : Type) :
    Shares ι (fun e : E × F => x e.1) ≃ Shares ι x × F where
  toFun a := (⟨a.base.1, a.part, a.sum_part⟩, a.base.2)
  invFun b := ⟨(b.1.base, b.2), b.1.part, b.1.sum_part⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Subtract a given share decomposition of `x`. -/
def subtract {ι : Type} [Finite ι] {x : E → G}
    (u : ι → E → G) (hu : ∀ e, ∑ᶠ i, u i e = x e) :
    Shares ι x ≃ E × Shares ι (fun _ : Unit => (0 : G)) where
  toFun a := (a.base, ⟨(), fun i => a.part i - u i a.base, by
    cases nonempty_fintype ι
    rw [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, ← finsum_eq_sum_of_fintype,
      ← finsum_eq_sum_of_fintype, a.sum_part, hu, sub_self]⟩)
  invFun b := ⟨b.1, fun i => b.2.part i + u i b.1, by
    cases nonempty_fintype ι
    rw [finsum_eq_sum_of_fintype, Finset.sum_add_distrib, ← finsum_eq_sum_of_fintype,
      ← finsum_eq_sum_of_fintype, b.2.sum_part, hu, zero_add]⟩
  left_inv a := Shares.ext rfl (funext fun i => sub_add_cancel ..)
  right_inv b := Prod.ext rfl (Shares.ext rfl (funext fun i => add_sub_cancel_right ..))

end Shares

namespace View

variable {ι κ E F G H : Type} [Finite ι] [Finite κ] [AddCommGroup G] [AddCommGroup H]

lemma read_comap (f : F → E) (V : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    (V.comap f).read (x ∘ f) s = (V.read x s).comap (Shares.mapBase f) := rfl

lemma read_swap (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (y : E → H) (t : κ → Finset Plane) :
    (V.read x s).read (fun a => y a.base) t =
      ((V.read y t).read (fun b => x b.base) s).comap (Shares.swap ι κ x y) := by
  ext
  simp only [rel_read, rel_comap]
  exact ⟨fun ⟨⟨h, hx⟩, hy⟩ => ⟨⟨h, hy⟩, hx⟩, fun ⟨⟨h, hy⟩, hx⟩ => ⟨⟨h, hx⟩, hy⟩⟩

lemma read_prod (V : View Plane E) (W : View Plane F) (x : E → G)
    (s : ι → Finset Plane) :
    (V.prod W).read (fun a => x a.1) s =
      ((V.read x s).prod W).comap (Shares.prod ι x F) := by
  ext
  simp only [rel_read, rel_prod, rel_comap]
  exact ⟨fun ⟨⟨h, w⟩, hx⟩ => ⟨⟨h, hx⟩, w⟩, fun ⟨⟨h, hx⟩, w⟩ => ⟨⟨h, w⟩, hx⟩⟩

lemma read_subtract (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (u : ι → E → G) (hu : ∀ e, ∑ᶠ i, u i e = x e)
    (h₀ : ∀ i, V.Has 0 (u i)) (h : ∀ i t, t ∈ s i → V.Has t (u i)) :
    V.read x s =
      (V.prod ((⊥ : View Plane Unit).read (fun _ => (0 : G)) s)).comap (Shares.subtract u hu) := by
  ext t a b
  simp only [rel_read, rel_prod, rel_comap, rel_bot, true_and]
  constructor
  · rintro ⟨hV, ha, ht⟩
    refine ⟨hV, ?_, fun i hi => congrArg₂ (· - ·) (ht i hi) (h i t hi hV)⟩
    rintro rfl
    exact funext fun i => congrArg₂ (· - ·) (congrFun (ha rfl) i) (h₀ i hV)
  · rintro ⟨hV, ha, ht⟩
    change V.rel t a.base b.base at hV
    refine ⟨hV, ?_, ?_⟩
    · rintro rfl
      funext i
      have e : a.part i - u i a.base = b.part i - u i b.base := congrFun (ha rfl) i
      rw [h₀ i hV] at e
      exact sub_left_inj.mp e
    · intro i hi
      have e : a.part i - u i a.base = b.part i - u i b.base := ht i hi
      rw [h i t hi hV] at e
      exact sub_left_inj.mp e

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis

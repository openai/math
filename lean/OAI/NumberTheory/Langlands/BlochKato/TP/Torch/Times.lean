module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Raw

/-!
# Multiplicative translation of words
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter MPoly Stage
open MvPolynomial (C X mem_support_iff)

variable {μ : Type} {u : Ultrafilter ℕ}

def times (τ : Raw μ u) (X : Word μ u) : Word μ u :=
  X.map (AddMonoidHom.mulLeft τ)

variable {τ : Raw μ u} {X Y : Word μ u}

lemma mem_times {y} : y ∈ times τ X ↔ ∃ x ∈ X, τ * x = y := Iff.rfl
lemma times_mono (τ : Raw μ u) (h : X ≤ Y) : times τ X ≤ times τ Y :=
  Set.image_mono h

lemma times_one (X : Word μ u) : times 1 X = X := by
  ext y
  simp only [mem_times, one_mul, exists_eq_right]

lemma times_mul (σ τ : Raw μ u) (X : Word μ u) : times (σ * τ) X = times σ (times τ X) := by
  ext y
  simp only [mem_times, mul_assoc]
  constructor
  · rintro ⟨_, hx, rfl⟩; exact ⟨_, ⟨_, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, hx, rfl⟩, rfl⟩; exact ⟨_, hx, rfl⟩

lemma times_mem_iff (ht : τ ≠ 0) {x} : τ * x ∈ times τ X ↔ x ∈ X := by
  simp only [mem_times, mul_right_inj' ht, exists_eq_right]

lemma times_inf (ht : τ ≠ 0) (X Y : Word μ u) :
    times τ (X ⊓ Y) = times τ X ⊓ times τ Y := by
  refine le_antisymm (le_inf (times_mono _ inf_le_left) (times_mono _ inf_le_right)) ?_
  rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
  exact (times_mem_iff ht).2 ⟨hx, (times_mem_iff ht).1 hy⟩

lemma times_bot (τ : Raw μ u) : times τ ⊥ = ⊥ := AddSubgroup.map_bot _
lemma times_sup (τ : Raw μ u) (X Y : Word μ u) :
    times τ (X ⊔ Y) = times τ X ⊔ times τ Y := AddSubgroup.map_sup _ _ _

lemma send_mul (t : ℕ → Poly μ) :
    send u (fun n x => t n * x) = fun x : Raw μ u => ↑t * x := by
  funext x
  induction x using Germ.inductionOn; rfl

lemma ground_times (t : ℕ → Poly μ) (X : Word μ u) :
    ground (times (↑t : Raw μ u) X) = send u (fun n x => t n * x) '' ground X := by
  rw [send_mul]; rfl

lemma Fits.times (hx : Fits X) (τ : Raw μ u) : Fits (times τ X) := by
  induction τ using Germ.inductionOn
  rw [Fits, ground_times]
  exact SmallEnough.image hx _

variable (hu : (u : Filter ℕ) ≤ atTop)
include hu

lemma Tame.times (hx : Tame X) (τ : Raw μ u) : Tame (times τ X) := by
  induction τ using Germ.inductionOn
  rw [Tame, ground_times]
  exact Nested.image hu hx _

lemma Legal.times (hx : Legal X) (τ : Raw μ u) : Legal (times τ X) :=
  ⟨hx.tame.times hu _, hx.fits.times _⟩

lemma Rate_times (ht : τ ≠ 0) (hx : Legal X) : Rate (times τ X) = Rate X := by
  induction τ using Germ.inductionOn
  unfold Rate
  rw [ground_times]
  refine price_image_inj hu hx.tame hx.fits ⟨_, X.zero_mem⟩ ?_
  rw [send_mul]
  exact fun _ _ _ _ e => mul_left_cancel₀ ht e

lemma rate_times (F : GField) (ht : τ ≠ 0) (hx : Legal X) :
    rate F (times τ X) = rate F X := by
  unfold rate
  rw [Rate_times hu ht hx]

lemma gapW_times (F : GField) (ht : τ ≠ 0) (hx : Legal X) (hy : Legal Y) :
    gapW F (times τ X) (times τ Y) = gapW F X Y := by
  unfold gapW
  rw [← times_inf ht, rate_times hu F ht hx, rate_times hu F ht (hx.inf hy)]

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch

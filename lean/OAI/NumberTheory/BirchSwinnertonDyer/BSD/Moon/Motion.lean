module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Invariant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base

/-!
# From path data to a living box

The only condition needed on the transport is that every germ
extends to a path-invariant family on an étale neighborhood.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

variable {X : Land}

abbrev Motion (M : X.Pt → DG) :=
  ∀ ⦃x y⦄, Jet x y → (M x).Hom (M y)

namespace Motion
variable {M : X.Pt → DG} (μ : Motion M) {Y : Land}

def Stable (f : Y ⟶ X) (s : ∀ y, M (f y)) : Prop :=
  ∀ ⦃a b⦄ (t : Jet a b), μ (t.map f) (s a) = s b

structure Works : Prop where
  bdd : ∃ i, ∀ x, (M x).GE i
  bij : ∀ ⦃x y⦄ (t : Jet x y), Function.Bijective (μ t)
  realize : ∀ P : ∀ x, M x → Prop,
    (∀ ⦃Y⦄ (f : Y ⟶ X), Et f → ∀ s, μ.Stable f s → ∀ y, P (f y) (s y)) →
      ∀ x α, P x α

variable {μ} {f : Y ⟶ X} {s : ∀ y, M (f y)}

theorem Stable.res (h : μ.Stable f s) {Z : Land} (g : Z ⟶ Y) :
    μ.Stable (g ≫ f) (fun z => s (g z)) := by
  intro a b t
  rw [t.map_comp]
  exact h (t.map g)

theorem Works.law (h : μ.Works) : Box.Law M (fun _ f => μ.Stable f) where
  bdd := h.bdd
  gl_zero _ _ _ _ _ := map_zero _
  gl_add _ _ _ _ hs ht _ _ _ := by rw [map_add, hs, ht]
  gl_neg _ _ _ hs _ _ _ := by rw [map_neg, hs]
  gl_d _ _ _ hs _ _ _ := by rw [← DG.Hom.d_apply₀, hs]
  gl_part _ _ _ hs _ _ _ _ := by rw [← DG.Hom.part_apply₀, hs]
  gl_res _ _ _ hs _ := hs.res
  sep _ f s hs P k :=
    jet_local _ (by
      intro x y t
      rw [← (h.bij (t.map f)).1.eq_iff, hs, map_zero]) P k
  descent _ f s l := by
    intro x y t
    refine l.jet_ind (fun a b t => μ (t.map f) (s a) = s b) ?_ x y t
    intro Z g _ st a b t
    rw [← t.map_comp]
    exact st t
  realize Y f P k y α := by
    refine h.realize
      (fun x β => ∀ y, x = f y → ∀ a, β ≍ a → P y a) ?_ (f y) α y rfl α .rfl
    intro Z g eg s hs z y e a ea
    obtain ⟨W, p, q, w, eq, sq, rfl, rfl⟩ := eg.common f e
    have : ∃ d, μ.Stable (p ≫ g) d ∧ d w ≍ a := ⟨_, hs.res p, ea⟩
    rw [sq] at this
    obtain ⟨d, hd, e⟩ := this
    cases eq_of_heq e
    exact k q eq d hd w

namespace Works

@[instance_reducible]
def box (h : μ.Works) : Box X := ⟨M, _, h.law⟩

theorem fly (h : μ.Works) {x y} (t : Jet x y) : h.box.fly t = μ t := by
  ext α
  induction x, y, t, α using Box.jet_ind with
  | k _ _ _ hs _ _ t => rw [hs.fly]; exact (hs t).symm

theorem lives (h : μ.Works) : h.box.Lives := by
  intro x y t
  rw [fly]; exact h.bij _

end Works
end Motion
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer

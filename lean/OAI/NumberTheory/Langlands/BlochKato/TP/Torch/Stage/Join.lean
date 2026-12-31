module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Stage.Exact

/-!
# Modularity of price
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter

namespace Stage

variable {u : Ultrafilter ℕ} {g : ℕ} {α β : Type} [AddCommGroup α] [AddCommGroup β]
variable {X Y : AddSubgroup (Lens u α)}

def both (X : AddSubgroup (Lens u α)) (Z : AddSubgroup (Lens u β)) :
    AddSubgroup (Lens u (α × β)) where
  carrier := duo X Z
  zero_mem' := ⟨X.zero_mem, Z.zero_mem⟩
  add_mem' := by
    intro a b
    refine Germ.inductionOn₂ a b ?_
    rintro _ _ ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨X.add_mem ha hb, Z.add_mem ha' hb'⟩
  neg_mem' := by
    intro a
    induction a using Germ.inductionOn
    exact fun h => ⟨X.neg_mem h.1, Z.neg_mem h.2⟩


def diff (u : Ultrafilter ℕ) : Lens u (α × α) → Lens u α :=
  send u (fun _ z => z.1 - z.2)

lemma diff_eq (z : Lens u (α × α)) : diff u z = fst z - snd z := by
  induction z using Germ.inductionOn; rfl

abbrev ground (X : AddSubgroup (Lens u α)) : Set (Lens u α) := X

lemma as_join (X Y : AddSubgroup (Lens u α)) :
    ground (X ⊔ Y) = diff u '' duo (ground X) (ground Y) := by
  ext z
  change z ∈ X ⊔ Y ↔ _
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, pair_mem hx (Y.neg_mem hy), by
      rw [diff_eq, fst_pair, snd_pair, sub_neg_eq_add]⟩
  · rintro ⟨a, ⟨h, h'⟩, rfl⟩
    exact ⟨_, h, _, Y.neg_mem h', by rw [diff_eq, sub_eq_add_neg]⟩

lemma Nested.join (hu : (u : Filter ℕ) ≤ atTop)
    (hx : Nested (ground X)) (hy : Nested (ground Y)) : Nested (ground (X ⊔ Y)) := by
  rw [as_join]
  exact (hx.duo hy).image hu _

lemma SmallEnough.join (hx : SmallEnough g (ground X)) (hy : SmallEnough g (ground Y)) :
    SmallEnough g (ground (X ⊔ Y)) := by
  rw [as_join]
  exact (hx.duo hy).image _

lemma price_modular (hu : (u : Filter ℕ) ≤ atTop)
    (tx : Nested (ground X)) (ty : Nested (ground Y))
    (sx : SmallEnough g (ground X)) (sy : SmallEnough g (ground Y)) :
    price g (ground (X ⊓ Y)) + price g (ground (X ⊔ Y)) =
      price g (ground X) + price g (ground Y) := by
  rw [← price_duo hu tx sx ⟨_, X.zero_mem⟩ ty sy ⟨_, Y.zero_mem⟩]
  have h (a b : Lens u (α × α)) : diff u (a - b) = diff u a - diff u b := by
    have hf : fst (a - b) = fst a - fst b := by
      refine Germ.inductionOn₂ a b ?_; intros; rfl
    have hs : snd (a - b) = snd a - snd b := by
      refine Germ.inductionOn₂ a b ?_; intros; rfl
    rw [diff_eq, diff_eq, diff_eq, hf, hs, sub_sub_sub_comm]
  refine Eq.trans ?_ (price_exact hu (W := both X Y)
    (tx.duo ty) (sx.duo sy) (fun a _ b _ => h a b)).symm
  let K := duo (ground X) (ground Y) ∩ diff u ⁻¹' {0}
  change _ = price g K + price g (diff u '' duo (ground X) (ground Y))
  rw [← as_join]
  refine congrArg (· + _) ?_
  let D := send u (fun _ (a : α) => (a,a))
  have dp (x) : D x = pair x x := by induction x using Germ.inductionOn; rfl
  have hk : K = D '' ground (X ⊓ Y) := by
    apply Set.Subset.antisymm
    · rintro z ⟨⟨hx, hy⟩, (hz : diff u z = 0)⟩
      rw [diff_eq, sub_eq_zero] at hz
      refine ⟨fst z, ⟨hx, by rw [hz]; exact hy⟩, ?_⟩
      rw [dp]
      nth_rw 2 [hz]
      exact pair_eta z
    · rintro _ ⟨x, ⟨hx, hy⟩, rfl⟩
      rw [dp]
      exact ⟨pair_mem hx hy, show diff u _ = 0 by
        rw [diff_eq, fst_pair, snd_pair, sub_self]⟩
  rw [hk]
  refine (price_image_inj hu (tx.inter ty) (sx.sub Set.inter_subset_left)
    ⟨_, X.zero_mem, Y.zero_mem⟩ ?_).symm
  apply Function.Injective.injOn
  exact Function.LeftInverse.injective (g := fst) (fun x => by change fst (D x) = _; rw [dp, fst_pair])

end Stage

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch

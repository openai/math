module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Trace

/-!
# Echo pairs of words and equality of their normalized rates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open Filter MPoly

variable {μ : Type} {u : Ultrafilter ℕ} {F E : GField}

structure Echo (M : Mirror F E) (X Y : Word μ u) : Prop where
  left : X ≤ over u F
  right : Y ≤ over u E
  up (i) ⦃z⦄ : z ∈ X → gem u (M.b i) * z ∈ Y
  down (i) : Sends (M.down u i) Y X

namespace Echo

variable {M : Mirror F E} {X X' Y Y' : Word μ u}

lemma inf (h : Echo M X Y) (h' : Echo M X' Y') : Echo M (X ⊓ X') (Y ⊓ Y') where
  left := inf_le_left.trans h.left
  right := inf_le_left.trans h.right
  up _ _ hx := ⟨h.up _ hx.1, h'.up _ hx.2⟩
  down _ := (h.down _).inf (h'.down _)

lemma shift (h : Echo M X Y) {τ : Raw μ u} (ht : τ ∈ over u F) :
    Echo M (times τ X) (times τ Y) where
  left := by
    rintro _ ⟨x,hx,rfl⟩
    exact over_mul ht (h.left hx)
  right := by
    rintro _ ⟨y,hy,rfl⟩
    exact over_mul (over_mono M.incl ht) (h.right hy)
  up i := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, h.up i hx, mul_left_comm ..⟩
  down i := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_, h.down i hy, (M.down_pull ht ..).symm⟩

def band (M : Mirror F E) (X : Word μ u) (s : Finset (Fin M.n)) :=
  s.sup fun i => times (gem u (M.b i)) X

lemma band_all (h : Echo M X Y) : band M X Finset.univ = Y := by
  apply le_antisymm
  · apply Finset.sup_le
    rintro i _ _ ⟨x,hx,rfl⟩
    exact h.up i hx
  · intro y hy
    rw [← M.expand_word (h.right hy)]
    refine AddSubgroup.sum_mem _ (fun i hi => ?_)
    have hi : times (gem u (M.b i)) X ≤ band M X Finset.univ :=
      Finset.le_sup (f := fun j => times (gem u (M.b j)) X) hi
    exact hi ⟨_, h.down i hy, rfl⟩

lemma band_inf {s : Finset (Fin M.n)} {i} (hi : i ∉ s) (hx : X ≤ over u F) :
    times (gem u (M.b i)) X ⊓ band M X s = ⊥ := by
  have hs : band M X s ≤ (M.down u i).ker := by
    apply Finset.sup_le
    rintro j hj _ ⟨x,hm,rfl⟩
    have hne : i ≠ j := by rintro rfl; contradiction
    change M.down u i (gem u (M.b j) * x) = 0
    rw [M.down_up (hx hm), ite_eq_right hne]
  apply bot_unique
  rintro _ ⟨⟨x,hm,rfl⟩, hb⟩
  have : M.down u i (gem u (M.b i) * x) = 0 := AddMonoidHom.mem_ker.mp (hs hb)
  rw [M.down_up (hx hm), ite_eq_left rfl] at this
  rw [this, map_zero]
  exact AddSubgroup.zero_mem _

variable (hu : (u : Filter ℕ) ≤ atTop)
include hu

lemma mass (h : Echo M X Y) (hx : Legal X) : Legal Y ∧ rate E Y = rate F X := by
  have hb (s : Finset (Fin M.n)) : Legal (band M X s) ∧ Rate (band M X s) = s.card * Rate X := by
    induction s using Finset.induction_on with
    | empty => simp [band, legal_bot, Rate_bot]
    | @insert i s hi ih =>
      have hl := hx.times hu (gem u (M.b i))
      have hr := Rate_modular hu hl ih.1
      rw [band_inf hi h.left, Rate_bot, zero_add,
        Rate_times hu (gem_ne (M.nz i)) hx, ih.2] at hr
      have he : band M X (insert i s) = times (gem u (M.b i)) X ⊔ band M X s :=
        Finset.sup_insert
      rw [he, hr, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      exact ⟨hl.sup hu ih.1, by ring⟩
  specialize hb Finset.univ
  rw [h.band_all, Finset.card_univ, Fintype.card_fin] at hb
  refine ⟨hb.1, ?_⟩
  rw [rate, rate, hb.2]
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr E.d_pos.ne') (Nat.cast_ne_zero.mpr F.d_pos.ne')).mpr
  rw [← M.deg, Nat.cast_mul]
  ring

end Echo

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Show
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

private lemma riemann (X : A.C) (w : ℝ → ℝ)
    (step : ∀ a b, 0 ≤ a → a < b → w b - w a ≤ (b-a) * size (geCut X (-b))) :
    MonotoneOn (fun t ↦ H0 X t - w t) (Set.Ici 0) := by
  intro a ha b _ hab
  rcases hab.eq_or_lt with h|h
  · exact h ▸ le_rfl
  let r x := size (geCut X (-x))
  let D x := H0 X x - w x
  suffices g : ∀ u > 0, ∀ n : ℕ, D a + u*r a ≤ D (a+n*u) + u*r (a+n*u) by
    by_contra! e
    have z : 0 < D a - D b := sub_pos.mpr e
    obtain ⟨n,hn⟩ := exists_nat_gt (max ((b-a)*(r b-r a)/(D a-D b)) 0)
    rw [max_lt_iff, div_lt_iff₀ z] at hn
    have := g _ (div_pos (sub_pos.mpr h) hn.2) n
    rw [mul_div_cancel₀ _ hn.2.ne', add_sub_cancel] at this
    have hn' := hn.2
    field_simp at this
    linarith only [hn.1,this]
  intro u hu n
  induction n with
  | zero => simp
  | succ n ih =>
    apply ih.trans
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    let x := a+n*u
    have hx : 0 ≤ x := add_nonneg ha (by positivity)
    change D x + u*r x ≤ D (x+u) + u*r (x+u)
    have s := step x (x+u) hx (lt_add_of_pos_right _ hu)
    have t := H0_support_ge X (-x) (x+u)
    rw [neg_neg] at t
    unfold D r; linarith only [s,t]

variable (T : Tape A)

structure Judged (F : Level) (W : T.ChoirLine X) (M : Subobject X) : Prop where
  slides : ∀ᶠ p in cofinite, Slides W p
  reads (a : ℝ) : T.Reads F (W a) M

def deficit (W : T.ChoirLine X) (M : Subobject X) (s : Cut X) (a : ℝ) : ℝ :=
  H0 ((M ⊓ sat s : Subobject X) : A.C) a - size (T.Γ a s ⊓ W a)

variable [Shifts A] [H.Good A] {T} [T.Good] [Neutral X] {W : T.ChoirLine X}
    {s : Cut X} {M : Subobject X}

theorem Judged.monotoneOn_deficit (h : T.Judged F W M) (hs : T.Core F s) (hr : Rational s) :
    MonotoneOn (T.deficit W M s) (Set.Ici 0) := by
  let V : T.ChoirLine X := fun a ↦ T.Γ a s ⊓ W a
  let L : A.C := (M ⊓ sat s : Subobject X)
  apply riemann L (fun a ↦ size (V a))
  have slides : ∀ᶠ p in cofinite, Slides V p := by
    filter_upwards [h.slides] with p hp
    intro a b e
    unfold V
    rw [pullCut_inf, hp e, hs.pull_radix_Γ p e]
  obtain ⟨p,hp⟩ := slides.exists
  obtain ⟨q,hq,hqp⟩ := (slides.and (show ∀ᶠ q in cofinite, q ≠ p by
    simp [eventually_cofinite])).exists
  intro a b ha hab
  apply ge_of_tendsto (((continuous_size.tendsto _).comp
    ((tendsto_geCut_left L _).comp (tendsto_neg_nhdsGT (a := b)))).const_mul (b-a))
  filter_upwards [self_mem_nhdsWithin] with c hc
  have clear : Clear (V b) := (hs.clear_Γ b).inf (h.reads b).clear
  obtain ⟨B,k,e⟩ :=
    ((h.reads b).mono clear inf_le_right le_rfl).optimizer hs hr inf_le_left
      (ha.trans_lt hab) (show b < c from hc)
  exact (k.increment hp hq (Ne.symm hqp) ha hab.le clear).trans_eq (by rw [e]; rfl)

omit [H.Good A] in
lemma deficit_zero (W : T.ChoirLine X) (M : Subobject X) (s : Cut X) {a}
    (ha : a ≤ 0) :
    T.deficit W M s a = 0 := by
  have r := size_mono (le_top (a := T.Γ a s ⊓ W a))
  rw [size_cut_top, mass_tensor, mass_obj, posPart_of_nonpos ha, zero_mul] at r
  have k := H0_sub_le (M ⊓ sat s) a
  rw [H0_neutral X, max_eq_right ha, zero_mul] at k
  rw [deficit, le_antisymm r (size_nonneg _), le_antisymm k (H0_nonneg ..), sub_self]

lemma Judged.nonneg (h : T.Judged F W M) (hs : T.Core F s) (hr : Rational s) (a) :
    0 ≤ T.deficit W M s a := by
  rcases le_total a 0 with ha|ha
  · exact (deficit_zero _ _ _ ha).ge
  · exact (deficit_zero _ _ _ (le_refl 0)).ge.trans
      (h.monotoneOn_deficit hs hr Set.self_mem_Ici ha ha)

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer

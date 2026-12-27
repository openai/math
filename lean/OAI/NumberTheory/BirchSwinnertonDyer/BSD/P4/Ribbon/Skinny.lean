module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Mirror


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P2

variable {I J : Type}

structure Skinny (C : Context) (u : I → ℝ) (X : I → Ribbon) : Prop extends Geo u X where
  valid (i) : (X i).Valid C
  card : Lin u (fun i => ((X i).support C.R.ref).card)
  scalar (i) : (X i).coeff = 1
  nonneg (i j) : 0 ≤ (X i).width j
  base_bound : ∃ M, ∀ i j, Pole.width |(X i).base j| ≤ M
  mass_bound : ∃ M, ∀ i j, j ∈ (X i).leaves → ((X i).star.spoke j).mass ≤ M

namespace Skinny

variable {C : Context} {u : I → ℝ} {X Y : I → Ribbon}

lemma ctrl (h : Skinny C u X) : Ctrl C u X :=
  ⟨h.toGeo,h.valid,h.card.poly⟩

lemma passive (h : Skinny C u X) (i) : (X i).Passive := fun j _ => h.nonneg i j


lemma comp (h : Skinny C u X) (f : J → I) : Skinny C (u ∘ f) (fun i => X (f i)) :=
  ⟨h.toGeo.comp f, fun _ => h.valid _, h.card.comp f,
    fun _ => h.scalar _, fun _ => h.nonneg _,
    h.base_bound.imp (fun _ b i => b (f i)), h.mass_bound.imp (fun _ b i => b (f i))⟩

lemma mono (h : Skinny C u X) {v} (e : Lin v u) : Skinny C v X :=
  ⟨h.toGeo.mono e, h.valid, h.card.mono e,
    h.scalar,h.nonneg,h.base_bound,h.mass_bound⟩

lemma congr (h : Skinny C u X) (e : ∀ i, X i = Y i) : Skinny C u Y := funext e ▸ h

lemma ite (h : Skinny C u X) (k : Skinny C u Y) (p : I → Prop) [DecidablePred p] :
    Skinny C u (fun i => if p i then X i else Y i) where
  toGeo := h.toGeo.ite k.toGeo p
  valid i := by split <;> [exact h.valid i; exact k.valid i]
  card := (h.card.ite p k.card).congr (by intro; split <;> rfl)
  scalar i := by split <;> [exact h.scalar i; exact k.scalar i]
  nonneg i j := by split <;> [exact h.nonneg i j; exact k.nonneg i j]
  base_bound := by
    obtain ⟨a,b⟩ := h.base_bound
    obtain ⟨c,d⟩ := k.base_bound
    refine ⟨max a c, fun i j => ?_⟩
    split <;> [exact le_max_of_le_left (b i j); exact le_max_of_le_right (d i j)]
  mass_bound := by
    obtain ⟨a,b⟩ := h.mass_bound
    obtain ⟨c,d⟩ := k.mass_bound
    refine ⟨max a c, fun i j => ?_⟩
    split
    · exact fun g => le_max_of_le_left (b i j g)
    · exact fun g => le_max_of_le_right (d i j g)

lemma card_le (h : Skinny C u X) (v : ∀ i, (Y i).Valid C)
    (e : ∀ i, (Y i).axes C ⊆ (X i).axes C) :
    Lin u (fun i => ((Y i).support C.R.ref).card) :=
  h.card.of_le' fun i => by
    rw [abs_of_nonneg (by positivity),Nat.cast_le]
    apply Finset.card_le_card
    rw [← Finset.coe_subset, (v i).coe_support, (h.valid i).coe_support]
    exact e i

lemma face_card (h : Skinny C u X) : Lin u (fun i => (X i).star.face.card) :=
  h.card.of_le' fun i => by
    rw [abs_of_nonneg (by positivity), Nat.cast_le]
    exact Finset.card_le_card (h.valid i).face_support

lemma leaves_card (h : Skinny C u X) : Lin u (fun i => (X i).leaves.card) :=
  h.face_card.of_le' fun i => by
    rw [abs_of_nonneg (by positivity), Nat.cast_le]
    exact Finset.card_le_card (Finset.erase_subset ..)

lemma width_bound (h : Skinny C u X) : ∃ M, ∀ i j, (X i).width j ≤ M := by
  obtain ⟨M,b⟩ := h.base_bound
  exact ⟨M, fun i j => (Pole.width_le_width (le_abs_self _)).trans (b i j)⟩

lemma keep (h : Skinny C u X) (s : I → Set ℝ) :
    Skinny C u (fun i => (X i).keep (s i)) := by
  have h' := h.ctrl.keep_of s (fun i j _ _ => h.nonneg i j)
  obtain ⟨M,b⟩ := h.mass_bound
  exact ⟨h'.toGeo,h'.valid,h.card_le h'.valid (fun i => live_keep ..),h.scalar,h.nonneg,h.base_bound,
    M,fun i j hj => b i j ((X i).leaves_keep (s i) hj)⟩

lemma pane (h : Skinny C u X) : Skinny C u (fun i => (X i).pane) := by
  have h' := h.ctrl.pane h.passive
  exact ⟨h'.toGeo,h'.valid,h.card_le h'.valid (fun _ => live_pane ..),h.scalar,h.nonneg,h.base_bound,
    0,by simp⟩

lemma target_nonneg (h : Skinny C u X) (i j) : 0 ≤ (X i).target j := by
  by_cases p : j ∈ (X i).leaves
  · rw [target_leaf _ p]; exact Spoke.mass_nonneg _
  rw [target_off _ p]; exact h.nonneg ..

lemma target_bound (h : Skinny C u X) : ∃ M, ∀ i j, (X i).target j ≤ M := by
  obtain ⟨M,w⟩ := h.width_bound
  obtain ⟨N,m⟩ := h.mass_bound
  refine ⟨max M N, fun i j => ?_⟩
  by_cases p : j ∈ (X i).leaves
  · rw [target_leaf _ p]; exact le_max_of_le_right (m _ _ p)
  rw [target_off _ p]; exact le_max_of_le_left (w ..)

variable {v : I → Place ℚ}

lemma reset (h : Skinny C u X) (hv : ExpLin u (fun i => (v i).size)) {b : I → ℝ → ℝ}
    (nn : ∀ i j, 0 ≤ b i j) (bound : ∃ M, ∀ i j, b i j ≤ M)
    (off : ∀ i j, j ∉ (X i).star.face → b i j = (X i).width j) :
    Skinny C u (fun i => (X i).reset (v i) (b i)) := by
  obtain ⟨M,w⟩ := bound
  have h' := h.ctrl.reset_of hv ((ExpLin.const _ M).of_le' fun i => by
    rw [abs_of_nonneg (nn ..)]; exact w ..) off
  refine ⟨h'.toGeo,h'.valid,h.card_le h'.valid (fun i => (live_reset _ _ _ (off i)).subset),
    h.scalar, fun i j => by simpa using nn i j, ?_, h.mass_bound⟩
  obtain ⟨N,f⟩ := h.base_bound
  refine ⟨N+max M N,fun i j => ?_⟩
  rw [base_reset]
  have d : |b i j - (X i).width j| ≤ max M N :=
    abs_le.mpr ⟨neg_le.mp (by
      rw [neg_sub]; exact (sub_le_self _ (nn ..)).trans
        (le_max_of_le_right ((Pole.width_le_width (le_abs_self _)).trans (f ..)))),
      (sub_le_self _ (h.nonneg ..)).trans (le_max_of_le_left (w ..))⟩
  refine (Pole.width_le_width (abs_add_le ..)).trans ?_
  rw [Pole.width_add]
  refine add_le_add (f ..) ((Pole.width_le_width
    (show _ ≤ max M N • Pole.atBase (v i) from ?_)).trans (by simp))
  intro x
  simpa [abs_mul,abs_of_nonneg (Pole.atBase_nonneg (v i) x)] using
    mul_le_mul_of_nonneg_right d (Pole.atBase_nonneg (v i) x)

lemma patch (h : Skinny C u X) (hv : ExpLin u (fun i => (v i).size)) (s : I → Set ℝ) :
    Skinny C u (fun i => (X i).patch (v i) (s i)) := by
  refine h.reset hv ?_ ?_ fun i => (X i).patchWidth_outside (s i)
  · intro i j
    rw [patchWidth]
    split <;> [exact h.nonneg ..; exact h.target_nonneg ..]
  obtain ⟨M,w⟩ := h.width_bound
  obtain ⟨N,t⟩ := h.target_bound
  refine ⟨max M N, fun i j => ?_⟩
  rw [patchWidth]
  split <;> [exact le_max_of_le_left (w ..); exact le_max_of_le_right (t ..)]

lemma adjust (h : Skinny C u X) (hv : ExpLin u (fun i => (v i).size)) :
    Skinny C u (fun i => (X i).adjust (v i)) :=
  h.reset hv h.target_nonneg h.target_bound fun i => (X i).target_outside

lemma size_spare (u : I → ℝ) (v : I → Place ℚ) :
    ExpLin u (fun i => (v i).spare.size) :=
  (ExpLin.const _ 3).of_le' fun i => by
    simpa using (Nat.cast_le (α := ℝ)).mpr (Place.size_spare (v i))

lemma ghost (h : Skinny C u X) (v : I → Place ℚ) (s : I → Set ℝ) :
    Skinny C u (fun i => (X i).ghost (v i) (s i)) :=
  (h.patch (size_spare u v) s).keep s

lemma mirror (h : Skinny C u X) (v : I → Place ℚ) :
    Skinny C u (fun i => (X i).mirror (v i)) :=
  (h.adjust (size_spare u v)).pane

end Skinny
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

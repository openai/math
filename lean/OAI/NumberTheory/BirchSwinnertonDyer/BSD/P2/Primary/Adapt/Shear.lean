module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt.Plumb

/-!
# Lower triangular rounding
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt

open Matrix Real Pole
open scoped Classical

private lemma recur {I X : Type} {r : I → I → Prop} (wr : WellFounded r)
    (P : ∀ i, (∀ j, r j i → X) → X → Prop)
    (step : ∀ i f, ∃ x, P i f x) : ∃ f : I → X, ∀ i, P i (fun j _ ↦ f j) (f i) := by
  choose next h using step
  refine ⟨wr.fix next, fun i ↦ ?_⟩
  conv => rhs; rw [WellFounded.fix_eq]
  exact h _ _

variable {I : Type} [Fintype I] {key : I → ℕ}
variable {F : Shire} {r : ℝ}


lemma Lower.mul {A B : Matrix I I Qbar} (h : Lower key A) (g : Lower key B) :
    Lower key (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases lt_or_ge (key i) (key k) with hi|hi
  · rw [h _ _ hi,zero_mul]
  · rw [g _ _ (hi.trans_lt hij),mul_zero]

lemma Lower.mul_diag {A B : Matrix I I Qbar} (h : Lower key A) (g : Lower key B)
    (hk : Function.Injective key) (i) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro k _ hn
  rcases lt_or_gt_of_ne (hk.ne hn) with e|e
  · rw [g _ _ e,mul_zero]
  · rw [h _ _ e,zero_mul]

structure Shear (key : I → ℕ) (r : ℝ) (v : AbsPlace) (W : Matrix I I Qbar) : Prop where
  low : Lower key W
  diag (i) : W i i = 1
  bound (i j) : v.abs (W i j) ≤ exp (r * H (.inl v))

lemma glue (hr : 0 ≤ r) (round : Round F r) (hk : Function.Injective key)
    (V : Place F → Matrix I I Qbar) (fin : (Set.range V).Finite) (over : ∀ w, Defined F.K (V w))
    (low : ∀ w, Lower key (V w)) (d : I → Qbar) (diag : ∀ w j, V w j j = d j)
    (ne : ∀ i, d i ≠ 0) :
    ∃ U : Matrix I I Qbar, Defined F.K U ∧ Lower key U ∧ (∀ i, U i i = d i) ∧
      ∀ v : AbsPlace, ∃ W, Shear key r v W ∧ W * V (F.sub v) = U := by
  let w₀ : Place F := .finite Classical.ofNonempty
  have mem (i) : d i ∈ F.K := diag w₀ i ▸ over w₀ i i
  let X := {x : Matrix I I Qbar → Qbar // ∀ w, x (V w) ∈ F.K}
  let tail j (f : ∀ k, key j < key k → X) m :=
    ∑ k, if h : key j < key k then (f k h).1 m * m k j else 0

  let P i j (f : ∀ k, key j < key k → X) (x : X) :=
    (∀ w, key i < key j → x.1 (V w) = 0) ∧ (∀ w, i = j → x.1 (V w) = 1) ∧
    (∀ v : AbsPlace, v.abs (x.1 (V (F.sub v))) ≤ exp (r * H (.inl v))) ∧
    (key j < key i → ∃ a, ∀ w, x.1 (V w) * d j + tail j f (V w) = a)
  have step (i j f) : ∃ x, P i j f x := by
    by_cases h : key j < key i
    · let cost m := tail j f m / d j
      have hc w : cost (V w) ∈ F.K := by
        refine div_mem (sum_mem fun k _ ↦ ?_) (mem _)
        split
        · exact mul_mem ((f k ‹_›).2 _) (over ..)
        · exact zero_mem _
      obtain ⟨c,hc',b⟩ := round _ (finite_comp fin cost) hc
      refine ⟨⟨fun m ↦ c - cost m, fun w ↦ sub_mem hc' (hc _)⟩, fun _ e ↦ (asymm h e).elim,
        fun _ e ↦ (h.ne (congrArg _ e.symm)).elim, b, fun _ ↦ ⟨c*d j,fun w ↦ ?_⟩⟩
      change (c - _ / d j) * _ + _ = _
      rw [sub_mul,div_mul_cancel₀ _ (ne _),sub_add_cancel]
    by_cases e : i = j
    · subst j
      exact ⟨⟨fun _ ↦ 1, fun _ ↦ one_mem _⟩, fun _ g ↦ (h g).elim, fun _ _ ↦ rfl,
        fun v ↦ (v.abs.map_one).trans_le (one_le_exp (mul_nonneg hr (H_nonneg _))),
        fun g ↦ (h g).elim⟩
    exact ⟨⟨fun _ ↦ 0, fun _ ↦ zero_mem _⟩, fun _ _ ↦ rfl, fun _ g ↦ (e g).elim,
      fun v ↦ (v.abs.map_zero).trans_le (exp_nonneg _), fun g ↦ (h g).elim⟩
  have wf : WellFounded (fun i j ↦ key j < key i) :=
    @Finite.wellFounded_of_trans_of_irrefl _ _ _ ⟨fun _ _ _ h g ↦ lt_trans g h⟩ ⟨fun _ ↦ lt_irrefl _⟩
  choose f hf using (fun i ↦ recur wf (P i) (step i))
  let W w : Matrix I I Qbar := of fun i j ↦ (f i j).1 (V w)
  have lw w : Lower key (W w) := fun i j ↦ (hf i j).1 w
  have dw w i : W w i i = 1 := (hf i i).2.1 w rfl

  have l w := (lw w).mul (low w)
  have g w i : (W w * V w) i i = d i := by rw [(lw w).mul_diag (low w) hk,dw,one_mul,diag]
  have ow : Defined F.K (W w₀) := fun i j ↦ (f i j).2 _
  refine ⟨_, ow.mul (over w₀), l _, g _, fun v ↦ ⟨_,⟨lw _,dw _,fun i j ↦ (hf i j).2.2.1 v⟩,?_⟩⟩
  ext i j
  rcases lt_trichotomy (key i) (key j) with h | h | h
  · rw [l _ _ _ h, l _ _ _ h]
  · rw [hk h,g,g]
  obtain ⟨a,ha⟩ := (hf i j).2.2.2 h
  have ha' w : (W w * V w) i j = a := by
    rw [Matrix.mul_apply, ← ha w, ← diag w j, ← sub_eq_iff_eq_add,
        show (f i j).1 (V w) = W w i j from rfl]
    -- subtract tail not diagonal
    unfold tail
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro k _ ne
      split
      · exact sub_self _
      · rw [low _ _ _ (lt_of_le_of_ne (le_of_not_gt ‹_›) (hk.ne ne)),mul_zero,sub_self]
  rw [ha',ha']

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt

module

public import OAI.NumberTheory.Langlands.ED.Code.Corridor

/-!
# Crossing sums and independence of representatives
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

namespace Corridor

variable {ι κ : Type}

section
variable {p q : Dir} {a b : Plane} {t s : ι → P}

lemma swap_cross (hc : Crossings p q a b t s) : Crossings q p b a s t where
  periods i := by simpa using (hc.periods i).neg
  full x y h := by
    obtain ⟨i,hi⟩ := hc.full y x (by simpa using h.neg)
    exact ⟨i,hi.symm⟩
  unique _ _ h := hc.unique (congrArg Prod.swap h)

lemma injective_cross (hc : Crossings p q a b t s) (hq : Primitive q) :
    Function.Injective (red ∘ t) := by
  intro i j h
  refine hc.unique (Prod.ext h (red_eq_iff.mpr ?_))
  have hv : Periods ((s i - s j) • vp q) := by
    have := ((hc.periods i).sub (hc.periods j)).add
      ((Periods.of_vp p).smul (red_eq_iff.mp h))
    convert this using 1
    rw [sub_smul, sub_smul]
    unfold along
    abel
  obtain ⟨r,hr⟩ := hq
  have := (Periods.of_vp (turn r)).dot hv
  rw [dotProduct_smul, ← cast_dot, ← det₂, det₂_switch, hr] at this
  simpa using this.neg

lemma translate_cross (hc : Crossings p q a b t s) {a' b' c d w}
    (hw : Periods w)
    (h : ∀ x y, along q b' (y+d) - along p a' (x+c) = along q b y - along p a x + w) :
    Crossings p q a' b' (fun i => t i + c) (fun i => s i + d) where
  periods i := by rw [h]; exact (hc.periods i).add hw
  full x y hp := by
    obtain ⟨x,rfl⟩ : ∃ z, x = z+c := ⟨_, (sub_add_cancel ..).symm⟩
    obtain ⟨y,rfl⟩ : ∃ z, y = z+d := ⟨_, (sub_add_cancel ..).symm⟩
    rw [h] at hp
    obtain ⟨i,hx,hy⟩ := hc.full x y (by simpa using hp.sub hw)
    exact ⟨i, by simp [hx,hy]⟩
  unique i j h := hc.unique (by simpa using h)

lemma equiv_cross (hc : Crossings p q a b t s) {t' s' : κ → P}
    (hc' : Crossings p q a b t' s') :
    ∃ e : ι ≃ κ, ∀ i, red (t i) = red (t' (e i)) ∧ red (s i) = red (s' (e i)) := by
  choose f hf hf' using fun i => hc'.full _ _ (hc.periods i)
  have hb : Function.Bijective f := by
    constructor
    · intro i j h
      exact hc.unique (by dsimp only; rw [hf i, hf' i, h, ← hf, ← hf'])
    · intro j
      obtain ⟨i,ht,hs⟩ := hc.full _ _ (hc'.periods j)
      exact ⟨i, hc'.unique (by dsimp only; rw [ht,hs,hf,hf'])⟩
  exact ⟨Equiv.ofBijective f hb, fun i => ⟨hf i,hf' i⟩⟩

end

variable {A D : Arm}

/-- Crossings in frame coordinates. -/
abbrev Intersects (A D : Arm) (u v : P) :=
  @Crossings A.p D.p (u • vp A.r) (v • vp D.r)

abbrev Index (A D : Arm) := Fin ((det₂ A.p D.p ^ 2).toNat)

lemma card_index (A D : Arm) : Fintype.card (Index A D) = det₂ A.p D.p ^ 2 := by
  rw [Fintype.card_fin, Int.toNat_of_nonneg (sq_nonneg _)]

lemma Pair.exists_cross (h : Pair A D) (u v) :
    ∃ t s : Index A D → P, Intersects A D u v t s :=
  @TorsionCounts.crossings torsionCounts _ _ h.ample.independent _ _ _ _ (card_index _ _)

lemma Intersects.period {u v t s} (hc : Intersects A D u v t s) (i : ι) :
    Periods (D.point (s i) v - A.point (t i) u) := hc.periods i

lemma Intersects.translate {u v} {t s : ι → P} (hc : Intersects A D u v t s)
    {u' v' c d w} (hw : Periods w)
    (h : ∀ x y, D.point (y+d) v' - A.point (x+c) u' = D.point y v - A.point x u + w) :
    Intersects A D u' v' (fun i => t i + c) (fun i => s i + d) :=
  translate_cross hc hw h

section

variable [Phases]

/-- Comparison of fibers of the same width at points differing by periods. -/
def tr (A : Arm) (x y : Plane) := deck A.B 0 (y-x) x

variable [PhaseLaws]

lemma tr_ne (A : Arm) (x y) : tr A x y ≠ 0 := deck_ne _ _ _ _

lemma Good.tr_comp (h : Good A) {x y z} (hp : Periods (y-x)) (hq : Periods (z-y)) :
    tr A y z * tr A x y = tr A x z := by
  simpa [tr] using (deck_add h.sy 0 hq hp x).symm

lemma Pair.tr_switch (h : Pair A D) {x y} (hp : Periods (y-x)) :
    tr D y x = tr A x y := by
  have hd : tr D y x = (tr A y x)⁻¹ := by
    rw [tr, tr, h.opp]
    simpa using deck_neg A.B 0 (x-y) y
  rw [hd]
  apply mul_left_cancel₀ (tr_ne A y x)
  rw [mul_inv_cancel₀ (tr_ne _ _ _), h.left.tr_comp hp (by simpa using hp.neg)]
  simp [tr]

lemma tr_add (A : Arm) (x y z) :
    tr A (x+z) (y+z) = tr A x y * pairing (y-x) (mp A.B *ᵥ z) := by
  rw [tr, tr, add_sub_add_right_eq_sub, deck, deck, add_zero, add_zero, mulVec_add,
    pairing_add_right, mul_assoc]

end

variable [Phases] [Division] [TorsionData]

lemma Good.slide [PhaseLaws] (h : Good A) (w : A.Sample) {t t'} (ht : red t = red t') :
    Periods (A.point t' w.2 - A.point t w.2) ∧
      w.1.val t' = tr A (A.point t w.2) (A.point t' w.2) * w.1.val t := by
  obtain ⟨l,hl,rfl⟩ : ∃ l, Period l ∧ t' = t+l :=
    ⟨_, red_eq_iff.mp ht.symm, by abel⟩
  have he : A.point (t+l) w.2 - A.point t w.2 = l • vp A.p := by
    unfold Arm.point along; rw [add_smul]; abel
  rw [tr, he, Arm.point, deck_along _ _ _ _ hl, h.twist_zero]
  exact ⟨(Periods.of_vp _).smul hl, w.1.property.1 _ _ hl⟩

/-- The expression summed over intersections. -/
def tie (w : A.Sample) (z : D.Sample) (t s) :=
  tr A (A.point t w.2) (D.point s z.2) * w.1.val t * z.1.val s

namespace Pair

variable [PhaseLaws]

lemma tie_slide (h : Pair A D) (w : A.Sample) (z : D.Sample) {t s t' s'}
    (hp : Periods (D.point s z.2 - A.point t w.2))
    (ht : red t = red t') (hs : red s = red s')
    (hp' : Periods (D.point s' z.2 - A.point t' w.2)) :
    tie w z t s = tie w z t' s' := by
  obtain ⟨ht,ht'⟩ := h.left.slide w ht
  obtain ⟨hs,hs'⟩ := h.right.slide z hs
  have hn : Periods (D.point s z.2 - D.point s' z.2) := by simpa using hs.neg
  have hm : Periods (D.point s' z.2 - A.point t w.2) := by simpa using hs.add hp
  rw [tie, tie, ht', hs', h.tr_switch hn, ← mul_assoc _ _ (w.1.val t),
    h.left.tr_comp ht hp', ← h.left.tr_comp hm hn]
  ring

lemma exists_kernel (h : Pair A D) (w : A.Sample) (z : D.Sample) :
    ∃ c, ∀ {ι : Type} [Fintype ι] {t s : ι → P}, Intersects A D w.2 z.2 t s →
      c = ∑ i, tie w z (t i) (s i) := by
  obtain ⟨t,s,hc⟩ := h.exists_cross w.2 z.2
  refine ⟨∑ i, tie w z (t i) (s i), ?_⟩
  intro ι _ t' s' hc'
  obtain ⟨e,he⟩ := equiv_cross hc hc'
  exact Fintype.sum_equiv e _ _ fun i =>
    h.tie_slide _ _ (hc.period _) (he i).1 (he i).2 (hc'.period _)

/-- Kernel pairing two frame samples. -/
def kernel (h : Pair A D) (w : A.Sample) (z : D.Sample) : K0 :=
  (h.exists_kernel w z).choose

lemma formula (h : Pair A D) (w : A.Sample) (z : D.Sample)
    [Fintype ι] {t s : ι → P} (hc : Intersects A D w.2 z.2 t s) :
    h.kernel w z = ∑ i, tie w z (t i) (s i) :=
  (h.exists_kernel w z).choose_spec hc

lemma switch_kernel (h : Pair A D) (w z) :
    h.switch.kernel z w = h.kernel w z := by
  obtain ⟨t,s,hc⟩ := h.exists_cross w.2 z.2
  rw [h.formula _ _ hc, h.switch.formula _ _ (swap_cross hc)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [tie, tie, h.tr_switch (hc.period _), mul_right_comm]

lemma kernel_add (h : Pair A D) (z) (f g) (u) :
    h.kernel (f+g,u) z = h.kernel (f,u) z + h.kernel (g,u) z := by
  obtain ⟨t,s,hc⟩ := h.exists_cross u z.2
  rw [h.formula _ _ hc, h.formula _ _ hc, h.formula _ _ hc]
  simp [tie, mul_add, add_mul, Finset.sum_add_distrib]

lemma kernel_smul (h : Pair A D) (z) (c : K0) (f) (u) :
    h.kernel (c • f,u) z = c * h.kernel (f,u) z := by
  obtain ⟨t,s,hc⟩ := h.exists_cross u z.2
  rw [h.formula _ _ hc, h.formula _ _ hc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    simp [tie]
    ring

lemma kernel_ne [UnaryLaws] (h : Pair A D) :
    ∃ w z, h.kernel w z ≠ 0 := by
  obtain ⟨t,s,hc⟩ := h.exists_cross 0 0
  obtain ⟨i⟩ : Nonempty (Index A D) :=
    Fintype.card_pos_iff.mp (by
      have := sq_pos_of_ne_zero h.ample.independent
      rw [← card_index] at this
      omega)
  have ha : Fintype.card (Index A D) < A.d := by rw [card_index]; exact h.ample.ample_pos
  have hd : Fintype.card (Index A D) < D.d := by
    rw [card_index, Arm.d, h.opp]; exact h.ample.ample_neg
  obtain ⟨f,hf⟩ := eval_surjective 0 (injective_cross hc h.ample.prim_neg) ha (Pi.single i 1)
  obtain ⟨g,hg⟩ := eval_surjective 0 (injective_cross (swap_cross hc) h.ample.prim_pos) hd 1
  refine ⟨(f,0), (g,0), ?_⟩
  rw [h.formula _ _ hc]
  simp only [tie, ← eval_apply, hf, hg]
  simp [Pi.single_apply, tr_ne]

end Pair
end Corridor
end OAI.NumberTheory.Langlands.ED.Code

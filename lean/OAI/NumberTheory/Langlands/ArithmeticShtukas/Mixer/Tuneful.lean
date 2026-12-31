module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mixer

/-! Growth and relative continuity calculus on the disk. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mixer

open CategoryTheory.Langlands

open scoped Ac
open BF Cyc

variable {p : ℕ} [Fact p.Prime] {C : Ac.{0}} [Abel C] [TauDepth C]
  {A B D : FB C} {x x' : K p → BL A} {y : K p → BL B}

@[expose] def Bound (t : ℝ) (x : K p → BL A) : Prop :=
  ∀ z, Good z → (BL.base _).move (-(t * v z)) ≤ x z ∧ x z ≤ (BL.base _).move (t * v z)

lemma Bound.mono {s t : ℝ} (h : Bound s x) (k : s ≤ t) : Bound t x := fun z hz =>
  have e := mul_le_mul_of_nonneg_right k hz.vpos.le
  ⟨(BL.move_mono le_rfl (neg_le_neg e)).trans (h z hz).1,
    (h z hz).2.trans (BL.move_mono le_rfl e)⟩

lemma Modest.weaker (h : Modest x) : ∃ t > 0, Bound t x :=
  let ⟨a,ha⟩ := h
  ⟨max a 1, lt_max_of_lt_right zero_lt_one, Bound.mono ha (le_max_left ..)⟩

lemma Modest.common (h : Modest x) (k : Modest y) : ∃ t > 0, Bound t x ∧ Bound t y :=
  let ⟨_,p,ha⟩ := h.weaker
  let ⟨_,_,hb⟩ := k.weaker
  ⟨_, lt_max_of_lt_left p, ha.mono (le_max_left ..), hb.mono (le_max_right ..)⟩

namespace Modest

lemma base : Modest (p := p) (fun _ => BL.base A) := ⟨0,by simp⟩

lemma congr (h : Modest x) (e : ∀ z, Good z → x z = x' z) : Modest x' :=
  h.imp fun _ k z hz => e z hz ▸ k z hz

lemma move (h : Modest x) (t : ℝ) : Modest (fun z => (x z).move (t * v z)) := by
  obtain ⟨a,h⟩ := h
  refine ⟨a + |t|, fun z hz => ?_⟩
  rw [add_mul, neg_add, ← BL.move_move, ← BL.move_move]
  exact ⟨BL.move_mono (h z hz).1 (by
           rw [← neg_mul]
           exact mul_le_mul_of_nonneg_right (neg_abs_le t) hz.vpos.le),
         BL.move_mono (h z hz).2 (mul_le_mul_of_nonneg_right (le_abs_self t) hz.vpos.le)⟩

lemma act (h : Modest x) (e : IsoA A B) : Modest (fun z => BF.act ((bd C).iso e) (x z)) := by
  obtain ⟨t,h⟩ := h
  refine ⟨t, fun z hz => ?_⟩
  let f := BF.act ((bd C).iso e)
  simpa only [f, act_move, act_bd_base] using And.intro
    (f.monotone (h z hz).1) (f.monotone (h z hz).2)

lemma push_base (f : Mor A B) :
    push ((bd C).map f) (BL.base A) (BL.base B) = BL.base B :=
  le_antisymm ((push_le _).mpr ⟨sends_base_iff.mpr ⟨_,rfl⟩,le_rfl⟩) (le_push ..)

lemma pull_base (f : Mor A B) :
    pull ((bd C).map f) (BL.base A) (BL.base B) = BL.base A :=
  le_antisymm (pull_le ..) ((le_pull _).mpr ⟨le_rfl,sends_base_iff.mpr ⟨_,rfl⟩⟩)

lemma push (h : Modest x) (k : Modest y) (f : Mor A B) :
    Modest (fun z => BF.push ((bd C).map f) (x z) (y z)) := by
  obtain ⟨t,-,h,k⟩ := h.common k
  refine ⟨t, fun z hz => ?_⟩
  simpa only [push_move, push_base] using And.intro
    (push_mono ((bd C).map f) (h z hz).1 (k z hz).1)
    (push_mono ((bd C).map f) (h z hz).2 (k z hz).2)

lemma pull (h : Modest x) (k : Modest y) (f : Mor A B) :
    Modest (fun z => BF.pull ((bd C).map f) (x z) (y z)) := by
  obtain ⟨t,-,h,k⟩ := h.common k
  refine ⟨t, fun z hz => ?_⟩
  simpa only [pull_move, pull_base] using And.intro
    (pull_mono ((bd C).map f) (h z hz).1 (k z hz).1)
    (pull_mono ((bd C).map f) (h z hz).2 (k z hz).2)

lemma tensor [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    (h : Modest x) (k : Modest y) : Modest (fun z => (x z).tensor (y z)) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,k⟩ := k
  refine ⟨t+s, fun z hz => ?_⟩
  rw [add_mul, neg_add]
  simpa only [BL.tensor_move_left, BL.tensor_move_right, BL.move_move, BL.tensor_base, add_comm]
    using And.intro (BL.tensor_mono (h z hz).1 (k z hz).1) (BL.tensor_mono (h z hz).2 (k z hz).2)

end Modest

variable [Measured C]

namespace Tuneful

lemma const (a : BL A) : Tuneful (p := p) (fun _ => a) :=
  fun _ h => ⟨2, one_lt_two, fun _ hz _ _ => (rdist_self _).trans_le (mul_pos h hz.vpos).le⟩

lemma congr (h : Tuneful x) (e : ∀ z, Good z → x z = x' z) : Tuneful x' := by
  intro ε hε
  obtain ⟨t,p,h⟩ := h ε hε
  refine ⟨t,p,fun z hz w hw => ?_⟩
  rw [← e z hz, ← e w (hw.good hz (lt_mul_of_one_lt_left hz.vpos p))]
  exact h z hz w hw

lemma move (h : Tuneful x) (s : ℝ) : Tuneful (fun z => (x z).move (s * v z)) := by
  intro ε hε
  obtain ⟨t,p,h⟩ := h ε hε
  refine ⟨t,p,fun z hz w hw => ?_⟩
  beta_reduce
  rw [hw.v_eq hz (lt_mul_of_one_lt_left hz.vpos p)]
  simpa only [rdist, BL.gap_eq_bGap, Length.bGap_move] using h z hz w hw

lemma act (h : Tuneful x) (e : IsoA A B) : Tuneful (fun z => BF.act ((bd C).iso e) (x z)) := by
  intro ε hε
  simpa only [rdist, BL.gap_eq_bGap, bGap_act] using h ε hε

lemma pair (h : Tuneful x) (k : Tuneful y) (ε : ℝ) (hε : 0 < ε) :
    ∃ t > (1 : ℝ), ∀ z, Good z → ∀ w, Near (t * v z) w z →
      rdist (x w) (x z) + rdist (y w) (y z) ≤ ε * v z := by
  obtain ⟨t,p,h⟩ := h _ (half_pos hε)
  obtain ⟨s,-,k⟩ := k _ (half_pos hε)
  refine ⟨max t s,lt_max_of_lt_left p,fun z hz w hw => ?_⟩
  rw [← add_halves ε,add_mul]
  exact add_le_add (h z hz w (hw.mono (mul_le_mul_of_nonneg_right (le_max_left ..) hz.vpos.le)))
    (k z hz w (hw.mono (mul_le_mul_of_nonneg_right (le_max_right ..) hz.vpos.le)))

lemma push (h : Tuneful x) (k : Tuneful y) (f : Mor A B) :
    Tuneful (fun z => BF.push ((bd C).map f) (x z) (y z)) := by
  intro ε hε
  obtain ⟨t,p,h⟩ := h.pair k ε hε
  refine ⟨t,p,fun z hz w hw => le_trans ?_ (h z hz w hw)⟩
  simp only [rdist, BL.gap_eq_bGap]
  exact (add_le_add (Length.bGap_push ..) (Length.bGap_push ..)).trans_eq (add_add_add_comm ..)

lemma pull (h : Tuneful x) (k : Tuneful y) (f : Mor A B) :
    Tuneful (fun z => BF.pull ((bd C).map f) (x z) (y z)) := by
  intro ε hε
  obtain ⟨t,p,h⟩ := h.pair k ε hε
  refine ⟨t,p,fun z hz w hw => le_trans ?_ (h z hz w hw)⟩
  simp only [rdist, BL.gap_eq_bGap]
  exact (add_le_add (Length.bGap_pull ..) (Length.bGap_pull ..)).trans_eq (add_add_add_comm ..)

variable [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

omit [SemTensor C] [TailTensor C] in
private lemma sampled (A : C) (e : Eval C) : evlen e A = len C A :=
  (FB.eq_of_evlen (fun w => by rw [Subsingleton.elim w e])).symm

lemma rdist_tensor_left (a a' : BL A) (b : BL B) :
    rdist (a.tensor b) (a'.tensor b) = len C (win 1 B) * rdist a a' := by
  simp only [rdist, BL.gap_eq_bGap, gap_tensor_left _ _ _ _ (sampled _), ← add_mul]
  exact mul_comm ..

lemma rdist_tensor_right (a : BL A) (b b' : BL B) :
    rdist (a.tensor b) (a.tensor b') = len C (win 1 A) * rdist b b' := by
  simp only [rdist, BL.gap_eq_bGap, gap_tensor_right _ _ _ _ (sampled _), mul_add]

lemma tensor (h : Tuneful x) (k : Tuneful y) :
    Tuneful (fun z => (x z).tensor (y z)) := by
  intro ε hε
  obtain ⟨d,hd⟩ := exists_gt (max 0 (max (len C (win 1 B)) (len C (win 1 A))))
  rw [max_lt_iff, max_lt_iff] at hd
  obtain ⟨t,p,h⟩ := h.pair k _ (div_pos hε hd.1)
  refine ⟨t,p,fun z hz w hw => (rdist_triangle _ ((x z).tensor (y w)) _).trans ?_⟩
  dsimp only
  rw [rdist_tensor_left,rdist_tensor_right]
  calc
    _ ≤ d * rdist (x w) (x z) + d * rdist (y w) (y z) :=
      add_le_add (mul_le_mul_of_nonneg_right hd.2.1.le (rdist_nonneg ..))
        (mul_le_mul_of_nonneg_right hd.2.2.le (rdist_nonneg ..))
    _ ≤ d * (ε / d * v z) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (h z hz w hw) hd.1.le
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ ε hd.1.ne']

end Tuneful
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mixer

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Deck.Deck

/-! Round states: closure, dilation and rotated comparator. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix

namespace BSD.Ad.World.Pad

variable {S : World} {I J : Span} {α β γ δ : Type}

section
variable [Finite α] [Finite β] [Finite γ] [Finite δ]

private lemma reassoc (x : S.Pad I α) (y : S.Pad I β) (z : S.Pad I γ) :
    (x.ten (y.ten z)).perm (Equiv.sumAssoc ..).symm = (x.ten y).ten z := by
  rw [← ten_assoc, perm_symm_perm]

open Equiv in
lemma Deck.shuffle (x : S.Pad I α) (y : S.Pad I β) (z : S.Pad I γ) (w : S.Pad I δ) :
    ((x.ten y).ten (z.ten w)).perm (sumSumSumComm ..) = (x.ten z).ten (y.ten w) := by
  have h : sumSumSumComm α β γ δ =
      (sumAssoc ..).symm.trans
        (((sumAssoc α β γ).sumCongr (Equiv.refl δ)).trans
          ((((Equiv.refl α).sumCongr (sumComm β γ)).sumCongr (Equiv.refl δ)).trans
            (((sumAssoc α γ β).symm.sumCongr (Equiv.refl δ)).trans (sumAssoc ..)))) := by
    ext ((a|a)|(a|a)) <;> rfl
  rw [h]
  simp only [perm_trans, reassoc, perm_sumCongr, ten_assoc, ten_swap, perm_refl]

end

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {x : S.Pad I α} {y : S.Pad I β}
open CAT

lemma Deck.act_isometry (g : Matrix α α ℝ) : Isometry (act (S:=S) (I:=I) g) :=
  .of_dist_eq (Deck.act_dist g)

lemma isClosed_round : IsClosed {x : S.Pad I α | x.Round} := by
  have hc : Continuous (fun x : S.Pad I α => x.ten x) := by
    exact isTensor.continuous.comp (continuous_id.prodMk continuous_id)
  simp only [Round, _root_.Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq ((Deck.act_isometry _).continuous.comp hc) hc

lemma Round.mix {z : S.Pad I α} (hx : x.Round) (hz : z.Round) (t : ℝ) :
    (CAT.mix t x z).Round := by
  intro a b h
  rw [ten_mix, (Deck.act_isometry _).catMix, hx _ _ h, hz _ _ h]

lemma round_perm (x : S.Pad I α) (e : α ≃ β) :
    (x.perm e).Round ↔ x.Round := by
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun _ => ?_
  rw [← perm_sumCongr, ← Rotor.perm e, ← Deck.act_perm, perm_inj]

lemma Round.perm (hx : x.Round) (e : α ≃ β) : (x.perm e).Round :=
  (round_perm ..).mpr hx

lemma round_ten (x : S.Pad I α) (y : S.Pad I β) :
    (x.ten y).Round ↔ x.Round ∧ y.Round := by
  unfold Round
  rw [← forall_and]
  refine forall_congr' fun a => ?_
  rw [← forall_and]
  refine forall_congr' fun b => ?_
  rw [← forall_and]
  refine forall_congr' fun h => ?_
  rw [← perm_inj (Equiv.sumSumSumComm ..), Deck.act_perm, Deck.shuffle,
    Rotor.unweave, Deck.act_ten _ _ (Rotor.nonsingular _ h) (Rotor.nonsingular _ h), ten_eq_ten]

lemma Round.ten (hx : x.Round) (hy : y.Round) : (x.ten y).Round :=
  (round_ten ..).mpr ⟨hx,hy⟩

lemma round_act (x : S.Pad I α) (g : Matrix α α ℝ) :
    (x.act g).Round ↔ x.Round := by
  by_cases hg : g.det = 0
  · rw [act_singular hg]
  have hb : (blockSum g g).det ≠ 0 := by simp [hg]
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun h => ?_
  have hr := Rotor.nonsingular α h
  rw [← Deck.act_ten _ _ hg hg, ← Deck.act_mul _ hr hb, Rotor.commute, Deck.act_mul _ hb hr]
  exact (Deck.act_isometry _).injective.eq_iff

lemma Round.act (hx : x.Round) (g : Matrix α α ℝ) : (x.act g).Round :=
  (round_act ..).mpr hx

lemma Round.clip (hx : x.Round) (h : J ≤ I) : (x.clip h).Round := by
  intro a b hab
  rw [← Deck.clip_ten, ← Deck.act_clip, hx _ _ hab]

variable {p : S.Pad I (α ⊕ β)}

lemma Round.head (hp : p.Round) : p.head.Round := by
  intro a b h
  have h₁ := hp _ _ h
  rw [← perm_inj (Equiv.sumSumSumComm ..), Deck.act_perm, Rotor.unweave, blockSum] at h₁
  rw [← Deck.grade_head, ← Deck.act_head _ (Rotor.nonsingular _ h) (Rotor.nonsingular β h) 0,
    h₁]

lemma Round.tail (hp : p.Round) : p.tail.Round := by
  intro a b h
  have h₁ := hp _ _ h
  rw [← perm_inj (Equiv.sumSumSumComm ..), Deck.act_perm, Rotor.unweave, blockSum] at h₁
  rw [← Deck.grade_tail, ← Deck.act_tail _ (Rotor.nonsingular α h) (Rotor.nonsingular _ h) 0,
    h₁]

lemma Round.low {z : S.Pad I α} (hx : x.Round) (hz : z.Round) : (x.low z).Round := by
  rw [low_eq]
  exact ((hx.ten hz).act _).head

lemma Round.high {z : S.Pad I α} (hx : x.Round) (hz : z.Round) : (x.high z).Round := by
  rw [high_eq]
  exact ((hx.ten hz).act _).tail

lemma Round.act_neg_one (hx : x.Round) : x.act (-1) = x := by
  have h := hx (-1) 0 (by norm_num)
  rw [Rotor.rot_minus_one, Deck.act_ten, ten_eq_ten] at h
  · exact h.1
  all_goals simp [Matrix.det_neg]

lemma Round.act_neg (hx : x.Round) (g : Matrix α α ℝ) :
    x.act (-g) = x.act g := by
  by_cases h : g.det = 0
  · rw [act_singular h, act_singular]; simp [det_neg, h]
  simpa [hx.act_neg_one] using Deck.act_mul x h (show (-1 : Matrix α α ℝ).det ≠ 0 by simp [det_neg])

/-! ## Dilation -/

lemma Round.dilate (hx : x.Round) (t : ℝ) : (x.dilate t).Round := hx.act _

lemma Local.dilate (hx : x.Local) (t : ℝ) : (x.dilate t).Local :=
  Deck.loc_act hx _

lemma Local.len_dilate (hx : x.Local) (t : ℝ) :
    (x.dilate t).len = x.len - I.width * (Fintype.card α * t) := by
  rw [Pad.dilate, Deck.len_act hx, det_smul, det_one, mul_one, abs_of_pos (by positivity),
    Real.log_pow, Real.log_exp]

variable (x y)

lemma exp_det (t : ℝ) : (Real.exp t • (1 : Matrix α α ℝ)).det ≠ 0 := by
  simp [Real.exp_ne_zero]

@[simp] lemma dilate_zero : x.dilate 0 = x := by
  simp [dilate, Deck.act_one]

lemma dilate_dilate (s t : ℝ) : (x.dilate s).dilate t = x.dilate (s+t) := by
  simp only [dilate, ← Deck.act_mul _ (exp_det _) (exp_det _),
    Matrix.smul_mul, Matrix.one_mul, smul_smul, ← Real.exp_add, add_comm t s]

lemma dist_dilate (z : S.Pad I α) (t : ℝ) :
    dist (x.dilate t) (z.dilate t) = dist x z := Deck.act_dist ..

lemma dilate_act (t : ℝ) (g : Matrix α α ℝ) :
    (x.dilate t).act g = (x.act g).dilate t := by
  by_cases h : g.det = 0
  · simp [act_singular h]
  rw [dilate, dilate, ← Deck.act_mul _ h (exp_det _), ← Deck.act_mul _ (exp_det _) h]
  simp

lemma dilate_perm (e : α ≃ β) (t : ℝ) :
    (x.dilate t).perm e = (x.perm e).dilate t := by
  rw [dilate, Deck.act_perm, Rotor.scalar_perm, dilate]

lemma dilate_ten (t : ℝ) :
    (x.ten y).dilate t = (x.dilate t).ten (y.dilate t) := by
  unfold dilate
  rw [← Rotor.scalar_pair, Deck.act_ten _ _ (exp_det _) (exp_det _)]

lemma dilate_clip (t : ℝ) (h : J ≤ I) :
    (x.dilate t).clip h = (x.clip h).dilate t := Deck.act_clip ..

/-! ## Comparator on two dilates -/
variable {x}
open Rotor

lemma Round.compare_dilate (hx : x.Round) (t : ℝ) :
    x.low (x.dilate t) = x.dilate (wing t) ∧
    x.high (x.dilate t) = x.dilate (t - wing t) := by
  obtain ⟨u,a,b,hr,hm⟩ := Rotor.compare_exp α t
  have h :
      ((x.ten (x.dilate t)).act (upperMatrix (-1))) =
      (x.ten x).act (fromBlocks (Real.exp (wing t) • 1) 0 u (Real.exp (t - wing t) • 1)) := by
    have hb : (blockSum (1 : Matrix α α ℝ) (Real.exp t • (1 : Matrix α α ℝ))).det ≠ 0 := by
      rw [det_blockSum, det_one, one_mul]
      exact exp_det t
    rw [← hm, Deck.act_mul, Deck.act_mul _ hb (nonsingular _ hr), hx _ _ hr,
      Deck.act_ten _ _ (by simp) (exp_det _), Deck.act_one, Pad.dilate]
    · simp
    · rw [det_mul]
      exact mul_ne_zero hb (nonsingular _ hr)
  rw [low_eq, high_eq, h, Deck.act_head _ (exp_det _) (exp_det _),
    Deck.act_tail _ (exp_det _) (exp_det _), Deck.head_ten, Deck.tail_ten]
  exact ⟨rfl,rfl⟩

lemma Round.low_self (hx : x.Round) :
    x.low x = x.dilate (wing 0) := by simpa using (hx.compare_dilate 0).1

lemma Round.high_self (hx : x.Round) :
    x.high x = x.dilate (-wing 0) := by simpa using (hx.compare_dilate 0).2

lemma Round.gap_dilate (hx : x.Round) (hl : x.Local) (t : ℝ) :
    x.gap (x.dilate t) = I.width * (Fintype.card α * wing t) := by
  rw [gap, (hx.compare_dilate t).1, hl.len_dilate, sub_sub_cancel]

lemma gap_act {z : S.Pad I α} (hx : x.Local) (hz : z.Local) (g : Matrix α α ℝ) :
    (x.act g).gap (z.act g) = x.gap z := by
  rw [gap, Deck.act_low, Deck.len_act hx, Deck.len_act (Deck.loc_low hx hz), gap]
  ring

end BSD.Ad.World.Pad

end OAI.NumberTheory.BirchSwinnertonDyer

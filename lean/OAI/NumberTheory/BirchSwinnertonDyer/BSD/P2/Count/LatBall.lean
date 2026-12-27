module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Lat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Literal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic

/-!
# Dimensions of lattice boxes

A coordinate of a diagonal ball contributes, up to O(1) in log cardinality,
the local degree times k times the remaining slot duration.
This also identifies constant-depth boxes with the expected lower slots.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Count

open CountCat SharedCat

variable {σ : Scale} (c : Coords σ) (F : Level) (v : FPlace F)

namespace BoxProof

variable (k : ℕ) (d t : ℝ)

def ball : AddSubgroup (LocalInt v.Completion) where
  carrier := {x | ‖(x : v.Completion)‖ ≤ Real.exp (k * (-t))}
  zero_mem' := by change ‖(0 : v.Completion)‖ ≤ _; rw [norm_zero]; positivity
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
  neg_mem' hx := (norm_neg _).trans_le hx

def rb := (ball F v k t).map (residueMk F v k d)


def pad := ball F v k t ⊔ tail F v (tailLog F v k d)

lemma tail_le_ball : tail F v (tailLog F v k t) ≤ ball F v k t :=
  fun _ hx => le_trans hx (tail_radius_le ..)

lemma ball_anti : Antitone (ball F v k) :=
  fun _ _ h _ hx => le_trans hx (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (neg_le_neg h) (Nat.cast_nonneg _)))

lemma ball_le_tail : ball F v k t ≤ tail F v (tailLog F v k t - 1) := by
  intro x hx
  change ‖(x : v.Completion)‖ ≤ _
  by_cases h : tailLog F v k t = 0
  · simpa [h] using (show ‖(x : v.Completion)‖ ≤ 1 from x.2)
  have ht : 0 ≤ t := by
    by_contra! h'
    apply h
    rw [← tailLog_posPart, posPart_of_nonpos h'.le]
    simp [tailLog]
  have hp : 0 < ((v.p : ℕ) : ℝ) := by exact_mod_cast v.p.property.pos
  refine le_trans (show _ ≤ Real.exp (k * (-t)) from hx) ?_
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow, Real.log_inv,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
  have := (tailLog_bounds F v k t).2
  rw [posPart_of_nonneg ht] at this
  push_cast
  linarith

lemma tail_le_pad : tail F v (tailLog F v k (min d t)) ≤ pad F v k d t := by
  unfold pad
  rcases le_total d t with h|h
  · rw [min_eq_left h]; exact le_sup_right
  · rw [min_eq_right h]; exact (tail_le_ball ..).trans le_sup_left

lemma pad_le_tail : pad F v k d t ≤ tail F v (tailLog F v k (min d t) - 1) :=
  (sup_le (ball_anti F v k (min_le_right ..))
    ((tail_le_ball ..).trans (ball_anti F v k (min_le_left ..)))).trans (ball_le_tail ..)

lemma cardResidue (m : ℕ) : Nat.card (residue F v m) = ((v.p : ℕ) ^ m)^v.localDegree := by
  obtain ⟨e⟩ := residue_equiv F v m
  rw [Nat.card_congr e.toEquiv, Nat.card_pi]
  simp

lemma index_tail (m : ℕ) : (tail F v m).index = ((v.p : ℕ) ^ m)^v.localDegree := cardResidue ..

lemma card_rb :
    Nat.card (rb F v k d t) * (pad F v k d t).index =
      ((v.p : ℕ) ^ tailLog F v k d)^v.localDegree := by
  have : (rb F v k d t).index = (pad F v k d t).index := by
    rw [rb, AddSubgroup.index_map, residueMk, QuotientAddGroup.ker_mk',
      AddMonoidHom.range_eq_top.mpr (QuotientAddGroup.mk'_surjective _),
      AddSubgroup.index_top, mul_one, pad]
  rw [←this, AddSubgroup.card_mul_index]
  exact cardResidue ..

lemma both_pos : 0 < Nat.card (rb F v k d t) ∧ 0 < (pad F v k d t).index := by
  rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, ←mul_ne_zero_iff, card_rb]
  exact pow_ne_zero _ (pow_ne_zero _ v.p.property.ne_zero)

lemma logp_pos : 0 < Real.log (v.p : ℕ) :=
  Real.log_pos (by exact_mod_cast v.p.property.one_lt)

lemma log_pad :
    |Real.log (pad F v k d t).index - v.localDegree * (k * (min d t)⁺)| ≤
      v.localDegree * Real.log (v.p : ℕ) := by
  let m := tailLog F v k (min d t)
  have hp := v.p.property.pos
  have hl := AddSubgroup.index_dvd_of_le (pad_le_tail F v k d t)
  have hu := AddSubgroup.index_dvd_of_le (tail_le_pad F v k d t)
  rw [index_tail] at hl hu
  have hpos := (both_pos F v k d t).2
  have hl' := Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd hpos hl))
  have hu' := Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd (by positivity) hu))
  push_cast at hl' hu'
  rw [Real.log_pow, Real.log_pow] at hl' hu'
  obtain ⟨ha,hb⟩ := tailLog_bounds F v k (min d t)
  rw [abs_le]
  constructor
  · have hm : (m : ℝ) - 1 ≤ ((m-1 : ℕ) : ℝ) := by rw [sub_le_iff_le_add]; norm_cast; omega
    have : k * (min d t)⁺ - Real.log (v.p : ℕ) ≤
        ((m-1 : ℕ) : ℝ) * Real.log (v.p : ℕ) :=
      le_trans (by dsimp [m]; linarith)
        (mul_le_mul_of_nonneg_right hm (logp_pos F v).le)
    linarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg v.localDegree)]
  · linarith [mul_le_mul_of_nonneg_left hb.le (Nat.cast_nonneg v.localDegree)]

lemma log_card_rb :
    |Real.log (Nat.card (rb F v k d t)) - v.localDegree * k * (d - t⁺)⁺| ≤
      2 * v.localDegree * Real.log (v.p : ℕ) := by
  obtain ⟨h₁,h₂⟩ := both_pos F v k d t
  have e := congrArg (fun n : ℕ => Real.log n) (card_rb F v k d t)
  push_cast at e
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at e
  have : (d - t⁺)⁺ = d⁺ - (min d t)⁺ := by
    clear * - d t
    change max (d - max t 0) 0 = max d 0 - max (min d t) 0
    grind
  rw [this, abs_le]
  obtain ⟨ha,hb⟩ := abs_le.mp (log_pad F v k d t)
  obtain ⟨hc,hd⟩ := tailLog_bounds F v k d
  have h := Nat.cast_nonneg (α := ℝ) v.localDegree
  constructor
  · linarith [mul_le_mul_of_nonneg_left hc h, mul_nonneg h (logp_pos F v).le]
  · linarith [mul_le_mul_of_nonneg_left hd.le h]

variable (h : ℝ) (w : ∀ n, c n → ℝ)

lemma card_latGroup_ball (n : ℕ) :
    Nat.card (latGroup c F v h d (latBall c F v w) n) =
      ∏ j, Nat.card (rb F v (σ.k n) d (w n j)) := by
  let S := latGroup c F v h d (latBall c F v w) n
  let B (j : c n) := rb F v (σ.k n) d (w n j)
  have he (z : c n → _) : z ∈ S ↔ ∀ j, z j ∈ B j := by
    constructor
    · rintro ⟨x,hx,rfl⟩ j
      exact ⟨x j, hx j, rfl⟩
    · intro hz
      have : ∀ j, ∃ x ∈ ball F v (σ.k n) (w n j), residueMk F v (σ.k n) d x = z j := hz
      choose x hx e using this
      exact ⟨x,hx,funext e⟩
  let e : S ≃ ∀ j, B j :=
    { toFun := fun z j => ⟨z.1 j, (he _).mp z.2 j⟩
      invFun := fun z => ⟨fun j => (z j).1, (he _).mpr fun j => (z j).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans Nat.card_pi

lemma log_card_latGroup_ball (n : ℕ) :
    |Real.log (Nat.card (latGroup c F v h d (latBall c F v w) n)) -
      v.localDegree * σ.k n * ∑ j, (d - (w n j)⁺)⁺| ≤
      c.card n * (2 * v.localDegree * Real.log (v.p : ℕ)) := by
  rw [card_latGroup_ball, Nat.cast_prod, Real.log_prod, Finset.mul_sum, ←Finset.sum_sub_distrib]
  · apply (Finset.abs_sum_le_sum_abs ..).trans
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Index.card] using
      (Finset.sum_le_sum (s := Finset.univ) fun j _ => log_card_rb F v (σ.k n) d (w n j))
  · exact fun _ _ => Nat.cast_ne_zero.mpr (both_pos ..).1.ne'

end BoxProof

variable (h d : ℝ)

public theorem tendsto_size_latBall (t : ∀ n, c n → ℝ) :
    Tendsto (fun n => v.localDegree * σ.k n * (∑ i, (d - (t n i)⁺)⁺) / σ.s n)
      σ.f (𝓝 (size (slotLat c F v h d (latBall c F v t)))) := by
  let A := latGroup c F v h d (latBall c F v t)
  rw [size_slotLat]
  have ht := tendsto_rate_real (a := fun n => Nat.card (A n))
    (((slot c F (.finite v) h d).subgroup A).bounded)
  apply ht.congr_dist
  have h0 := c.small.mul_const (2 * v.localDegree * Real.log (v.p : ℕ))
  rw [zero_mul] at h0
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (σ.s_pos n), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (BoxProof.log_card_latGroup_ball ..) (σ.s_pos n).le

public theorem size_latBall (t : ∀ n, c n → ℝ) :
    size (slotLat c F v h d (latBall c F v t)) =
      limUnder σ.f (fun n => v.localDegree * σ.k n * (∑ i, (d - (t n i)⁺)⁺) / σ.s n) :=
  (tendsto_size_latBall ..).limUnder_eq.symm

public theorem size_latDepth (t : ℝ) :
    size (slotLat c F v h d (latDepth c F v t)) =
      c.volume * v.localDegree * (d - t⁺)⁺ := by
  refine tendsto_nhds_unique (tendsto_size_latBall c F v h d (fun _ _ => t)) ?_
  refine ((c.tendsto.mul_const _).mul_const _).congr fun n => ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold Index.card
  ring

public theorem slotLat_depth {t : ℝ} (ht : 0 ≤ t) :
    slotLat c F v h d (latDepth c F v t) =
      imageSubobject (slotComp c F (.finite v) (h-t) (d-t) h d) := by
  have hc := sub_le_self h ht
  have hp : h - t - (d - t) = h - d := by ring
  have := slotComp_mono c F (.finite v) hc hp
  apply eq_of_le_of_size_eq
  · refine le_of_in fun _ z hz => ?_
    obtain ⟨x,hx,rfl⟩ := in_slotLat.mp hz
    exact in_image.mpr ⟨_, slotComp_read hc hp.le
      (inflate_bound_of_depth (.of_forall fun n i => (hx n i).2))⟩
  · rw [size_latDepth, posPart_of_nonneg ht, size_imageSubobject, rk_of_mono, len_slot]
    rfl

end BSD.P2.Count

end OAI.NumberTheory.BirchSwinnertonDyer

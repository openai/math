module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Tract

/-!
# Solving a dilation batch

Compare the normalized costs (divide by δ). Carrying a later solution
back by an inverse dilation does not increase normalized cost at
the earlier discount. The gap estimate gives dilation motion controlled
by normalized cost increment. Choose one good increment for all dilations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open Pump EN Lab


private theorem small_step {J : ℕ} (h : 0 < J) (x : ℕ → ℝ) {r : ℝ}
    (h₀ : 0 ≤ x 0) (h₁ : x J ≤ r) :
    ∃ j < J, x (j+1) - x j ≤ r / J := by
  by_contra! he
  have p : 0 < (J : ℝ) := by exact_mod_cast h
  have : r < x J - x 0 := calc
    _ = ∑ _j ∈ Finset.range J, (r / J) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel₀ _ p.ne']
    _ < ∑ j ∈ Finset.range J, (x (j+1) - x j) :=
      Finset.sum_lt_sum_of_nonempty ⟨0,Finset.mem_range.mpr h⟩
        fun j hj => he j (Finset.mem_range.mp hj)
    _ = _ := Finset.sum_range_sub ..
  linarith

structure Batch where
  J : ℕ
  b : ℕ
  u : ℕ → ℕ
  δ : ℕ → ℝ

namespace Tract

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {P : Spool B}
  {D A : Bus} {I : Type} [Fintype I] [Nonempty I] (T : Tract P D A I)

def limit := (dist T.p 0)^2 + 3

structure Ready (w : ℝ) : Prop where
  rules : P.Rules
  hot (i) : (T.band i).Hot T.s false
  width : 0 < w
  thin : w ≤ T.s 1
  fixed (g) : sendBy g T.p = T.p
  cf : P.Fine T.center w
  ce : P.fee T.center ≤ T.s (-2000)
  rf : P.Fine T.rival w
  re : P.fee T.rival ≤ T.s (-2000)

structure Discount (δ : ℝ) : Prop where
  large : T.s (-1) ≤ δ
  small : δ ≤ 1/2
  sends : sendLow T.x ^ 2 ≤ δ

structure ReadyBatch (w : ℝ) (L : Batch) : Prop extends T.Ready w where
  rounds : 0 < L.J
  reach : 1 ≤ L.b
  step (j) : 16 * L.δ (j+1) ≤ L.δ j
  turn (j) : L.b * (2 * L.u j) ≤ L.u (j+1)
  disc (j) : j ≤ L.J → T.Discount (L.δ j)

/-- Successful run at discount δ. -/
structure Result (w : ℝ) (u : ℕ) (δ : ℝ) (y : T.Frame) : Prop
    extends T.Ready w, T.Discount δ where
  fine : P.Fine y w
  solid : P.Solid T.s (T.patrol u) δ T.center y
  even : (T.bag y).Even

structure Finish (w : ℝ) (L : Batch) (j : ℕ) (y : T.Frame) : Prop
    extends T.Result w (L.u j) (L.δ j) y where
  le : j ≤ L.J
  turn {r : ℕ} {g : Equiv.Perm A} (hg : ∀ i, g i = r • i) (l : r ≤ L.b) :
    cost (clearFog _) y (T.dial g) ^ 2 ≤ 16 * (T.limit / L.J + 1)

def score (u : ℕ) (δ : ℝ) (y : T.Frame) :=
  T.s 10 * P.fee y / δ + T.link u y / 2 + ((1-δ)/4 * T.toll u y) / δ

variable {T} {w δ : ℝ}

omit [Fintype I] [Nonempty I] in section
lemma Discount.pos (d : T.Discount δ) : 0 < δ := (T.s.pos _).trans_le d.large

lemma Discount.half (d : T.Discount δ) : 1/2 ≤ 1-δ := by linarith only [d.small]

lemma Discount.weight (d : T.Discount δ) : 0 ≤ (1-δ)/4 :=
  div_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans d.half) (by norm_num)
end

lemma Ready.solve (R : T.Ready w) (u) (d : T.Discount δ) :
    ∃ y, T.Result w u δ y :=
  let ⟨y,a,b,c⟩ := R.rules.solve T.s (T.patrol u) (fun j => R.hot j.1)
    d.large (d.small.trans (by norm_num)) R.width R.thin R.cf R.ce
  ⟨y,R,d,b,a,T.even R.fixed c⟩

lemma Discount.score (d : T.Discount δ) (u y) :
    T.score u δ y = P.cost T.s (T.patrol u) δ T.center y / δ := by
  unfold Tract.score link toll Spool.cost
  rw [add_div,add_div]
  rw [div_mul_eq_mul_div δ, div_right_comm (δ * _),mul_div_cancel_left₀ _ d.pos.ne']

lemma Ready.bound (R : T.Ready w) (u) (d : T.Discount δ) :
    T.score u δ T.rival ≤ T.limit - 1 := by
  have a : T.s 10 * P.fee T.rival / δ ≤ 1 := (div_le_one d.pos).mpr (calc
    _ ≤ T.s 10 * T.s (-2000) := mul_le_mul_of_nonneg_left R.re (T.s.nn _)
    _ ≤ T.s (-1) := by rw [T.s.mul]; exact T.s.mono
    _ ≤ δ := d.large)
  have b : ((1-δ)/4 * T.toll u T.rival) / δ ≤ 1 := (div_le_one d.pos).mpr (calc
    _ ≤ 1/4 * (2 * sendLow T.x)^2 := mul_le_mul (by linarith only [d.pos])
      (T.toll_rival u) (T.toll_nn ..) (by norm_num)
    _ = sendLow T.x ^ 2 := by ring
    _ ≤ δ := d.sends)
  unfold score limit
  linarith only [a,b,T.link_rival u,sq_nonneg (dist T.p 0)]

namespace Result

variable {u : ℕ} {y : T.Frame} (h : T.Result w u δ y)
include h

lemma gap {z : T.Frame} {v} (hz : P.Fine z v) :
    dist y z ^ 2 / 4 ≤ T.score u δ z - T.score u δ y + 1 := calc
  _ = (δ/4 * dist y z ^ 2) / δ := by
    rw [div_mul_eq_mul_div, div_right_comm (δ * _),mul_div_cancel_left₀ _ h.pos.ne']
  _ ≤ _ := by
    refine le_trans (div_le_div_of_nonneg_right
      ((h.rules.atShot h.solid.shot).gap hz) h.pos.le) ?_
    rw [h.toDiscount.score,h.toDiscount.score,add_div,sub_div]
    exact add_le_add le_rfl ((div_le_one h.pos).mpr ((T.s.mono (by decide)).trans h.large))

lemma total : T.score u δ y + dist y T.rival ^ 2 / 4 ≤ T.limit := by
  linarith only [h.gap h.rf,h.toReady.bound u h.toDiscount]

lemma bound : T.score u δ y ≤ T.limit :=
  le_trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num))) h.total

lemma lower : 0 ≤ T.s 10 * P.fee y / δ ∧
    0 ≤ T.link u y / 2 ∧ 0 ≤ ((1-δ)/4 * T.toll u y) / δ :=
  ⟨div_nonneg (mul_nonneg (T.s.nn _) (h.rules.nonneg h.fine)) h.pos.le,
    div_nonneg (T.link_nn ..) (by norm_num),
    div_nonneg (mul_nonneg h.weight (T.toll_nn ..)) h.pos.le⟩

lemma nn : 0 ≤ T.score u δ y :=
  add_nonneg (add_nonneg h.lower.1 h.lower.2.1) h.lower.2.2

lemma dist_sq : dist y T.rival ^ 2 ≤ 4 * T.limit := by linarith only [h.nn,h.total]

lemma fee : P.fee y ≤ T.s (-10) * T.limit := by
  have a : T.s 10 * P.fee y / δ ≤ T.limit :=
    ((le_add_of_nonneg_right h.lower.2.1).trans (le_add_of_nonneg_right h.lower.2.2)).trans h.bound
  rw [← T.s.inv,inv_mul_eq_div]
  apply (le_div_iff₀' (T.s.pos _)).mpr
  exact ((div_le_iff₀ h.pos).mp a).trans
    (mul_le_of_le_one_right (h.nn.trans h.bound) (h.small.trans (by norm_num)))

lemma toll : T.toll u y ≤ 8 * (T.limit * δ) := by
  have a : ((1-δ)/4 * T.toll u y) / δ ≤ T.limit :=
    (le_add_of_nonneg_left (add_nonneg h.lower.1 h.lower.2.1)).trans h.bound
  linarith only [(div_le_iff₀ h.pos).mp a,
    mul_le_mul_of_nonneg_right h.half (T.toll_nn u y)]

variable {u' : ℕ} {δ' : ℝ} {z : T.Frame}

lemma compare (k : T.Result w u' δ' z) (disc : 16 * δ' ≤ δ)
    {r : ℕ} {g : Equiv.Perm A} (hg : ∀ i, g i = r • i) (l : r*(2*u) ≤ u') :
    T.score u δ (T.unwind g z) ≤ T.score u' δ' z := by
  have de : δ' ≤ δ := by linarith only [disc,k.pos]
  unfold score
  rw [T.unwind_fee k.rules,T.link_unwind (h.fixed g) _ u']
  refine add_le_add (add_le_add (div_le_div_of_nonneg_left
    (mul_nonneg (T.s.nn _) (k.rules.nonneg k.fine)) k.pos de) le_rfl) ?_
  calc
    _ ≤ ((1-δ')/4 * (8 * T.toll u' z))/δ :=
      div_le_div_of_nonneg_right (mul_le_mul (by linarith only [de]) (T.toll_unwind hg l z)
        (T.toll_nn ..) k.weight) h.pos.le
    _ = ((1-δ')/4 * T.toll u' z)/(δ/8) := by rw [div_div_eq_mul_div]; ring
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg k.weight (T.toll_nn ..)) k.pos
      (by linarith only [disc,k.pos])

lemma unwound (k : T.Result w u' δ' z) (disc : 16 * δ' ≤ δ)
    {r : ℕ} {g : Equiv.Perm A} (hg : ∀ i, g i = r • i) (l : r*(2*u) ≤ u') :
    dist y (T.unwind g z) ^ 2 / 4 ≤ T.score u' δ' z - T.score u δ y + 1 :=
  (h.gap (z := T.unwind g z) (h.rules.perm _ k.fine)).trans
    (add_le_add (sub_le_sub (h.compare k disc hg l) le_rfl) le_rfl)

lemma motion (k : T.Result w u' δ' z) (disc : 16 * δ' ≤ δ)
    {b : ℕ} (p : 1 ≤ b) (l : b*(2*u) ≤ u')
    {r : ℕ} {g : Equiv.Perm A} (hg : ∀ i, g i = r • i) (hr : r ≤ b)
    {v} (hv : T.score u' δ' z - T.score u δ y ≤ v) :
    cost (clearFog _) z (T.dial g) ^ 2 ≤ 16 * (v+1) := by
  rw [dial_cost]
  refine (pow_le_pow_left₀ dist_nonneg (dist_triangle z y _) 2).trans ((add_sq_le ..).trans ?_)
  have a := h.unwound k disc hg ((Nat.mul_le_mul_right _ hr).trans l)
  have e := h.unwound k disc (g := .refl _) (fun _ => (one_smul ..).symm)
    ((Nat.mul_le_mul_right _ p).trans l)
  rw [unwind_id,dist_comm] at e
  linarith only [a,e,hv]

end Result

lemma ReadyBatch.finish {L} (H : T.ReadyBatch w L) :
    ∃ j y, T.Finish w L j y := by
  have h (j : ℕ) : ∃ y, j ≤ L.J → T.Result w (L.u j) (L.δ j) y := by
    by_cases l : j ≤ L.J
    · obtain ⟨y,hy⟩ := H.toReady.solve (L.u j) (H.disc j l)
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0, fun hj => (l hj).elim⟩
  choose y hy using h
  obtain ⟨j,hj,e⟩ := small_step H.rounds (fun j => T.score (L.u j) (L.δ j) (y j))
    (hy _ (Nat.zero_le _)).nn (hy _ le_rfl).bound
  refine ⟨j+1,y (j+1),hy _ hj,hj,?_⟩
  intro r g hg hr
  exact (hy _ hj.le).motion (hy _ hj) (H.step j) H.reach (H.turn j) hg hr e

end Tract

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit

module

public import OAI.NumberTheory.Langlands.Degree.DegreeSlice
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.NumberTheory.Langlands.Degree.DegreeProfit
import OAI.NumberTheory.Langlands.Degree.HN
import Mathlib.Tactic.Linarith

/-!
# A small-energy common enlargement

Used instead of the sections semicontinuity argument of SW:X7:weak.
Given cuts a, b close in rank, each with a regular two-step grid,
maximize net at a sufficiently large price above their join,
obtaining c. Then both grids through a, c and through b, c
have controlled call energies, including on their last step.
This permits direct comparison of the transverse increments.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.Canopy

open MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- Gain over top, at price t. -/
def sell (D : Degree L) (t : ℝ) :=
  D.profit t - (D.total - t * rk (⊤ : L))

/-- Symmetric call, on the two tails. -/
def both (D : Degree L) (t : ℝ) := D.profit t + sell D (-t)

/-- Second moment bound expressed as call integral. -/
def Cap (D : Degree L) (B : ℝ) :=
  ∀ t, 0 ≤ t → 2 * ∫ s in 0..t, both D s ≤ B

variable [CutOK L] {D : Degree L}

lemma sell_nonneg (D : Degree L) (t) : 0 ≤ sell D t :=
  sub_nonneg.mpr (D.total_sub_le_profit t)

lemma both_anti (D : Degree L) : Antitone (both D) := by
  intro t u h
  apply add_le_add (D.profit_antitone h)
  unfold sell
  linarith only [D.profit_sub_le (neg_le_neg h)]


lemma both_bound {B} (h : Cap D B) {t} (ht : 0 ≤ t) :
    2 * (t * both D t) ≤ B := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le_two) (h t ht)
  have i : IntervalIntegrable (fun _ => both D t) volume 0 t := intervalIntegrable_const
  have b := intervalIntegral.integral_mono_on ht i ((both_anti D).intervalIntegrable)
    (fun _ hu => both_anti D hu.2)
  simpa [smul_eq_mul] using b

open Set in
private lemma dominated {X Y : Type*} [CompleteLattice X] [Ranked X] [CutOK X]
    [CompleteLattice Y] [Ranked Y] [CutOK Y]
    {E : Degree X} {F : Degree Y} {A B} (ha : Cap E A) (hb : Cap F B)
    {k r C : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r)
    (hc : A + B + 2 * k * r ≤ C)
    (h : ∀ t, 0 ≤ t → both D t ≤ both E t + both F t + if t ≤ k then r else 0) :
    Cap D C := by
  let f := (Iic k).indicator (fun _ => r)
  intro u hu
  have i1 : IntervalIntegrable (both E) volume 0 u := (both_anti E).intervalIntegrable
  have i2 : IntervalIntegrable (both F) volume 0 u := (both_anti F).intervalIntegrable
  have i : IntervalIntegrable f volume 0 u :=
    ⟨(integrable_const r).indicator measurableSet_Iic, (integrable_const r).indicator measurableSet_Iic⟩
  have z : ∫ t in (0:ℝ)..u, f t ≤ k * r := by
    rw [intervalIntegral.integral_of_le hu, setIntegral_indicator measurableSet_Iic,
      Ioc_inter_Iic, setIntegral_const, Real.volume_real_Ioc, sub_zero, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (max_le (min_le_right ..) hk) hr
  have h' := intervalIntegral.integral_mono_on hu ((both_anti D).intervalIntegrable)
    ((i1.add i2).add i) (fun t ht => by simpa [f, indicator] using h t ht.1)
  rw [intervalIntegral.integral_add (i1.add i2) i, intervalIntegral.integral_add i1 i2] at h'
  linarith only [ha u hu, hb u hu, hc, h', z]

variable (D)

/-- Real net on finite cuts. -/
def n (u : ℝ) (x : L) := (D x).toReal - u * rk x

variable {D} {a b c : L}
  (ha : D a ≠ ⊥) (hb : D b ≠ ⊥)

omit [CutOK L] in
private lemma coe (ha : D a ≠ ⊥) (u : ℝ) : (n D u a : EReal) = D.net u a := by
  rw [n, EReal.coe_sub, D.coe_of_ne_bot ha]
  rfl

private lemma slice_cost (h : a ≤ b) (u : ℝ) :
    sell (D.slice h ha hb) u =
      (D.slice h ha hb).profit u - (n D u b - n D u a) := by
  rw [sell, D.total_slice, RankIcc.rk_eq, RankIcc.val_top]
  unfold n; ring

private lemma le_profit (h : a ≤ b) (u : ℝ) {x} (hx : D x ≠ ⊥)
    (h1 : a ≤ x) (h2 : x ≤ b) :
    n D u x - n D u a ≤ (D.slice h ha hb).profit u := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_sub, coe ha, coe hx]
  have p := (D.slice h ha hb).net_le_profit u ⟨x,h1,h2⟩
  rwa [D.net_slice] at p

private lemma le_sell (h : a ≤ b) (u : ℝ) {x} (hx : D x ≠ ⊥) (h1 : a ≤ x) (h2 : x ≤ b) :
    n D u x - n D u b ≤ sell (D.slice h ha hb) u := by
  rw [slice_cost]
  linarith only [le_profit ha hb h u hx h1 h2]

private lemma attains (E : Degree L) (t : ℝ) : ∃ x, E.net t x = E.profit t := by
  exact ⟨_, E.net_hn_ge _⟩

private lemma profit_sell (h : a ≤ b) (u) :
    ∃ x, D x ≠ ⊥ ∧ a ≤ x ∧ x ≤ b ∧
      (D.slice h ha hb).profit u = n D u x - n D u a ∧
      sell (D.slice h ha hb) u = n D u x - n D u b := by
  obtain ⟨x,hx⟩ := attains (D.slice h ha hb) u
  have hf : D x.val ≠ ⊥ := by
    rw [← D.slice_ne_bot_iff h ha hb x, ← Degree.net_ne_bot _ u, hx]
    exact EReal.coe_ne_bot _
  have e : (D.slice h ha hb).profit u = n D u x.val - n D u a := by
    rw [← EReal.coe_eq_coe_iff, EReal.coe_sub, coe ha, coe hf, ← hx, D.net_slice]
  refine ⟨x.val,hf,x.lower,x.upper,e,?_⟩
  rw [slice_cost, e, sub_sub_sub_cancel_right]

omit [CutOK L] in
private lemma n_shift (D : Degree L) (a : L) (u v) :
    n D v a = n D u a + (u-v) * rk a := by unfold n; ring

omit [CutOK L] in
private lemma n_shift_le {u v : ℝ} (h : u ≤ v) (hab : a ≤ b) :
    n D v b - n D v a ≤ n D u b - n D u a := by
  rw [n_shift D b u v, n_shift D a u v]
  linarith only [mul_le_mul_of_nonpos_left (rk_mono hab) (sub_nonpos.mpr h)]

section Side

structure HighPeak (D : Degree L) (k : ℝ) (a b c : L) : Prop where
  ac : a ≤ c
  bc : b ≤ c
  fin : D c ≠ ⊥
  le {y} : D y ≠ ⊥ → a ≤ y → b ≤ y → n D k y ≤ n D k c

variable {k : ℝ} (m : HighPeak D k a b c)

include hb m in
/-- Up to price k, sell on approach to c can be transported back to b. -/
private lemma back {u} (h : u ≤ k) {x} (hx : D x ≠ ⊥) (hx₁ : a ≤ x) (hx₂ : x ≤ c) :
    n D u x - n D u c ≤ n D u (x ⊓ b) - n D u b := by
  obtain ⟨hs,hi⟩ := D.finite_sup_inf hx hb
  have net : n D u x + n D u b ≤ n D u (x ⊔ b) + n D u (x ⊓ b) := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add,
      coe hx, coe hb, coe hs, coe hi]
    exact D.net_supermod u x b
  linarith only [net, n_shift_le (D := D) h (sup_le hx₂ m.bc),
    m.le hs (hx₁.trans le_sup_left) le_sup_right]

include ha hb m in
private lemma back_start {u} (h : u ≤ k) :
    n D u a - n D u c ≤ sell (D.low hb) (-u) + 2*u*(rk b - rk (a ⊓ b)) := by
  refine (back hb m h ha le_rfl m.ac).trans ?_
  rw [n_shift D _ (-u) u, n_shift D b (-u) u]
  unfold Degree.low
  linarith only [le_sell D.bot_ne_bot hb bot_le (-u)
    (D.finite_sup_inf ha hb).2 bot_le inf_le_right]

/-- On [a,c], bound the positive tail using a, the negative tail using b. -/
private lemma both_segment {t} (ht : -t ≤ k) :
    both (D.slice m.ac ha m.fin) t ≤ both (D.high ha) t + both (D.low hb) t := by
  unfold both
  refine add_le_add ?_ ?_
  · obtain ⟨x,hx,h₁,_,e,_⟩ := profit_sell ha m.fin m.ac t
    rw [e]
    exact (le_profit ha D.top_ne_bot le_top _ hx h₁ le_top).trans
      (le_add_of_nonneg_right (sell_nonneg ..))
  · obtain ⟨x,hx,h₁,h₂,_,e⟩ := profit_sell ha m.fin m.ac (-t)
    rw [e]
    exact (back hb m ht hx h₁ h₂).trans ((le_sell D.bot_ne_bot hb bot_le _
      (D.finite_sup_inf hx hb).2 bot_le inf_le_right).trans
      (le_add_of_nonneg_left (Degree.profit_nonneg ..)))

private lemma both_tail {t} (ht : 0 ≤ t) {w} (hw : rk b - rk (a ⊓ b) ≤ w) :
    both (D.high m.fin) t ≤ both (D.high ha) t + both (D.low hb) t +
      if t ≤ k then 2*k*w else 0 := by
  have sell_le : sell (D.high m.fin) (-t) ≤ sell (D.high ha) (-t) := by
    obtain ⟨x,hx,h₁,_,_,e⟩ := profit_sell m.fin D.top_ne_bot le_top (-t)
    exact e.le.trans (le_sell ha D.top_ne_bot le_top _ hx (m.ac.trans h₁) le_top)
  obtain ⟨x,hx,h₁,_,e,_⟩ := profit_sell m.fin D.top_ne_bot le_top t
  change (D.high m.fin).profit t = _ at e
  unfold both
  rw [e]
  split
  next h =>
    have u := le_profit ha D.top_ne_bot le_top t hx (m.ac.trans h₁) le_top
    have i := back_start ha hb m h
    have j := mul_le_mul h hw (sub_nonneg.mpr (rk_mono inf_le_right)) (ht.trans h)
    unfold Degree.high at *
    linarith only [u,i,j,sell_le,(D.low hb).profit_nonneg t]
  next h =>
    linarith only [n_shift_le (D := D) (le_of_not_ge h) h₁,
      m.le hx (m.ac.trans h₁) (m.bc.trans h₁), sell_le, (D.high ha).profit_nonneg t,
      (D.low hb).profit_nonneg t, sell_nonneg (D.low hb) (-t)]

private lemma side (hk : 0 < k) {w} (hw : rk b - rk (a ⊓ b) ≤ w)
    {B} (he : B = k^2 * w)
    (u : Cap (D.high ha) B) (v : Cap (D.low hb) B) :
    rk c - rk a ≤ 7*w ∧ Cap (D.slice m.ac ha m.fin) (2*B) ∧
      Cap (D.high m.fin) (6*B) := by
  have w0 : 0 ≤ w := (sub_nonneg.mpr (rk_mono inf_le_right)).trans hw
  refine ⟨?_, ?_, ?_⟩
  · have i : n D k a - n D k c ≤ both (D.low hb) k + 2*k*w :=
      (back_start ha hb m le_rfl).trans (add_le_add
        (le_add_of_nonneg_left (Degree.profit_nonneg ..))
        (mul_le_mul_of_nonneg_left hw (mul_nonneg zero_le_two hk.le)))
    have j : n D (k/2) c - n D (k/2) a ≤ both (D.high ha) (k/2) :=
      (le_profit ha D.top_ne_bot le_top _ m.fin m.ac le_top).trans
        (le_add_of_nonneg_right (sell_nonneg ..))
    rw [n_shift D c k, n_shift D a k] at j
    apply le_of_mul_le_mul_left _ (pow_pos hk 2)
    linarith only [mul_le_mul_of_nonneg_left i hk.le, mul_le_mul_of_nonneg_left j hk.le,
      both_bound u (half_pos hk).le, both_bound v hk.le, he]
  · refine dominated u v hk.le (le_refl 0) (by linarith) (fun t ht => ?_)
    rw [ite_self, add_zero]
    exact both_segment ha hb m ((neg_nonpos.mpr ht).trans hk.le)
  · exact dominated u v hk.le (mul_nonneg (mul_nonneg zero_le_two hk.le) w0)
      (by linarith only [he]) (fun _ ht => both_tail ha hb m ht hw)

end Side

private lemma high_peak (ha : D a ≠ ⊥) (hb : D b ≠ ⊥) (k : ℝ) :
    ∃ c, HighPeak D k a b c := by
  have h := (D.finite_sup_inf ha hb).1
  obtain ⟨c,hc,h₁,_,e,_⟩ := profit_sell h D.top_ne_bot le_top k
  refine ⟨c,le_sup_left.trans h₁,le_sup_right.trans h₁,hc,?_⟩
  intro y hy hay hby
  have u := le_profit h D.top_ne_bot le_top k hy (sup_le hay hby) le_top
  exact (sub_le_sub_iff_right _).mp (u.trans e.le)

/-- Small-energy common enlargement. -/
lemma common (hne : a ≠ b) {B} (hB : 0 < B)
    (ua : Cap (D.high ha) B) (va : Cap (D.low ha) B)
    (ub : Cap (D.high hb) B) (vb : Cap (D.low hb) B) :
    ∃ c, ∃ hac : a ≤ c, ∃ hbc : b ≤ c, ∃ hc : D c ≠ ⊥,
      rk c - rk a ≤ 7 * rdist a b ∧ rk c - rk b ≤ 7 * rdist a b ∧
      Cap (D.slice hac ha hc) (2*B) ∧ Cap (D.slice hbc hb hc) (2*B) ∧
      Cap (D.high hc) (6*B) := by
  have hr : 0 < rdist a b :=
    lt_of_le_of_ne (rdist_nonneg ..) (Ne.symm (mt rdist_eq_zero.mp hne))
  let k := √(B / rdist a b)
  have hk := Real.sqrt_pos.mpr (div_pos hB hr)
  have e : B = k^2 * rdist a b := by
    unfold k; rw [Real.sq_sqrt (div_pos hB hr).le, div_mul_cancel₀ _ hr.ne']
  obtain ⟨c,m⟩ := high_peak ha hb k
  have m' : HighPeak D k b a c :=
    ⟨m.bc,m.ac,m.fin,fun h i j => m.le h j i⟩
  obtain ⟨a₁,a₂,a₃⟩ := side ha hb m hk (by
    rw [rdist_eq]; exact sub_le_sub (rk_mono le_sup_right) le_rfl) e ua vb
  obtain ⟨b₁,b₂,_⟩ := side hb ha m' hk (by
    rw [rdist_eq, inf_comm]; exact sub_le_sub (rk_mono le_sup_left) le_rfl) e ub va
  exact ⟨c,m.ac,m.bc,m.fin,a₁,b₁,a₂,b₂,a₃⟩


open Set in
lemma cap_iff {B} (hB : 0 ≤ B) : Cap D B ↔
    2 * (∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (both D t)) ≤ ENNReal.ofReal B := by
  let μ := volume.withDensity (fun t => ENNReal.ofReal (both D t))
  have e (t : ℝ) (ht : 0 ≤ t) : 2 * μ (Ioc 0 t) ≤ ENNReal.ofReal B ↔
      2 * ∫ s in 0..t, both D s ≤ B := by
    have i : IntervalIntegrable (both D) volume 0 t := (both_anti D).intervalIntegrable
    rw [withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal i.1 (Filter.Eventually.of_forall fun x =>
        add_nonneg (Degree.profit_nonneg ..) (sell_nonneg ..)),
      intervalIntegral.integral_of_le ht, ← ENNReal.ofReal_le_ofReal_iff hB,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [← setLIntegral_congr Ioi_ae_eq_Ici, ← withDensity_apply _ measurableSet_Ioi]
  constructor
  · intro h
    have hs : Ioi (0:ℝ) = ⋃ n : ℕ, Ioc 0 (n : ℝ) := by
      refine le_antisymm ?_ (iUnion_subset fun _ => Ioc_subset_Ioi_self)
      intro x hx
      obtain ⟨n,hn⟩ := exists_nat_gt x
      exact mem_iUnion.mpr ⟨n,hx,hn.le⟩
    have hm : Monotone (fun n : ℕ => Ioc 0 (n : ℝ)) :=
      fun _ _ h => Ioc_subset_Ioc_right (Nat.cast_le.mpr h)
    rw [hs,hm.measure_iUnion,ENNReal.mul_iSup]
    exact iSup_le fun n => (e _ (Nat.cast_nonneg n)).mpr (h _ (Nat.cast_nonneg n))
  · intro h t ht
    exact (e t ht).mp ((mul_le_mul_right (measure_mono Ioc_subset_Ioi_self) 2).trans h)


private lemma split_low (h : a ≤ b) (t) :
    (D.low hb).profit t ≤ (D.low ha).profit t + (D.slice h ha hb).profit t := by
  obtain ⟨x,hx,_,hxb,e,_⟩ := profit_sell D.bot_ne_bot hb bot_le t
  obtain ⟨hs,hi⟩ := D.finite_sup_inf hx ha
  have net : n D t x + n D t a ≤ n D t (x ⊔ a) + n D t (x ⊓ a) := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add,
      coe hx, coe ha, coe hs, coe hi]
    exact D.net_supermod t x a
  unfold Degree.low
  linarith only [e, net,
    le_profit D.bot_ne_bot ha bot_le t hi bot_le inf_le_right,
    le_profit ha hb h t hs le_sup_right (sup_le hxb h)]

private lemma cap_low (h : a ≤ b) {A B}
    (u : Cap (D.low ha) A) (v : Cap (D.slice h ha hb) B) :
    Cap (D.low hb) (A+B) := by
  refine dominated u v (le_refl 0) (le_refl 0) (by linarith) (fun t _ => ?_)
  rw [ite_self, add_zero]
  have x := split_low ha hb h t
  have y := split_low ha hb h (-t)
  unfold Degree.low at *
  unfold both
  rw [slice_cost,slice_cost,slice_cost]
  linarith only [x,y]

/-- The join may instead be approximated arbitrarily well from above,
without a uniform bound requirement. -/
lemma join {A B C} (la : Cap (D.low ha) A) (ua : Cap (D.high ha) B)
    (lb : Cap (D.low hb) C) {ε} (hε : 0 < ε) :
    ∃ c, ∃ hc : D c ≠ ⊥, a ⊔ b ≤ c ∧ rk c - rk (a ⊔ b) < ε ∧
      (∃ M, Cap (D.low hc) M) ∧ (∃ M, Cap (D.high hc) M) := by
  obtain ⟨R,hR⟩ := D.bounded
  obtain ⟨k,hk⟩ := exists_gt (max 0 ((R - (D (a ⊔ b)).toReal) / ε))
  obtain ⟨c,m⟩ := high_peak ha hb k
  obtain ⟨h0,h⟩ := max_lt_iff.mp hk
  have s : Cap (D.slice m.ac ha m.fin) (B+C) := by
    refine dominated ua lb h0.le (le_refl 0) (by linarith) (fun t ht => ?_)
    rw [ite_self,add_zero]
    exact both_segment ha hb m ((neg_nonpos.mpr ht).trans h0.le)
  refine ⟨c,m.fin,sup_le m.ac m.bc, ?_, ⟨_, cap_low ha m.fin m.ac la s⟩,
    ⟨_, dominated ua lb h0.le (mul_nonneg (mul_nonneg zero_le_two h0.le)
      (sub_nonneg.mpr (rk_mono inf_le_right))) le_rfl
        (fun _ ht => both_tail ha hb m ht le_rfl)⟩⟩
  have n := m.le (D.finite_sup_inf ha hb).1 le_sup_left le_sup_right
  have d : (D c).toReal ≤ R := by
    rw [← EReal.coe_le_coe_iff,D.coe_of_ne_bot m.fin]
    exact hR c
  unfold Canopy.n at n
  apply (mul_lt_mul_iff_right₀ h0).mp
  linarith only [(div_lt_iff₀ hε).mp h, d, n]

end OAI.NumberTheory.Langlands.BlochKato.HS.Canopy

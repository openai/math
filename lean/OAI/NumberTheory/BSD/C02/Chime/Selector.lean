module

public import OAI.NumberTheory.BSD.C02.Chime.Settlement
import Mathlib.Data.Nat.Choose.Lucas
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.BSD.C02.Fiscal.Nonarch

/-!
# Cutoff via a thin selector

We can replace an infinite sensor with its finite truncation and a cheap
small selector wire. This is uniform even for unbounded positive degree
penalties.

Block length N. Writing k = q N + r, the minus site uses r, and selects q
for the plus site. At the plus site we reduce degrees integrally: take the
Hasse derivative at q N, then reduce modulo a monic polynomial vanishing
to order N at every alphabet element. Reading the r-th coefficient now gives
the original one times (k choose r). With N a power of residue characteristic
this is a unit, removable at minus.

As N/t grows, the selector wire (charged proportional to N/t) gets cheap.
With cutoff M large enough we can take N a sufficiently large multiple in
ratio to t and still have enough output degrees on the plus side.
-/

@[expose] public section
noncomputable section
open NumberField
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits.Bose OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.RankCircuits (Sensor)
open Polynomial

namespace OAI.NumberTheory.BSD.C02.Mill.Lens

open Chime

variable {K L α : Type} [Field K] [Field L]


section
variable {A : Type} [CommRing A] [Fintype α]

private def basis (x : α → A) (N : ℕ) : A[X] :=
  ∏ i, (X - C (x i))^N

/-- Degree no greater than j, and at most the block length times the alphabet. -/
private def block (x : α → A) (N j q : ℕ) : A[X] :=
  hasseDeriv (N*q) (X^j) %ₘ basis x N

private lemma pascal_entry (a : A) (j k) :
    (taylor a (X^j)).coeff k = pascal a j k := by
  rw [taylor_X_pow, coeff_X_add_C_pow, mul_comm]
  rfl

private lemma block_entry (x : α → A) {N : ℕ} (hn : 0 < N) (j k : ℕ) (a : α) :
    (taylor (x a) (block x N j (k/N))).coeff (k%N) =
    k.choose (k%N) * pascal (x a) j k := by
  have dvd : (X - C (x a))^N ∣ basis x N :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  have hz (p : A[X]) :
      (taylor (x a) (basis x N * p)).coeff (k%N) = 0 := by
    obtain ⟨q,h⟩ := dvd
    rw [h,mul_assoc,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right,
      coeff_X_pow_mul',ite_eq_right (Nat.mod_lt _ hn).not_ge]
  rw [block, ← add_zero ((taylor (x a) _).coeff _), ← hz ((hasseDeriv (N*(k/N)) (X^j)) /ₘ basis x N),
    ← coeff_add, ← map_add, modByMonic_add_div]

  rw [taylor_coeff, ← LinearMap.comp_apply,hasseDeriv_comp,Nat.mod_add_div,LinearMap.smul_apply,
    nsmul_eq_mul,eval_mul,eval_natCast, ← taylor_coeff, pascal_entry]

variable [IsDomain A]

private lemma block_le (x : α → A) (N j q : ℕ) :
    (block x N j q).natDegree ≤ j :=
  natDegree_modByMonic_le_left.trans ((natDegree_hasseDeriv_le ..).trans
    ((Nat.sub_le ..).trans (by simp)))

private lemma block_sum (x : α → A) {N : ℕ} (hn : 0 < N) {M : ℕ}
    (hm : Nat.card α * N ≤ M) (j k : ℕ) (a : α) :
    ∑ i : Fin (M+1), (block x N j (k/N)).coeff i * pascal (x a) i (k%N) =
    k.choose (k%N) * pascal (x a) j k := by
  have each : ∀ i ∈ Finset.univ, Monic ((X - C (x i))^N) :=
    fun _ _ => (monic_X_sub_C _).pow _
  have he : (basis x N).natDegree = Nat.card α * N := by
    simp [basis,natDegree_prod_of_monic _ _ each,natDegree_pow,Nat.card_eq_fintype_card]
  have h : (block x N j (k/N)).natDegree < M+1 :=
    Nat.lt_succ_of_le ((natDegree_modByMonic_le _ (monic_prod_of_monic _ _ each)).trans
      (he.le.trans hm))
  conv_rhs => rw [← block_entry x hn, as_sum_range_C_mul_X_pow' _ h,
    ← Fin.sum_univ_eq_sum_range, map_sum, finsetSum_coeff]
  simp only [taylor_mul,taylor_C,coeff_C_mul,pascal_entry]

end


abbrev full (σ : K →+* L) (t : ℕ+) (z : Sensor K α) (lam : ℝ) :=
  layout σ t z lam id (scene.core z.plus) (scene.core z.minus)

variable (R : Counter L) (σ : K →+* L) (t M : ℕ+) {z : Sensor K α}

lemma restriction (z : Sensor K α) (lam : ℝ) :
    R.make (device σ t M z lam) ≤ R.make (full σ t z lam) :=
  R.make_le.mpr (Device.le_of (fun i => (i.1.1,i.2.1))
    (fun _ _ _ h => ⟨fun e => congrArg Fin.val (h.1 e), fun e => congrArg Fin.val (h.2 e)⟩)
    (fun _ => rfl) (fun _ => le_rfl))

open RankCircuits.Chip

lemma blocks [Finite α] (hz : 0 ≤ z.size) {lam : ℝ} (hl : 0 ≤ lam)
    {N : ℕ} (hn : 0 < N) (hn' : N ≤ M.1 * t.1) (hm : Nat.card α * N ≤ M.1 * t.1)
    (hu : ∀ k : ℕ, R.v (k.choose (k%N)) = 1) :
    R.make (full σ t z lam) ≤ R.make (device σ t M z lam) +
      coin (hingeCost (2*z.size) (z.size*z.band.b/t * N)) := by
  let := Fintype.ofFinite α
  let u : Pair Site := ⟨scene.core z.plus,0⟩
  let d : Pair Site := ⟨scene.core z.minus,z.size*z.band.b/t * N⟩
  have h : Low u d := by
    rcases hz.eq_or_lt with h | h
    · exact .inr (by simp [u,d,Sensor.plus,Sensor.minus,← h])
    · exact .inl (mul_pos (div_pos (mul_pos h z.band.pos') (by positivity)) (by positivity))

  rw [show hingeCost .. = pulse R.P u d by simp [pulse,u,d,R.metric,ridge hz],
    ← scope_zero _ h,scope,Counter.make,Counter.make, ← mint_prod]

  let r (k : ℕ) : Idx M t := ⟨k%N, Nat.lt_succ_of_le ((Nat.mod_lt _ hn).le.trans hn')⟩
  let c (j : ℕ) (y : ℕ × Idx M t) := σ ((block z.read N j y.1).coeff y.2)
  let e (k : ℕ) : L := (k.choose (k%N) : L)⁻¹

  have wire (q p : ℕ) :
      (scopeDev u d (0 : α → L)).val (q,p) = if q=p then 1 else 0 := by
    change ((C (0 : α → L) + X)^q).coeff p = _
    simp [coeff_X_pow,eq_comm]

  refine R.make_le.mpr (Device.le_sum
    ((Set.finite_singleton u.site).subset (Layout.supp_atom ..))
    (fun v => ((v.2.2,r v.1.2),(v.2.1,v.1.2/N)))
    (fun v => c v.1.1 v.2 * e v.1.2) ?_ ?_
    (fun v => {(v.2/N)} ×ˢ Finset.univ) ?_ ?_ ?_)
  · intro _ _ _ h
    exact ⟨⟨fun h' => congrArg Prod.snd (h.2 h'), fun h' => congrArg r (h.1.2 h')⟩,
      fun h' => congrArg (fun x : ℕ × Idx M t => x.1) (h.2 h'), fun h' => congrArg (· / N) (h.1.2 h')⟩
  · refine Layout.Pure.mul (Layout.At.pure (s:=u.site) ?_) (Layout.At.pure (s:=d.site) ?_)
    · exact fun _ _ h => congrArg₂ c (h.1.1 rfl) (h.2 rfl)
    · exact fun _ _ h => congrArg e (h.1.2 rfl)

  · rintro ⟨j,k⟩ ⟨q,i⟩ h
    right
    have ne : q ≠ k/N := by rintro rfl; exact h (by simp)
    change _ * (scopeDev ..).val _ = _
    rw [wire, ite_eq_right ne,mul_zero]
  · rintro ⟨j,k⟩
    rw [Finset.sum_product, Finset.sum_singleton]
    ext a
    rw [Finset.sum_apply]
    change pascal (σ (z.read a)) j k = ∑ i : Idx M t,
      c j (k/N,i) * e k * (pascal (σ (z.read a)) i (k%N) * (scopeDev u d (0 : α → L)).val (k/N,k/N) a)
    rw [wire, ite_eq_left rfl]
    simp only [Pi.one_apply,mul_one, mul_comm _ (e k),mul_assoc, ← Finset.mul_sum]
    have g := congrArg (σ.comp (algebraMap (𝓞 K) K)) (block_sum z.read hn hm j k a)
    simp only [pascal,map_sum,map_mul,map_pow,map_natCast] at g
    rw [show (∑ i : Idx M t, c j (k/N,i) * pascal (σ (z.read a)) i _) =
      k.choose (k%N) * pascal (σ (z.read a)) j k from g]
    exact (inv_mul_cancel_left₀ (R.v.pos_iff.mp ((hu k).symm ▸ one_pos)) _).symm
  · rintro ⟨⟨j,k⟩,q,i⟩ hg _
    have hv : R.v (c j (q,i) * e k) ≤ 1 := by
      simp only [e,map_mul,map_inv₀,hu,inv_one,mul_one]
      exact ultraval R.P.ultra σ (Subtype.property _)
    refine le_trans (add_le_of_nonpos_right (Real.log_nonpos (R.v.nonneg _) hv)) ?_

    change ℕ at j k
    have le : i.val ≤ j := by
      by_contra! hn'
      have hz := coeff_eq_zero_of_natDegree_lt ((block_le z.read N j q).trans_lt hn')
      simp [c,hz] at hg
    have hcast : (i.val:ℝ) ≤ j := by exact_mod_cast le
    have hp : plusScore t z lam j ≤ plusScore t z lam i :=
      add_le_add (mul_le_mul_of_nonpos_left hcast
        (neg_nonpos.mpr (div_nonneg (mul_nonneg hz z.band.pos.le) (by positivity))))
        (mul_le_mul_of_nonneg_left
          (sub_le_sub le_rfl (div_le_div_of_nonneg_right hcast (by positivity))) hl)
    change plusScore t z lam j + minusScore t z k + _ ≤
      plusScore t z lam i + minusScore t z (k%N) + _ +
      (0*q + -(z.size*z.band.b/t*N * ((k/N : ℕ):ℝ)))
    refine (add_le_add (add_le_add hp le_rfl) le_rfl).trans_eq ?_
    conv_lhs => rw [← Nat.mod_add_div k N]
    unfold minusScore
    push_cast
    ring

open Filter Topology

/-- Unit property needed of the counter. -/
def Residue (p : Nat.Primes) : Prop :=
  ∀ k : ℕ, ¬ p.val ∣ k → R.v k = 1

private lemma congr (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    k.choose (k % p^n) ≡ 1 [MOD p] := by
  induction n generalizing k with
  | zero => rw [pow_zero,Nat.mod_one,Nat.choose_zero_right]
  | succ n ih =>
    apply Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans
    rw [pow_succ',Nat.mod_mul_right_mod,Nat.choose_self,one_mul,Nat.mod_mul_right_div_self]
    exact ih _

private lemma cheap (hz : 0 ≤ z.size) :
    Tendsto (fun x => hingeCost (2*z.size) (z.size*z.band.b * x)) atTop (𝓝 0) := by
  rcases hz.eq_or_lt with h|h
  · simp [← h,hingeCost]
  have hx : Tendsto (fun x => -(z.size*z.band.b * x) / (2*z.size)) atTop atBot := by
    simp only [neg_div]
    exact tendsto_neg_atTop_atBot.comp
      ((tendsto_id.const_mul_atTop (mul_pos h z.band.pos')).atTop_div_const (by positivity))
  have he : Tendsto (fun x => 1 - Real.exp (-(z.size*z.band.b * x) / (2*z.size))) atTop (𝓝 1) := by
    simpa using (Real.tendsto_exp_atBot.comp hx).const_sub 1
  simpa [hingeCost] using (he.log one_ne_zero).neg.const_mul (2*z.size)


lemma cutoff [Finite α] [Nonempty α] (p : Nat.Primes) (hz : 0 ≤ z.size) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M in atTop, ∀ t (R : Counter L), Residue R p → ∀ lam : ℝ, 0 ≤ lam →
      R.make (full σ t z lam) ≤ R.make (device σ t M z lam) + coin ε := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((cheap hz).eventually (ge_mem_nhds he))
  obtain ⟨b,hb⟩ := exists_nat_gt (max 0 a)
  have hb0 : 0 < b := by exact_mod_cast lt_of_le_of_lt (le_max_left ..) hb
  have hc := Nat.card_pos (α:=α)
  have hp : 0 < p.val := p.prop.pos
  have : Fact p.val.Prime := ⟨p.prop⟩
  filter_upwards [eventually_ge_atTop (⟨Nat.card α * (b*p.val),by positivity⟩ : ℕ+)]
    with M hM t R hr lam hl
  change Nat.card α * (b*p.val) ≤ M.1 at hM
  obtain ⟨n,h,k⟩ := exists_nat_pow_near (Nat.succ_le_of_lt (Nat.mul_pos hb0 t.prop)) p.prop.one_lt
  have hu (j : ℕ) : R.v (j.choose (j % p.val ^ (n+1))) = 1 :=
    hr _ (fun h => p.prop.not_dvd_one (((congr _ _ _).dvd_iff dvd_rfl).mp h))
  have hm : Nat.card α * p.val ^ (n+1) ≤ M.1*t.1 := by
    rw [pow_succ]
    refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)) ?_
    rw [mul_right_comm b,← mul_assoc]
    exact Nat.mul_le_mul_right _ hM

  refine (blocks R σ t M hz hl (by positivity) ((Nat.le_mul_of_pos_left _ hc).trans hm) hm hu).trans
    (add_le_add le_rfl (coin_mono ?_))
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact ha _ ((le_max_right ..).trans (hb.le.trans ((le_div_iff₀ (by positivity)).mpr
    (by exact_mod_cast k.le))))


/-! ## Cold multiplier lemma

For the cold price, the endpoint with zero degree coefficient on plus can be
compared systematically to that at any nonnegative multiplier. This uses
Newton decoding, through the stamp of the sensor's alphabet. Convexity then
compares the plain sensor to the penalized one.
-/

open Real

private lemma decay_low {x τ : ℝ} (hx : 0 < x) (ht : 1 ≤ τ) :
    log τ - (τ-1)*x ≤ -log (1-exp (-x)) := by
  have h : 0 < 1-exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (by cash))
  rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le, ← log_mul (by cash) h.ne',
    log_le_iff_le_exp (by cash)]
  have := add_one_le_exp (-x)
  have := exp_pos (-x)
  exact le_trans (by cash) (add_one_le_exp ((τ-1)*x))

private lemma decay_high {x τ : ℝ} (hx : 0 < x) (ht : 1 ≤ τ) :
    -log (1-exp (-x)) ≤ log τ + 1/(x*τ) := by
  have h : 0 < 1-exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (by cash))
  rw [← log_inv, ← sub_le_iff_le_add', ← log_div (by cash) (by cash)]
  refine (log_le_sub_one_of_pos (by cash)).trans ?_
  have := add_one_le_exp x
  rw [exp_neg] at *
  have h1 : (1-(exp x)⁻¹)⁻¹ ≤ 1+1/x := by
    field_simp
    cash
  rw [← div_div]
  rw [sub_le_iff_le_add,div_le_iff₀ (by cash), add_mul, div_mul_cancel₀ _ (by cash)]
  apply h1.trans
  cash

private lemma pulse_difference {s b τ c : ℝ} (hs : 0 ≤ s) (hb : 0 < b) (ht : 1 ≤ τ) (hc : 0 ≤ c) :
    hingeCost (2*s) (s*b/τ) - hingeCost (2*s) (s*b/τ + c) + c ≤
      c*τ + s*(b + 4/b) := by
  unfold hingeCost
  rw [neg_div,neg_div]
  rcases hs.eq_or_lt with h | h
  · cash
  have hi := decay_high (x:=s*b/τ/(2*s)) (by cash) ht
  rw [show 1/(s*b/τ/(2*s)*τ) = 2/b by field_simp] at hi
  have lo := decay_low (x:=(s*b/τ+c)/(2*s)) (by cash) ht
  refine (add_le_add (sub_le_sub (mul_le_mul_of_nonneg_left hi (by cash))
    (mul_le_mul_of_nonneg_left lo (by cash))) le_rfl).trans ?_
  have : 0 < τ := by cash
  field_simp
  cash

variable [Finite α] [Nonempty α]

private lemma endpoint (hc : ∀ x, log (R.v x) = 0)
    (hz : 0 ≤ z.size) {lam : ℝ} (hl : 0 ≤ lam) :
    R.make (full σ t z (-(z.size*z.band.a))) ≤ R.make (full σ t z lam) := by
  let x (l : ℝ) : Pair Site := ⟨scene.core z.plus, -((z.size*z.band.a + l)/t)⟩
  let y : Pair Site := ⟨scene.core z.minus,z.size*z.band.b/t⟩
  have g (l : ℝ) :
      R.make (full σ t z l) = scope R.P (x l) y (image σ z) + coin (l * cap z - normal t z) := by
    rw [scope, ← mint_bonus]
    refine mint_eq (.refl _) (fun _ _ _ h => h) ?_ ?_
    · rintro ⟨j,k⟩
      change _ = (scopeDev ..).val (j,k)
      rw [scope_val]
      ext
      simp [pascal,image]
    · intro
      simp [full,layout,plusScore,minusScore,x,y]
      ring

  have ha := z.band.pos
  have hb := z.band.pos'
  have ht : 1 ≤ (t.val:ℝ) := by exact_mod_cast t.prop
  let k := -(z.size*z.band.a)
  have xk : (x k).score = 0 := by simp [x,k]
  have xl : (x lam).score ≤ 0 := by unfold x; dsimp; cash
  have h {d : ℝ} (hd : d ≤ 0) : Low ⟨scene.core z.plus,d⟩ y := by
    rcases hz.eq_or_lt with h | h
    · rcases hd.eq_or_lt with rfl | hd
      · right; simp [y,Sensor.plus,Sensor.minus,← h]
      left; simpa [y,← h]
    · left; change d < z.size*z.band.b/t; cash


  let c := 0 - Nat.card (Set.range z.read) * (x lam).score
  have hc' : 0 ≤ c := sub_nonneg.mpr
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) xl)
  have hs : Low (soften (x lam) c) y := h (neg_nonpos.mpr hc')
  let f := Set.rangeFactorization z.read
  let w (a : Set.range z.read) := σ a.val
  have hw : Function.Injective w :=
    fun _ _ e => Subtype.ext (Subtype.ext (σ.injective e))
  let := Fintype.ofFinite (Set.range z.read)

  have b := scope_via_stamp R.P (lo:=x k) (h xk.le) xk.le (image_le R σ z)
  have l : stamp R.mkt (x k).site (image σ z) ≤ stamp R.mkt (x lam).site f :=
    stamp_mono _ (fun _ _ => congrArg w)
  have r := l.trans ((coin_move _).mp (recover R.P hw
    (fun i => ultraval R.P.ultra σ i.val.property) xl
    (fun _ => by rw [hc]) hs f))

  rw [g,g]
  refine (add_le_add (b.trans (add_le_add r le_rfl)) le_rfl).trans ?_
  simp only [add_assoc, ← map_add]
  refine add_le_add le_rfl (coin_mono ?_)
  have fee :
      pulse R.P (x k) y - pulse R.P (soften (x lam) c) y + c ≤
      c*t + z.size*(z.band.b + 4/z.band.b) := by
    rw [pulse,pulse,xk,sub_zero]
    simp only [x,y,soften,R.metric,ridge hz, sub_neg_eq_add]
    exact pulse_difference hz hb ht hc'

  have gain : c*t + z.size*(z.band.b + 4/z.band.b) ≤ (lam + z.size*z.band.a) * cap z := by
    dsimp only [cap,c,x]
    field_simp
    cash
  dsimp only [k] at *
  cash

lemma penalty (hc : ∀ x, log (R.v x) = 0)
    (hz : 0 ≤ z.size) {lam : ℝ} (hl : 0 ≤ lam) :
    R.make (full σ t z 0) ≤ R.make (full σ t z lam) := by
  rcases hl.eq_or_lt with rfl | h
  · exact le_rfl
  let a := z.size*z.band.a
  have ha : 0 ≤ a := mul_nonneg hz z.band.pos.le
  let u := a/(a+lam)
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> unfold u <;> cash
  have mix : 0 = (1-u)*(-a) + u*lam := by unfold u; cash
  have hp := Bell.Path.atom (u:=u) (Bell.mid_self (scene.core z.plus)) id
    (a:=plusScore t z (-a)) (b:=plusScore t z lam) (c:=plusScore t z 0)
    (fun _ => by rw [mix]; unfold plusScore; exact (by ring : _ = _).le)
  have g := (hp.joins
    (.refl (Bell.Dev.atom (scene.core z.minus) (minusScore t z) id))
    (fun j k i => pascal (σ (z.read i)) j k)).plus
    (a:= -normal t z) (b:= -normal t z) (c:= -normal t z)
    (by cash)
  apply R.item_le
  intro r hr
  refine (R.path_bill g hu hr).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (run_le_run r (endpoint R σ t hc hz hl))
    (EReal.coe_nonneg.mpr (sub_nonneg.mpr hu.2))) le_rfl).trans ?_
  erw [← EReal.right_distrib_of_nonneg (EReal.coe_nonneg.mpr (sub_nonneg.mpr hu.2))
    (EReal.coe_nonneg.mpr hu.1), ← EReal.coe_add]
  simp

end OAI.NumberTheory.BSD.C02.Mill.Lens

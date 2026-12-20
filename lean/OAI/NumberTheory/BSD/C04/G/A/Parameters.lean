module

public import OAI.NumberTheory.BSD.C04.G.A.Path
public import OAI.NumberTheory.BSD.C04.G.I.RoundFacts
public import OAI.NumberTheory.BSD.C04.G.I.Family
public import OAI.NumberTheory.BSD.C04.Box
public import OAI.NumberTheory.BSD.C04.G.A.Width
public import OAI.NumberTheory.BSD.C04.High
public import OAI.NumberTheory.BSD.LogPrime
public import OAI.NumberTheory.BSD.C04.ProbeCore

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

open Real


open scoped Round

variable {b : GRW} (r : Round b)

/-- Tiny rank, cost and distance error per comparison. -/
def tiny := r.q * r.U ^ (-1000:ℝ)

/-- Target mass factor for test and trial. -/
def pay := 1 - (r.k:ℝ) ^ (-2:ℝ)

/-- Error in auxiliary comparison mass and predictions. -/
def auxErr := (r.N:ℝ) ^ (-0.1:ℝ)

/-- End trim for auxiliary charging interval. -/
def trim := (r.N:ℝ) ^ (-0.05:ℝ)

/-- Step error budget in proportion to next a. -/
def err := (r.N:ℝ) ^ (-0.000001:ℝ)

/-- High-level threshold in normalized scores. -/
def thr (j : r.J) (z : ℝ) := r.sigma j * r.thresh z / r.lam j

attribute [scoped money_unfold] tiny pay auxErr trim err tolerance Scope

variable (j : r.J) (i : Fin b.D)

lemma score_window (z x : ℝ) :
    r.v j i * (thr r j (z+x) - thr r j (z+r.eps)) =
      (x - r.eps) / r.K j i := by
  unfold thr Round.thresh
  rw [div_eq_mul_inv (x - _), ← r.lam_K]
  ring

lemma score_est {n : ℕ} {z h e : ℝ} (hs : Scope r.k n z h e) (l : ℕ) (hl : l < n) :
    let a := thr r j (z+r.eps)
    let b := thr r j (z + (l+1:ℝ)*h)
    let rate := pay r * r.v j i
    a ≤ b ∧
    (l+1:ℝ) * ((1-e)*h/r.K j i) ≤ rate * (b-a) ∧
    tiny r + rate * ((b-a)*tiny r + tiny r) ≤ 3 * tiny r := by
  intro a b rate
  have diff : r.v j i * (b-a) =
      ((l+1:ℝ)*h - r.eps) / r.K j i := score_window ..
  refine ⟨?_,?_,?_⟩
  · money
  · unfold rate
    rw [mul_assoc (pay r), diff]
    rw [← mul_div_assoc, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (r.K_pos _ _).le
    let x := (l+1:ℝ)*h
    have slack : (r.k:ℝ)^(-2:ℝ)*x + pay r * r.eps ≤ e*x := by money only [hs]
    unfold pay at slack ⊢
    unfold x at slack
    linear_combination slack
  · money (budget := 800000)

lemma new_cost {L : ℝ} (hL : L ≤ 3*r.k*r.q) :
    let a := trim r
    let rate := 1-auxErr r
    let d := r.q * (r.N:ℝ)^(-0.005:ℝ)
    d + ((1-rate*(1-a-a))*L + tiny r + rate*(2*(1-a-a)*tiny r+tiny r))
      ≤ r.q * (r.N:ℝ)^(-0.001:ℝ) := by
  intro a rate d
  have factor : 0 ≤ 1-rate*(1-a-a) ∧ 1-rate*(1-a-a) ≤ 4*a := by
    rw [show 1-rate*(1-a-a) = auxErr r + 2*a*rate by unfold rate; ring]
    money only
  money only [factor, hL]

lemma test_rates {n : ℕ} {z h e w A : ℝ}
    (hs : Scope r.k n z h e) (hw : (r.k:ℝ)⁻¹ ≤ w) (hA : r.q ≤ A) :
    let rate := pay r / w
    1-e ≤ rate*w ∧ rate*w ≤ 1 ∧
    rate * (A * (r.N:ℝ)^(-0.0001:ℝ) + tiny r) ≤ A * err r := by
  money (budget := 800000)

lemma little {n : ℕ} {z h e A L : ℝ}
    (hs : Scope r.k n z h e) (hA : 0 ≤ A)
    (hL : L ≤ A * (r.N:ℝ)^(0.01:ℝ)) :
    (3+n) * (A * err r) + n * ((1-e)*h/r.K j i*L) ≤ e*A := by
  money (budget := 800000)

end OAI.NumberTheory.BSD.C04.G.Move

end

/-!
Canonical family after moving bands and then d axes.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

open RankCircuits.EC


variable {b : GRW}

def moved (r : Round b) (x : ℝ) (P : Fin b.g → Pt) (d : ℕ) : Family b where
  x := {x}
  p i := if i.val < d then {P i} else r.torList

namespace moved

variable {r : Round b} {x : ℝ} {P : Fin b.g → Pt} {d : ℕ}

lemma card : (moved r x P d).groups.card = r.countTail (d+1) := by
  rw [Family.card_groups]
  simp only [moved, Finset.card_singleton, one_mul, Round.countTail, Finset.prod_filter]
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, Nat.not_add_one_le_zero, ↓reduceIte, one_mul,
    Fin.val_succ, Nat.add_le_add_iff_right]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i.val < d
  · rw [ite_eq_left h, ite_eq_right h.not_ge, Finset.card_singleton]
  · rw [ite_eq_right h, ite_eq_left (not_lt.mp h), r.card_torList i]

lemma all {Good : Pt → Prop}
    (grid : ∀ Q ∈ r.torList, Good Q) (hP : ∀ i, Good (P i))
    (i) : ∀ Q ∈ (moved r x P d).p i, Good Q := by
  simp only [moved]
  split
  · simpa using hP i
  · exact grid

variable {t : r.Trial}

lemma bands_start (Q : Fin b.g → Pt) (hQ : ∀ i, Q i ∈ r.torList) (bin k) :
    ⟨x, Q, bin, k⟩ ∈ (moved r x P 0).trials r := by
  simpa [Family.mem_trials,moved] using hQ

lemma center (ht : t ∈ (moved r x P d).trials r) : t.x = x :=
  Finset.mem_singleton.mp (Family.mem_trials.mp ht).1

lemma early (ht : t ∈ (moved r x P d).trials r) (i) (hi : i.val < d) :
    t.P i = P i := by
  simpa [moved,hi] using (Family.mem_trials.mp ht).2 i

lemma late (ht : t ∈ (moved r x P d).trials r) (i) (hi : d ≤ i.val) :
    t.P i ∈ r.torList := by
  simpa [moved,hi.not_gt] using (Family.mem_trials.mp ht).2 i

lemma next {i : Fin b.g} (ht : t ∈ (moved r x P i).trials r) (Q : Pt) :
    { t with P := Function.update t.P i Q } ∈
      (moved r x (Function.update P i Q) (i.val+1)).trials r := by
  refine Family.mem_trials.mpr ⟨(Family.mem_trials.mp ht).1, fun k => ?_⟩
  by_cases h : k = i
  · subst k
    simp [moved]
  · have eq : k.val < i.val+1 ↔ k.val < i.val := by omega
    simpa only [moved, Function.update_of_ne h, eq] using (Family.mem_trials.mp ht).2 k

lemma current {i : Fin b.g} {Q : Pt}
    (ht : t ∈ (moved r x (Function.update P i Q) (i.val+1)).trials r) :
    t.P i = Q := (early ht i i.val.lt_succ_self).trans (Function.update_self ..)

lemma final (ht : t ∈ (moved r x P b.g).trials r) :
    t.P = P := funext fun i => early ht i i.isLt

lemma sum_zero {f : Pt → ℝ} (grid : ∀ Q ∈ r.torList, f Q = 0)
    (ht : t ∈ (moved r x P 0).trials r) :
    ∑ i, f (t.P i) = 0 :=
  Finset.sum_eq_zero fun i _ => grid _ (late ht i (Nat.zero_le _))

lemma sum_next {i : Fin b.g} {Q : Pt} {f : Pt → ℝ}
    (grid : ∀ Q ∈ r.torList, f Q = 0)
    (ht : t ∈ (moved r x (Function.update P i Q) (i.val+1)).trials r) :
    ∑ k, f (t.P k) ≤ f Q + ∑ k, |f (P k)| := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), current ht]
  apply add_le_add le_rfl
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset i _) (fun _ _ _ => abs_nonneg _))
  apply Finset.sum_le_sum
  intro k hk
  rcases lt_or_ge k.val (i.val+1) with h|h
  · rw [early ht k h, Function.update_of_ne (Finset.mem_erase.mp hk).1]
    exact le_abs_self _
  · rw [grid _ (late ht k h)]
    exact abs_nonneg _

end moved

end OAI.NumberTheory.BSD.C04.G.Move

end

/-!
Boxes and rotation windows for step zero.

A rotation moves a box B to a band with left endpoint in x+(a,b].
Its available mass, as x→∞, is (exp b−exp a)*thickness/(W*d).
All requests stay strictly below this mass.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

open Real Set


open scoped Round
variable {b : GRW} (r : Round b) (j : r.J)

/-- The retained box. -/
def keep (x : ℝ) : Box where
  band := ⟨x - r.ell j, x + r.ell j, by money, by money⟩
  h := (r.N:ℝ)⁻¹
  pos := by money

lemma keep_mass (x : ℝ) : (keep r j x).m ≤ b.W := by
  simp only [keep, Box.m, Band.ell]
  ring_nf
  money

/-- The auxiliary ramp box, with mass W(1-1/N). -/
def ramp : Box where
  band := ⟨0, (r.N:ℝ)⁻¹, by money, by money⟩
  h := b.W * (r.N - 1:ℝ)
  pos := by money

lemma ramp_ell : (ramp r).band.ell = (r.N:ℝ)⁻¹ := by
  simp [ramp, Band.ell]

lemma ramp_room : (ramp r).m + (r.ell j)^2 ≤ b.W := by
  rw [Box.m, ramp_ell]
  change (b.W * (r.N-1:ℝ)) * _ + _ ≤ _
  rw [mul_sub, sub_mul]
  money

lemma ramp_mass : (ramp r).m ≤ b.W :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (ramp_room r (fun _ => 0))

/-- Strict affordability of a rotation window. -/
def Fee (b : GRW) (d h m l u : ℝ) : Prop :=
  m * (b.W*d) < (exp u - exp l) * h

lemma exp_gap (x y : ℝ) : (y-x) * exp x ≤ exp y - exp x := by
  rw [le_sub_iff_add_le, ← add_one_mul]
  apply (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos x).le).trans
  rw [← exp_add, sub_add_cancel]

/-! Covering the retained box. -/

lemma covers {B : Box} (hB : (r.N:ℝ)⁻¹ ≤ B.h)
    (x t : ℝ)
    (h : B.band.lo + t - x ∈ Ioc (r.ell j - B.band.ell) (-r.ell j)) :
    keep r j x ≤ B.shift t := by
  rw [mem_Ioc, Band.ell] at h
  refine ⟨⟨?_,?_⟩,hB⟩
  · change B.band.lo + t ≤ x - _
    linarith [h.2]
  · change x + r.ell j ≤ B.band.hi + t
    linarith [h.1]

lemma near3 {x y z e : ℝ} (he : 0 < e) (he' : e ≤ 1)
    (hx : 1-e/4 ≤ x) (hy : 1-e/4 ≤ y) (hz : 1-e/4 ≤ z) :
    1-e < x*y*z := by
  have p : 0 ≤ 1-e/4 := by linarith
  apply lt_of_lt_of_le _ (show (1-e/4) * (1-e/4) * (1-e/4) ≤ x*y*z by
    have := mul_nonneg (p.trans hx) (p.trans hy)
    gcongr
    linarith)
  nlinarith [mul_nonneg (sq_nonneg e) p]

lemma ramp_fee :
    Fee b 1 (ramp r).h (1 - auxErr r)
      (r.ell j - (ramp r).band.ell) (-r.ell j) := by
  rw [ramp_ell]
  let x := r.ell j - (r.N:ℝ)⁻¹
  let y := -r.ell j
  unfold Fee
  rw [mul_one]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (exp_gap x y) (ramp r).pos.le)
  have near : 1 - auxErr r < ((y-x) * r.N) * exp x * (1-(r.N:ℝ)⁻¹) := by
    apply near3 (by money) (by money) _ _ (by money)
    · dsimp [x,y]
      rw [sub_mul, sub_mul, inv_mul_cancel₀ (by money)]
      money only
    · exact le_trans (by money) (add_one_le_exp x)
  apply (mul_lt_mul_of_pos_right near (show (0:ℝ)<b.W by money)).trans_eq
  change _ = _ * (b.W * (r.N-1:ℝ))
  have hN : (r.N:ℝ) ≠ 0 := by money
  field_simp

lemma test_fee (B : Box)
    (large : (r.k:ℝ)⁻¹ ≤ 1-exp (-B.band.ell)) {d : ℝ} (hd : 0 < d) :
    Fee b d B.h
      (pay r / (((1-exp (-B.band.ell))*B.h/(b.W*d))⁻¹))
      (r.ell j - B.band.ell) (-r.ell j) := by
  unfold Fee
  rw [div_inv_eq_mul, ← mul_div_assoc, div_mul_cancel₀ _ (by money),
    ← mul_assoc]
  apply mul_lt_mul_of_pos_right _ B.pos
  have l := add_one_le_exp (-B.band.ell)
  have h := exp_gap (r.ell j - B.band.ell) (-B.band.ell)
  rw [show -B.band.ell - (r.ell j - B.band.ell) = -r.ell j by ring] at h
  have short : exp (r.ell j - B.band.ell) ≤ 1 := exp_le_one_iff.mpr (by money)
  rw [pay, sub_mul, one_mul]
  have slack : 2*r.ell j < (r.k:ℝ)^(-2:ℝ) * (1-exp (-B.band.ell)) := by
    money only [large]
  linarith only [h, add_one_le_exp (-r.ell j), slack,
    mul_le_mul_of_nonneg_left short (r.ell_pos j).le]

/-! The bin windows. -/

def binEdge (bin : Fin r.n) (t : ℝ) := r.ell j * r.start bin t

lemma bin_fee (bin : Fin r.n) :
    Fee b r.d (r.ell j) (pay r * r.v j 0 / r.n)
      (binEdge r j bin 0) (binEdge r j bin 1) := by
  let x := binEdge r j bin 0
  let y := binEdge r j bin 1
  have gap : y - x = r.ell j * (r.eps * (1-4*r.eps)) := by
    unfold y x binEdge
    rw [← mul_sub, r.start_length]
  have near : pay r < (1-4*r.eps) * exp x := by
    rw [pay, ← mul_one ((1-4*r.eps) * exp x)]
    apply near3 (by money) (by money) (by money) _ (by money)
    refine le_trans ?_ (add_one_le_exp x)
    unfold x binEdge
    money only [r.start_bounds bin le_rfl zero_le_one]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (exp_gap x y) (r.ell_pos j).le)
  rw [gap, r.v_zero]
  calc
    _ = pay r * (r.eps * r.ell j * r.ell j) := by
      have nz : (b.W * r.d : ℝ) ≠ 0 := by money
      unfold Round.eps
      rw [div_mul_eq_mul_div, mul_assoc, div_mul_cancel₀ _ nz]
      ring
    _ < _ := (mul_lt_mul_of_pos_right near (by money)).trans_eq (by ring)

lemma bin_unique {a b : Fin r.n} {x : ℝ}
    (ha : x ∈ Ioc (binEdge r j a 0) (binEdge r j a 1))
    (hb : x ∈ Ioc (binEdge r j b 0) (binEdge r j b 1)) :
    a = b := by
  have sep (c d : Fin r.n) (h : c < d) : binEdge r j c 1 ≤ binEdge r j d 0 :=
    mul_le_mul_of_nonneg_left
      (le_trans (le_add_of_nonneg_right (by positivity))
        (r.start_sep h le_rfl le_rfl)) (r.ell_pos j).le
  rcases lt_trichotomy a b with h|h|h
  · exact (hb.1.not_ge (ha.2.trans (sep _ _ h))).elim
  · exact h
  · exact (ha.1.not_ge (hb.2.trans (sep _ _ h))).elim

lemma bin_near (bin : Fin r.n) {x y : ℝ}
    (h : y-x ∈ Ioc (binEdge r j bin 0) (binEdge r j bin 1)) :
    ∃ i : r.Grid, |y - (x + r.ell j * r.offset bin i)| ≤
      r.ell j * (r.eps^6/(r.T:ℝ)^2) := by
  have cont : Continuous (binEdge r j bin) := by
    unfold binEdge Round.start
    fun_prop
  obtain ⟨u,hu,eq⟩ := intermediate_value_Icc zero_le_one cont.continuousOn (Ioc_subset_Icc_self h)
  obtain ⟨i,hi⟩ := r.exists_offset_near bin hu.1 hu.2
  refine ⟨i, ?_⟩
  rw [← sub_sub, ← eq, binEdge, ← mul_sub, abs_mul, abs_of_pos (r.ell_pos j)]
  exact mul_le_mul_of_nonneg_left hi (r.ell_pos j).le

end OAI.NumberTheory.BSD.C04.G.Move

end

/-!
The two step currencies pay the estimated small-simplex premium.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

open Real Filter


open scoped Round
variable {b : GRW} {r : Round b} (j : r.J)

private lemma exp_small :
    1 - (r.N:ℝ)^(-0.2:ℝ) ≤ exp (-(r.ell j)) :=
  le_trans (by money) (add_one_le_exp _)

lemma premium {S x lo H : ℝ} (lo_le : lo ≤ x)
    (hH : 0 < H)
    (h : b.W + b.R*S + (r.N:ℝ)^(-0.4:ℝ) ≤ H * (1 + (r.N:ℝ)^(-0.2:ℝ))) :
    r.m j * exp (lo + r.ell j) * (b.W + b.R*S + (r.N:ℝ)^(-0.4:ℝ)) ≤
      r.m j * (exp x * H) * (1 + (r.N:ℝ)^(-0.01:ℝ)) := by
  have slope : 1 + (r.N:ℝ)^(-0.2:ℝ) ≤
      (1 + (r.N:ℝ)^(-0.01:ℝ)) * exp (-(r.ell j)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (exp_small j) (by positivity))
    rw [mul_sub, mul_one]
    money only
  calc
    _ ≤ r.m j * exp (lo + r.ell j) *
        (H * ((1 + (r.N:ℝ)^(-0.01:ℝ)) * exp (-(r.ell j)))) :=
      mul_le_mul_of_nonneg_left
        (h.trans (mul_le_mul_of_nonneg_left slope hH.le)) (by money)
    _ = r.m j * (exp lo * H) * (1 + (r.N:ℝ)^(-0.01:ℝ)) := by
      rw [exp_add, exp_neg]
      field_simp
    _ ≤ _ := by
      have := r.m_pos j
      gcongr

lemma bandPremium {S x lo : ℝ} (lo_le : lo ≤ x) (hS : S = 0) :
    r.m j * exp (lo + r.ell j) * (b.W + b.R*S + (r.N:ℝ)^(-0.4:ℝ)) ≤
      r.m j * (b.W * exp x) * (1 + (r.N:ℝ)^(-0.01:ℝ)) := by
  rw [mul_comm (b.W:ℝ)]
  apply premium j lo_le (by money)
  rw [hS,mul_zero,add_zero,mul_add,mul_one]
  money

lemma pointPremium (x A : ℝ) :
    ∀ᶠ h in atTop, ∀ S ≤ h + A, ∀ lo ≤ x,
      r.m j * exp (lo + r.ell j) * (b.W + b.R*S + (r.N:ℝ)^(-0.4:ℝ)) ≤
        r.m j * (exp x * b.R * h) * (1 + (r.N:ℝ)^(-0.01:ℝ)) := by
  have tend : Tendsto (fun h => (b.R:ℝ)*h*(r.N:ℝ)^(-0.2:ℝ)) atTop atTop :=
    (tendsto_id.const_mul_atTop (by money)).atTop_mul_const (by money)
  filter_upwards [eventually_gt_atTop 0,
    tend.eventually (eventually_ge_atTop (b.W + b.R*A + (r.N:ℝ)^(-0.4:ℝ)))]
    with h hh large S hS lo lo_le
  rw [mul_assoc (exp x)]
  apply premium j lo_le (by money)
  linear_combination large + (b.R:ℝ)*hS

end OAI.NumberTheory.BSD.C04.G.Move

end

/-!
A probe's eventual finite readiness.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

open RankCircuits RankCircuits.EC Real C02 Filter


variable {E : Geo} {b : GRW}

def slopes : ProbeGen E b → Fin b.g → ℝ
  | .digit .. => 0
  | .shape _ _ _ s .. => s

lemma slopes_nonneg (p : ProbeGen E b) (i) : 0 ≤ slopes p i := by
  cases p with
  | digit => exact le_rfl
  | shape _ _ _ _ _ _ hs => exact hs i

lemma slopes_w (p : ProbeGen E b) (i : Fin b.g) :
    p.w i.succ = b.R * slopes p i := by
  cases p <;> simp [ProbeGen.w, slopes]

/-- Ready for the frequency motion. -/
def Fits (k : ℝ) (F : NF) : ProbeGen E b → Prop
  | .digit p _ => logp p ≤ k
  | .shape B c .. => c.F ≤ F ∧ B.h⁻¹ ≤ k ∧ (1-exp (-B.band.ell))⁻¹ ≤ k

structure Ready (k : ℝ) (F : NF) (p : ProbeGen E b) : Prop where
  fits : Fits k F p
  slopes_le (i) : slopes p i ≤ k
  width (i) : (p.w i)⁻¹ ≤ k

lemma ready_eventually {I : Type} {u : Ultrafilter I} {F : I → NF} {k : I → ℝ}
    (exh : Exhausts u F) (hk : Tendsto k u atTop) (p : ProbeGen E b) :
    ∀ᶠ i in u, Ready (k i) (F i) p := by
  have fits : ∀ᶠ i in u, Fits (k i) (F i) p := by
    cases p with
    | digit => exact tendsto_atTop.1 hk _
    | shape B c =>
      exact (exh c.F.field).and
        ((tendsto_atTop.1 hk _).and (tendsto_atTop.1 hk _))
  have bound {J : Type} [Finite J] (f : J → ℝ) : ∀ᶠ i in u, ∀ j, f j ≤ k i :=
    eventually_all.mpr (fun _ => tendsto_atTop.1 hk _)
  filter_upwards [fits, bound (slopes p), bound (fun j => (p.w j)⁻¹)]
    with i a b c using ⟨a,b,c⟩

end OAI.NumberTheory.BSD.C04.G.Move

end

/-!
Support estimates for simplex scores.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

open Real


variable {ι : Type} [Fintype ι] {s : ι → ℝ} {h : ℝ}

lemma shape_ignores {u : ℝ} {y y' : ι → ℝ}
    (agree : ∀ i, s i ≠ 0 → y i = y' i) :
    shapeScore h s (u,y) = shapeScore h s (u,y') := by
  have eq : ∑ i, s i * y i = ∑ i, s i * y' i := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : s i = 0
    · rw [hz, zero_mul, zero_mul]
    · rw [agree i hz]
  simp [shapeScore, eq]

lemma shape_y (hs : ∀ i, 0 ≤ s i) (hh : 0 ≤ h)
    {x : Age ι} (hu : 0 ≤ x.1) (hy : ∀ i, 0 ≤ x.2 i)
    (pos : 0 < shapeScore h s x)
    (i : ι) (hi : 0 < s i) :
    x.2 i < (s i)⁻¹ := by
  simp only [shapeScore, lt_sup_iff, lt_self_iff_false, or_false] at pos
  have term : s i * x.2 i ≤ ∑ k, s k * x.2 k :=
    Finset.single_le_sum (fun k _ => mul_nonneg (hs k) (hy k)) (Finset.mem_univ i)
  rw [← one_div, lt_div_iff₀' hi]
  linarith [div_nonneg hu hh]

lemma shape_thicker {h' : ℝ} (hh : 0 < h) (hle : h ≤ h')
    {x : Age ι} (hu : 0 ≤ x.1) :
    shapeScore h s x ≤ shapeScore h' s x := by
  unfold shapeScore
  gcongr

open scoped Round

lemma shape_high {b : GRW} (r : Round b) (j : r.J)
    {s : Fin b.g → ℝ}
    (hs : ∀ i, s i ≤ r.k) (hh : (r.N:ℝ)⁻¹ ≤ h)
    {x : Age (Fin b.g)} (hu : 0 ≤ x.1) (hy : ∀ i, 0 ≤ x.2 i)
    (pos : 0 < shapeScore (r.ell j) (fun i => (r.ap j i)⁻¹) x) :
    1 - auxErr r ≤ shapeScore h s x := by
  simp only [shapeScore, lt_sup_iff, lt_self_iff_false, or_false] at pos
  have u : x.1 / h ≤ auxErr r * (x.1 / r.ell j) := by money only [hh,hu]
  have v : ∑ i, s i * x.2 i ≤ auxErr r * ∑ i, (r.ap j i)⁻¹ * x.2 i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by money only [hs i]) (hy i)
  unfold shapeScore
  apply le_max_of_le_left
  linarith only [u,v,mul_nonneg (show 0 ≤ auxErr r by money only) pos.le]

end OAI.NumberTheory.BSD.C04.G.Move

end

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Rest.Constant


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape

open H SharedCat Film

namespace Rest
open _root_.CategoryTheory CategoryTheory Real Set OrderDual

variable {A : Arith} {T : Tape A}
variable {σ : Shift A} {D w : ℝ} {p : Nat.Primes} {F : Level}
variable {I J : Stripe F} {H a b η l t : ℝ}

private lemma halves_mass (I : Stripe F) :
    I.halfL.ικ + I.halfR.ικ = I.ικ := by
  unfold Stripe.ικ
  rw [← add_div,show I.halfL.y = I.halfR.x from rfl]
  congr 1
  rw [show I.halfL.x = I.x from rfl, show I.halfR.y = I.y from rfl]
  ring

private lemma integrate {c : ℝ} (hc : 0 ≤ c) (f : Stripe F → ℝ)
    (bounds : ∀ J ≤ I, f J ∈ Icc (exp J.x * J.κ * c) (exp J.y * J.κ * c))
    (add : ∀ J, f J = f J.halfL + f J.halfR) :
    f I = I.ικ * c := by
  have err (n : ℕ) (J) (hJ : J ≤ I) : |f J - J.ικ * c| ≤ J.len * J.ικ * c / 2^n := by
    induction n generalizing J with
    | zero =>
      obtain ⟨hl,hr⟩ := bounds J hJ
      rw [pow_zero,div_one,show J.len * J.ικ = exp J.y * J.κ - exp J.x * J.κ by
        unfold Stripe.κ Stripe.ικ; ring,mul_comm (_ - _),mul_sub]
      apply abs_le.mpr
      constructor
      · linarith only [hl,mul_le_mul_of_nonneg_right J.le_upper hc]
      · linarith only [hr,mul_le_mul_of_nonneg_right J.lower_le hc]
    | succ n ih =>
      rw [add J,← halves_mass J, add_mul,add_sub_add_comm]
      refine (abs_add_le ..).trans ((add_le_add
        (ih _ (J.halfL_le.trans hJ)) (ih _ (J.halfR_le.trans hJ))).trans_eq ?_)
      rw [pow_succ,Stripe.halfL_len,Stripe.halfR_len]
      ring
  have := ge_of_tendsto' (tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)))
    (fun n => err n I le_rfl)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

namespace Active
variable [Shifts A] [ChainComplete A] [T.Good]

omit [Shifts A] [T.Good] in
private lemma W_le_of_all {Z : Box T σ D w}
    (k : ∀ J ≤ I, C T σ D w J (exp J.x * l) t a ≤ Z) :
    W T σ D w I l t a ≤ Z := by
  apply iSup_le
  intro n
  induction n generalizing I with
  | zero =>
    rw [dy]
    exact k I le_rfl
  | succ n ih =>
    rw [dy]
    exact sup_le (ih fun J hj => k J (hj.trans I.halfL_le))
      (ih fun J hj => k J (hj.trans I.halfR_le))

variable (h : Active T σ D w p F H)
include h

private lemma above (hl : 0 < l) (ha : a ∈ Icc 0 H) :
    W T σ D w I l t a ≤ C T σ D w I (exp I.y * l) t a :=
  W_le_of_all (fun J hj => h.C_mono ha (mul_pos (exp_pos _) hl)
    (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (J.xy.le.trans (Stripe.le_iff.mp hj).2.1)) hl.le) hj)

lemma area (hl : 0 < l) (ha : a ∈ Icc 0 H) (ht : a ≤ t)
    (hD : exp I.y * l * t ≤ D) :
    size (W T σ D w I l t a) =
      σ.weight * I.ικ * l * a * (t - a/2) := by
  have hc : 0 ≤ σ.weight * l * a * (t - a/2) :=
    mul_nonneg (mul_nonneg (mul_nonneg σ.weight_pos.le hl.le) ha.1)
      (sub_nonneg.mpr ((half_le_self ha.1).trans ht))
  refine (integrate hc (fun J => size (W T σ D w J l t a)) ?_ ?_).trans (by ring)
  · intro J hj
    have calc' (x) (hx : x ≤ I.y) :
        size (C T σ D w J (exp x * l) t a) =
          exp x * J.κ * (σ.weight * l * a * (t - a/2)) :=
      ((h.grid J).size_cap (mul_pos (exp_pos x) hl) ha ht
        ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) hl.le)
          (ha.1.trans ht)).trans hD)).trans (by ring)
    have hy := (Stripe.le_iff.mp hj).2.1
    rw [← calc' J.x (J.xy.le.trans hy), ← calc' J.y hy]
    exact ⟨size_mono C_le_W,size_mono (h.above hl ha)⟩
  · intro J
    rw [h.W_halves J ha hl]
    exact plus ((h.separate J ha).mono (h.W_le ha) (h.W_le ha))

lemma rect_le_W (ha : a ∈ Icc 0 H)
    {x d : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) (hd : d ∈ Icc 0 D)
    (het : x ≤ t - d / (exp I.x * l)) :
    X T σ D w I x ⊓ P T σ D w d ≤ W T σ D w I l t a :=
  ((h.grid I).rect_le_cap ha hx hxa hd het).trans C_le_W

private lemma compare (hl : 0 < l) {l' t' : ℝ} (hl' : 0 < l')
    (ha : a ∈ Icc 0 H) (hb : b ∈ Icc 0 H)
    (k : ∀ x, 0 ≤ x → x ≤ a → x ≤ t → x ≤ b ∧ l*(t-x) ≤ l'*(t'-x)) :
    W T σ D w I l t a ≤ W T σ D w I l' t' b := by
  apply iSup_mono
  intro n
  induction n generalizing I with
  | zero =>
    rw [dy,dy]
    apply (h.grid I).cap_le ha
    intro x hx hxa d hd ht
    obtain ⟨hxb,hle⟩ := k x hx.le hxa (ht.trans
      (sub_le_self _ (div_nonneg hd.1 (mul_pos (exp_pos _) hl).le)))
    apply (h.grid I).rect_le_cap hb hx.le hxb hd
    rw [le_sub_comm, div_le_iff₀' (mul_pos (exp_pos _) hl), mul_assoc] at ht
    rw [le_sub_comm, div_le_iff₀' (mul_pos (exp_pos _) hl'), mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left hle (exp_pos _).le)
  | succ n ih =>
    simp only [dy]
    exact sup_le_sup ih ih

lemma shrink (hl : 0 < l) (ha : a ∈ Icc 0 H) (hb : b ∈ Icc 0 H) (ht : t ≤ b) :
    W T σ D w I l t a ≤ W T σ D w I l t b :=
  h.compare hl hl ha hb fun _ _ _ hxt => ⟨hxt.trans ht,le_rfl⟩

lemma vanish (hl : 0 < l) (ha : a ∈ Icc 0 H) (ht : t ≤ 0) :
    W T σ D w I l t a = ⊥ := by
  have hz : (0:ℝ) ∈ Icc 0 H := ⟨le_rfl,h.height⟩
  exact bot_unique (((h.shrink hl ha hz ht).trans (h.W_le hz)).trans_eq
    ((h.grid I).start_age h.height))

lemma time_mono (hl : 0 < l) (ha : a ∈ Icc 0 H) :
    Monotone (fun t => W T σ D w I l t a) :=
  fun _ _ ht => h.compare hl hl ha ha
    (fun _ _ hxa _ => ⟨hxa,mul_le_mul_of_nonneg_left (sub_le_sub_right ht _) hl.le⟩)

lemma age_mono (hl : 0 < l) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) :
    W T σ D w I l t a ≤ W T σ D w I l t b :=
  (h.W_clip hl ha hab hb).symm.trans_le inf_le_left

variable {u s : ℝ}

/-- Dual radix into the lower triangle. -/
lemma attenuate (e : Att p w u s) (ht : t ≤ H) (ha : a ∈ Icc 0 H) :
    φ p w (W T σ D u I (logPeriod p) t a) ≤
      W T σ D w I (logPeriod p) (t-s) a := by
  unfold W
  have g := φ_gc (T := T) (σ := σ) (D := D) (p := p) (w := w) (u := u)
  rw [g.l_iSup]
  apply iSup_mono
  intro n
  induction n generalizing I with
  | zero =>
    rw [dy,dy]
    exact h.φ_C e (mul_pos (exp_pos _) (logPeriod_pos _)) le_rfl ht ha
  | succ n ih =>
    simp only [dy,φ_gc.l_sup]
    exact sup_le_sup ih ih

lemma extra (e : Att p w u s) {q : ℝ} (hq : 1 < q) (ht : t ≤ H) (hb : b ∈ Icc 0 H) :
    φ p w (W T σ D u J (logPeriod p / q) t b) ≤
      W T σ D w J (logPeriod p / q) (t-s-(q-1)*(s-b)) b := by
  have hp := logPeriod_pos p
  have hq' : 0 < q := by positivity
  have hq1 := sub_nonneg.mpr hq.le
  have hr := div_pos hp hq'
  have ht' : (t+(q-1)*b)/q ≤ H := by
    rw [div_le_iff₀ hq']
    linarith only [mul_le_mul_of_nonneg_left hb.2 hq1,ht]
  refine le_trans (φ_mono ?before)
    ((h.attenuate (I := J) e ht' hb).trans ?after)
  case before =>
    apply (h.larger e.le).compare hr hp hb hb
    intro x _ hx _
    refine ⟨hx,?_⟩
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hx hq1]
  case after =>
    apply h.compare hp hr hb hb
    intro x hx hxb _
    refine ⟨hxb,?_⟩
    field_simp
    linarith only [mul_nonneg hq1 hx]

end Active

/-- Two stripes paired for the overlap computation. q is the ratio
of frequencies, from the lower to the higher stripe. -/
structure Paired [Shifts A] (σ : Shift A) (p : Nat.Primes) (I J : Stripe F) (q : ℝ) :
    Prop where
  gap : 1 < q
  jump : ∃ (v : FPlace F) (i : ℤ), v.p = p ∧
    (∀ d, σ d ≤ A.shiftAt F (.finite v) d) ∧
    I.shift (F.jump v i) = J ∧ (F.jump v i).R = q

namespace Paired
variable [Shifts A] {q : ℝ} (k : Paired σ p I J q)
include k

lemma pos : 0 < q := zero_lt_one.trans k.gap

lemma scale : 0 < logPeriod p / q := div_pos (logPeriod_pos p) k.pos

lemma lo : exp J.x * (logPeriod p / q) = exp I.x * logPeriod p := by
  obtain ⟨v,i,_,_,rfl,r⟩ := k.jump
  rw [Stripe.shift_x,exp_add, mul_assoc,
    show exp (F.jump v i).t = q from r, mul_div_cancel₀ _ k.pos.ne']

lemma hi : exp J.y * (logPeriod p / q) = exp I.y * logPeriod p := by
  obtain ⟨v,i,_,_,rfl,r⟩ := k.jump
  rw [Stripe.shift_y,exp_add, mul_assoc,
    show exp (F.jump v i).t = q from r, mul_div_cancel₀ _ k.pos.ne']

lemma area_coeff :
    σ.weight * J.ικ * (logPeriod p / q) = σ.weight * I.ικ * logPeriod p := by
  obtain ⟨v,i,_,_,rfl,r⟩ := k.jump
  rw [Stripe.shift_ικ,r,mul_comm q I.ικ, ← mul_assoc,mul_assoc _ q,mul_div_cancel₀ _ k.pos.ne']

lemma halves :
    Paired σ p I.halfL J.halfL q ∧ Paired σ p I.halfR J.halfR q := by
  obtain ⟨v,i,hp,hv,rfl,r⟩ := k.jump
  rw [Stripe.shift_halfL,Stripe.shift_halfR]
  exact ⟨⟨k.gap,v,i,hp,hv,rfl,r⟩,⟨k.gap,v,i,hp,hv,rfl,r⟩⟩

end Paired
namespace Active
variable [Shifts A] [ChainComplete A] [T.Good]
variable (h : Active T σ D w p F H)
include h

/-- The two descriptions of the same triangle. -/
lemma match_W {q} (k : Paired σ p I J q) (ht : t ≤ H) :
    W T σ D w I (logPeriod p) t H = W T σ D w J (logPeriod p / q) t H := by
  apply iSup_congr
  intro n
  induction n generalizing I J with
  | zero =>
    rw [dy,dy,k.lo]
    have he := mul_pos (exp_pos I.x) (logPeriod_pos p)
    have hlo : exp I.x ≤ exp J.x := by
      apply le_of_mul_le_mul_right _ (logPeriod_pos p)
      rw [← k.lo]
      exact mul_le_mul_of_nonneg_left (div_le_self (logPeriod_pos p).le k.gap.le)
        (exp_pos _).le
    obtain ⟨v,i,hp,hv,hJ,_⟩ := k.jump
    apply eq_of_le_of_size_eq
    · exact (h.grid I).cap_cross (h.grid J) he ht h.bound
        (h.cross_jump hp hv hJ (by rw [min_eq_left hlo]))
    · unfold C cap
      rw [(h.grid I).size_shade (run_anti he) (run_mem h.bound),
        (h.grid J).size_shade (run_anti he) (run_mem h.bound),
        ← hJ,Stripe.shift_κ]
  | succ n ih =>
    rw [dy,dy,ih k.halves.1,ih k.halves.2]

end Active
end Rest
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Ledger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Dyadic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierBox

/-!
# Elementary estimates for Rf

* Costs of working on an annulus, including the Bernstein factor.
* Tiny arrays (`Fuzz`) on frequency balls of polynomial size.
* Closure of `Peak` and Cheap bounds under hyperfinite dyadic sums.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

noncomputable section

open scoped FilterAll

open Micro Ultra Stat Stat.Rf

variable {b : Budget} {I : Type} {A : Hy ℝ}

namespace Stat.Peak

variable {n : ℕ} {J : Hy (Type*)} [Testable J]
  {s : Family (Finset J)} {w : Family (J → ℝ)} {f : Family (J → FSeq n I)}

private theorem finSum {J : Type*} (s : Finset J) (f : J → FSeq n I)
    (h : ∀ j ∈ s, FinSupp (f j)) : FinSupp (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))

theorem hsum (h : ∀ j : Family J, Ev (j ∈ s) → Peak b (f j) (w j)) :
    Peak b (∑ j ∈ s, f j) (∑ j ∈ s, |w j|) := by
  constructor
  · have hh : Ev (∀ j ∈ s, FinSupp (f j)) :=
      Testable.ev_all fun j => ev_imp.mpr fun g => (h j g).fin
    exact hh.mono (finSum s f)
  · intro x i
    simp only [map_sum, Finset.sum_apply]
    exact GRel.norm_hsum fun j g => (h j g).at_x x i

theorem hsum_const (h : ∀ j : Family J, Ev (j ∈ s) → Peak b (f j) A) :
    Peak b (∑ j ∈ s, f j) (s.card * A) := by
  refine (hsum (w := fun _ => A) h).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact .mul .rfl (.abs .rfl)

end Stat.Peak

variable {p : Hy ℝ} {u : Hy (FSeq 3 I)}

namespace Stat.Rf

/-! ## Bernstein -/

theorem vsynth_fball {r p : ℝ} {x : FSeq 3 I} (h : Ball 1 x r) (hp : 1 ≤ p)
    (hs : Supported (fball p) x) (z : V 3) (i : I) :
    ‖vsynth x z i‖ ≤ bern (2 * p) * r := by
  have hs' (k) (hk : x (k, i) ≠ 0) : ‖freq k‖ ≤ p :=
    (norm_le_brk _).trans (show (k, i) ∈ fball p from not_not.mp fun he => hk (hs _ he))
  rw [vsynth_apply, bern, show (1.5 : ℝ) = (↑(3 : ℕ) / 2) by norm_num]
  exact (Ball.pr (w := 1) h i).synth_band hp hs' z

theorem bern_same {q : Hy ℝ} (hp : Ev (0 < p)) (hq : Ev (0 < q)) (e : p ≐[b] q) :
    bern p ≐[b] bern q := rpow_same e hp hq _

theorem bern_scale (hp : Ev (0 < p)) {M : ℝ} (hM : 0 < M) :
    bern (M * p) ≐[b] bern p :=
  bern_same (hp.mono (mul_pos hM)) hp (by fgrow [hM])

end Stat.Rf

namespace Micro.RBall

variable [Finite I]

/-- Bernstein inequality on a frequency ball. -/
theorem peak_fball (h : OBall b 1 u A) (hp : Ev (1 ≤ p)) (hs : Ev (Supported (fball p) u)) :
    Peak b u (bern p * A) := by
  let := Fintype.ofFinite I
  obtain ⟨r, hx, hr⟩ := h
  have hp' : Ev (0 < p) := hp.mono (zero_lt_one.trans_le ·)
  have hh : Peak b u (bern (2 * p) * r) := .of_exact
    (hs.mono fun g => g.finSupp (finite_fball _))
    (filter_all _i => vsynth_fball ¡hx ¡hp ¡hs)
  exact hh.trans (.mul (bern_scale hp' zero_lt_two).1 hr)

theorem peak_ann (h : OBall b 1 u A) (hp : Ev (1 ≤ p)) {M : ℝ} (hM : 1 ≤ M)
    (hs : Ev (Supported (ann M p) u)) : Peak b u (bern p * A) :=
  (h.peak_fball (hp.mono (one_le_mul_of_one_le_of_one_le hM))
    (hs.mono fun g => g.mono (ann_subset_fball ..))).trans
    (.mul (bern_scale (hp.mono (zero_lt_one.trans_le ·)) (zero_lt_one.trans_le hM)).1 .rfl)

end Micro.RBall

/-! ## Changing the exponent of a Sobolev estimate -/

namespace Stat.Rf

/-- Bracket on an annulus. -/
theorem brk_same_of_ann (b : Budget) {M : ℝ} (hM : 0 < M)
    {i : Hy (Port I)} (h : Ev (i ∈ ann M p)) :
    brk (freq i.1) ≐[b] p := by
  have h₁ : Ev (p / M ≤ brk (freq i.1)) := h.mono fun g => g.1
  have h₂ : Ev (brk (freq i.1) ≤ M * p) := h.mono fun g => g.2
  fgrow [hM, h₁, h₂, show Ev (0 < brk (freq i.1)) from .of_forall (brk_pos _)]

theorem brk_pow_same_of_ann (b : Budget) {M : ℝ} (hM : 0 < M)
    {i : Hy (Port I)} (h : Ev (i ∈ ann M p)) (a : ℝ) :
    brk (freq i.1) ^ a ≐[b] p ^ a :=
  rpow_same (brk_same_of_ann b hM h) (.of_forall (brk_pos _))
    (h.mono fun g => pos_of_mul_pos_right ((brk_pos _).trans_le g.2) hM.le) a

end Stat.Rf

namespace Micro.RBall

variable {R : Hy ℝ → Hy ℝ → Prop} [rel : GRel R b]
include rel

theorem shift_vsob {a a' : ℝ} {c : Hy ℝ} {S : Hy (Set (Port I))}
    (h : RBall R (vsob a) u A) (hs : Ev (Supported S u))
    (hv : ∀ i : Hy (Port I), Ev (i ∈ S) → brk (freq i.1) ^ (a' - a) ≲[b] c) :
    RBall R (vsob a') u (c * A) := by
  apply h.dom_mul
  intro i
  by_cases hi : Ev (i ∈ S)
  · have e (j : Port I) : vsob a' j = brk (freq j.1) ^ (a' - a) * vsob a j := by
      rw [vsob_apply, vsob_apply, sob_apply, sob_apply, ← Real.rpow_add (brk_pos _), sub_add_cancel]
    simpa only [e, mul_assoc] using (hv i hi).mul (.refl (vsob a i * ‖u i‖))
  · have e : Ev (u i = 0) := (hs.and (ev_not.mpr hi)).mono fun g => g.1 _ g.2
    exact .of_ev_eq (e.mono fun g => by rw [g, norm_zero, mul_zero, mul_zero, mul_zero])

variable {a a' M : ℝ}

/-- Change Sobolev exponent on an annulus. -/
theorem ann_shift (h : RBall R (vsob a) u A) (hM : 0 < M)
    (hs : Ev (Supported (ann M p) u)) (a' : ℝ) :
    RBall R (vsob a') u (p ^ (a' - a) * A) :=
  h.shift_vsob hs fun _ i => (brk_pow_same_of_ann b hM i _).1

theorem ann_up (h : RBall R 1 u A) (hM : 0 < M) (hs : Ev (Supported (ann M p) u)) (a : ℝ) :
    RBall R (vsob a) u (p ^ a * A) := by
  have g : RBall R (vsob 0) u A := by simpa only [vsob_zero]
  simpa only [sub_zero] using g.ann_shift hM hs a

theorem ann_down (h : RBall R (vsob a) u A) (hM : 0 < M) (hs : Ev (Supported (ann M p) u)) :
    RBall R 1 u (p ^ (-a) * A) := by
  simpa only [zero_sub, vsob_zero] using h.ann_shift hM hs 0

theorem fball_shift (h : RBall R (vsob a) u A)
    (hs : Ev (Supported (fball p) u)) (ha : a ≤ a') :
    RBall R (vsob a') u (p ^ (a' - a) * A) :=
  h.shift_vsob hs fun _ i => .of_le (.of_forall (Real.rpow_nonneg (brk_nonneg _) _))
    (i.mono fun g => Real.rpow_le_rpow (brk_nonneg _) g (sub_nonneg.mpr ha))

theorem high_shift (h : RBall R (vsob a) u A) (hp : Ev (0 < p))
    (hs : Ev (Supported (fball p)ᶜ u)) (ha : a' ≤ a) :
    RBall R (vsob a') u (p ^ (a' - a) * A) :=
  h.shift_vsob hs fun _ i => .of_le (.of_forall (Real.rpow_nonneg (brk_nonneg _) _))
    ((hp.and i).mono fun g => Real.rpow_le_rpow_of_nonpos g.1 (le_of_not_ge g.2) (sub_nonpos.mpr ha))

theorem vsob_weak (h : RBall R (vsob a) u A) (ha : a' ≤ a) :
    RBall R (vsob a') u A :=
  h.wmono fun _ => .of_le (.of_forall ((vsob a').nonneg _)) (.of_forall (vsob_mono ha _))

/-- Change Sobolev exponent on a ball, paying only for a positive increase. -/
theorem fball_shift_max (h : RBall R (vsob a) u A)
    (hs : Ev (Supported (fball p) u)) (a' : ℝ) :
    RBall R (vsob a') u (p ^ max (a' - a) 0 * A) := by
  rcases le_total a a' with ha | ha
  · simp only [max_eq_left (sub_nonneg.mpr ha)]
    exact h.fball_shift hs ha
  · simp only [max_eq_right (sub_nonpos.mpr ha), Real.rpow_zero, one_mul]
    exact h.vsob_weak ha

end Micro.RBall

namespace Stat.Rf

theorem buf_bd_one (M p : ℝ) (w : Wt (Port I)) :
    Bd w w (buf M p) 1 := by
  apply bd_diagOp zero_le_one
  intro i
  rw [one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (w.nonneg i) (abs_bufSym_le_one ..)

end Stat.Rf

namespace Micro.RBall

variable {R : Hy ℝ → Hy ℝ → Prop} [rel : GRel R b]
  {w : Hy (Wt (Port I))} {a : ℝ}

include rel

theorem via_lpBand (h : RBall R w u A) (p : Hy ℝ) :
    RBall R w (lpBand p u) A := by
  simpa only [one_mul] using (RBd.of_ball (.of_forall (lpBand_bd p w))).ap_right h

theorem via_lpLow (h : RBall R w u A) (p : Hy ℝ) :
    RBall R w (lpLow p u) A := by
  simpa only [one_mul] using (RBd.of_ball (.of_forall (lpLow_bd p w))).ap_right h

theorem via_buf (h : RBall R w u A) (M p : Hy ℝ) :
    RBall R w (buf M p u) A := by
  simpa only [one_mul] using (RBd.of_ball (.of_forall (buf_bd_one M p w))).ap_right h

theorem lpBand_down (h : RBall R (vsob a) u A) (hp : Ev (1 ≤ p)) :
    RBall R 1 (lpBand p u) (p ^ (-a) * A) :=
  (h.via_lpBand p).ann_down (M := 3) (by norm_num) (hp.mono fun g => supported_lpBand g _)

theorem buf_down (h : RBall R (vsob a) u A) (hp : Ev (1 ≤ p)) {M : ℝ} (hM : 1 ≤ M) :
    RBall R 1 (buf M p u) (p ^ (-a) * A) :=
  (h.via_buf M p).ann_down (mul_pos (by norm_num : (0 : ℝ) < 4) (zero_lt_one.trans_le hM))
    (hp.mono fun g => supported_buf hM g _)

theorem lpBand_up (h : RBall R 1 (lpBand p u) A) (hp : Ev (1 ≤ p)) (a : ℝ) :
    RBall R (vsob a) (lpBand p u) (p ^ a * A) :=
  h.ann_up (M := 3) (by norm_num) (hp.mono fun g => supported_lpBand g _) _

end Micro.RBall

/-! ## Elementwise control -/

namespace Micro.RBall

/-- Use coefficient bounds on a set of bounded size (in the budget). -/
theorem coord_fin {X : Hy Type} [Testable X] {x : Family (Arr X)} {w : Family (Wt X)}
    {s : Family (Finset X)} {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]
    (hx : Ev (Supported ↑s x)) (hc : s.card ≲[b] 1)
    (h : ∀ i : Family X, Ev (i ∈ s) → R (w i * ‖x i‖) A) :
    RBall R w x A := by
  have step (i : Family X) (hi : Ev (i ∈ s)) : RBall R w (x i • unit i) A :=
    ⟨_, .of_forall ((ball_unit w i).smul (x i)),
      GRel.pre (.of_ev_eq (.of_forall (mul_comm ..))) (h i hi)⟩
  have eq : Ev (∑ i ∈ s, x i • unit i = x) :=
    hx.mono fun g => (sum_unit _ _).trans g.proj
  exact ((hsum_const step).congr eq).trans (hc.mul_left .rfl)

end Micro.RBall

variable [Freq]
local notation "N" => Freq.N

namespace Stat.Rf

/-- Array supported in a frequency ball of polynomial radius. -/
@[expose] def Shelled (x : Hy (FSeq 3 I)) : Prop :=
  ∃ p : Hy ℝ, Ev (1 ≤ p) ∧ p ≲[poly] 1 ∧ Ev (Supported (fball p) x)

namespace Shelled

theorem of_cap (h : Ev (Capped N u)) : Shelled u :=
  ⟨_, Freq.huge.one_lt.mono (fun g =>
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ g.le)),
    by fgrow [Freq.tame.1], h⟩

theorem ann {M : ℝ} (hp : Ev (1 ≤ p)) (hp' : p ≲[poly] 1) (hM : 1 ≤ M)
    (h : Ev (Supported (ann M p) u)) : Shelled u :=
  ⟨_, hp.mono (one_le_mul_of_one_le_of_one_le hM), by fgrow [hp'],
    h.mono fun g => g.mono (ann_subset_fball ..)⟩

theorem band (hp : Dyad p) (u : Hy (FSeq 3 I)) :
    Shelled (lpBand p u) :=
  .ann hp.one_le hp.tame.1 (by norm_num : (1 : ℝ) ≤ 3)
    (hp.one_le.mono fun g => supported_lpBand g _)

theorem shift {R : Hy ℝ → Hy ℝ → Prop} [GRel R poly] {a : ℝ}
    (hx : Shelled u) (h : RBall R (vsob a) u A) (a' : ℝ) :
    RBall R (vsob a') u A := by
  obtain ⟨p, h₁, h₂, h₃⟩ := hx
  have g : p ^ max (a' - a) 0 ≲[poly] 1 := by
    simpa only [Real.one_rpow] using h₂.rpow (powers_zero _) (.const _)
      (.of_forall (le_max_right (a' - a) 0)) (.of_forall zero_le_one)
  exact (h.fball_shift_max h₃ a').trans (g.mul_left .rfl)

end Shelled

theorem card_fball_poly [Fintype I] (hp : Ev (1 ≤ p)) (hq : p ≲[poly] 1) :
    ↑(finite_fball (I := I) p).toFinset.card ≲[poly] 1 := by
  have e : Ev (((finite_fball (I := I) p).toFinset.card : ℝ) ≤ Fintype.card I * (2 * p)^3) := by
    filter_upwards [hp] with _ h
    rw [← Set.ncard_eq_toFinset_card _ (finite_fball _)]
    exact card_fball_le h
  exact (Budget.Bound.of_le (.of_forall (Nat.cast_nonneg _)) e).trans (by fgrow [hq])

namespace Shelled

theorem from_l2 {R : Hy ℝ → Hy ℝ → Prop} [GRel R poly]
    (hx : Shelled u) (h : RBall R 1 u A) (a : ℝ) : RBall R (vsob a) u A :=
  hx.shift (a := 0) (by simpa only [vsob_zero]) _

theorem to_l2 {R : Hy ℝ → Hy ℝ → Prop} [GRel R poly] {a : ℝ}
    (hx : Shelled u) (h : RBall R (vsob a) u A) : RBall R 1 u A := by
  simpa only [vsob_zero] using hx.shift h 0

variable [Finite I]

theorem from_entries {R : Hy ℝ → Hy ℝ → Prop} [GRel R poly]
    (hx : Shelled u) (h : ∀ i : Hy (Port I), R ‖u i‖ A) :
    RBall R 1 u A := by
  let := Fintype.ofFinite I
  obtain ⟨p, h₁, h₂, h₃⟩ := hx
  refine RBall.coord_fin ?_ (card_fball_poly h₁ h₂) ?_
  · simpa only [Set.Finite.coe_toFinset]
  · intro i _
    simpa only [Wt.one_apply, one_mul] using h i

theorem peak (hx : Shelled u) (h : OBall poly 1 u A) : Peak poly u A := by
  obtain ⟨p, h₁, h₂, h₃⟩ := hx
  have hp : Tame p := ⟨h₂, .of_le (.of_forall zero_le_one) h₁⟩
  have hb : Tame (bern p) := hp.rpow_posBase (h₁.mono (zero_lt_one.trans_le ·)) _
  exact (h.peak_fball h₁ h₃).trans (hb.1.mul_left .rfl)

end Shelled

end Stat.Rf

/-! ## Tiny arrays -/

namespace Micro.RBall

theorem to_fuzz {x : Hy (Arr I)} (h : RBall poly.Little 1 x 1) : x ≋ 0 := by
  refine Fuzz.zero_iff.mpr fun i => ?_
  have hi : ‖x i‖ ≺₀[poly] 1 := by simpa only [Wt.one_apply, one_mul] using h.coord i
  exact hi.elim Tiny.of_zero id

section

variable {X : Hy Type} {w : Family (Wt X)} {x : Family (Arr X)}

/-- Tiny remainder at any budget up to polynomial. -/
theorem tiny_little (h : RBall poly.Little w x 1) (hb : b ≤ poly) (ha : Tame A) :
    RBall b.Little w x A := by
  obtain ⟨_, hx, hz | hz⟩ := h
  · exact ⟨_, hx, .inl hz⟩
  · exact ⟨_, hx, .inr (fun g => hz (ha.2.trans (g.mono hb)))⟩

theorem tiny_big (h : RBall poly.Little w x 1) (ha : Tame A) :
    OBall b w x A := by
  obtain ⟨_, hx, hz | hz⟩ := h
  · exact ⟨_, hx, (.trans (.of_ev_eq hz) .zero)⟩
  · exact ⟨_, hx, b.of_bound (Tiny.rel hz ha).strict.bound⟩

end

end Micro.RBall

namespace Stat.Fuzz

variable [Finite I]

theorem dust_l2 (h : u ≋ 0) (hs : Shelled u) : RBall poly.Little 1 u 1 :=
  hs.from_entries fun i => (h.norm i).little

theorem dust_vsob (h : u ≋ 0) (hs : Shelled u) (a : ℝ) :
    RBall poly.Little (vsob a) u 1 :=
  hs.from_l2 (h.dust_l2 hs) _

theorem shelled_peak (h : u ≋ 0) (hs : Shelled u) (ha : Tame A) :
    Peak b u A := by
  have dust := h.dust_l2 hs
  obtain ⟨p, h₁, h₂, h₃⟩ := hs
  have hp : Tame p := ⟨h₂, .of_le (.of_forall zero_le_one) h₁⟩
  have hb : Tame (bern p) := hp.rpow_posBase (h₁.mono (zero_lt_one.trans_le ·)) _
  exact ((dust.tiny_big (ha.div hb)).peak_fball h₁ h₃).trans
    (.of_ev_eq (hb.nz.mono (fun g => mul_div_cancel₀ A g)))

theorem shelled_map {X : Type} {T : Hy (Op (Port I) X)}
    (h : u ≋ 0) (hs : Shelled u) (ht : OBd poly 1 1 T 1) : T u ≋ 0 := by
  apply RBall.to_fuzz
  simpa only [one_mul] using ht.ap_right (h.dust_l2 hs)

end Stat.Fuzz

/-! ## Summing dyadic estimates -/

section
variable {M : Hy ℝ} {a : ℝ}

namespace Stat.Rf

/-- Price summation for weights centered at M. -/
theorem wt_sum_abs (b : Budget) (A : Hy ℝ) (hM : Ev (0 < M)) (ha : a < 0) :
    (∑ p ∈ dyads N, |wt M p ^ a * A|) ≲[b] A := by
  have e : Ev (∑ p ∈ dyads N, |wt M p ^ a * A| =
      (∑ p ∈ dyads N, wt M p ^ a) * |A|) := by
    filter_upwards [hM] with _ h
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (wt_pos h
      (zero_lt_one.trans_le (one_le_of_mem_powers hp))).le a)]
  exact (Budget.Bound.of_ev_eq e).trans ((wt_sum _ _ hM ha).mul_left (.abs .rfl))

theorem cap_sum_eq (hu : Ev (Capped N u)) :
    Ev (∑ p ∈ dyads N, lpBand p u = u) :=
  (Freq.huge.one_lt.and hu).mono fun g => sum_dyads_lpBand g.1.le g.2

end Stat.Rf

namespace Micro.RBall

variable {X : Hy Type} {R : Hy ℝ → Hy ℝ → Prop}
  {f : Family (ℝ → Arr X)} {w : Family (Wt X)}

theorem sum_dyads_wt [GRel R b] (hM : Ev (0 < M)) (ha : a < 0)
    (h : ∀ p : Hy ℝ, Dyad p → RBall R w (f p) (wt M p ^ a * A)) :
    RBall R w (∑ p ∈ dyads N, f p) A :=
  (hsum (w := fun p => wt M p ^ a * A) h).trans (wt_sum_abs _ _ hM ha)

theorem sum_dyads_soft [GRel R subpow]
    (h : ∀ p : Hy ℝ, Dyad p → RBall R w (f p) A) :
    RBall R w (∑ p ∈ dyads N, f p) A :=
  (hsum_const h).trans (dyads_card.mul_left .rfl)

variable {v : Hy (Wt (Port I))}

theorem of_dyads_soft [GRel R subpow] (hu : Ev (Capped N u))
    (h : ∀ p : Hy ℝ, Dyad p → RBall R v (lpBand p u) A) :
    RBall R v u A :=
  (sum_dyads_soft (f := fun p => lpBand p u) h).congr (cap_sum_eq hu)

theorem of_dyads_wt [GRel R b] (hu : Ev (Capped N u)) (hM : Ev (0 < M)) (ha : a < 0)
    (h : ∀ p : Hy ℝ, Dyad p → RBall R v (lpBand p u) (wt M p ^ a * A)) :
    RBall R v u A :=
  (sum_dyads_wt (f := fun p => lpBand p u) hM ha h).congr (cap_sum_eq hu)

end Micro.RBall

namespace Stat.Peak

variable {f : Hy (ℝ → FSeq 3 I)}

theorem sum_dyads_wt (hM : Ev (0 < M)) (ha : a < 0)
    (h : ∀ p : Hy ℝ, Dyad p → Peak b (f p) (wt M p ^ a * A)) :
    Peak b (∑ p ∈ dyads N, f p) A :=
  (hsum (w := fun p => wt M p ^ a * A) h).trans (wt_sum_abs _ _ hM ha)

theorem sum_dyads_soft
    (h : ∀ p : Hy ℝ, Dyad p → Peak subpow (f p) A) :
    Peak subpow (∑ p ∈ dyads N, f p) A :=
  (hsum_const h).trans (dyads_card.mul_left .rfl)

theorem of_dyads_soft (hu : Ev (Capped N u))
    (h : ∀ p : Hy ℝ, Dyad p → Peak subpow (lpBand p u) A) :
    Peak subpow u A :=
  (sum_dyads_soft (f := fun p => lpBand p u) h).congr (cap_sum_eq hu)

theorem of_dyads_wt (hu : Ev (Capped N u)) (hM : Ev (0 < M)) (ha : a < 0)
    (h : ∀ p : Hy ℝ, Dyad p → Peak b (lpBand p u) (wt M p ^ a * A)) :
    Peak b u A :=
  (sum_dyads_wt (f := fun p => lpBand p u) hM ha h).congr (cap_sum_eq hu)

end Stat.Peak

end

/-! ## Cheap errors -/

namespace Stat.Rf

open Set

omit [Freq] in
theorem respond_source {L : ℝ → Op I I} {f g : Traj I} {T : ℝ}
    (e : EqOn f g (Icc 0 T)) : EqOn (respond L 0 f) (respond L 0 g) (Icc 0 T) := by
  intro t ht
  rw [respond_def, respond_def]
  exact arrInt_congr fun _ h => congrArg _ (e (uIcc_subset_Icc
    ⟨le_rfl, ht.1.trans ht.2⟩ ht h))

variable {v : Hy (FSeq 3 I)} {J : Hy (Type*)} [Testable J]
  {D : Family (Finset J)} {c : Hy ℂ}

namespace CheapAt

theorem zero : CheapAt (I := I) 0 := RBall.zero

theorem add (h : CheapAt u) (g : CheapAt v) : CheapAt (u + v) := RBall.add h g

theorem neg (h : CheapAt u) : CheapAt (-u) := RBall.neg h

theorem sub (h : CheapAt u) (g : CheapAt v) : CheapAt (u - v) := RBall.sub h g

theorem smul (h : CheapAt u) (hc : ‖c‖ ≲ₛ 1) : CheapAt (c • u) := by
  simpa only [CheapAt, one_mul] using RBall.smul h hc

theorem congr (h : CheapAt u) (e : Ev (u = v)) : CheapAt v :=
  RBall.congr h e

theorem hsum {f : Family (J → FSeq 3 I)} (hd : ↑D.card ≲ₛ 1)
    (h : ∀ j : Family J, Ev (j ∈ D) → CheapAt (f j)) :
    CheapAt (∑ j ∈ D, f j) :=
  (RBall.hsum_const h).trans (hd.mul_left .rfl)

end CheapAt

variable {X : Indices} {s : Hy (Sys I X)} {T : Hy ℝ}
  {u₁ u₂ : Hy (ℝ → FSeq 3 I)} {f : Family (J → ℝ → FSeq 3 I)}

namespace CheapResponse

theorem zero : CheapResponse s T 0 := by
  intro _ _
  simp only [map_zero, Pi.zero_apply]
  exact .zero

theorem add (h : CheapResponse s T u₁) (g : CheapResponse s T u₂) :
    CheapResponse s T (u₁ + u₂) := by
  intro _ ht
  simp only [map_add, Pi.add_apply]
  exact (h ht).add (g ht)

theorem neg (h : CheapResponse s T u₁) : CheapResponse s T (-u₁) := by
  intro _ ht
  simp only [map_neg, Pi.neg_apply]
  exact (h ht).neg

theorem sub (h : CheapResponse s T u₁) (g : CheapResponse s T u₂) :
    CheapResponse s T (u₁ - u₂) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem smul (h : CheapResponse s T u₁) (hc : ‖c‖ ≲ₛ 1) :
    CheapResponse s T (c • u₁) := by
  intro _ ht
  simpa only [map_smul, Pi.smul_apply, one_mul] using (h ht).smul hc

theorem congr (h : CheapResponse s T u₁) (e : Ev (EqOn u₁ u₂ (Icc 0 T))) :
    CheapResponse s T u₂ :=
  fun _ ht => (h ht).congr (filter_all _i => respond_source ¡e ¡ht)

theorem hsum (hd : ↑D.card ≲ₛ 1)
    (h : ∀ j : Family J, Ev (j ∈ D) → CheapResponse s T (f j)) :
    CheapResponse s T (∑ j ∈ D, f j) := by
  intro t ht
  simp only [map_sum, Finset.sum_apply]
  exact (RBall.hsum_const (s := D)
    (f := fun j => respond (s.lin N) 0 (f j) t) (fun j g => h j g ht)).trans (hd.mul_left .rfl)

end CheapResponse

namespace Cheap

theorem zero : Cheap s T 0 := ⟨fun _ => CheapAt.zero, .zero⟩

theorem add (h : Cheap s T u₁) (g : Cheap s T u₂) : Cheap s T (u₁ + u₂) :=
  ⟨fun ht => (h.raw ht).add (g.raw ht), h.resp.add g.resp⟩

theorem neg (h : Cheap s T u₁) : Cheap s T (-u₁) :=
  ⟨fun ht => (h.raw ht).neg, h.resp.neg⟩

theorem sub (h : Cheap s T u₁) (g : Cheap s T u₂) : Cheap s T (u₁ - u₂) :=
  ⟨fun ht => (h.raw ht).sub (g.raw ht), h.resp.sub g.resp⟩

theorem smul (h : Cheap s T u₁) (hc : ‖c‖ ≲ₛ 1) : Cheap s T (c • u₁) :=
  ⟨fun ht => (h.raw ht).smul hc, h.resp.smul hc⟩

theorem congr (h : Cheap s T u₁) (e : Ev (EqOn u₁ u₂ (Icc 0 T))) : Cheap s T u₂ :=
  ⟨fun ht => (h.raw ht).congr (filter_all _i => (¡e) ¡ht), h.resp.congr e⟩

theorem hsum (hd : ↑D.card ≲ₛ 1)
    (h : ∀ j : Family J, Ev (j ∈ D) → Cheap s T (f j)) :
    Cheap s T (∑ j ∈ D, f j) := by
  constructor
  · intro t ht
    simp only [Finset.sum_apply]
    exact CheapAt.hsum hd fun j hj => (h j hj).raw ht
  · exact CheapResponse.hsum hd fun j hj => (h j hj).resp

end Cheap

end Stat.Rf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

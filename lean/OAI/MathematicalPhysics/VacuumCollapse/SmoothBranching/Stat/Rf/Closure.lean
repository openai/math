module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.RfAmplitude
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Ticket
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.EnergyOpenAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearPath

/-!
# Bootstrap improvement and Galerkin limit

`Bootstrap.improve`: Duhamel argument of Rf8. We have a Galerkin
trajectory up to a possible exit time and a splitting into statistical
pieces and a remainder. The rendering estimates are inputs; we derive
strict improvements.

* `Amp.top_lp` etc give the envelope for the top energy estimate
(`EnergyAPI.top`). This yields the active range and the amplitude profile
for the full field. Thus we can use the fourth-order error bound.
* With that error and the deterministic residual estimates, get a
`Scenario`: the remainder evolves by the linear generator plus a
potential, a mean stress and cheap forcing.
* Use the raw estimates to unlock the cheap response.
* By discounted estimates with a carefully chosen exponential clock, the
solution stays sharp (even without logarithmic losses) in low norms.
* Via the stronger response estimate on the mean stress, split off a solution
which has high enough regularity for paying for the potential. The difference
is then small by energy with the perturbed generator.

There is special care regarding a putative exit at 0, since the tests include
velocities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

noncomputable section
open scoped FilterAll

section

open Micro Ultra Set
open Freq (N)
open scoped FastInstances

variable {I : Type} {X : Indices} [Freq]
local notation "R" => radius Freq.N

/-! ## Sobolev bookkeeping -/

private theorem cushion {x y : Hy ℝ} (hx : Ev (0 < x)) (hy : Ev (0 < y))
    (ax : x ≺ₛ 1) (ay : y ≺ₛ 1) :
    ∃ k : Hy ℝ, Ev (1 ≤ k) ∧ 1 ≺ₛ k ∧ x * k ≺ₛ 1 ∧ y * k ≺ₛ 1 := by
  refine ⟨(x + y) ^ (-0.5 : ℝ), ?_, ?_, ?_, ?_⟩
  all_goals fgrow [ax, ay, hx, hy]

private theorem cut_price {p k : Hy ℝ} {a b : ℝ} (h : a < b)
    (hk : Ev (1 ≤ k)) (hp : Ev (p = N * k)) (good : N ^ (a - b) * k ≺ₛ 1) :
    (3 * p) ^ (a + 1 - b) * N⁻¹ ≺ₛ 1 := by
  have e : Ev ((3 * p) ^ (a + 1 - b) * N⁻¹ ≤ 3 * (N ^ (a - b) * k)) := by
    filter_upwards [hp, hk, Freq.huge.pos] with _ eq kk n
    have g : N ≤ 3 * p := by
      rw [eq]; exact (le_mul_of_one_le_right n.le kk).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    rw [show a + 1 - b = a - b + 1 by ring, Real.rpow_add_one (n.trans_le g).ne']
    calc
      _ ≤ N ^ (a - b) * (3 * p) * N⁻¹ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos n g (sub_neg.mpr h).le)
          (n.trans_le g).le) (inv_pos.mpr n).le
      _ = _ := by rw [eq]; field_simp
  fgrow [e, hk, hp, good, Freq.huge.pos]

/-- A solution made of a part small at order `b`, and a part even cheaper at
order `a<b`, is small even when paying a derivative. Above the active
range the tail is tiny; the cutoff can be chosen near enough to N
that raising orders up to the cutoff doesn't eat up all the savings. -/
private theorem raising {a b : ℝ} (h : a < b) (h' : b ≤ a + 1)
    {x u v : Hy (FSeq 3 I)} (high : Active x) (sum : Ev (u + v = x))
    (hu : OBall subpow (vsob b) u N⁻¹) (hv : RBall subpow.Little (vsob a) v N⁻¹) :
    RBall subpow.Little (vsob (a + 1)) x 1 := by
  have hi : N ^ (a - b) ≺ₛ 1 := by
    intro g
    have bad : Ev (0 ≤ a - b) :=
      (Freq.huge.bound_subpow_rpow_iff' (.const _)).mp (by simpa only [Real.rpow_zero])
    exact (sub_neg.mpr h).not_ge (ev_const.mp bad)
  obtain ⟨c, hc, pos, hv⟩ := hv.out
  have sm : c ≺ₛ 1 :=
    hc.resolve_left (ev_not.mp (pos.mono fun g => g.ne'))
  obtain ⟨k, kk, lk, ok, win⟩ := cushion (Freq.huge.pos.mono (Real.rpow_pos_of_pos · _))
    pos hi sm
  let p : Hy ℝ := N * k
  have one : Ev (1 ≤ p) := by unfold p; fgrow [Freq.huge.one_lt, kk]
  have big : N ≺ₛ p := by unfold p; fgrow [lk, Freq.huge.pos]
  have hi := (high.high_cut (one.mono (zero_lt_one.trans_le ·)) big (a + 1)).tiny_little
    subpow_le_poly .one
  suffices low : RBall subpow.Little (vsob (a+1)) (lpLow p x) 1 by
    simpa only [sub_add_cancel] using hi.add low
  apply RBall.congr (x := lpLow p u + lpLow p v) _ (sum.mono fun e => by rw [← map_add, e])
  apply RBall.add
  · exact ((hu.via_lpLow p).fball_shift (one.mono fun g => supported_lpLow g _) h').trans_rel
      (Or.inr (cut_price h kk (.of_forall rfl) ok))
  · refine (((RBall.of_ball hv).via_lpLow p).fball_shift (one.mono fun g => supported_lpLow g _)
      (show a ≤ a + 1 by linarith only)).trans_rel (Or.inr ?_)
    simp only [add_sub_cancel_left, Real.rpow_one]
    unfold p
    fgrow [win, Freq.huge.pos]

variable [Later]

/-- Gain for the response to mean stress. -/
private theorem tune {u : Hy (FSeq 3 I)}
    (lo : OBall sharp (vsob 0) u N⁻¹)
    (hi : OBall sharp (vsob 0.9) u (R / N)) :
    RBall sharp.Little (vsob 0.505) u (R / N) := by
  have one : Ev (1 ≤ R) := radius_huge.one_lt.mono le_of_lt
  have high : Ev (Supported (fball R)ᶜ (u - lpLow R u)) :=
    radius_pos.mono fun g i h => sub_eq_zero.mpr (lpLow_eqOn g u (not_not.mp h)).symm
  have a : RBall sharp.Little (vsob 0.505) (u - lpLow R u) (R / N) :=
    ((hi.sub (hi.via_lpLow R)).high_shift radius_pos high (by norm_num)).trans_rel
      (Or.inr (by fgrow [radius_pos, radius_large, Freq.huge.pos]))
  have b : RBall sharp.Little (vsob 0.505) (lpLow R u) (R / N) :=
    ((lo.via_lpLow R).fball_shift (one.mono fun g => supported_lpLow g _) (by norm_num)).trans_rel
      (Or.inr (by fgrow [radius_pos, radius_large, Freq.huge.pos]))
  simpa only [sub_add_cancel] using a.add b

private theorem tighten {w : Hy (Wt (Port I))} {x : Hy (FSeq 3 I)} {r : Hy ℝ}
    (hx : RBall subpow.Little w x r) : RBall sharp.Little w x r := by
  obtain ⟨c, hc, g | g⟩ := hx
  · exact ⟨c, hc, Or.inl g⟩
  · exact ⟨c, hc, Or.inr (fun e => g (e.mono sharp_le))⟩

/-! ## Closing a discounted estimate

`x` and `v` measure normalized low norms of the remainder and its derivative.
A budget B controls them (with an exponential clock at rate k). At rate k=1
we want the budget sharp. We already have *some* budget. It suffices to
strictly improve any budget that isn't sharp, at any rate above sharp.
-/

section Discount
omit [Freq] [Later]

private structure Budgeted (T : ℝ) (x v : ℝ → ℝ) (k B : ℝ) : Prop where
  one : 1 ≤ B
  pos (t) : t ∈ Icc 0 T → x t ≤ B * Real.exp (k * t)
  vel (t) : t ∈ Icc 0 T → v t ≤ k * (B * Real.exp (k * t))

private theorem near_best {P : ℝ → Prop} (min : ∀ x, P x → 1 ≤ x) (h : ∃ x, P x) :
    ∃ x, P x ∧ ¬ P (x/2) := by
  let s : Set ℝ := {x | P x}
  have a : 1 ≤ sInf s := le_csInf h min
  obtain ⟨x, hx, lt⟩ := exists_lt_of_csInf_lt h (show sInf s < 2 * sInf s by linarith only [a])
  refine ⟨x, hx, fun smaller => ?_⟩
  have bdd : BddBelow s := ⟨1, fun _ => min _⟩
  linarith only [csInf_le bdd smaller, lt]

variable {T : Hy ℝ} {x v : Hy (ℝ → ℝ)}

private theorem best {k : Hy ℝ} (h : Ev (∃ B, Budgeted T x v k B)) :
    ∃ B : Hy ℝ, Ev (Budgeted T x v k B) ∧ ¬ Ev (Budgeted T x v k (B/2)) := by
  obtain ⟨B, hb⟩ := ev_exists.mp (h.mono (near_best fun _ h => h.one))
  exact ⟨B, (ev_and.mp hb).1, ev_not.mp (ev_and.mp hb).2⟩

private theorem slow_clock {B : Hy ℝ} (one : Ev (1 ≤ B)) (big : 1 ≺[sharp] B) :
    ∃ k : Hy ℝ, Ev (1 ≤ k) ∧ 1 ≺[sharp] k ∧ k * Real.exp k ≺[sharp] B := by
  have h := (sharp_huge_iff (one.mono (zero_le_one.trans ·))).mp big
  let k : Hy ℝ := Real.log B / 4
  have e : Ev (Real.exp k ^ 4 = B) := by
    filter_upwards [h.pos] with _ p
    unfold k
    rw [← Real.exp_nat_mul, show (↑(4 : ℕ) : ℝ) * (Real.log B / 4) = Real.log B by ring,
      Real.exp_log p]
  have le : Ev (k ≤ Real.exp k) :=
    .of_forall ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have k1 : Ev (1 ≤ k) := by unfold k; fgrow [h.log.pos, sharp_huge h.log]
  exact ⟨k, k1, by unfold k; fgrow [sharp_huge h.log], by fgrow [e, le, k1, big]⟩

private theorem forget_clock {T k c B : ℝ} {x v : ℝ → ℝ} (hT : T ≤ 1) (hk : 1 ≤ k)
    (h : Budgeted T x v k c) (hB : 1 ≤ B) (ok : k * (c * Real.exp k) ≤ B) :
    Budgeted T x v 1 B := by
  have := h.one
  have aux (t) (ht : t ∈ Icc 0 T) : k * (c * Real.exp (k * t)) ≤ B * Real.exp (1 * t) := by
    calc
      _ ≤ k * (c * Real.exp k) := by
          gcongr; exact mul_le_of_le_one_right (by positivity) (ht.2.trans hT)
      _ ≤ B := ok
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp_iff.mpr (mul_nonneg zero_le_one ht.1))
  exact ⟨hB,
    fun t ht => (h.pos _ ht).trans ((le_mul_of_one_le_left (by positivity) hk).trans (aux t ht)),
    fun t ht => (h.vel _ ht).trans ((aux t ht).trans (one_mul _).ge)⟩

private theorem close_discount (hT : Ev (T ≤ 1))
    (start : ∀ k : Hy ℝ, Ev (1 ≤ k) → Ev (∃ B, Budgeted T x v k B))
    (step : ∀ k B : Hy ℝ, Ev (1 ≤ k) → 1 ≺[sharp] k →
      Ev (Budgeted T x v k B) → 1 ≺[sharp] B → Ev (Budgeted T x v k (B/2))) :
    ∃ B : Hy ℝ, Ev (Budgeted T x v 1 B) ∧ B ≲[sharp] 1 := by
  obtain ⟨B, hB, bad⟩ := best (start 1 (.of_forall le_rfl))
  refine ⟨B, hB, ?_⟩
  by_contra big
  change 1 ≺[sharp] B at big
  have b1 := hB.mono fun h => h.one
  obtain ⟨k, k1, high, ok⟩ := slow_clock b1 big
  obtain ⟨c, hc, bad'⟩ := best (start k k1)
  have cheap : c ≲[sharp] 1 := by
    by_contra large
    exact bad' (step k c k1 high hc large)
  exact bad (filter_all _i => forget_clock ¡hT ¡k1 ¡hc
    ¡(show Ev (1 ≤ B/2) by fgrow [b1, big])
    ¡(show Ev (k * (c * Real.exp k) ≤ B/2) by fgrow [ok, cheap, b1]))

end Discount

/-! ## Remainder bootstrap -/

variable [Engine] [Fintype I] {s : Hy (Sys I X)}

section Notation

variable (s : Sys I X) (N : ℝ) (r : ℝ → FSeq 3 I)

private abbrev insertion (u : ℝ → FSeq 3 I) (t : ℝ) :=
  s.ins N .soft t (r t) (u t)

private abbrev posCost (t : ℝ) := N * wnorm 1 (r t)
private abbrev velCost (t : ℝ) := N * wnorm (vsob (-1)) (r t)

end Notation

private structure Scenario (s : Hy (Sys I X)) (T : Hy ℝ) (r r' y m e : Hy (ℝ → FSeq 3 I)) : Prop where
  good : Good s
  hist : Ev (StrongHist N T r r')
  high {t : Hy ℝ} : Ev (t ∈ Icc 0 T) → Active (r t)
  init : ∃ j : ℝ, 0.505 < j ∧ OBall sharp (vsob j) (r 0) N⁻¹
  deriv : Ev (PathDerivOn (Icc 0 T) r y)
  cont : Ev (ContinuousOn y (Icc 0 T))
  agree : Ev (∀ t ∈ Icc 0 T, r' t = y t ∨ (T = 0 ∧ r' t = 0))
  rhs : Ev (∀ t ∈ Icc 0 T,
    y t = s.lin N t (r t) + (insertion s N r r t + m t + e t))
  bill : BillSharp s T r r' m
  free : Deferred s T (Mild s T r r') e

namespace Scenario

variable {T t k B : Hy ℝ} {r r' y m e : Hy (ℝ → FSeq 3 I)} (h : Scenario s T r r' y m e)
include h

local notation "ins" => insertion s N r
local notation "paid" => Budgeted T (posCost N r) (velCost N r')
local notation "resp" => Micro.respond (s.lin N) 0

section
omit [Later]

theorem adm : Ev (Admissible N R T r) :=
  h.hist.mono fun g => g.toAdmissible

theorem time : Ev (T ∈ Icc 0 1) := h.adm.mono fun g => g.time

theorem zero_mem : Ev (0 ∈ Icc 0 T) := h.time.mono fun g => ⟨le_rfl, g.1⟩

theorem init_order :
    ∃ j : ℝ, 0.505 < j ∧ j ≤ 0.9 ∧ OBall sharp (vsob j) (r 0) N⁻¹ := by
  obtain ⟨j, gt, bound⟩ := h.init
  exact ⟨min j 0.9, lt_min gt (by norm_num), min_le_right ..,
    bound.vsob_weak (min_le_left ..)⟩

theorem initial : OBall sharp (vsob 0.505) (r 0) N⁻¹ := by
  obtain ⟨_, g, q⟩ := h.init
  exact q.vsob_weak g.le

theorem space (ht : Ev (t ∈ Icc 0 T)) : OBall sharp (vsob 0.505) (r t) (R / N) :=
  insInput_of h.adm ht

theorem stress (hk : Ev (1 ≤ k)) (hb : Ev (paid k B)) (ht : Ev (t ∈ Icc 0 T)) :
    OBall sharp (vsob 0) (m t) (B * Real.exp (k * t) / N) := by
  simpa only [vsob_zero] using h.bill.raw hk (hb.mono fun g => g.one)
    (hb.mono fun g => g.pos) (hb.mono fun g => g.vel) ht

theorem cheap (ht : Ev (t ∈ Icc 0 T)) :
    RBall subpow.Little (vsob (-0.465)) (e t) N⁻¹ :=
  h.free.raw ht

theorem exponential (ht : Ev (t ∈ Icc 0 T)) : Real.exp (1 * t) ≲[sharp] 1 :=
  sharp_exp (by fgrow [show Ev (0 ≤ t ∧ t ≤ 1) from
    filter_all _i => ⟨(¡ht).1, (¡ht).2.trans (¡h.time).2⟩])

end

theorem seed (hk : Ev (1 ≤ k)) : Ev (paid k (R^2)) := by
  filter_upwards [hk, h.hist, Freq.huge.pos, radius_huge.one_lt] with _ k1 hist n large
  have b : 1 ≤ R^2 := one_le_pow₀ large.le
  have aux (t : ℝ) (ht : t ∈ Icc 0 T) : R^2 ≤ R^2 * Real.exp (k * t) :=
    le_mul_of_one_le_right (zero_le_one.trans b)
      (Real.one_le_exp_iff.mpr (mul_nonneg (zero_le_one.trans k1) ht.1))
  refine ⟨b, fun t ht => ?_, fun t ht => ?_⟩
  · have g : 1 ≤ vsob (I := I) (n := 3) 0.505 := by
      rw [← vsob_zero]; exact vsob_mono (by norm_num)
    refine ((le_div_iff₀' n).mp ((hist.ball _ ht).wmono g).wnorm_le).trans
      ((le_self_pow₀ large.le (by decide)).trans (aux _ ht))
  · exact ((le_div_iff₀' n).mp
      ((hist.bound' ht).wmono (vsob_mono (show (-1 : ℝ) ≤ -0.495 by norm_num))).wnorm_le).trans
      ((aux _ ht).trans (le_mul_of_one_le_left ((zero_le_one.trans b).trans (aux _ ht)) k1))

/-! ## Raw estimates -/

variable [EnergyAPI]

/-- Potential estimate on a vector along this path. -/
theorem insert (ht : Ev (t ∈ Icc 0 T)) (j : ℝ) :
    OBd subpow (vsob (j + 1)) (vsob j) (s.ins N .soft t (r t)) N⁻¹ :=
  ((EnergyAPI.ins_sob h.good .soft t (h.space ht) j).mono sharp_le).trans
    (by fgrow [radius_soft])

theorem ins_high (ht : Ev (t ∈ Icc 0 T)) : Active (ins r t) := by
  intro j
  have g := h.high ht (j+1)
  rw [Nat.cast_add, Nat.cast_one] at g
  exact ((h.insert ht j).ap g).trans (.of_ev_eq (Freq.huge.pos.mono fun a => by
    rw [pow_succ]; field_simp))

/-- The potential term is cheap in L² since r is small in H¹. -/
theorem ins_lo (ht : Ev (t ∈ Icc 0 T)) : RBall subpow.Little (vsob 0) (ins r t) N⁻¹ := by
  have low : OBall subpow (vsob 0.505) (r t) N⁻¹ :=
    ((h.space ht).mono sharp_le).trans (by fgrow [radius_soft])
  simpa only [mul_one] using (h.insert ht 0).ap_right (raising
    (by norm_num) (by norm_num) (h.high ht) (.of_forall (add_zero _)) low .zero)

/-- Undiscounted first bound, needed to invoke the response estimates
for deterministic residuals. -/
theorem mild (positive : Ev (T ≠ 0)) : Mild s T r r' := by
  intro t ht
  have a : OBall subpow (vsob 0) (m t) N⁻¹ :=
    ((h.stress (.of_forall le_rfl) (h.seed (.of_forall le_rfl)) ht).mono sharp_le).trans
      (by fgrow [radius_soft, (h.exponential ht).mono sharp_le])
  refine ((((h.ins_lo ht).bound.add a).vsob_weak (by norm_num)).add (h.cheap ht).bound).congr ?_
  filter_upwards [h.rhs, h.agree, positive, ht] with _ eq ag ne ht'
  rw [(ag _ ht').resolve_right (fun k => ne k.1), eq _ ht', add_sub_cancel_left]

theorem cheap_resp : CheapResponse s T e := by
  by_cases pt : Ev (T = 0)
  · intro t ht
    refine RBall.zero.congr ?_
    filter_upwards [pt, ht] with _ eq hw
    rw [le_antisymm (hw.2.trans eq.le) hw.1, respond_self]
  · exact h.free.resp (h.mild (ev_not.mpr pt))

theorem prop_ic (ht : Ev (t ∈ Icc 0 T)) {j : ℝ} (hi : OBall sharp (vsob j) (r 0) N⁻¹) :
    OBall sharp (vsob j) (prop (s.lin N) t 0 (r 0)) N⁻¹ :=
  ((EnergyAPI.prop_lin h.good
    (filter_all _i => ⟨(¡ht).1, (¡ht).2.trans (¡h.time).2⟩)
    (ht.mono fun g => ⟨le_rfl, g.1⟩)).sob j).ap₁ hi

theorem deriv_price [RawAPI] (ht : Ev (t ∈ Icc 0 T)) {j : ℝ} (hj : j ≤ -0.465) {C : Hy ℝ}
    (ok : N⁻¹ ≲[sharp] C)
    (hr : OBall sharp (vsob (j+1)) (r t) C) (hs : OBall sharp (vsob 0) (m t) C) :
    OBall sharp (vsob j) (y t) C ∧ OBall sharp (vsob j) (r' t) C := by
  have lin := (h.good.raw.lin_sob t j).ap₁ hr
  have k := ((tighten (h.ins_lo ht)).bound.trans ok).add hs
  have rem := (tighten (h.cheap ht)).bound.trans ok
  have vel : OBall sharp (vsob j) (y t) C :=
    (lin.add (((k.vsob_weak (by norm_num)).add rem).vsob_weak hj)).congr
      (filter_all _i => ((¡h.rhs) t ¡ht).symm)
  refine ⟨vel, ?_⟩
  have ag := (h.agree.and ht).mono fun g => g.1 t g.2
  rcases ev_or.mp ag with a|z
  · exact vel.congr (a.mono fun g => g.symm)
  · exact RBall.zero.congr (z.mono fun g => g.2.symm)

/-! ## First Duhamel formula -/

variable [GalAPI]

theorem stable : StableGen T (s.lin N) := h.good.lin_stable h.time

theorem formula (ht : Ev (t ∈ Icc 0 T)) :
    Ev (prop (s.lin N) t 0 (r 0) + (resp (ins r) t + resp m t + resp e t) = r t) := by
  filter_upwards [h.good.genBase, h.stable.gen, h.zero_mem, ht,
    h.adm, h.rhs, h.deriv, h.cont] with _ base gen z ht' adm eq d c
  have hf : ContinuousOn (ins r + m + e) (Icc 0 T) :=
    (c.sub (base.lin_on continuousOn_id adm.continuousOn)).congr
      (fun u hu => by simp only [Pi.add_apply, Pi.sub_apply, id_eq, eq u hu, add_sub_cancel_left])
  simpa only [map_add, Pi.add_apply] using
    (gen.duhamel z ht' hf (d.congr_deriv (fun u hu => eq u hu))).symm

omit [EnergyAPI] [Later] in
theorem ins_cont : Ev (ContinuousOn (ins r) (Icc 0 T)) :=
  filter_all _i => (¡h.good.genBase).ins_on .soft continuousOn_id
    (¡h.adm).continuousOn (¡h.adm).continuousOn

omit [Engine] [Fintype I] [Freq] [Later] [EnergyAPI] [GalAPI] h in
theorem earlier {u : Hy ℝ} (ht : Ev (t ∈ Icc 0 T)) (hu : Ev (u ∈ Icc 0 t)) :
    Ev (u ∈ Icc 0 T) :=
  filter_all _i => ⟨(¡hu).1, (¡hu).2.trans (¡ht).2⟩

theorem feedback_low (ht : Ev (t ∈ Icc 0 T)) : OBall sharp (vsob 0) (resp (ins r) t) N⁻¹ :=
  h.stable.response (RespWt.sob _) le_rfl h.ins_cont ht
    (fun _ hu => (tighten (h.ins_lo (earlier ht hu))).bound)

theorem feedback_high (ht : Ev (t ∈ Icc 0 T)) : Active (resp (ins r) t) :=
  fun j => h.stable.response (RespWt.sob _) sharp_le h.ins_cont ht
    (fun _ hu => h.ins_high (earlier ht hu) j)

/-! ## Sharp low norms -/

omit [Engine] [Freq] [Later] [EnergyAPI] [GalAPI] [Fintype I] h in
theorem growth_lower (hk : Ev (1 ≤ k)) (ht : Ev (t ∈ Icc 0 T)) : Ev (1 ≤ Real.exp (k * t)) :=
  filter_all _i => Real.one_le_exp_iff.mpr (mul_nonneg (zero_le_one.trans ¡hk) (¡ht).1)

theorem slow (hk : Ev (1 ≤ k)) (hb : Ev (paid k B)) (ht : Ev (t ∈ Icc 0 T)) :
    OBall sharp (vsob 0) (r t) (N⁻¹ + B/N/k * Real.exp (k * t)) := by
  have gain : OBall sharp (vsob 0) (resp m t) (B/N/k * Real.exp (k * t)) :=
    h.stable.response_exp (RespWt.sob _) le_rfl h.bill.cont ht
      (hk.mono (zero_lt_one.trans_le ·))
      (fun _ hu => (h.stress hk hb (earlier ht hu)).trans (by fgrow []))
  have b1 := hb.mono fun g => g.one
  have lo : N⁻¹ ≲[sharp] (N⁻¹ + B/N/k * Real.exp (k * t)) := by
    fgrow [hk, b1, growth_lower hk ht, Freq.huge.pos]
  have body := ((h.feedback_low ht).trans lo).add
    (gain.trans (by fgrow [hk, b1, growth_lower hk ht, Freq.huge.pos]))
  exact (((h.prop_ic ht (h.initial.vsob_weak (by norm_num))).trans lo).add
    (body.add (((tighten (h.cheap_resp ht)).bound.trans lo).vsob_weak (by norm_num)))).congr
    (h.formula ht)

section

variable [RawAPI]

theorem speed (hk : Ev (1 ≤ k)) (hb : Ev (paid k B)) (ht : Ev (t ∈ Icc 0 T)) :
    OBall sharp (vsob (-1)) (r' t) (B * Real.exp (k * t) / N) := by
  have b1 := hb.mono fun g => g.one
  exact (h.deriv_price ht (by norm_num)
    (by fgrow [b1, growth_lower hk ht])
    (((h.slow hk hb ht).vsob_weak (by norm_num)).trans
      (by fgrow [b1, hk, growth_lower hk ht]))
    (h.stress hk hb ht)).2

theorem low_budget : ∃ B : Hy ℝ, Ev (paid 1 B) ∧ B ≲[sharp] 1 := by
  refine close_discount (h.time.mono fun g => g.2)
    (fun _ hk => (h.seed hk).mono fun g => ⟨_, g⟩) ?_
  intro k B hk lk hb lb
  have b1 := hb.mono fun g => g.one
  have pos : Ev (∀ t ∈ Icc 0 T, posCost N r t ≤ B/2 * Real.exp (k*t)) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    have g := (h.slow hk hb ht).norm
    rw [vsob_zero] at g
    unfold posCost
    fgrow [g, b1, lb, lk, hk, growth_lower hk ht, Freq.huge.pos]
  have vel : Ev (∀ t ∈ Icc 0 T, velCost N r' t ≤ k * (B/2 * Real.exp (k*t))) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    unfold velCost
    fgrow [(h.speed hk hb ht).norm, b1, lk, hk, growth_lower hk ht, Freq.huge.pos]
  exact filter_all _i => ⟨¡(show Ev (1 ≤ B/2) by fgrow [lb,b1]), ¡pos, ¡vel⟩

theorem low_sharp (ht : Ev (t ∈ Icc 0 T)) :
    OBall sharp 1 (r t) N⁻¹ ∧ OBall sharp (vsob (-1)) (r' t) N⁻¹ := by
  obtain ⟨_, hb, small⟩ := h.low_budget
  rw [← vsob_zero]
  exact ⟨(h.slow (.of_forall le_rfl) hb ht).trans (by fgrow [small, h.exponential ht]),
    (h.speed (.of_forall le_rfl) hb ht).trans (by fgrow [small, h.exponential ht])⟩

theorem stress_low (ht : Ev (t ∈ Icc 0 T)) : OBall sharp (vsob 0) (m t) N⁻¹ := by
  obtain ⟨_, hb, small⟩ := h.low_budget
  exact (h.stress (.of_forall le_rfl) hb ht).trans (by fgrow [small, h.exponential ht])

theorem stress_high (ht : Ev (t ∈ Icc 0 T)) : OBall sharp (vsob 0.9) (resp m t) (R/N) :=
  h.bill.resp (fun _ hu => (h.low_sharp hu).1) (fun _ hu => (h.low_sharp hu).2) ht

theorem stress_middle (ht : Ev (t ∈ Icc 0 T)) : RBall sharp.Little (vsob 0.505) (resp m t) (R/N) :=
  tune (h.stable.response (RespWt.sob _) le_rfl h.bill.cont ht
    (fun _ hu => h.stress_low (earlier ht hu))) (h.stress_high ht)

end

/-! ## Second Duhamel formula

`feedback` is the response to the potential term. Subtracting it gives
`freePath`: the free solution from the other sources and initial data.
Equivalently, the feedback evolves under the perturbed generator with
source the insertion applied to the free path.
-/

local notation "feedback" => resp (ins r)
local notation "freePath" => (r - resp (ins r))

theorem perturbed : StableGen T (s.gen N .soft r) := h.good.gen_stable .soft h.adm

theorem feedback_deriv :
    Ev (PathDerivOn (Icc 0 T) feedback
      (fun u => s.gen N .soft r u (feedback u) + ins freePath u)) := by
  filter_upwards [h.stable.gen, h.zero_mem, h.ins_cont] with _ base z c
  refine (base.respond_deriv z c).congr_deriv fun u _ => ?_
  simp only [Sys.gen_apply, insertion, Pi.sub_apply, map_sub, add_assoc, add_sub_cancel]

theorem free_cont : Ev (ContinuousOn (ins freePath) (Icc 0 T)) :=
  filter_all _i => (¡h.good.genBase).ins_on .soft continuousOn_id (¡h.adm).continuousOn
    ((¡h.adm).continuousOn.sub (¡h.feedback_deriv).continuousOn)

theorem feedback_eq (ht : Ev (t ∈ Icc 0 T)) :
    Ev (respond (s.gen N .soft r) 0 (ins freePath) t = feedback t) := by
  filter_upwards [h.perturbed.gen, h.zero_mem, ht, h.free_cont, h.feedback_deriv]
    with _ base z ht' c d
  simpa only [respond_self, map_zero, zero_add] using (base.duhamel z ht' c d).symm

variable [RawAPI]

/-- The free solution saves even after paying a derivative. -/
theorem free_raised (ht : Ev (t ∈ Icc 0 T)) :
    RBall subpow.Little (vsob (0.505 + 1)) (freePath t) 1 := by
  obtain ⟨j, gt, le, hx⟩ := h.init_order
  have a : Active (freePath t) := (h.high ht).sub (h.feedback_high ht)
  have b : OBall subpow (vsob j) (prop (s.lin N) t 0 (r 0) + resp m t) N⁻¹ :=
    ((h.prop_ic ht hx).mono sharp_le).add
      ((((h.stress_high ht).vsob_weak le).mono sharp_le).trans (by fgrow [radius_soft]))
  refine raising gt (le.trans (by norm_num)) a ?_ b (h.cheap_resp ht)
  filter_upwards [h.formula ht] with _ eq
  rw [Pi.sub_apply, ← eq]
  abel

theorem feedback_mid (ht : Ev (t ∈ Icc 0 T)) :
    RBall subpow.Little (vsob 0.505) (feedback t) N⁻¹ := by
  refine (h.perturbed.response (RespWt.sob _) sharp_le h.free_cont ht (fun u hu => ?_)).congr
    (h.feedback_eq ht)
  have d := earlier ht hu
  simpa only [mul_one] using (h.insert d 0.505).ap_right (h.free_raised d)

theorem improve_rest (ht : Ev (t ∈ Icc 0 T)) : RBall sharp.Little (vsob 0.505) (r t) (R/N) := by
  have save : N⁻¹ ≺[sharp] R/N := by fgrow [radius_large, Freq.huge.pos]
  have body := ((tighten (h.feedback_mid ht)).trans_base save.strict.bound).add
    (h.stress_middle ht)
  exact (((h.prop_ic ht h.initial).trans_rel save.little).add
    (body.add ((tighten (h.cheap_resp ht)).trans_base save.strict.bound))).congr (h.formula ht)

theorem improve_deriv (ht : Ev (t ∈ Icc 0 T)) : RBall sharp.Little (vsob (-0.495)) (y t) (R^2/N) := by
  have g : N⁻¹ ≲[sharp] R/N := by fgrow [radius_large]
  exact (h.deriv_price ht (by norm_num) g ((h.space ht).vsob_weak (by norm_num))
    ((h.stress_low ht).trans g)).1.trans_rel
    (Or.inr (by fgrow [radius_large, Freq.huge.pos, radius_pos]))

end Scenario

/-! ## Bootstrap improvement, including the high norms -/

@[expose] public section

/-- Error in projecting the full Galerkin right side to the remainder's
working cutoff and Taylor expanding there. -/
def Sys.projectError (s : Sys I X) (N K t : ℝ) (x : FSeq 3 I) : FSeq 3 I :=
  let v := lpLow (N ^ 2) x
  lpLow (N ^ 2) (s.gal K t x) -
    (s.src N t + s.lin N t v + s.q N t v v + s.c N t v v v)

/-- Taylor estimate used here. -/
def ProjectOK (s : Hy (Sys I X)) : Prop :=
  ∀ {K : Hy ℝ}, Ev (N^3 ≤ K) → ∀ t : Hy ℝ, ∀ {x : Hy (FSeq 3 I)},
    Profile x → Ev (vflipConj x = x) →
      RBall subpow.Little (vsob 0.505) (s.projectError N K t x) N⁻¹

/-- Initial condition on the remainder, allowing a variable order. -/
def InitialGain (x : Hy (FSeq 3 I)) : Prop :=
  ∃ j : ℝ, 0.505 < j ∧ OBall sharp (vsob j) x N⁻¹

/-- A Galerkin trajectory. -/
structure GalSolution (s : Sys I X) (K T : ℝ) (u : ℝ → FSeq 3 I) : Prop where
  real {t} : t ∈ Icc 0 T → vflipConj (u t) = u t
  supp {t} : t ∈ Icc 0 T → Supported (fball (3 * K)) (u t)
  deriv : PathDerivOn (Icc 0 T) u (fun t => s.gal K t (u t))

/-- A trajectory up to a possible exit, with the estimates from rendering.
`y` is the actual remainder derivative; `r'` can be zero instead on a degenerate
interval (in that case the bootstrap hypotheses do not include bounds on
the velocities). -/
structure Bootstrap (s : Hy (Sys I X)) (K T : Hy ℝ) (u r r' y : Hy (ℝ → FSeq 3 I))
    (v v' : Hy (ℝ → Piece → FSeq 3 I)) : Prop where
  good : Good s
  cut : Ev (N^3 ≤ K)
  sol : Ev (GalSolution s K T u)
  init : Active (u 0)
  init_r : InitialGain (r 0)
  hist : Ev (StrongHist N T r r')
  deriv : Ev (PathDerivOn (Icc 0 T) r y)
  cont : Ev (ContinuousOn y (Icc 0 T))
  agree : Ev (∀ t ∈ Icc 0 T, r' t = y t ∨ (T = 0 ∧ r' t = 0))
  pos : Ev (∀ t ∈ Icc 0 T, Ball (vsob 10000) (u t) (N ^ (10002 : ℝ)))
  vel : Ev (0 < T → ∀ t ∈ Icc 0 T, Ball (vsob 10000) (s.gal K t (u t)) (N ^ (10002 : ℝ)))
  run : Ev (RunPieces N T v v')
  amp {t : Hy ℝ} : Ev (t ∈ Icc 0 T) → Amp s t (v t) (v' t)
  posted : Posted s T r r' (fun t => s.tab N t (r t) (v t) (v' t))
  split : Ev (∀ t ∈ Icc 0 T, lpLow (N^2) (u t) - combine (v t) = r t)
  split_vel : Ev (∀ t ∈ Icc 0 T, lpLow (N^2) (s.gal K t (u t)) - combine (v' t) = y t)

/-- Improved inequalities at any time. -/
structure Improved (N : ℝ) (x z r y : FSeq 3 I) : Prop where
  pos : wnorm (vsob 10000) x < N ^ (10002 : ℝ)
  vel : wnorm (vsob 10000) z < N ^ (10002 : ℝ)
  rest : wnorm (vsob 0.505) r < radius N / N
  speed : wnorm (vsob (-0.495)) y < radius N ^ 2 / N

end

namespace Bootstrap

variable {K T t : Hy ℝ} {u r r' y : Hy (ℝ → FSeq 3 I)} {v v' : Hy (ℝ → Piece → FSeq 3 I)}
  (h : Bootstrap s K T u r r' y v v')

include h

omit [Later] in
private theorem capped (ht : Ev (t ∈ Icc 0 T)) : Ev (∀ i, Capped N (v t i)) :=
  filter_all _i => (¡h.run).capped ¡ht

omit [Later] in
private theorem time : Ev (T ∈ Icc 0 1) := h.hist.mono fun g => g.time

variable [VertexAPI] [RawAPI] [PassAPI]

private theorem setup : TopSetup s K T u where
  cutoff := by fgrow [Freq.huge.one_lt, h.cut]
  time := h.time
  supp := h.sol.mono fun g _ => g.supp
  real := h.sol.mono fun g _ => g.real
  eqn := h.sol.mono fun g => g.deriv
  init := h.init
  lp ht hp := (h.amp ht).top_lp hp
    (.of_ball (filter_all _i => (¡h.pos) _ ¡ht)) (.of_ball (filter_all _i => by
      rw [(¡h.split) _ ¡ht]
      exact (¡h.hist).ball _ ¡ht))
  lp_dt hT ht hp := (h.amp ht).top_lp_dt h.good (h.capped ht) hp
    (.of_ball (filter_all _i => (¡h.vel) ¡hT _ ¡ht)) (.of_ball (filter_all _i => by
      rw [(¡h.split_vel) _ ¡ht,
        ← ((¡h.agree) _ ¡ht).resolve_right (fun g => (¡hT).ne' g.1)]
      exact (¡h.hist).bound' ¡ht))

variable [EnergyAPI]

private theorem active (ht : Ev (t ∈ Icc 0 T)) : Active (u t) :=
  fun j => (EnergyAPI.top h.good h.setup ht j).1

public theorem rest_active (ht : Ev (t ∈ Icc 0 T)) : Active (r t) :=
  (((h.active ht).lpLow _).sub ((h.amp ht).combined (h.capped ht)).active).congr
    (filter_all _i => (¡h.split) _ ¡ht)

public theorem profile (ht : Ev (t ∈ Icc 0 T)) : Profile (u t) := by
  have htiny := (h.active ht).cap_cut 0.505
  have tail : Profile (u t - lpLow (N^2) (u t)) :=
    .of_low ((h.active ht).sub ((h.active ht).lpLow _)) (htiny.tiny_big Freq.tame.inv)
  have base : Profile (r t) := .of_low (h.rest_active ht)
    ((RBall.of_ball (filter_all _i => (¡h.hist).ball _ ¡ht)).trans (by fgrow [radius_soft]))
  exact (tail.add (base.add ((h.amp ht).combined (h.capped ht)))).congr
    (filter_all _i => by rw [← (¡h.split) _ ¡ht, sub_add_cancel, sub_add_cancel])

variable [GalAPI]

private theorem error (ok : ProjectOK s) :
    Cheap s T (fun τ => s.projectError N K τ (u τ)) := by
  have g (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 T)) :=
    ok h.cut t (h.profile ht) (filter_all _i => (¡h.sol).real ¡ht)
  refine ⟨fun ht => (g _ ht).vsob_weak (by norm_num), fun t ht =>
    (h.good.lin_stable h.time).response (RespWt.sob _) sharp_le ?_ ht
      (fun u hu => g u (Scenario.earlier ht hu))⟩
  filter_upwards [h.good.galData, Freq.huge.one_lt, h.setup.cutoff, h.sol]
    with _ d hn hk sol
  have base := d.genBase hn.le
  have c : Continuous (lpLow (I := I) (n := 3) (N^2)) :=
    continuous_pi (fun i => continuous_const.mul (continuous_apply i))
  have v := c.comp_continuousOn sol.deriv.continuousOn
  have w := (d.gal (hn.le.trans hk)).comp_continuousOn
    (continuousOn_id.prodMk sol.deriv.continuousOn)
  exact (c.comp_continuousOn w).sub ((((d.src N).continuousOn.add
    (base.lin_on continuousOn_id v)).add
    (base.q_on continuousOn_id v v)).add (base.c_on continuousOn_id v v v))

variable [ResidualAPI]

private theorem exists_scenario (ok : ProjectOK s) :
    ∃ m e : Hy (ℝ → FSeq 3 I), Scenario s T r r' y m e := by
  obtain ⟨m, bill, cheap⟩ := h.posted
  have free := h.good.surplus_cheap h.hist (fun _ ht => h.rest_active ht) h.run
    (fun _ ht => h.amp ht)
  have cheap := cheap.add (h.error ok)
  refine ⟨m, (fun τ => s.tab N τ (r τ) (v τ) (v' τ)) - m +
    (fun τ => s.projectError N K τ (u τ)) + (fun τ => s.surplus N τ (r τ) (v τ)), h.good, h.hist,
    fun ht => h.rest_active ht, h.init_r, h.deriv, h.cont, h.agree, ?_, bill,
    fun ht => (cheap.raw ht).add (free.raw ht),
    fun ex => cheap.resp.add (free.resp ex)⟩
  filter_upwards [h.split, h.split_vel] with _ eq eq' t ht
  simp only [Pi.add_apply, Pi.sub_apply, Sys.tab, Sys.projectError, Sys.surplus,
    ← eq t ht, ← eq' t ht, sub_add_cancel, insertion, map_sub]
  abel

end Bootstrap

section

omit [Engine] [Fintype I]

public theorem InitialGain.start {x : Hy (FSeq 3 I)} (h : InitialGain x) :
    Ev (wnorm (vsob 0.505) x < R/N) := by
  obtain ⟨_, hl, hb⟩ := h
  fgrow [(hb.vsob_weak hl.le).norm, radius_large, radius_pos, Freq.huge.pos]

omit [Later] in
public theorem Active.start {x : Hy (FSeq 3 I)} (h : Active x) :
    Ev (wnorm (vsob 10000) x < N ^ (10002 : ℝ)) := by
  have g := (h 10000).norm
  rw [Nat.cast_ofNat] at g
  fgrow [g, Freq.large, Freq.huge.pos]

end

/-- Bootstrap improvement, used on a prefix up to a hypothetical exit. -/
public theorem Bootstrap.improve
    [VertexAPI] [RawAPI] [PassAPI] [EnergyAPI] [GalAPI] [ResidualAPI]
    {K T : Hy ℝ} {u r r' y : Hy (ℝ → FSeq 3 I)} {v v' : Hy (ℝ → Piece → FSeq 3 I)}
    (h : Bootstrap s K T u r r' y v v') (ok : ProjectOK s) :
    Ev (∀ t ∈ Icc 0 T, Improved N (u t) (s.gal K t (u t)) (r t) (y t)) := by
  obtain ⟨_, _, q⟩ := h.exists_scenario ok
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  have hv : Ev (wnorm (vsob 10000) (s.gal K t (u t)) < N ^ (10002 : ℝ)) := by
    have g := (EnergyAPI.top h.good h.setup ht 10000).2.norm
    rw [Nat.cast_ofNat, show (10000 : ℕ) + 1 = 10001 by norm_num] at g
    fgrow [g, Freq.large, Freq.huge.pos]
  have aux {a b : Hy ℝ} (l : sharp.Little a b) (p : Ev (0 < b)) : Ev (a < b) := by
    rcases l with g|g <;> fgrow [g,p]
  exact filter_all _i => ⟨¡((h.active ht).start), ¡hv,
    ¡(aux (q.improve_rest ht).norm (by fgrow [radius_pos, Freq.huge.pos])),
    ¡(aux (q.improve_deriv ht).norm (by fgrow [radius_pos, Freq.huge.pos]))⟩

end

open Micro Ultra Set Filter
open scoped Topology FastInstances

variable {I : Type} {X : Indices}

/-! ## Galerkin limit

The top estimate is uniform as we remove the cutoff. The resulting
trajectories are compact for weak convergence. We retain proximity to
one Galerkin trajectory; we will use it to transfer the moment estimates.
-/

/-- A trajectory at full time with a crude uniform bound. -/
public structure FullGal (s : Sys I X) (N K : ℝ) (w : FSeq 3 I)
    (u : ℝ → FSeq 3 I) : Prop extends GalSolution s K 1 u where
  init : u 0 = lpLow K w
  pos {t} : t ∈ Icc 0 1 → Ball (vsob 20) (u t) (N ^ (10002 : ℝ))
  vel {t} : t ∈ Icc 0 1 → Ball (vsob 20) (s.gal K t (u t)) (N ^ (10002 : ℝ))

/-- The solution inherits uniform Galerkin Sobolev bounds
(in particular, for smoothness at any fixed index of a family). -/
@[expose] public def InheritsGal (s : Sys I X) (N : ℝ) (w : FSeq 3 I)
    (v : ℝ → FSeq 3 I) : Prop :=
  ∀ t ∈ Icc 0 1, ∀ j r : ℝ,
    (∀ K, N ^ 3 ≤ K → ∀ z, FullGal s N K w z → Ball (vsob j) (z t) r) →
      Ball (vsob j) (v t) r

section Ordinary

private structure GalLimit (s : Sys I X) (M : ℝ) (w : FSeq 3 I)
    (u : ℝ → ℝ → FSeq 3 I) (v : ℝ → FSeq 3 I) : Prop where
  init : v 0 = w
  real {t} : t ∈ Icc 0 1 → vflipConj (v t) = v t
  deriv : PathDerivOn (Icc 0 1) v (fun t => s.F t (v t))
  inherit_ball {t} (ht : t ∈ Icc 0 1) (j r : ℝ) :
    (∀ K, M ≤ K → Ball (vsob j) (u K t) r) → Ball (vsob j) (v t) r
  close {ε : ℝ} : 0 < ε → ∃ K, M ≤ K ∧ ∀ t ∈ Icc 0 1, Ball (vsob 4) (v t - u K t) ε

variable {A : Type} {l : Filter A}

private theorem tendsto_low {K : A → ℝ} {f : A → FSeq 3 I} {x : FSeq 3 I}
    (hk : Tendsto K l atTop) (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => lpLow (K i) (f i)) l (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun k => (tendsto_pi_nhds.mp hf k).congr' ?_
  filter_upwards [hk.eventually (eventually_ge_atTop (brk (freq k.1)))] with i hi
  exact (lpLow_eqOn ((brk_pos _).trans_le hi) _ hi).symm

private theorem together {S : Set ℝ} (hc : IsCompact S) {P : A → ℝ → Prop}
    (h : ∀ t ∈ S, ∀ᶠ p in l ×ˢ 𝓝[S] t, P p.1 p.2) :
    ∀ᶠ i in l, ∀ t ∈ S, P i t := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc
  have g : ∀ᶠ p in l ×ˢ 𝓝ˢ (univ : Set S), P p.1 p.2 :=
    isCompact_univ.mem_prod_nhdsSet_of_forall (fun t _ =>
      ((tendsto_id (x := l)).prodMap (show Tendsto Subtype.val (𝓝 t) (𝓝[S] t) from
        tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.tendsto t,
          .of_forall Subtype.property⟩)).eventually (h t t.2))
  exact g.curry.mono fun _ hi t ht => hi.self_of_nhdsSet ⟨t, ht⟩ trivial

variable {s : Sys I X}

private theorem tendsto_gal (d : GalData s) {K : A → ℝ} (hk : Tendsto K l atTop)
    [l.NeBot] {t : A → ℝ} {t₀ : ℝ} (ht : Tendsto t l (𝓝 t₀))
    {x : A → FSeq 3 I} {x₀ : FSeq 3 I} (hx : Tendsto x l (𝓝 x₀))
    {r : ℝ} (hb : ∀ᶠ i in l, Ball (vsob 20) (x i) r) :
    Tendsto (fun i => s.gal (K i) (t i) (x i)) l (𝓝 (s.F t₀ x₀)) := by
  simp only [Sys.gal]
  refine tendsto_low hk ((d.F r (t₀, x₀) (show Ball _ _ _ from .of_tendsto hx hb)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht.prodMk_nhds (tendsto_low hk hx), ?_⟩))
  filter_upwards [hb] with i g
  simpa only [one_mul] using (lpLow_bd (K i) _).ap g

private theorem gal_limit [Finite I] (d : GalData s) {N M : ℝ}
    {w : FSeq 3 I} {u : ℝ → ℝ → FSeq 3 I}
    (h : ∀ K, M ≤ K → FullGal s N K w (u K)) :
    ∃ v, GalLimit s M w u v := by
  let l : Filter ℝ := (Ultrafilter.of (atTop : Filter ℝ))
  have lk : Tendsto id l atTop := tendsto_id.mono_right (Ultrafilter.of_le _)
  have high : ∀ᶠ K in l, M ≤ K := lk.eventually (eventually_ge_atTop _)
  have allu := high.mono h
  obtain ⟨v, hv⟩ : ∃ v : ℝ → FSeq 3 I, ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun K => u K t) l (𝓝 (v t)) := by
    suffices ∀ t, ∃ x, t ∈ Icc (0 : ℝ) 1 → Tendsto (fun K => u K t) l (𝓝 x) from
      Classical.skolem.mp this
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨x, _, hx⟩ := (isCompact_ball _ _).ultrafilter_le_nhds'
        ((Ultrafilter.of atTop).map (fun K => u K t)) (allu.mono fun _ g => g.pos ht)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun g => (ht g).elim⟩
  have deriv := allu.mono fun _ g => g.deriv
  have joint {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :=
    PathDerivOn.joint (convex_Icc ..) deriv
      (allu.mono fun _ g _ => g.vel) ht (hv _ ht)
  have couple {t : ℝ} : ∀ᶠ p in l ×ˢ 𝓝[Icc 0 1] t,
      Ball (vsob 20) (u p.1 p.2) (N ^ (10002 : ℝ)) := by
    filter_upwards [tendsto_fst.eventually allu, tendsto_snd.eventually self_mem_nhdsWithin]
      with p g m
    exact g.pos m
  have dlim : PathDerivOn (Icc 0 1) v (fun t => s.F t (v t)) := by
    refine PathDerivOn.of_joint (convex_Icc ..) deriv hv fun t ht => ?_
    have := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure ht)
    exact tendsto_gal d (lk.comp tendsto_fst) (tendsto_snd.mono_right nhdsWithin_le_nhds)
      (joint ht) couple
  refine ⟨v, ?_, ?_, dlim, ?_, ?_⟩
  · exact tendsto_nhds_unique (hv _ ⟨le_rfl, zero_le_one⟩)
      ((tendsto_low lk (tendsto_const_nhds (x := w))).congr'
        (allu.mono fun _ g => g.init.symm))
  · intro t ht
    have c : Continuous (vflipConj (I := I) (n := 3)) :=
      continuous_pi fun _ => Complex.conjCLE.continuous.comp (continuous_apply _)
    exact tendsto_nhds_unique ((c.tendsto _).comp (hv _ ht))
      ((hv _ ht).congr' (allu.mono fun _ g => (g.real ht).symm))
  · exact fun ht _ _ g => Ball.of_tendsto (hv _ ht) (high.mono g)
  · intro ε ep
    have close : ∀ᶠ K in l, ∀ t ∈ Icc 0 1, Ball (vsob 4) (v t - u K t) ε := by
      refine together isCompact_Icc (fun t ht => ?_)
      have cv : Tendsto (fun p : ℝ × ℝ => v p.2) (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 (v t)) :=
        (dlim.continuousOn t ht).tendsto.comp tendsto_snd
      have cost : ∀ᶠ p in l ×ˢ 𝓝[Icc 0 1] t,
          Ball (vsob 20) (v p.2 - u p.1 p.2) (N ^ (10002 : ℝ) + N ^ (10002 : ℝ)) := by
        filter_upwards [couple, tendsto_snd.eventually self_mem_nhdsWithin] with p g m
        exact (Ball.of_tendsto (hv _ m) (allu.mono fun _ k => k.pos m)).sub g
      simpa only [sub_self, sub_zero] using (compactWt_vsob (show (4 : ℝ) < 20 by norm_num)).tendsto
        (cv.sub (joint ht)) cost _ ep
    exact (high.and close).exists

end Ordinary

variable [Engine] [Fintype I] [Freq]
open Freq (N)

/-- Remove the Galerkin cutoff. Starting from trajectories chosen internally,
one for every cutoff, get a solution at infinity *and* a cutoff sufficient for
the subsequent use of the moments calculation. -/
public theorem Good.gal_limit [GalAPI]
    {s : Hy (Sys I X)} (hs : Good s) {w : Hy (FSeq 3 I)}
    {u : Hy (ℝ → ℝ → FSeq 3 I)}
    (full : Ev (∀ K, N ^ 3 ≤ K → FullGal s N K w (u K)))
    (prof : ∀ K : Hy ℝ, Ev (N ^ 3 ≤ K) →
      ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) → Profile (u K t)) :
    ∃ v : Hy (ℝ → FSeq 3 I), Ev (v 0 = w) ∧ Solution s v ∧ Ev (InheritsGal s N w v) ∧
    ∃ K : Hy ℝ, Ev (N ^ 3 ≤ K) ∧
      Ev (∀ t ∈ Icc 0 1, Ball (vsob 4) (v t - u K t) ((N^3)⁻¹)) := by
  obtain ⟨v, lim⟩ := ev_exists.mp (filter_all _i => Rf.gal_limit ¡hs.galData ¡full)
  obtain ⟨K, close⟩ := ev_exists.mp (filter_all _i =>
    (¡lim).close (inv_pos.mpr (pow_pos ¡Freq.huge.pos 3)))
  obtain ⟨big, close⟩ := ev_and.mp close
  have inheritGal : Ev (InheritsGal s N w v) := filter_all _i => fun _ ht _ _ h =>
    (¡lim).inherit_ball ht _ _ fun K hK => h K hK _ ((¡full) K hK)
  refine ⟨v, lim.mono GalLimit.init, ⟨lim.mono (fun g _ => g.real), ?_,
    lim.mono GalLimit.deriv⟩, inheritGal, K, big, close⟩
  intro t ht
  have act : Active (v t) := by
    intro j
    obtain ⟨r, price, _, hr⟩ := (wg_evValid (vsob j)).uniform_const (fun k => N ^ 3 ≤ k)
      (fun k => u k t) (N ^ j) (fun k hk => (prof k hk t ht).active j)
    exact ⟨r, filter_all _i => (¡lim).inherit_ball ¡ht j r ¡hr, price⟩
  have uk := prof K big t ht
  have diff : Profile (v t - u K t) := .of_low (act.sub uk.active)
    (((RBall.of_ball (filter_all _i => (¡close) _ ¡ht)).vsob_weak (by norm_num)).trans
      (by fgrow [Freq.huge.one_lt]))
  simpa only [sub_add_cancel] using diff.add uk

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsPitch
public import Mathlib.Basic.Real.Sign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsConormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsCorners
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.PastActionAPIConePane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
import Mathlib.Analysis.PSeries

/-!
# Temporal stripes and seam cutters for leakage analysis

This proves the pitch contract and tools for wave filtering
and the plateau comparison.

One use of finite temporal period is particularly helpful here.
A rough operator has all its temporal-frequency commutators under
control. This lets us cut the **matrix itself** sharply to a
temporal stripe. By summing over time harmonics and using that the
period is at most polynomial we can cut with negligible operator
error. (All negligibility here is in the coarse scale of the reversal.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Plateau

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FilterAll Ultra.Auction

section
open Ultra Micro RM Years

variable {I J K : Type}

section
variable [Period]

/-- Temporal matrix stripe truncation. -/
def shear (d : ℝ) (T : COp I J) : COp I J :=
  ⟨fun j i => if |tau j.1.1 - tau i.1.1| ≤ d then T.get j i else 0⟩

/-- Iterated commutator multiplier. -/
def shearAd (n : ℕ) (T : COp I J) : COp I J :=
  ⟨fun j i => Complex.ofReal ((tau i.1.1 - tau j.1.1)^n) * T.get j i⟩

variable {T : COp I J} {d C : ℝ} {w : Wt (CIdx × I)} {z : Wt (CIdx × J)}

/-- Cutting away from temporal diagonal gains to all orders. We pay
a crude polynomial loss in the period. -/
theorem shear_tail (n : ℕ) (hd : 0 < d) (hb : MBd w z (shearAd (n+2) T) C) :
    MBd w z (T - shear d T)
      ((C * (d ^ n)⁻¹ * Period.rad^2) * ∑' k : ℤ, 1 / (k:ℝ)^2) := by
  have hc := hb.bd.nonneg
  have hs : Summable fun k : ℤ => 1 / (k:ℝ)^2 :=
    Real.summable_one_div_int_pow.mpr (by decide)
  apply MBd.of_test
  refine TestBd.of_parts (p := fun i => i.1.1) (q := fun j => j.1.1) ((Schur.sub
    (fun k : ℤ => show 0 ≤ 1 / (k:ℝ)^2 by positivity)
    (fun p => hs.sum_le_tsum p (by intros; positivity))).mul (by positivity)) ?_
  intro l k
  by_cases h : |tau l - tau k| ≤ d
  · refine (testBd_tile_zero ?_).mono (by positivity)
    rintro j i rfl rfl
    rw [MatOp.mat_run, MatOp.sub_get]
    simp only [shear, ite_eq_left h, sub_self]
  have hd' : d ≤ |tau k - tau l| := by rw [abs_sub_comm]; exact le_of_not_ge h
  have hk := abs_pos.mp (hd.trans_le hd')
  refine (((hb.bd.test.tile (fun i => i.1.1) (fun j => j.1.1) l k).smul
    (Complex.ofReal (((tau k - tau l)^(n+2))⁻¹))).congr ?_).mono ?_
  · intro j i
    rw [mat_smul, mat_tile, mat_tile, MatOp.mat_run, MatOp.mat_run]
    split
    · rename_i hf
      obtain ⟨rfl, rfl⟩ := hf
      rw [MatOp.sub_get]
      simp only [shearAd, shear, ite_eq_right h, sub_zero]
      rw [Complex.ofReal_inv, inv_mul_cancel_left₀]
      exact_mod_cast pow_ne_zero _ hk
    · simp
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_pow, pow_add, mul_inv,
      sq_abs]
    have dt : tau k - tau l = ((l-k:ℤ) : ℝ) / Period.rad := by
      simp only [tau, Int.cast_sub]; ring
    rw [show ((tau k - tau l)^2)⁻¹ = Period.rad^2 * (1 / ((l-k:ℤ):ℝ)^2) by
      rw [dt, div_pow, inv_div]; ring]
    calc
      _ ≤ (d ^ n)⁻¹ * (Period.rad^2 * (1 / ((l-k:ℤ):ℝ)^2)) * C := by gcongr
      _ = _ := by ring

end

theorem ap_survives {T : MatOp I J} {x : Arr I} {j : J}
    (h : T x j ≠ 0) : ∃ i, T.get j i ≠ 0 ∧ x i ≠ 0 := by
  by_contra! hn
  apply h (T.produces j x 0 ?_)
  convert hasSum_zero (α := ℂ) using 1
  funext i
  by_cases hi : T.get j i = 0
  · rw [hi, zero_mul]
  · rw [hn i hi, mul_zero]

theorem mul_survives {T : MatOp J K} {S : MatOp I J} {k i}
    (h : (T ⊚ S).get k i ≠ 0) : ∃ j, T.get k j ≠ 0 ∧ S.get j i ≠ 0 := by
  rw [MatOp.mul_get] at h
  exact ap_survives h

section
variable [Fintype I] [Fintype J] [RoughAPI] [HPeriod]

theorem rough_shearAd {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane} {X : Hy (COp I J)}
    (h : Rough b A m i j X) (n : ℕ) : Rough b A m i j (shearAd n X) := by
  induction n with
  | zero =>
    refine h.congr (.of_forall ?_)
    intro
    ext q p
    simp only [shearAd, pow_zero, Complex.ofReal_one, one_mul]
  | succ n ih =>
    have hb := ih.comm_momOp (coeff_frameV 0)
      (.of_forall (show IsTangent (frameV 0) from isTangent_omegaV .time))
    simp only [one_mul] at hb
    refine hb.congr (.of_forall ?_)
    intro
    ext q p
    rw [momOp_frameV, momOp_frameV, frameOp_zero, frameOp_zero, MatOp.smul_mul,
      MatOp.mul_smul, MatOp.sub_get, MatOp.smul_get, MatOp.smul_get, MatOp.diag_mul_get,
      MatOp.mul_diag_get]
    simp only [smul_eq_mul]
    simp only [shearAd, pow_succ, Complex.ofReal_mul, Complex.ofReal_sub]
    linear_combination - ((tau p.1.1 : ℂ) - tau q.1.1) *
      (Complex.ofReal ((tau p.1.1 - tau q.1.1)^n)) * X.get q p * Complex.I_sq

end

section
variable [Request] [Design] [Scene]

/-- Support in a temporal stripe (exact), of width p up to subpower slack. -/
def Stripe (p : Hy ℝ) (T : Hy (COp I J)) : Prop :=
  ∃ d : Hy ℝ, d ≲[faint] p ∧
    Ev (∀ j i, T.get j i ≠ 0 → |tau j.1.1 - tau i.1.1| ≤ d)

/-- Stripe-supported up to negligible error, specified mapping norm. -/
structure Flank (p : Hy ℝ) (w : Hy (Wt (CIdx × I))) (z : Hy (Wt (CIdx × J)))
    (T : Hy (COp I J)) : Prop where
  bound : OMB coarse w z T 1
  approx : ∃ S : Hy (COp I J), Stripe p S ∧ RMB coarse.Little w z (T - S) 1

variable {p q : Hy ℝ} {T S : Hy (COp I J)} {U : Hy (COp J K)}
variable {w : Hy (Wt (CIdx × I))} {z : Hy (Wt (CIdx × J))} {v : Hy (Wt (CIdx × K))}

theorem Stripe.add (h : Stripe p T) (g : Stripe p S) : Stripe p (T + S) := by
  obtain ⟨d, hd, h⟩ := h
  obtain ⟨e, he, g⟩ := g
  refine ⟨|d|+|e|, by aprice [hd, he], ?_⟩
  filter_upwards [h, g] with _ ht hs j i ha
  by_cases hz : T.get j i ≠ 0
  · exact le_add_of_le_of_nonneg ((ht j i hz).trans (le_abs_self _)) (abs_nonneg _)
  · rw [MatOp.add_get, not_not.mp hz, zero_add] at ha
    exact le_add_of_nonneg_of_le (abs_nonneg _) ((hs j i ha).trans (le_abs_self _))

theorem Stripe.mul (h : Stripe p U) (g : Stripe p T) : Stripe p (U ⊚ T) := by
  obtain ⟨d, hd, h⟩ := h
  obtain ⟨e, he, g⟩ := g
  refine ⟨d+e, by aprice [hd, he], ?_⟩
  filter_upwards [h, g] with _ hu ht k i ha
  obtain ⟨j, hj, hi⟩ := mul_survives ha
  exact (abs_sub_le ..).trans (add_le_add (hu _ _ hj) (ht _ _ hi))

theorem Stripe.flank (h : Stripe p T) (g : OMB coarse w z T 1) : Flank p w z T :=
  ⟨g, _, h, by simp only [sub_self]; exact RMB.zero⟩

namespace Flank

theorem add (h : Flank p w z T) (g : Flank p w z S) : Flank p w z (T + S) := by
  obtain ⟨a, ha, ea⟩ := h.approx
  obtain ⟨b, hb, eb⟩ := g.approx
  refine ⟨h.bound.add g.bound, _, ha.add hb, (ea.add eb).congr (.of_forall ?_)⟩
  intro; abel

theorem mul (h : Flank p z v U) (g : Flank p w z T) : Flank p w v (U ⊚ T) := by
  obtain ⟨a, ha, ea⟩ := h.approx
  obtain ⟨b, hb, eb⟩ := g.approx
  have ba : OMB coarse z v a 1 := by
    simpa using h.bound.sub ea.bound
  refine ⟨by simpa using h.bound.mul g.bound, _, ha.mul hb, ?_⟩
  simpa [MatOp.sub_mul, MatOp.mul_sub] using (ea.mul g.bound).add (ba.mul_right eb)

theorem congr (h : Flank p w z T) (e : Ev (T = S)) : Flank p w z S := by
  obtain ⟨a, ha, ea⟩ := h.approx
  exact ⟨h.bound.congr e, a, ha, ea.congr (e.mono fun he => by rw [he])⟩

theorem mono (h : Flank p w z T) (he : p ≲[faint] q) : Flank q w z T :=
  let ⟨a, ⟨d, hd, ha⟩, ea⟩ := h.approx
  ⟨h.bound, a, ⟨d, hd.trans he, ha⟩, ea⟩

private theorem rad_bound : Period.rad ≲[coarse] 1 := by
  change Yradius ≲[coarse] 1
  unfold Yradius
  exact (Budget.bound_one _).mpr ⟨1, .const _, by price []⟩

theorem of_ad (hp : 1 ≺[faint] p)
    {A : Hy ℝ} (hA : A ≲[coarse] 1)
    (h : ∀ n : ℕ, OMB faint w z (shearAd n T) A) :
    Flank p w z T := by
  refine ⟨?_, shear |p| T, ⟨|p|, by aprice [], .of_forall ?_⟩, ?_⟩
  · refine (((h 0).mono (Budget.subpow_le_poly ..)).trans hA).congr (.of_forall ?_)
    intro
    ext q r
    simp only [shearAd, pow_zero, Complex.ofReal_one, one_mul]
  · intro _ j i hji
    by_contra hn
    exact hji (ite_eq_right hn)
  · have ht (n : ℕ) : OMB faint w z (T - shear |p| T)
        ((|p|⁻¹) ^ n * (A * Period.rad ^ 2)) := by
      obtain ⟨C, hb, hc⟩ := h (n+2)
      exact ⟨_, (hp.nz.and hb).mono (fun e => shear_tail n (abs_pos.mpr e.1) e.2),
        by aprice [hc]⟩
    exact RMB.iff.mpr ⟨(ht 0).maps, (Budget.decay (δ := |p|⁻¹) (A := A * Period.rad ^ 2)
      (by aprice [hp]) (by aprice [rad_bound, hA])
      (fun n => (RMB.iff.mp (ht n)).2)).little⟩

variable [Fintype I] [Fintype J] [RoughAPI]

theorem of_rough {A : Hy ℝ} {m s t : ℝ} {i j : Lane}
    (hp : 1 ≺[faint] p) (hA : A ≲[coarse] 1)
    (h : Rough faint A m i j T) (hs : t + m ≤ s) :
    Flank p (i.wt s) (j.wt t) T :=
  of_ad hp hA (fun n => (rough_shearAd h n).shift.omb hs)

end Flank

omit [Request] [Design] [Scene] in
private theorem ballMid {w : Wt I} {x : Arr I} {a b : ℝ}
    (ha : Ball 1 x a) (hb : Ball (w*w) x b) :
    Ball w x (Real.sqrt (a*b)) := by
  refine ⟨Real.sqrt_nonneg _, fun s => ?_⟩
  rw [Real.sq_sqrt (mul_nonneg ha.nonneg hb.nonneg)]
  refine le_trans ?_ (le_trans (Real.sum_mul_le_sqrt_mul_sqrt s _ _)
    (mul_le_mul (ha.sqrt_le s) (hb.sqrt_le s) (Real.sqrt_nonneg _) ha.nonneg))
  apply le_of_eq
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Wt.one_apply, Wt.mul_apply]
  ring

variable {x : Hy (CField I)}

theorem mootMid (ha : Moot x) (hb : OBall coarse (w*w) x 1) :
    RBall coarse.Little w x 1 := by
  obtain ⟨a, ha, h⟩ := ha
  obtain ⟨b, hb, g⟩ := hb
  exact ⟨_, (ha.and hb).mono (fun e => ballMid e.1 e.2), by aprice [h, g]⟩

/-- Transfer negligible frequency windows. We only need extra
regularity when the operator would cost derivatives. -/
theorem Flank.move {t : Hy (Set (CIdx × J))}
    (h : Flank p w 1 T) (hx : OBall coarse w x 1) (hx' : OBall coarse (w*w) x 1)
    (hg : ∀ d : Hy ℝ, d ≲[faint] p → ∃ s : Hy (Set (CIdx × I)),
      Moot (projOp s x) ∧ Ev (∀ j i, |tau j.1.1 - tau i.1.1| ≤ d → j ∈ t → i ∈ s)) :
    Moot (projOp t (T x)) := by
  obtain ⟨S, ⟨d, hd, hS⟩, he⟩ := h.approx
  obtain ⟨s, ha, hg⟩ := hg d hd
  have h₁ : Moot (T (projOp s x)) := by
    simpa using h.bound.rbd.ap_right (mootMid ha (hx'.proj s))
  have h₂ : Moot ((T - S) (x - projOp s x)) := by
    simpa using he.ap (hx.sub (hx.proj s))
  refine (((h₁.add h₂).proj t).congr ?_)
  filter_upwards [hS, hg] with _ hS hg
  rw [MatOp.sub_ap, MatOp.ap_sub, ← add_sub_assoc, add_sub_cancel, map_sub, sub_eq_self]
  funext j
  by_cases hj : j ∈ t
  · rw [projOp_mem _ hj]
    by_contra hn
    obtain ⟨i, hji, hi⟩ := ap_survives hn
    exact hi (by rw [Pi.sub_apply, projOp_mem _ (hg j i (hS j i hji) hj), sub_self])
  · exact projOp_notMem _ hj

theorem Flank.dim (h : Flank p w 1 T) (hp : p ≲[faint] q)
    (hx : OBall coarse w x 1) (hx' : OBall coarse (w*w) x 1) (ha : Dim q x) :
    Dim q (T x) := by
  intro s hs
  refine h.move hx hx' ?_
  intro d hd
  refine ⟨_, ha (s/2) (by aprice [hs]), ?_⟩
  have hd' : Ev (d ≤ |s| / 2) := by aprice [hd, hp, hs]
  filter_upwards [hd'] with _ hd j i hji hj

  calc
    _ = |s|/2 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    _ ≤ |tau j.1.1| - |tau j.1.1 - tau i.1.1| := by linarith
    _ ≤ _ := by simpa using abs_sub_abs_le_abs_sub (tau j.1.1) (tau j.1.1 - tau i.1.1)

theorem Flank.loud (h : Flank p w 1 T) (hp : p ≺[faint] q)
    (hx : OBall coarse w x 1) (hx' : OBall coarse (w*w) x 1) (ha : Loud q x) :
    Loud q (T x) := by
  intro s hs
  refine h.move hx hx' ?_
  intro d hd
  refine ⟨_, ha (|s|+d) (by aprice [hs, hp, hd]), .of_forall ?_⟩
  intro _ j i hji hj
  simp only [Set.mem_ofPred_eq] at hj ⊢
  calc
    _ ≤ |tau j.1.1| + |tau j.1.1 - tau i.1.1| := by
      simpa using abs_sub (tau j.1.1) (tau j.1.1 - tau i.1.1)
    _ ≤ |s| + d := add_le_add hj hji
    _ ≤ _ := le_abs_self _

/-- Sign of the temporal frequency, odd also at zero. -/
def chirp [Period] : COp I I :=
  MatOp.diag fun p => Real.sign (tau p.1.1)

theorem omb_chirp {b : Budget} : OMB b w w chirp 1 :=
  RMB.of_mbd (.of_forall (MBd.diag zero_le_one fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (w.nonneg i)
    rcases lt_trichotomy (tau i.1.1) 0 with h|h|h
    · simp [Real.sign_of_neg h]
    · simp [h]
    · simp [Real.sign_of_pos h]))

omit [Request] [Design] [Scene] in
private theorem sign_across {s t d : ℝ} (h : |s - t| ≤ d) (g : |d| < |t|) :
    Real.sign s = Real.sign t := by
  have h' := (h.trans (le_abs_self _)).trans_lt g
  rcases le_or_gt t 0 with ht | ht
  · rw [abs_of_nonpos ht] at h'
    rw [Real.sign_of_neg, Real.sign_of_neg]
    · exact neg_pos.mp ((abs_nonneg _).trans_lt h')
    · linarith [le_abs_self (s - t)]
  · rw [abs_of_pos ht] at h'
    rw [Real.sign_of_pos (by linarith [neg_le_abs (s - t)]), Real.sign_of_pos ht]

theorem Flank.chirp_comm (h : Flank p w 1 T) (hp : p ≺[faint] q)
    (hx : OBall coarse w x 1) (hx' : OBall coarse (w*w) x 1) (ha : Loud q x) :
    Moot (T (chirp x) - chirp (T x)) := by
  suffices Moot ((T ⊚ chirp - chirp ⊚ T) x) by
    simpa only [MatOp.sub_ap, chirp, MatOp.diag_mul_ap, MatOp.mul_diag_ap] using this
  obtain ⟨S, ⟨d, hd, hS⟩, he⟩ := h.approx
  let s : Hy (Set (CIdx × I)) := {i | |tau i.1.1| ≤ |d|}
  have hs : Moot (projOp s x) := ha d (by aprice [hd, hp])
  have h₁ : Moot ((T ⊚ chirp - chirp ⊚ T) (projOp s x)) := by
    have hb := (h.bound.mul omb_chirp).sub (omb_chirp.mul h.bound)
    simpa using hb.rbd.ap_right (mootMid hs (hx'.proj s))
  have h₂ : Moot (((T ⊚ chirp - chirp ⊚ T) - (S ⊚ chirp - chirp ⊚ S)) (x - projOp s x)) := by
    have hb := (he.mul omb_chirp).sub (omb_chirp.mul_right he)
    simp only [MatOp.mul_sub, MatOp.sub_mul] at hb
    have hb' : RMB coarse.Little w 1
        ((T ⊚ chirp - chirp ⊚ T) - (S ⊚ chirp - chirp ⊚ S)) (1*1) :=
      hb.congr (.of_forall (by intro; abel))
    simpa using hb'.ap (hx.sub (hx.proj s))
  refine (h₁.add h₂).congr ?_
  filter_upwards [hS] with _ hS
  rw [MatOp.sub_ap _ (S ⊚ chirp - _), MatOp.ap_sub, ← add_sub_assoc, add_sub_cancel, sub_eq_self]
  funext j
  by_contra hn
  obtain ⟨i, hji, hi⟩ := ap_survives hn
  have hni : i ∉ s := fun h => hi (by rw [Pi.sub_apply, projOp_mem _ h, sub_self])
  apply hji
  rw [MatOp.sub_get, chirp, chirp, MatOp.diag_mul_get, MatOp.mul_diag_get]
  by_cases he : S.get j i = 0
  · rw [he, zero_mul, mul_zero, sub_self]
  · rw [sign_across (hS j i he) (lt_of_not_ge hni), mul_comm, sub_self]

/-- Negative-order temporal cost on a loud field is inherited at
the operator's advertised (non-negligible) L² price. -/
theorem Flank.loud_cost {s : ℝ} (hs : s ≤ 0)
    (h : Flank p 1 1 T) (hp : p ≺[faint] q)
    (hx : OBall coarse 1 x 1) (ha : Loud q x)
    {A B : Hy ℝ} (hT : OMB faint 1 1 T A) (hb : OBall faint (temp s) x B)
    (hA : 1 ≲[coarse] A) (hAB : 1 ≲[coarse] A*B) :
    OBall faint (temp s) (T x) (A*B) := by
  obtain ⟨S, ⟨d, hd, hS⟩, he⟩ := h.approx
  have hbS : OMB faint 1 1 S A := by
    have he' : OMB faint 1 1 (T-S) A := by
      obtain ⟨c, hc, h₀⟩ := he
      exact ⟨_, hc, by aprice [h₀, hA]⟩
    simpa using hT.sub he'
  let t : Hy (Set (CIdx × I)) := {i | |tau i.1.1| ≤ |2*d|}
  have hmain : OMB faint (temp s) (temp s) (S ⊚ MatOp.proj tᶜ) A := by
    simpa using (hbS.mul (RMB.proj _ (tᶜ))).change (d := 1) (w' := temp s) (z' := temp s)
      (fun j i hn => by
        have hp' : Ev (|tau j.1.1 - tau i.1.1| ≤ d ∧ |2*d| ≤ |tau i.1.1|) := by
          filter_upwards [hn, hS] with _ hn hS
          rw [MatOp.proj_eq, MatOp.mul_diag_get, mul_ne_zero_iff] at hn
          exact ⟨hS _ _ hn.1, le_of_not_ge (fun hi =>
            hn.2 (Set.indicator_of_notMem (show i ∉ tᶜ from Set.notMem_compl_iff.mpr hi) _))⟩
        simp only [temp_apply, tlam, br, Wt.one_apply]
        have hsame : tau j.1.1 ≐ tau i.1.1 := by aprice [hp']
        aprice [hsame])
  have he₁ : Moot ((T - S) x) := by simpa using he.ap hx
  have he₂ : Moot (S (projOp t x)) := by
    have hbS' : OMB coarse 1 1 S 1 := by simpa using h.bound.sub he.bound
    simpa only [one_mul] using hbS'.rbd.ap_right (ha (2*d) (by aprice [hp, hd]))
  have he₃ : OBall faint (temp s) ((T-S) x + S (projOp t x)) (A*B) := by
    have hn : Ev (temp s ≤ (1 : Wt (CIdx × J))) := .of_forall
      (fun i => Real.rpow_le_one_of_one_le_of_nonpos (one_le_tlam i.1.1) hs)
    obtain ⟨c, hc, h₀⟩ := (he₁.add he₂).wmono_ev hn
    exact ⟨_, hc, by aprice [h₀, hAB]⟩
  refine ((hmain.ap hb).add he₃).congr (.of_forall ?_)
  intro
  rw [MatOp.sub_ap, MatOp.proj_eq, MatOp.mul_diag_ap, ←MatOp.proj_eq, MatOp.run_proj]
  rw [show projOp tᶜ x = x - projOp t x by
      funext i
      by_cases hi : i ∈ t <;> simp [projOp_apply, hi], MatOp.ap_sub]
  abel

theorem pitch_middle (hp : p ≺[faint] q) (hq : 1 ≺[faint] q) :
    ∃ s : Hy ℝ, p ≲[faint] s ∧ 1 ≺[faint] s ∧ s ≺[faint] q ∧ p ≺[faint] s := by
  refine ⟨Real.sqrt ((1+|p|)*|q|), ?_, ?_, ?_, ?_⟩ <;> aprice [hp, hq]

theorem dim_loud (hp : p ≺[faint] q) (hq : 1 ≺[faint] q)
    (hd : Dim p x) (hl : Loud q x) : Moot x := by
  obtain ⟨s, _, _, hs, hp⟩ := pitch_middle hp hq
  refine ((hl _ hs).add ((hd _ hp).proj {p | |s| < |tau p.1.1|})).congr (.of_forall ?_)
  intro
  funext i
  rcases le_or_gt |tau i.1.1| |s| with h|h
  · simp [projOp_apply, h, not_lt_of_ge h]
  · simp [projOp_apply, h, h.le, not_le_of_gt h]

theorem Stripe.diag (d : Hy (CField I)) : Stripe p (MatOp.diag d) := by
  classical
  refine ⟨0, by aprice [], .of_forall ?_⟩
  intro _ j i h
  by_cases hj : j = i
  · simp [hj]
  · simp [MatOp.diag_get, hj] at h

theorem Flank.dim₀ (h : Flank p 1 1 T) (hp : p ≲[faint] q)
    (hx : OBall coarse 1 x 1) (ha : Dim q x) :
    Dim q (T x) :=
  h.dim hp hx (by simpa only [one_mul]) ha

theorem Flank.loud₀ (h : Flank p 1 1 T) (hp : p ≺[faint] q)
    (hx : OBall coarse 1 x 1) (ha : Loud q x) :
    Loud q (T x) :=
  h.loud hp hx (by simpa only [one_mul]) ha

theorem Flank.chirp_comm₀ (h : Flank p 1 1 T) (hp : p ≺[faint] q)
    (hx : OBall coarse 1 x 1) (ha : Loud q x) :
    Moot (T (chirp x) - chirp (T x)) :=
  h.chirp_comm hp hx (by simpa only [one_mul]) ha

end
section
variable [Period]

omit [Period] in
theorem dag_diag_real (d : I → ℝ) :
    (MatOp.diag fun i => Complex.ofReal (d i))† = MatOp.diag fun i => d i := by
  rw [MatOp.dag_diag]
  congr 1; funext; simp

theorem cbar_chirp [Swap I] (x : CField I) : cbar (chirp x) = -chirp (cbar x) := by
  funext i
  simp only [cbar_apply, barOp_apply, chirp, MatOp.diag_ap, Pi.neg_apply,
    tau_neg, Real.sign_neg, map_mul, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]
  ring

theorem cbra_chirp [Swap I] (x y : CField I) :
    cbra (chirp x) y = -cbra x (chirp y) := by
  rw [cbra, cbra, cbar_chirp, pair_neg_left, chirp, MatOp.pair_diag, dag_diag_real]

variable [RoughAPI] [Fintype I]

private theorem words_time (l : List Omega) {j i : CIdx × I}
    (h : (wordsOp (l.map omegaOp)).get j i ≠ 0) : j.1.1 = i.1.1 := by
  classical
  induction l generalizing j with
  | nil =>
    by_cases hj : j = i
    · rw [hj]
    · simp [MatOp.one_get, hj] at h
  | cons a l ih =>
    rw [List.map_cons, wordsOp_cons] at h
    obtain ⟨k, hj, hk⟩ := mul_survives h
    exact (omegaOp_band a hj).1.trans (ih hk)

theorem words_diag (l : List Omega) (d : ℤ → ℂ) (x : CField I) :
    wordsOp (l.map omegaOp) (MatOp.diag (fun i => d i.1.1) x) =
    MatOp.diag (fun i => d i.1.1) (wordsOp (l.map omegaOp) x) := by
  rw [←MatOp.mul_diag_ap, ←MatOp.diag_mul_ap]
  suffices wordsOp (l.map omegaOp) ⊚ MatOp.diag (I := CIdx × I) (fun i => d i.1.1) =
      MatOp.diag (fun i => d i.1.1) ⊚ wordsOp (l.map omegaOp) by rw [this]
  ext j i
  rw [MatOp.mul_diag_get, MatOp.diag_mul_get]
  by_cases h : (wordsOp (l.map omegaOp)).get j i = 0
  · rw [h, mul_zero, zero_mul]
  · rw [words_time l h, mul_comm]

end
section
variable [RoughAPI] [Fintype I] [HPeriod]
variable {b : Budget} {k : ℕ} {A : Hy ℝ} {x : Hy (CField I)}

theorem conorm_diag (d : Hy (ℤ → ℂ)) (h : OMB b 1 1
    (MatOp.diag (I := CIdx × I) fun i => d i.1.1) 1) (hx : Conorm x) :
    Conorm (MatOp.diag (fun i => d i.1.1) x) := by
  intro l
  simp only [words_diag]
  exact filter_all _ => (¡h.maps).ap ¡(hx l)

theorem motif_diag (d : Hy (ℤ → ℂ)) (h : OMB b 1 1
    (MatOp.diag (I := CIdx × I) fun i => d i.1.1) 1) (hx : MotifOver k b A x) :
    MotifOver k b A (MatOp.diag (fun i => d i.1.1) x) := by
  refine ⟨conorm_diag d h hx.conorm, fun l hl => ?_⟩
  simpa only [one_mul, words_diag] using h.ap (hx.bound l hl)

theorem motif_weight (hx : MotifOver k b A x) :
    MotifOver k b A (MatOp.weight (temp (-1)) x) := by
  simp only [MatOp.weight_eq, temp_apply]
  refine motif_diag (fun n => Complex.ofReal (tlam n ^ (-1 : ℝ))) ?_ hx
  exact RMB.of_mbd (.of_forall (MBd.diag zero_le_one fun i => by
    rw [Wt.one_apply, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h := one_le_tlam i.1.1
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)))

end
section
variable [Request] [Design] [Scene]
variable {w : Hy (Wt (CIdx × I))} {b : Budget} {k : ℕ} {A : Hy ℝ} {x : Hy (CField I)}

theorem flank_chirp (p : Hy ℝ) : Flank p w w chirp :=
  (Stripe.diag _).flank omb_chirp

theorem motif_chirp [RoughAPI] [Fintype I] (hx : MotifOver k b A x) :
    MotifOver k b A (chirp x) :=
  motif_diag (fun n => Real.sign (tau n)) omb_chirp hx

variable {q : Hy ℝ}

/-- Exact temporal exclusion with a power gap implies Dim. -/
theorem dim_exact (h : ∀ i : Hy (CIdx × I), Ev (x i ≠ 0) → tau i.1.1 ≲[faint] q) :
    Dim q x := by
  intro p hp
  refine RBall.zero.congr ?_
  simp only [funext_iff, ev_forall]
  intro i
  by_cases hi : Ev (x i = 0)
  · exact hi.mono fun e => by simp [projOp_apply, e]
  have hb : Ev (|tau i.1.1| < |p|) := by aprice [h i (ev_not.mpr hi), hp]
  exact hb.mono fun e => (projOp_notMem _ (show i ∉ {j | |p| ≤ |tau j.1.1|} from e.not_ge)).symm

theorem loud_exact (h : ∀ i : Hy (CIdx × I), Ev (x i ≠ 0) → q ≲[faint] tau i.1.1) :
    Loud q x := by
  intro p hp
  refine RBall.zero.congr ?_
  simp only [funext_iff, ev_forall]
  intro i
  by_cases hi : Ev (x i = 0)
  · exact hi.mono fun e => by simp [projOp_apply, e]
  have hb : Ev (|p| < |tau i.1.1|) := by aprice [h i (ev_not.mpr hi), hp]
  exact hb.mono fun e => (projOp_notMem _ (show i ∉ {j | |tau j.1.1| ≤ |p|} from e.not_ge)).symm

end

/-! ## Temporal cutters

The clear low-pass `lp` and the odd high-pass `hue` are the
individual temporal diagonals appearing between films in
`eclipse` and `twist` respectively. -/

def soft (s : ℝ) : ℂ := Real.smoothTransition (2 - s^2)
def tint (s t : ℝ) : ℂ :=
    (Real.smoothTransition (s-1) : ℂ) - Real.smoothTransition (t-1)

def lp [Period] (r : ℝ) : COp I I :=
  MatOp.diag fun i => soft (r⁻¹ * tau i.1.1)
def hue [Period] (r : ℝ) : COp I I :=
  MatOp.diag fun i => tint (r⁻¹ * tau i.1.1) (r⁻¹ * -tau i.1.1)

theorem dag_lp [Period] (r : ℝ) : (lp (I := I) r)† = lp r := dag_diag_real _

theorem dag_hue [Period] (r : ℝ) : (hue (I := I) r)† = hue r := by
  simp only [hue, tint, ← Complex.ofReal_sub]
  exact dag_diag_real _

theorem soft_high {s : ℝ} (hs : 2 ≤ |s|) : soft s = 0 := by
  rw [soft, Real.smoothTransition.zero_of_nonpos, Complex.ofReal_zero]
  linarith [pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hs 2, sq_abs s]

theorem soft_low {s : ℝ} (hs : |s| ≤ 1) : soft s = 1 := by
  rw [soft, Real.smoothTransition.one_of_one_le, Complex.ofReal_one]
  linarith [pow_le_pow_left₀ (abs_nonneg _) hs 2, sq_abs s]

theorem tint_high {r s : ℝ} (hr : 0 < r) (hs : 2 ≤ |r*s|) :
    tint (r*s) (r * -s) = Real.sign s := by
  rw [mul_neg, tint]
  rcases le_or_gt s 0 with h|h
  · rw [abs_of_nonpos (by exact mul_nonpos_of_nonneg_of_nonpos hr.le h)] at hs
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith),
      Real.sign_of_neg (lt_of_le_of_ne h (by rintro rfl; norm_num at hs))]
    simp
  · rw [abs_of_pos (mul_pos hr h)] at hs
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), Real.sign_of_pos h]
    simp

theorem tint_low {r s : ℝ} (hs : |r*s| ≤ 1) : tint (r*s) (r * -s) = 0 := by
  rw [abs_le] at hs
  rw [mul_neg, tint, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

private theorem ramp_bound (s : ℝ) : ‖(Real.smoothTransition s : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

variable [Request] [Design] [Scene]
variable {r q : Hy ℝ} {x : Hy (CField I)}
variable {w : Hy (Wt (CIdx × I))} {b : Budget} {k : ℕ} {A : Hy ℝ}

theorem omb_lp (r : Hy ℝ) : OMB b w w (lp r) 1 :=
  RMB.of_mbd (.of_forall (MBd.diag zero_le_one fun i =>
    (mul_comm ..).trans_le (mul_le_mul_of_nonneg_right (ramp_bound _) (w.nonneg i))))

theorem omb_hue (r : Hy ℝ) : OMB b w w (hue r) 1 :=
  ⟨1+1, .of_forall (MBd.diag (by norm_num) fun i =>
    (mul_comm ..).trans_le (mul_le_mul_of_nonneg_right
      ((norm_sub_le ..).trans (add_le_add (ramp_bound _) (ramp_bound _))) (w.nonneg i))),
    by aprice []⟩

theorem flank_lp (q r : Hy ℝ) : Flank q w w (lp r) :=
  (Stripe.diag _).flank (omb_lp r)

theorem conorm_lp [RoughAPI] [Fintype I] (r : Hy ℝ) (hx : Conorm x) :
    Conorm (lp r x) :=
  conorm_diag (fun k => soft (r⁻¹ * tau k)) (omb_lp (b := coarse) r) hx

theorem motif_lp [RoughAPI] [Fintype I] (r : Hy ℝ) (hx : MotifOver k b A x) :
    MotifOver k b A (lp r x) :=
  motif_diag (fun k => soft (r⁻¹ * tau k)) (omb_lp r) hx

theorem flank_hue (q r : Hy ℝ) : Flank q w w (hue r) :=
  (Stripe.diag _).flank (omb_hue r)

theorem conorm_hue [RoughAPI] [Fintype I] (r : Hy ℝ) (hx : Conorm x) :
    Conorm (hue r x) :=
  conorm_diag (fun k => tint (r⁻¹ * tau k) (r⁻¹ * -tau k)) (omb_hue (b := coarse) r) hx

theorem motif_hue [RoughAPI] [Fintype I] (r : Hy ℝ) (hx : MotifOver k b A x) :
    MotifOver k b A (hue r x) :=
  motif_diag (fun k => tint (r⁻¹ * tau k) (r⁻¹ * -tau k)) (omb_hue r) hx

theorem dim_lp (hr : Ev (0 < r)) : Dim r (lp r x) := by
  apply dim_exact
  intro i hi
  have h : Ev (|r⁻¹ * tau i.1.1| ≤ 2) := hi.mono fun hn =>
    le_of_not_ge (fun ht => hn (by rw [lp, MatOp.diag_ap, soft_high ht, zero_mul]))
  aprice [h, hr]

theorem dim_hue (hr : Ev (0 < r)) : Dim r (hue r x - chirp x) := by
  apply dim_exact
  intro i hi
  have h : Ev (|r⁻¹ * tau i.1.1| ≤ 2) := by
    filter_upwards [hr, hi] with _ hp hn
    exact le_of_not_ge (fun ht => hn (by rw [Pi.sub_apply, hue, chirp,
      MatOp.diag_ap, MatOp.diag_ap, tint_high (inv_pos.mpr hp) ht, sub_self]))
  aprice [h, hr]

theorem loud_lp (r : Hy ℝ) : Loud r (x - lp r x) := by
  apply loud_exact
  intro i hi
  have h : Ev (1 ≤ |r⁻¹ * tau i.1.1|) := hi.mono fun hn =>
    le_of_not_ge (fun ht => hn (by
      rw [Pi.sub_apply, lp, MatOp.diag_ap, soft_low ht, one_mul, sub_self]))
  aprice [h]

theorem loud_hue (r : Hy ℝ) : Loud r (hue r x) := by
  apply loud_exact
  intro i hi
  have h : Ev (1 ≤ |r⁻¹ * tau i.1.1|) := hi.mono fun hn =>
    le_of_not_ge (fun ht => hn (by rw [hue, MatOp.diag_ap, tint_low ht, zero_mul]))
  aprice [h]

theorem low_lp (h : Dim q x) (hx : OBall coarse 1 x 1)
    (hr : 1 ≺[faint] r) (hq : q ≺[faint] r) : Moot (x - lp r x) :=
  dim_loud hq hr (h.sub ((flank_lp q r).dim₀ (.refl _) hx h)) (loud_lp r)

end

/-!
## Blending seam operators for leakage

The basic construction is a sum over time panes:

```
blend D = ∑ j, film j ⊚ D j ⊚ film j
```

The middle operator can vary by pane (in applications it is diagonal).
The two films would compose to the pane if not separated; in particular
blending respects the unit.

We prove boundedness and pitch-cutting criteria, simultaneously treating
the temporal cutter, full cutter, and sign variation. This proves the
pitch contract and part of the seam contract.
-/

section
open Ultra Micro RM Years Action

variable {I J : Type}

section
variable [Request] [Design] [Scene]
variable {s : Family (Finset Pane)} {u : Family (Pane → CField I)}
variable {b : Budget} {R : Hy ℝ → Hy ℝ → Prop} {q A : Hy ℝ} {w : Hy (Wt (CIdx × I))}

theorem pane_card (s : Family (Finset Pane)) (hp : Nat.cast paneCount ≲[b] 1) :
    Nat.cast s.card ≲[b] 1 := by
  have h : Ev (s.card ≤ paneCount) := .of_forall (by intro; simpa using Finset.card_le_univ s)
  aprice [h, hp]

theorem rball_panes [GRel R b] (hp : Nat.cast paneCount ≲[b] 1)
    (h : ∀ i : HPane, Ev (i ∈ s) → RBall R w (u i) A) :
    RBall R w (∑ i ∈ s, u i) A :=
  (RBall.hsum_const h).trans (by simpa only [one_mul] using (pane_card s hp).mul (.refl A))

theorem conorm_panes (h : ∀ i : HPane, Ev (i ∈ s) → Conorm (u i)) :
    Conorm (∑ i ∈ s, u i) := by
  intro l
  have he : Ev (∀ i ∈ s, Fits 1 (wordsOp (l.map omegaOp) (u i))) :=
    ev_forall'.mpr fun i => ev_imp.mpr fun hi => h i hi l
  simp only [map_sum]
  exact he.mono fun g => Fits.sum g

theorem motif_panes {k : ℕ} (hp : Nat.cast paneCount ≲[b] 1)
    (h : ∀ i : HPane, Ev (i ∈ s) → MotifOver k b A (u i)) :
    MotifOver k b A (∑ i ∈ s, u i) := by
  refine ⟨conorm_panes (fun i hi => (h i hi).conorm), fun l hl => ?_⟩
  simp only [map_sum]
  exact rball_panes hp (fun i hi => (h i hi).bound l hl)

theorem rmb_panes {z : Hy (Wt (CIdx × J))} {T : Family (Pane → COp I J)}
    [GRel R b] (hp : Nat.cast paneCount ≲[b] 1)
    (h : ∀ i : HPane, Ev (i ∈ s) → RMB R w z (T i) A) :
    RMB R w z (∑ i ∈ s, T i) A := by
  simp only [RMB, MatOp.run_sum]
  exact (RBd.hsum_const (fun i hi => (h i hi).rbd)).trans
    (by simpa only [one_mul] using (pane_card s hp).mul (.refl A))

variable [GalaxyAPI]

theorem moot_panes (h : ∀ i : HPane, Ev (i ∈ s) → Moot (u i)) :
    Moot (∑ i ∈ s, u i) :=
  rball_panes paneCount_coarse h

theorem dim_panes (h : ∀ i : HPane, Ev (i ∈ s) → Dim q (u i)) :
    Dim q (∑ i ∈ s, u i) := by
  intro r hr
  simp only [map_sum]
  exact moot_panes (fun i hi => h i hi r hr)

theorem loud_panes (h : ∀ i : HPane, Ev (i ∈ s) → Loud q (u i)) :
    Loud q (∑ i ∈ s, u i) := by
  intro r hr
  simp only [map_sum]
  exact moot_panes (fun i hi => h i hi r hr)

end

section
variable [Period]

def blend (D : Pane → COp I I) : COp I I :=
  ∑ j, film j ⊚ D j ⊚ film j

theorem blend_sub (D E : Pane → COp I I) :
    blend (fun j => D j - E j) = blend D - blend E := by
  simp only [blend, MatOp.mul_sub, MatOp.sub_mul, Finset.sum_sub_distrib]

variable [GalaxyAPI] [Fintype I]

theorem blend_one : blend (I := I) (fun _ => 1) = 1 := by
  simp only [blend, MatOp.one_mul, film_sq, sum_pane]

theorem blend_cut (D : Pane → COp I I) :
    blend (fun j => 1 - D j) = 1 - blend D := by
  rw [blend_sub, blend_one]

theorem row_blend {D : Pane → COp I I} (h : ∀ j, (D j).RowFin) : (blend D).RowFin :=
  .sum (fun j _ => (film_narrow j).rowFin.mul ((h j).mul (film_narrow j).rowFin))

theorem blend_ap {D : Pane → COp I I} (h : ∀ j, (D j).RowFin) (x : CField I) :
    blend D x = ∑ j, film j (D j (film j x)) := by
  rw [blend, MatOp.sum_ap]
  exact Finset.sum_congr rfl (fun j _ => by rw [(film_narrow j).rowFin.mul_ap, (h j).mul_ap])

theorem dag_blend {D : Pane → COp I I} (h : ∀ j, (D j)† = D j) :
    (blend D)† = blend D := by
  rw [blend, MatOp.dag_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [MatOp.dag_mul, MatOp.dag_mul,
    (film_narrow j).dag, h, (film_narrow j).rowFin.mul_assoc])

variable {T U V : COp I I}

omit [GalaxyAPI] [Fintype I] [Period] in
theorem commute_product (ht : T.RowFin) (hu : U.RowFin)
    (e : T ⊚ U = U ⊚ T) (f : T ⊚ V = V ⊚ T) :
    T ⊚ (U ⊚ V) = (U ⊚ V) ⊚ T := by
  rw [← ht.mul_assoc, e, hu.mul_assoc, f, hu.mul_assoc]

theorem commute_blend {D : Pane → COp I I} (ht : T.RowFin) (h : ∀ j, (D j).RowFin)
    (e : ∀ j, T ⊚ film j = film j ⊚ T) (f : ∀ j, T ⊚ D j = D j ⊚ T) :
    T ⊚ blend D = blend D ⊚ T := by
  rw [blend, MatOp.mul_sum, MatOp.sum_mul]
  exact Finset.sum_congr rfl fun j _ =>
    commute_product ht (film_narrow j).rowFin (e j) (commute_product ht (h j) (f j) (e j))

end

/-! ## Analytic bounds -/

section
variable [Request] [Design] [Scene]
variable {x : Hy (CField I)} {T : Hy (COp I J)} {D : Family (Pane → COp I I)}
variable {b : Budget} {p : Hy ℝ}

/-- L² operator of polynomial norm. Short name and helpers here
for working repeatedly with polynomial bounds. -/
abbrev BOp (T : Hy (COp I J)) : Prop := OMB coarse 1 1 T 1
abbrev BL (x : Hy (CField I)) : Prop := OBall coarse 1 x 1

theorem BOp.bl (h : BOp T) (hx : BL x) : BL (T x) := by simpa using h.ap hx

theorem BOp.moot (h : BOp T) (hx : Moot x) : Moot (T x) := by
  simpa using h.rbd.ap_right hx

theorem BOp.compose {K : Type} {S : Hy (COp J K)} (g : BOp S) (h : BOp T) :
    BOp (S ⊚ T) := by simpa using g.mul h

variable [GalaxyAPI] [Fintype I]

theorem bop_film (j : HPane) : BOp (film (I := I) j) :=
  RMB.of_mbd (.of_forall (film_narrow j).mbd)

theorem flank_film (j : HPane) : Flank 1 1 1 (film (I := I) j) :=
  Stripe.flank ⟨1e-7, by aprice [], .of_forall
    (fun _ _ h => ((film_narrow j).band h).1)⟩ (bop_film j)

variable {i : HPane}

theorem away_film (hx : BL x) (ha : Around x i) {j : HPane} (h : ¬ Halo i j) :
    Moot (film j x) := by
  simpa only [sub_zero] using (ha.away h).moot_film (by simpa only [sub_zero])

theorem temp_film [RoughAPI] (b : Budget) (s : ℝ) (j : HPane) :
    OMB b (temp s) (temp s) (film (I := I) j) 1 :=
  ((smooth_film b j).tt le_rfl).shift.omb (show s + 0 ≤ s by simp)

/-- A family of blend inputs with basic bounds. -/
structure Stamp (D : Family (Pane → COp I I)) : Prop where
  bound (j : HPane) : BOp (D j)
  row : Ev (∀ j, (D j).RowFin)

namespace Stamp

theorem expr (h : Stamp D) (x : Hy (CField I)) :
    Ev ((∑ j, film j (D j (film j x))) = blend D x) :=
  h.row.mono fun g => (blend_ap g x).symm

theorem deep (h : Stamp D) (g : ∀ j : HPane, Deep (D j)) : Deep (blend D) :=
  Deep.hsum inferInstance Finset.univ _ (pane_card _ paneCount_coarse) (fun j _ =>
    (deep_film j).mul₀ ((g j).mul₀ (deep_film j) (h.bound j) (bop_film j))
      (bop_film j) ((h.bound j).compose (bop_film j)))

theorem motif [RoughAPI] [ConAPI] {k : ℕ} {A : Hy ℝ}
    (h : Stamp D) (hp : Nat.cast paneCount ≲[b] 1)
    (hx : MotifOver k b A x) (g : ∀ j : HPane, ∀ y : Hy (CField I),
      MotifOver k b A y → MotifOver k b A (D j y)) :
    MotifOver k b A (blend D x) := by
  refine (motif_panes hp ?_).congr (h.expr x)
  intro j _
  have hr := (smooth_film (I := I) b j).tt le_rfl
  exact (g j _ (hx.rough₁ hr)).rough₁ hr

theorem moot (h : Stamp D) (hx : BL x) (ha : Around x i)
    (g : ∀ j : HPane, Halo i j → Moot (D j (film j x))) : Moot (blend D x) := by
  refine (moot_panes ?_).congr (h.expr x)
  intro j _
  apply (bop_film j).moot
  by_cases hi : Halo i j
  · exact g j hi
  · exact (h.bound j).moot (away_film hx ha hi)

theorem dim_all (h : Stamp D) (hx : BL x) (hp : 1 ≲[faint] p)
    (g : ∀ j : HPane, Dim p (D j (film j x))) : Dim p (blend D x) := by
  refine (dim_panes ?_).congr (h.expr x)
  intro j _
  exact (flank_film j).dim₀ hp ((h.bound j).bl ((bop_film j).bl hx)) (g j)

theorem dim (h : Stamp D) (hx : BL x) (ha : Around x i) (hp : 1 ≲[faint] p)
    (g : ∀ j : HPane, Halo i j → Dim p (D j (film j x))) : Dim p (blend D x) := by
  refine h.dim_all hx hp ?_
  intro j
  by_cases hi : Halo i j
  · exact g j hi
  · exact .of_moot ((h.bound j).moot (away_film hx ha hi))

theorem preserve_dim (h : Stamp D) (hf : ∀ j : HPane, Flank 1 1 1 (D j))
    (hx : BL x) (ha : Dim p x) (hp : 1 ≲[faint] p) : Dim p (blend D x) :=
  h.dim_all hx hp fun j => (hf j).dim₀ hp ((bop_film j).bl hx) ((flank_film j).dim₀ hp hx ha)

theorem loud_all (h : Stamp D) (hx : BL x) (hp : 1 ≺[faint] p)
    (g : ∀ j : HPane, Loud p (D j (film j x))) : Loud p (blend D x) := by
  refine (loud_panes ?_).congr (h.expr x)
  intro j _
  exact (flank_film j).loud₀ hp ((h.bound j).bl ((bop_film j).bl hx)) (g j)

theorem loud (h : Stamp D) (hx : BL x) (ha : Around x i) (hp : 1 ≺[faint] p)
    (g : ∀ j : HPane, Halo i j → Loud p (D j (film j x))) : Loud p (blend D x) := by
  refine h.loud_all hx hp ?_
  intro j
  by_cases hi : Halo i j
  · exact g j hi
  · exact .of_moot ((h.bound j).moot (away_film hx ha hi))

theorem preserve_loud (h : Stamp D) (hf : ∀ j : HPane, Flank 1 1 1 (D j))
    (hx : BL x) (ha : Loud p x) (hp : 1 ≺[faint] p) : Loud p (blend D x) :=
  h.loud_all hx hp fun j => (hf j).loud₀ hp ((bop_film j).bl hx) ((flank_film j).loud₀ hp hx ha)

omit [GalaxyAPI] [Fintype I]

theorem one : Stamp (I := I) (fun _ => 1) := ⟨fun _ => RMB.one, .of_forall (fun _ => .one)⟩

theorem sub {E : Family (Pane → COp I I)} (h : Stamp D) (g : Stamp E) :
    Stamp (fun j => D j - E j) :=
  ⟨fun j => (h.bound j).sub (g.bound j),
    filter_all _ => fun j => ((¡h.row) j).sub ((¡g.row) j)⟩

end Stamp

omit [GalaxyAPI] [Fintype I] in
theorem omb_blend {w : Hy (Wt (CIdx × I))} (hp : Nat.cast paneCount ≲[b] 1)
    (hf : ∀ j : HPane, OMB b w w (film j) 1)
    (h : ∀ j : HPane, OMB b w w (D j) 1) :
    OMB b w w (blend D) 1 :=
  rmb_panes hp (fun j _ => by simpa only [one_mul] using (hf j).mul ((h j).mul (hf j)))

/-- Although chirp needn't be local, on loud fields we can blend it
from pane cuts, with negligible commutation errors through the films. -/
theorem blend_chirp (hx : BL x) (ha : Loud p x) (hp : 1 ≺[faint] p) :
    Moot (blend (fun _ => chirp) x - chirp x) := by
  have h : Moot (∑ j, (film j (chirp (film j x)) - chirp (film j (film j x)))) :=
    moot_panes fun j _ => (flank_film j).chirp_comm₀ hp ((bop_film j).bl hx)
      ((flank_film j).loud₀ hp hx ha)
  refine h.congr (.of_forall ?_)
  intro
  have e := blend_ap (D := fun _ => 1) (fun _ => .one) x
  simp only [blend_one, MatOp.one_ap] at e
  rw [Finset.sum_sub_distrib, ←map_sum, ←e, blend_ap (D := fun _ => chirp) (fun _ => .diag _)]

end

/-! ## Eclipse and twist -/

variable [Request] [Design]

section
variable [Moment] [Tempo] [Horizon]

theorem eclipse_eq (u : Slide) :
    eclipse u = blend (fun j => lp (seam u (mark j))) := rfl

theorem twist_eq :
    twist = blend (fun j => hue (bootP (mark j))) := rfl

variable [GalaxyAPI]

theorem row_eclipse (u : Slide) : (eclipse u).RowFin :=
  row_blend (D := fun j => lp (seam u (mark j))) (fun _ => .diag _)

theorem row_twist : twist.RowFin :=
  row_blend (D := fun j => hue (bootP (mark j))) (fun _ => .diag _)

theorem dag_eclipse (u : Slide) : (eclipse u)† = eclipse u :=
  dag_blend (fun _ => dag_lp _)

theorem dag_twist : twist† = twist :=
  dag_blend (fun _ => dag_hue _)

end

variable [Scene]

theorem deep_lp [FlashGate] [Fintype I] {r : Hy ℝ} (hr : 1 ≺[faint] r) :
    Deep (lp (I := I) r) := by
  simpa only [add_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, lp, soft] using
    deep_transition_ball (I := I) (fun _ => r⁻¹) (fun _ => 0) (fun _ => 0)
      (fun _ => by aprice [hr])

theorem deep_hue [GalaxyAPI] [FlashGate] [Fintype I] {r : Hy ℝ} (hr : 1 ≺[faint] r) :
    Deep (hue (I := I) r) := by
  have h := deep_transition (I := I) (fun _ => r⁻¹) (fun _ => -1) (fun _ => by aprice [hr])
  have g := deep_transition (I := I) (fun _ => -r⁻¹) (fun _ => -1) (fun _ => by aprice [hr])
  refine (h.sub g).congr (.of_forall ?_)
  intro
  simp only [neg_mul, hue, tint, mul_neg, sub_eq_add_neg]
  rw [← sub_eq_add_neg, ← map_sub]
  rfl

theorem Stamp.lp (r : Family (Pane → ℝ)) : Stamp (fun j => lp (I := I) (r j)) :=
  ⟨fun _ => omb_lp _, .of_forall (fun _ => .diag _)⟩

theorem Stamp.hue (r : Family (Pane → ℝ)) : Stamp (fun j => hue (I := I) (r j)) :=
  ⟨fun _ => omb_hue _, .of_forall (fun _ => .diag _)⟩

variable [Pace]

section
variable [Span] [GalaxyAPI] {b : Budget} {k : ℕ} {A : Hy ℝ} {x : Hy EllField}

theorem motif_eclipse [RoughAPI] [ConAPI] (u : Slide)
    (hp : Nat.cast paneCount ≲[b] 1) (hx : MotifOver k b A x) :
    MotifOver k b A (eclipse u x) := by
  simp only [eclipse_eq]
  exact (Stamp.lp _).motif hp hx fun _ _ => motif_lp _

theorem temp_eclipse [RoughAPI] [Sparse] (u : Slide) (s : ℝ) :
    OMB faint (temp s) (temp s) (eclipse u) 1 := by
  simp only [eclipse_eq]
  exact omb_blend paneCount_faint (temp_film _ _) fun _ => omb_lp _

theorem preserve_eclipse (u : Slide) {p : Hy ℝ} (hx : BL x)
    (h : Dim p x) (hp : 1 ≲[faint] p) : Dim p (eclipse u x) := by
  simp only [eclipse_eq]
  exact (Stamp.lp _).preserve_dim (fun _ => flank_lp _ _) hx h hp

theorem motif_twist [RoughAPI] [ConAPI]
    (hp : Nat.cast paneCount ≲[b] 1) (hx : MotifOver k b A x) :
    MotifOver k b A (twist x) := by
  simp only [twist_eq]
  exact (Stamp.hue _).motif hp hx fun _ _ => motif_hue _

theorem temp_twist [RoughAPI] [Sparse] (s : ℝ) :
    OMB faint (temp s) (temp s) twist 1 := by
  simp only [twist_eq]
  exact omb_blend paneCount_faint (temp_film _ _) fun _ => omb_hue _

theorem preserve_twist {p : Hy ℝ} (hx : BL x)
    (h : Dim p x) (hp : 1 ≲[faint] p) : Dim p (twist x) := by
  simp only [twist_eq]
  exact (Stamp.hue _).preserve_dim (fun _ => flank_hue _ _) hx h hp

end

section
variable [Span] [GoodSpan] [RatioAPI]
variable {p : Hy ℝ} {i j : HPane} {x : Hy EllField}

theorem boot_big (t : Hy ℝ) : 1 ≺[faint] bootP t := (RatioAPI.boot_axes t).p_big

theorem seam_big (u : Slide) (t : Hy ℝ) : 1 ≺[faint] seam u t := by
  aprice [boot_big t, RatioAPI.boot_lt_seam u t]

theorem seam_halo (u : Slide) (h : Halo i j) :
    seam u (mark i) ≐[faint] seam u (mark j) := by
  aprice [(RatioAPI.seam_flow u).halo h]

theorem boot_halo (h : Halo i j) :
    bootP (mark i) ≐[faint] bootP (mark j) := by
  simp only [bootP]
  aprice [RatioAPI.P_flow.halo h]

variable [GalaxyAPI]

theorem deep_eclipse [FlashGate] (u : Slide) : Deep (eclipse u) := by
  simp only [eclipse_eq]
  exact (Stamp.lp _).deep fun _ => deep_lp (seam_big _ _)

theorem deep_twist [FlashGate] : Deep twist := by
  simp only [twist_eq]
  exact (Stamp.hue _).deep fun _ => deep_hue (boot_big _)

theorem dim_eclipse (u : Slide) (hx : BL x) (ha : Around x i) :
    Dim (seam u (mark i)) (eclipse u x) := by
  simp only [eclipse_eq]
  refine (Stamp.lp _).dim hx ha (seam_big _ _).bound ?_
  exact fun _ g => (dim_lp (.of_forall (seam_pos _ _))).mono (seam_halo u g).2

theorem loud_twist (hx : BL x) (ha : Around x i) :
    Loud (bootP (mark i)) (twist x) := by
  simp only [twist_eq]
  exact (Stamp.hue _).loud hx ha (boot_big _) fun _ g => (loud_hue _).mono (boot_halo g).1

theorem loud_eclipse (u : Slide) (hx : BL x) (ha : Around x i) :
    Loud (seam u (mark i)) (x - eclipse u x) := by
  have hs := Stamp.lp (I := EllIx) (fun j => seam u (mark j))
  have h := (Stamp.one.sub hs).loud hx ha (seam_big u (mark i)) (fun j g => by
    simp only [MatOp.sub_ap, MatOp.one_ap]
    exact (loud_lp _).mono (seam_halo u g).1)
  simpa only [eclipse_eq, blend_cut, MatOp.sub_ap, MatOp.one_ap] using h

theorem low_eclipse (u : Slide) (hx : BL x) (ha : Around x i)
    (hd : Dim p x) (hp : p ≺[faint] seam u (mark i)) :
    Moot (x - eclipse u x) := by
  have hb := seam_big u (mark i)
  obtain ⟨s, hs, ht, h, _⟩ := pitch_middle hp hb
  exact dim_loud h hb ((hd.mono hs).sub (preserve_eclipse u hx (hd.mono hs) ht.bound))
    (loud_eclipse u hx ha)

theorem low_twist (hx : BL x) (ha : Around x i)
    (hd : Dim p x) (hp : p ≺[faint] bootP (mark i)) :
    Moot (twist x) := by
  have hb := boot_big (mark i)
  obtain ⟨s, hs, ht, h, _⟩ := pitch_middle hp hb
  exact dim_loud h hb (preserve_twist hx (hd.mono hs) ht.bound) (loud_twist hx ha)

/-- On loud fields well above the detector, the localized signed
variation agrees with the global chirp. -/
theorem high_twist (hx : BL x) (ha : Around x i)
    (hl : Loud p x) (hp : bootP (mark i) ≺[faint] p) :
    Moot (twist x - chirp x) := by
  have hb : 1 ≺[faint] p := by aprice [boot_big (mark i), hp]
  have h : Moot (blend (fun j => hue (bootP (mark j)) - chirp) x) := by
    refine ((Stamp.hue _).sub (show Stamp (fun _ => chirp) from
      ⟨fun _ => omb_chirp, .of_forall (fun _ => .diag _)⟩)).moot hx ha ?_
    intro j g
    simp only [MatOp.sub_ap]
    refine dim_loud hp hb ((dim_hue (.of_forall (bootP_pos _))).mono (boot_halo g).2) ?_
    have hy := (flank_film j).loud₀ hb hx hl
    have by' := (bop_film j).bl hx
    exact ((flank_hue _ _).loud₀ hb by' hy).sub ((flank_chirp _).loud₀ hb by' hy)
  simp only [blend_sub, MatOp.sub_ap] at h
  simpa only [sub_add_sub_cancel, twist_eq] using h.add (blend_chirp hx hl hb)

end

theorem pitch_provider [GalaxyAPI] [RoughAPI] [ConAPI] [Sparse]
    [FlashGate] [RatioAPI] [DimAPI] : PitchAPI where
  deep := deep_eclipse
  bound u := by simpa using temp_eclipse u 0
  temp_bound := temp_eclipse
  motif u := motif_eclipse u paneCount_coarse
  adj u := .of_forall (dag_eclipse u)
  dim u := dim_eclipse u
  loud u := loud_eclipse u
  low hb hp ha := low_eclipse _ hb.oball ha (Dim.of_bw hb) hp
  weight := motif_weight

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.Plateau.pitch_provider

/-!
## The seam cutter on waves

Here we implement the remaining parts of CombAPI. The proof also records
pitch properties: on the narrow cone the difference from the identity
has temporal frequency floor at our seam. Further pitch tools for
cone fields are included.
-/

open Ultra Micro RM Years Action

variable {I : Type}

section
variable [Period]

variable [Fintype I] [Swap I] [BaseAPI] [GalaxyAPI]

theorem bar_blend {D : Pane → COp I I} (hr : ∀ j, (D j).RowFin)
    (h : ∀ j, cbarMat (D j) = D j) : cbarMat (blend D) = blend D := by
  rw [blend, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hf : cbarMat (film (I := I) j) = film j :=
    Corners.cbarMat_clock (fun p => filmFn j p.1)
  rw [cbarMat_mul (.of_rowFin (film_narrow j).rowFin),
    cbarMat_mul (.of_rowFin (hr j)), hf, h]

omit [GalaxyAPI] [Fintype I] in
theorem bar_lp (r : ℝ) : cbarMat (lp (I := I) r) = lp r :=
  Corners.cbarMat_diag_even _ fun p => by
    change Real.smoothTransition (2 - (r⁻¹ * tau (-p.1.1)) ^ 2) = _
    rw [tau_neg, mul_neg, neg_sq]

end

section
variable [JointAPI] [Period]

/-- Pointwise consequences of the sharp spectral cone condition. -/
theorem cone_freq {w : ℝ} (hw : w < 1) {x : Wave} (hx : InCone w x) {q} (h : x q ≠ 0) :
    lam q.1 ≤ (1 + 3 * (1-w)⁻¹) * tlam q.1.1 ∧ Real.sign (tau q.1.1) = q.2.1.val := by
  rw [←hx.fixed, coneCut, spectralCut, csp_eq] at h
  obtain ⟨p, hp, _⟩ := ap_survives h
  obtain ⟨ht, hs, hd, k, hk, hv⟩ := cjoint_support _ hp
  let n := waveFreq (S3.deg p.1.2) k
  have hc : coneOK w p.2.1 p.1.1 n := of_not_not fun he => hv (ite_eq_right he)
  rw [lam_congr ht hd, ht, hs]
  refine ⟨hc.lam_le hw hk, ?_⟩
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.succ_le_iff.mp (one_le_waveFreq ..))
  have ha : 0 < p.2.1.val * tau p.1.1 := by
    rw [coneOK, abs_le] at hc
    linarith [mul_lt_mul_of_pos_right hw hn]
  revert ha
  cases p.2.1 <;> simp [Sense.val]
  · exact fun h => Real.sign_of_pos h
  · exact fun h => Real.sign_of_neg h

end

variable [Request] [Design]

section
variable [Moment] [Tempo] [Horizon]

theorem combBase_eq (u : Slide) :
    combBase u = blend (fun j => 1 - hicut (seam u (mark j))) := rfl

theorem sub_combBase (u : Slide) [GalaxyAPI] :
    1 - combBase u = blend (fun j => hicut (seam u (mark j))) := by
  rw [combBase_eq, blend_cut, sub_sub_cancel]

variable [GalaxyAPI]

theorem bar_eclipse [BaseAPI] (u : Slide) : cbarMat (eclipse u) = eclipse u := by
  rw [eclipse_eq]
  exact bar_blend (fun _ => .diag _) fun _ => bar_lp _

theorem row_combBase (u : Slide) : (combBase u).RowFin := by
  rw [combBase_eq]
  exact row_blend fun _ => .sub .one (rowFin_hicut _)

theorem commute_combBase {T : COp WaveIx WaveIx}
    (ht : T.RowFin) (hf : ∀ j, T ⊚ film j = film j ⊚ T)
    (hg : ∀ r, T ⊚ hicut r = hicut r ⊚ T) (u : Slide) :
    T ⊚ combBase u = combBase u ⊚ T := by
  rw [combBase_eq]
  refine commute_blend ht (fun _ => .sub .one (rowFin_hicut _)) hf ?_
  exact fun _ => by rw [MatOp.mul_sub, MatOp.sub_mul, hg, MatOp.one_mul, MatOp.mul_one]

theorem dag_combBase (u : Slide) : (combBase u)† = combBase u := by
  rw [combBase_eq]
  exact dag_blend fun _ => by rw [MatOp.dag_sub, MatOp.dag_one, dag_hicut]

theorem bar_combBase [BaseAPI] (u : Slide) : cbarMat (combBase u) = combBase u := by
  rw [combBase_eq]
  exact bar_blend (fun _ => .sub .one (rowFin_hicut _)) fun _ => by
    rw [map_sub, cbarMat_one, Corners.cbarMat_hicut]

theorem cone_combBase [BaseAPI] [JointAPI] (u : Slide) {w} {x : Wave} (hx : InCone w x) :
    InCone (w + 0.0001) (combBase u x) := by
  rw [combBase_eq, blend_ap (by exact fun _ => .sub .one (rowFin_hicut _))]
  apply InCone.sum
  intro j _
  rw [MatOp.sub_ap, MatOp.one_ap]
  have h := hx.map_narrow (film_narrow j)
  exact ((h.sub (h.map_hicut _)).map_narrow (film_narrow j)).mono (by linarith)

variable [MirrorOK]

theorem row_comb (u : Slide) : (comb u).RowFin :=
  .smul (.add (row_combBase u) (.mul (MirrorOK.wave.rowFin _) (.mul (row_combBase u)
    (MirrorOK.wave.rowFin _)))) _

theorem comb_ap (u : Slide) (x : Wave) :
    comb u x = (1 / 2 : ℂ) • (combBase u x +
      reflectWave .wall (combBase u (reflectWave .wall x))) := by
  rw [comb, MatOp.smul_ap, MatOp.add_ap, (MirrorOK.wave.rowFin _).mul_ap,
    (row_combBase _).mul_ap]

theorem sub_comb_ap (u : Slide) (x : Wave) :
    x - comb u x = (1 / 2 : ℂ) • ((x - combBase u x) +
      reflectWave .wall (reflectWave .wall x - combBase u (reflectWave .wall x))) := by
  rw [comb_ap, map_sub, MirrorOK.wave.inv]
  module

theorem commute_comb {T : COp WaveIx WaveIx}
    (ht : T.RowFin) (hf : ∀ j, T ⊚ film j = film j ⊚ T)
    (hg : ∀ r, T ⊚ hicut r = hicut r ⊚ T)
    (hw : T ⊚ reflectWave .wall = reflectWave .wall ⊚ T) (u : Slide) :
    T ⊚ comb u = comb u ⊚ T := by
  have h := commute_combBase ht hf hg u
  rw [comb, MatOp.smul_mul, MatOp.mul_smul, MatOp.mul_add, MatOp.add_mul, h,
    commute_product ht (MirrorOK.wave.rowFin _) hw
      (commute_product ht (row_combBase _) h hw)]

theorem tt_comb [JointAPI] (u : Slide) :
    projectTT ⊚ comb u = comb u ⊚ projectTT := by
  refine commute_comb rowFin_projectTT ?_ ?_ (reflectWave_mul_projectTT _).symm u
  · rw [projectTT]
    exact fun j => (film_narrow j).spatial _
  · rw [projectTT_eq]
    exact fun _ => cjoint_mul_hicut ..

theorem sense_comb [JointAPI] (u : Slide) :
    senseOp ⊚ comb u = comb u ⊚ senseOp := by
  refine commute_comb ?_ ?_ ?_ ?_ u
  · rw [senseOp, csp_eq]
    exact rowFin_cjoint _
  · intro j
    have e : senseOp = MatOp.diag (fun p => p.2.1.val) := by
      rw [senseOp, csp_eq]
      exact cjoint_right _
    ext q p
    rw [e, MatOp.diag_mul_get, MatOp.mul_diag_get, mul_comm]
    by_cases h : (film j).get q p = 0
    · rw [h, zero_mul, zero_mul]
    · rw [((film_narrow j).band h).2.2]
  · rw [senseOp, csp_eq]
    exact fun _ => cjoint_mul_hicut ..
  · rw [senseOp, reflectWave_mul_csp]

theorem cone_comb [BaseAPI] [JointAPI] (u : Slide) {w} {x : Wave} (hx : InCone w x) :
    InCone (w + 0.0001) (comb u x) := by
  rw [comb_ap]
  exact ((cone_combBase _ hx).add ((cone_combBase _ (hx.reflect _)).reflect _)).smul _

theorem dag_comb (u : Slide) : (comb u)† = comb u := by
  rw [comb, MatOp.dag_smul, MatOp.dag_add, MatOp.dag_mul, MatOp.dag_mul, dag_combBase,
    MirrorOK.wave.dag, (MirrorOK.wave.rowFin _).mul_assoc]
  simp [map_ofNat]

theorem bar_comb [BaseAPI] (u : Slide) : cbarMat (comb u) = comb u := by
  rw [comb, map_smulₛₗ, map_add, cbarMat_mul (.of_rowFin (MirrorOK.wave.rowFin _)),
    cbarMat_mul (.of_rowFin (row_combBase _)), bar_combBase, MirrorOK.wave.bar]
  simp [map_ofNat]

theorem wall_comb (u : Slide) :
    reflectWave .wall ⊚ comb u = comb u ⊚ reflectWave .wall := by
  have hr := MirrorOK.wave.rowFin .wall
  rw [comb, MatOp.smul_mul, MatOp.mul_smul, MatOp.mul_add, MatOp.add_mul,
    ←hr.mul_assoc, MirrorOK.wave.sq, MatOp.one_mul, hr.mul_assoc,
    (row_combBase _).mul_assoc, MirrorOK.wave.sq, MatOp.mul_one, add_comm]
end

variable [Scene]

theorem loud_hicut [JointAPI] {w : ℝ} (hw : w < 1)
    {p : Hy ℝ} (hp : Ev (0 < p)) (hb : 1 ≺[faint] p)
    {x : Hy Wave} (hx : Ev (InCone w x)) :
    Loud p (hicut p x) := by
  apply loud_exact
  intro q hq
  have h : Ev (p ≤ lam q.1 ∧ lam q.1 ≤ (1 + 3 * (1-w)⁻¹) * tlam q.1.1) := by
    filter_upwards [hp, hx, hq] with _ hp hx hq
    exact ⟨le_of_not_ge (fun hh => hq (hicut_zero hp _ hh)),
      (cone_freq hw (hx.map_hicut _) hq).1⟩
  simp only [tlam, br] at h
  aprice [h, hb, hp]

theorem bop_reflect [MirrorOK] (r) : BOp (reflectWave r) :=
  RMB.of_mbd (.of_forall (MirrorOK.wave.mbd r))

/-- An isotropic bandwidth respects reflection. -/
theorem iso_reflect [MirrorOK] [BandAPI] [RoughAPI] {p : Hy ℝ} {x : Hy Wave}
    (hx : FullBw p p x) (r) : FullBw p p (reflectWave r x) := by
  obtain ⟨A, hA, h⟩ := regular_cost hx.oball
  refine Band.of_sob hx.axes (fun n => ?_) hA.1
  have hg : OMB faint (full n) (full n) (reflectWave r) 1 :=
    ((MirrorOK.wave.shift r .F).omb (show (n : ℝ)+0 ≤ n by simp)).mono (Budget.base_le _)
  simpa using hg.ap (hx.full_ball h hA.2 n)

theorem Stamp.hicut (r : Family (Pane → ℝ)) :
    Stamp (I := I) (fun j => hicut (r j)) :=
  ⟨fun _ => RMB.of_mbd (.of_forall (mbd_hicut ..)), .of_forall (fun _ => rowFin_hicut _)⟩

theorem huge_m : Huge 0 m⁻¹ := by
  intro x hx
  obtain ⟨_, h⟩ := std_zero_iff.mp hx
  price [h]

theorem coarse_m : m ≐[coarse] 1 := by
  aprice [show m⁻¹ ≐[coarse] 1 from huge_m.same_poly]

theorem faint_m : m ≺[faint] 1 := by
  aprice [show 1 ≺[faint] m⁻¹ from huge_m.one_strict]

theorem faint_le : faint ≤ coarse := Budget.subpow_le_poly ..

variable [Pace]

section
variable [Span] [GoodSpan] [RatioAPI]

open scoped Years.TimePrice in
theorem P_poly (t : Hy ℝ) : P t ≐[coarse] 1 := by
  have hlo := (RatioAPI.boot_axes t).p_lo
  have hhi := (RatioAPI.boot_axes t).p_hi
  unfold bootP at hlo hhi
  price [hlo, hhi, coarse_m, faint_le]

theorem seam_axes (u : Slide) (t : Hy ℝ) : Axes (seam u t) (seam u t) := by
  have hlo := (seam_big u t).bound
  have hhi : seam u t ≲[coarse] 1 := by aprice [RatioAPI.seam_lt_P u t, P_poly t]
  exact ⟨hlo, hhi, hlo, hhi⟩

variable [GalaxyAPI]

omit [GoodSpan] [RatioAPI] in
theorem bop_combBase (u : Slide) : BOp (combBase u) := by
  simp only [combBase_eq]
  exact omb_blend paneCount_coarse bop_film
    (Stamp.one.sub (Stamp.hicut (I := WaveIx) (fun j => seam u (mark j)))).bound

theorem deep_combBase [FlashGate] (u : Slide) : Deep (combBase u) := by
  simp only [combBase_eq]
  refine (Stamp.one.sub (Stamp.hicut _)).deep ?_
  intro j
  exact Deep.one.sub (deep_lam_high _
    (.of_forall (seam_pos _ _)) (by aprice [seam_big u (mark j)]))

theorem deep_comb [MirrorOK] [FlashGate] (u : Slide) : Deep (comb u) :=
  have h := deep_combBase u
  have d := MirrorOK.wave.deep .wall
  have g := bop_combBase u
  have t := bop_reflect .wall
  (h.add (d.mul₀ (h.mul₀ d g t) t (g.compose t))).smul (.const _)

variable {i : HPane} {x : Hy Wave} {p : Hy ℝ}

theorem loud_combBase [JointAPI] [BaseAPI] (u : Slide)
    (hx : BL x) (ha : Around x i) (hc : Ev (InCone 0.5 x)) :
    Loud (seam u (mark i)) (x - combBase u x) := by
  have h := (Stamp.hicut (fun j => seam u (mark j))).loud hx ha (seam_big u (mark i))
    (fun j g => (loud_hicut (w := 0.5 + 1e-7) (by norm_num) (.of_forall (seam_pos _ _))
      (seam_big _ _) (hc.mono fun c => c.map_narrow (film_narrow _))).mono (seam_halo u g).1)
  simpa only [←sub_combBase, MatOp.sub_ap, MatOp.one_ap] using h

theorem loud_comb [JointAPI] [BaseAPI] [MirrorOK] [BrightSky] [DimAPI]
    (u : Slide) (hx : BL x) (ha : Around x i) (hc : Ev (InCone 0.5 x)) :
    Loud (seam u (mark i)) (x - comb u x) := by
  simp only [sub_comb_ap]
  refine ((loud_combBase u hx ha hc).add ?_).smul (.const _)
  have hr := bop_reflect .wall
  have hy := hr.bl hx
  exact (loud_combBase u hy (ha.op (MirrorOK.wave.deep _) hr hx)
    (hc.mono fun c => c.reflect _)).loud_op (hy.sub ((bop_combBase u).bl hy)) hr
    (.of_forall (fun _ _ h => by rw [(MirrorOK.wave.support _ h).1]))

variable [BandAPI] [RoughAPI]

theorem kills_combBase {u : Slide} (hb : FullBw p p x)
    (hp : p ≺[faint] seam u (mark i)) (ha : Around x i) :
    Moot (x - combBase u x) := by
  have h := (Stamp.hicut (fun j => seam u (mark j))).moot hb.oball ha (fun j g =>
    moot_hicut (.of_forall (seam_pos _ _)) (by aprice [hp, seam_halo u g])
      (hb.rough (smooth_film _ _).rough .rfl))
  simpa only [←sub_combBase, MatOp.sub_ap, MatOp.one_ap] using h

theorem kills_comb [MirrorOK] [BrightSky] {u : Slide} (hb : FullBw p p x)
    (hp : p ≺[faint] seam u (mark i)) (ha : Around x i) :
    Moot (x - comb u x) := by
  have hr := bop_reflect .wall
  have h := hr.moot (kills_combBase (iso_reflect hb _) hp
    (ha.op (MirrorOK.wave.deep _) hr hb.oball))
  simpa only [sub_comb_ap, one_mul] using ((kills_combBase hb hp ha).add h).smul
    (show ‖(1 / 2 : ℂ)‖ ≲[coarse] 1 from .const _)

variable [Sparse]

theorem smooths_combBase (u : Slide) (hx : BL x) (ha : Around x i) :
    FullBw (seam u (mark i)) (seam u (mark i)) (combBase u x) := by
  obtain ⟨A, hA, h⟩ := regular_cost hx
  refine Band.of_sob (seam_axes _ _) (fun n => ?_) hA.1
  simp only [combBase_eq]
  refine (rball_panes paneCount_faint ?_).congr
    ((Stamp.one.sub (Stamp.hicut _)).expr x)
  intro j _
  have hf : OMB faint (full n) (full n) (film (I := WaveIx) j) 1 :=
    (smooth_film _ _).rough.shift.omb (show (n : ℝ) + 0 ≤ n by simp)
  have hf₀ : OMB faint 1 1 (film (I := WaveIx) j) 1 :=
    RMB.of_mbd (.of_forall (film_narrow j).mbd)
  -- Amplitude may be negligible on other halos; there, use the
  -- actual L² norm rather than this upper bound.
  have g : (seam u (mark j)) ^ n * wnorm 1 (film j x) ≲[faint] (seam u (mark i)) ^ n * A := by
    by_cases hij : Halo i j
    · aprice [(RBall.iff.mp (hf₀.ap h)).2, seam_halo u hij]
    · have ht := away_film hx ha hij
      aprice [(RBall.iff.mp ht).2, hA, (seam_axes u (mark j)).p_hi,
        (seam_axes u (mark i)).p_lo, faint_le]
  simpa only [one_mul] using hf.ap
    (((omb_sub_hicut (.of_forall (seam_pos _ _)) n).ap
      (RBall.iff.mpr ⟨(hf₀.ap h).fits, .rfl⟩)).trans g)

theorem smooths_comb [MirrorOK] [BrightSky] (u : Slide) (hx : BL x) (ha : Around x i) :
    FullBw (seam u (mark i)) (seam u (mark i)) (comb u x) := by
  simp only [comb_ap]
  have hr := bop_reflect .wall
  have hb := smooths_combBase u (hr.bl hx) (ha.op (MirrorOK.wave.deep _) hr hx)
  exact ((smooths_combBase u hx ha).add (iso_reflect hb _)).smul_const _

end

theorem comb_given [Kit] [GalaxyAPI] [Sparse] [RatioAPI] [RoughAPI] [BaseAPI]
    [MirrorOK] [JointAPI] [BrightSky] [FlashGate] [BandAPI]
    (steady : ∀ [Span] [GoodSpan] (u : Slide), Steady faint 1 (comb u)) : CombAPI where
  deep := deep_comb
  steady := steady
  adj u := .of_forall (dag_comb u)
  sense u := .of_forall (sense_comb u)
  wall u := .of_forall (wall_comb u)
  bar u := .of_forall (bar_comb u)
  cone u := .of_forall (fun _ _ _ => cone_comb u)
  tt u := .of_forall (tt_comb u)
  smooths u := smooths_comb u
  kills hb hp ha := by simpa only [neg_sub] using (kills_comb hb hp ha).neg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Plateau

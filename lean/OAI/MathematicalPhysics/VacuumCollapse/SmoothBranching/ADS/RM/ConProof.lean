module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsConormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonRMicroCapsLocalPW
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsCbar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
import Mathlib.Data.Set.Finite.List

/-!
# Estimating conormal words

Proofs toward `ConAPI`: basic estimates and transport, interpolation,
full regularity away from the wall, and piecewise fields.
In the second part, also product-rule and width estimates (supposing
the basic product estimate).

The definition uses a fixed finite alphabet of banded generators. This
helps with the domain problems for products of matrices. It also allows
passing between an external estimate of each word and an internal estimate
of the maximum of finitely many weighted norms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.ConProof

set_option autoImplicit false

noncomputable section

section
open scoped Ultra.Auction

open Ultra Micro Filter Topology
open scoped ContDiff

variable {I J : Type} {k j : ℕ} {b : Budget} {A B : Hy ℝ}
  {x : Hy (CField I)}

/-! ## The internal maximum -/

section

variable [Period] {z : CField I}

def height (k : ℕ) (z : CField I) : ℝ :=
  (List.finite_length_le Omega k).toFinset.sup' ⟨[], by simp⟩
    (fun l => wnorm 1 (wordsOp (l.map omegaOp) z))

theorem height_attained (k : ℕ) (z : CField I) :
    ∃ l : List Omega, l.length ≤ k ∧ height k z = wnorm 1 (wordsOp (l.map omegaOp) z) := by
  simpa only [height, Set.Finite.mem_toFinset, Set.mem_ofPred] using
    Finset.exists_mem_eq_sup' (s := (List.finite_length_le Omega k).toFinset)
      ⟨[], by simp⟩ (fun l => wnorm 1 (wordsOp (l.map omegaOp) z))

theorem le_height {l : List Omega} (h : l.length ≤ k) :
    wnorm 1 (wordsOp (l.map omegaOp) z) ≤ height k z :=
  Finset.le_sup' (fun l : List Omega => wnorm 1 (wordsOp (l.map omegaOp) z))
    ((List.finite_length_le Omega k).mem_toFinset.mpr h)

theorem base_le : wnorm 1 z ≤ height k z := by
  simpa using (le_height (z := z) (l := []) (k := k) (by simp))

theorem height_nonneg : 0 ≤ height k z :=
  (wnorm_nonneg ..).trans base_le

theorem height_zero : height 0 z = wnorm 1 z := by
  obtain ⟨l, h, e⟩ := height_attained 0 z
  simp at h
  simp [e, h]

end

theorem at_height [HPeriod] (hx : Conorm x) (k : ℕ) (b : Budget) :
    MotifOver k b (height k x) x :=
  ⟨hx, fun l hl => RBall.of_ball ((hx l).mono fun h => h.ball_iff.mpr (le_height hl))⟩

theorem height_bound [HPeriod] (hx : MotifOver k b A x) : height k x ≲[b] A := by
  by_contra bad
  have : Ev (∀ l : List Omega, l.length ≤ k →
      height k x ≠ wnorm 1 (wordsOp (l.map omegaOp) x)) :=
    (List.finite_length_le Omega k).eventually_all.mpr fun l hl =>
      ev_not.mpr fun e => bad ((Budget.Bound.of_ev_eq e).trans (hx.bound l hl).norm)
  obtain ⟨i, hi⟩ := this.exists_point
  obtain ⟨l, hl, e⟩ := height_attained k x
  exact hi l hl e

/-! ## Basic recursion and shifts -/

section

theorem by_energy [Fintype J] {z w : Hy (Wt I)} {D : Hy (J → MatOp I I)}
    (h : Ev (Energy z w D)) {x : Hy (Arr I)} (hx : OBall b w x A)
    (hd : ∀ i, OBall b w (D i x) A) :
    OBall b z x A := by
  have hf : Ev (Fits z x) := by
    have : Ev (∀ i, Fits w (D i x)) := eventually_all.mpr fun i => (hd i).fits
    filter_upwards [h, hx.fits, this] with n hn hx hd using (hn.fits _).mpr ⟨hx, hd⟩
  refine RBall.iff.mpr ⟨hf, ?_⟩
  have he : Ev (wnorm z x ^ 2 = wnorm w x ^ 2 + ∑ i, wnorm w (D i x) ^ 2) :=
    h.mp (hf.mono fun hn h => h.wnorm_sq hn)
  have hs (s : Finset J) : (∑ i ∈ s, wnorm w (D i x) ^ 2) ≲[b] A ^ 2 := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (Budget.Bound.zero (b := b) (x := A^2))
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((hd i).norm.pow 2).add ih
  have h2 := (Budget.Bound.of_ev_eq he).trans ((hx.norm.pow 2).add (hs Finset.univ))
  aprice [h2]

variable [HPeriod] {α : Type} {D : Hy (α → COp I I)}

/-- Through a given length, for later use also with more general alphabets. -/
def Narrow (k : ℕ) (b : Budget) (A : Hy ℝ)
    (D : Hy (α → COp I I)) (x : Hy (CField I)) : Prop :=
  Conorm x ∧ ∀ l : List α, l.length ≤ k → OBall b 1 (wordsOp (l.map D) x) A

theorem Narrow.ball (hx : Narrow k b A D x) : OBall b 1 x A := by
  simpa using hx.2 [] (by simp)

theorem narrow_zero :
    Narrow 0 b A D x ↔ Conorm x ∧ OBall b 1 x A := by
  simp [Narrow]

theorem narrow_omega :
    Narrow k b A omegaOp x ↔ MotifOver k b A x :=
  ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

variable [Fintype I] [RoughAPI]

theorem narrow_succ (h : ∀ a, Ready Conorm Conorm (D a)) :
    Narrow (k + 1) b A D x ↔
    Narrow k b A D x ∧ ∀ a, Narrow k b A D (D a x) := by
  have e (hx : Conorm x) (l : List α) (a) :
      Ev (wordsOp ((l ++ [a]).map D) x = wordsOp (l.map D) (D a x)) := by
    simpa using wordsOp_append_ap Conorm.testDom h l [a] hx
  constructor
  · intro hx
    refine ⟨⟨hx.1, fun l hl => hx.2 l (by omega)⟩, fun a => ⟨(h a).ap hx.1, fun l hl => ?_⟩⟩
    exact (hx.2 (l ++ [a]) (by simpa)).congr (e hx.1 l a)
  · rintro ⟨hx, ha⟩
    refine ⟨hx.1, ?_⟩
    intro l hl
    cases l using List.reverseRecOn with
    | nil => exact hx.2 _ (by simp)
    | append_singleton l a =>
      exact ((ha a).2 l (by simpa using hl)).congr ((e hx.1 l a).mono Eq.symm)

theorem succ :
    MotifOver (k + 1) b A x ↔
    MotifOver k b A x ∧ ∀ a, MotifOver k b A (omegaOp a x) := by
  simp only [← narrow_omega]
  exact narrow_succ ready_omegaOp

theorem step_temp [BaseAPI] (hx : MotifOver k b A x) :
    OBall b (temp k) x A := by
  induction k generalizing x with
  | zero => simpa using hx.ball
  | succ k ih =>
    obtain ⟨hy, h⟩ := succ.mp hx
    rw [Nat.cast_succ]
    refine by_energy (.of_forall (energy_temp k)) (ih hy) fun _ => ?_
    simpa [-neg_smul, omegaOp_time, MatOp.smul_ap, smul_smul] using
      (ih (h .time)).smul (a := Complex.I) (.const _)

theorem weaker {s t : ℝ} (h : OBall b (full t) x A) (hle : s ≤ t) : OBall b (full s) x A := by
  simpa using ((Shift.one (i := .F) (b := b)).omb (t := s) (by simpa using hle)).ap h

theorem via_full (hx : Conorm x) (h : OBall b (full k) x A) : MotifOver k b A x := by
  induction k generalizing x with
  | zero => exact MotifOver.zero_iff.mpr ⟨hx, by simpa using h⟩
  | succ k ih =>
    rw [Nat.cast_succ] at h
    refine succ.mpr ⟨ih hx (weaker h (by simp)), fun a => ih ((ready_omegaOp a).ap hx) ?_⟩
    simpa using ((Smooth.omegaOp a (b := b)).shift.bound k).ap h

end

public theorem estimates [BaseAPI] [RoughAPI] : ConCore.Estimates where
  exists_motif hx k b := ⟨_, at_height hx k b⟩
  tighten hx := ⟨_, height_bound hx, at_height hx.conorm _ _⟩
  temp := step_temp
  of_full := via_full
  omega hx := (succ.mp hx).2

/-! ## Interpolation

Take maxima over conormal words. The graph IBP identity for each
generator gives discrete log convexity. Compare with a geometric
progression by a maximum principle.
-/

theorem max_principle (f : ℕ → ℝ) (hn : ∀ i, 0 ≤ f i)
    (hv : ∀ i, i+1 < k → f (i+1)^2 ≤ f i * f (i+2))
    (h₀ : f 0 ≤ 1) (hk : f k ≤ 1) (hj : j ≤ k) : f j ≤ 1 := by
  -- Select index of max; if interior and positive, previous
  -- index also has to attain that value.
  obtain ⟨m, hm, hm'⟩ := Finset.exists_max_image (Finset.Iic k) f ⟨k, by simp⟩
  simp only [Finset.mem_Iic] at hm hm'
  refine (hm' _ hj).trans ?_
  induction m with
  | zero => exact h₀
  | succ m ih =>
    rcases hm.eq_or_lt with h|h
    · simpa [h]
    have hh : f (m+1)^2 ≤ f m * f (m+1) :=
      (hv m h).trans (mul_le_mul_of_nonneg_left (hm' _ h) (hn _))
    have he : f (m+1) ≤ f m := by nlinarith [hn m]
    exact he.trans (ih (by omega) fun i hi => (hm' i hi).trans he)

section
variable [Period] [Fintype I] [RoughAPI] {x : CField I}

def through (k : ℕ) (x : CField I) : Prop :=
  ∀ l : List Omega, l.length ≤ k → Fits 1 (wordsOp (l.map omegaOp) x)

theorem log_convex (hx : through (j+2) x) :
    height (j+1) x ^ 2 ≤ height j x * height (j+2) x := by
  obtain ⟨_ | ⟨a, l⟩, hl, e⟩ := height_attained (j+1) x
  · simp at e
    rw [e, pow_two]
    exact mul_le_mul base_le base_le (wnorm_nonneg ..) height_nonneg
  have y₀ := hx l (by simp at hl; omega)
  have y₁ := hx (a::l) (hl.trans (by omega))
  have y₂ := hx (a::a::l) (by simpa using hl)
  have z₀ := y₀.self.mono (le_height (k := j) (by simpa using hl))
  have z₂ := y₂.self.mono (le_height (k := j+2) (by simpa using hl))
  simp only [List.map_cons, wordsOp_cons, (rowFin_omegaOp _).mul_ap] at y₁ y₂ z₂ e
  have ib := ibp_omegaOp a y₀ y₁ y₁ (by rwa [dag_omegaOp])
  rw [dag_omegaOp, y₁.pair_self, ← e] at ib
  have h := Ball.pair_le (by rw [inv_one]; exact z₀) z₂
  rwa [← ib, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h

theorem height_interp {a d s : ℝ} (hs : 0 ≤ s) (hx : through k x) (ha : height k x ≤ a)
    (hk : Ball (temp k) x a) (hv : Ball (temp (-s)) x d) (hj : j ≤ k) :
    height j x ≤ a ^ ((j+s)/(k+s)) * d ^ (1 - (j+s)/(k+s)) := by
  rcases eq_or_ne x 0 with rfl|hx0
  · obtain ⟨l, _, e⟩ := height_attained j (0 : CField I)
    rw [e, map_zero, wnorm_zero]
    exact mul_nonneg (Real.rpow_nonneg hk.nonneg _) (Real.rpow_nonneg hv.nonneg _)
  have a0 : 0 < a := hk.nonneg.lt_of_ne (by rintro rfl; exact hx0 hk.eq_zero)
  have d0 : 0 < d := hv.nonneg.lt_of_ne (by rintro rfl; exact hx0 hv.eq_zero)
  rcases (add_nonneg (Nat.cast_nonneg k) hs).eq_or_lt with h|h
  · have : (k:ℝ) = 0 := by linarith
    have : k = 0 := by exact_mod_cast this
    subst k
    simp at hj h
    subst j s
    simpa [height_zero] using hv.wnorm_le
  let t (i : ℕ) := (i+s)/(k+s)
  let C (i : ℕ) := a ^ t i * d ^ (1 - t i)
  have cp (i) : 0 < C i := by unfold C; positivity
  refine (div_le_one (cp j)).mp (max_principle (fun i => height i x / C i)
    (fun i => div_nonneg height_nonneg (cp i).le) ?_ ?_ ?_ hj)
  · intro i hi
    have e : C i * C (i+2) = C (i+1) ^ 2 := by
      unfold C
      rw [mul_pow]
      rw [mul_mul_mul_comm]
      have v : t i + t (i+2) = t (i+1) + t (i+1) := by
        unfold t; rw [← add_div, ← add_div]
        congr 1; push_cast; ring
      simp only [sq, ← Real.rpow_add a0, ← Real.rpow_add d0]
      rw [v, show 1-t i + (1-t (i+2)) = 1-t (i+1) + (1-t (i+1)) by linarith only [v]]
    rw [div_pow, ← mul_div_mul_comm, e]
    exact div_le_div_of_nonneg_right (log_convex fun l hl => hx l (hl.trans hi)) (sq_nonneg _)
  · rw [div_le_one (cp 0), height_zero]
    unfold C
    rw [mul_comm]
    have ht : t 0 ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by unfold t; positivity, (div_le_one h).mpr (by simp)⟩
    have hr := hv.interp hk ht
    have r : -s * (1 - t 0) + k * t 0 = 0 := by
      unfold t
      push_cast
      field_simp
      ring
    rw [Wt.mix, ← temp.mul, ← temp.mul, ← temp.add, r, temp.zero] at hr
    exact hr.wnorm_le
  · simpa [div_le_one a0, C, t, div_self h.ne'] using ha

end

section

theorem cost_power (h : A ≲[b] B) (hA : Ev (0 ≤ A)) {s : ℝ} (hs : 0 ≤ s) :
    A ^ s ≲[b] |B| ^ s := by
  aprice [h, hA, hs]

variable [BaseAPI] [RoughAPI] [HPeriod] [Fintype I] {s : ℝ}

theorem mix (hx : MotifOver k b A x) (hs : 0 ≤ s) (hv : OBall b (temp (-s)) x B)
    (hj : j ≤ k) :
    MotifOver j b (|A| ^ ((j+s)/(k+s)) * |B| ^ (1 - (j+s)/(k+s))) x := by
  obtain ⟨a, ha, hac⟩ := step_temp hx
  obtain ⟨d, hd, hdc⟩ := hv
  have hc := (height_bound hx).max hac
  have ht : (j+s)/(k+s) ≤ 1 := div_le_one_of_le₀ (by gcongr) (by positivity)
  have h0 := cost_power hc (.of_forall (le_sup_of_le_left height_nonneg))
    (show 0 ≤ (j+s)/(k+s) by positivity)
  have h1 := cost_power hdc (hd.mono fun h => h.nonneg) (sub_nonneg.mpr ht)
  apply (at_height hx.conorm _ _).mono
  refine (Budget.Bound.of_le (.of_forall height_nonneg) ?_).trans (h0.mul h1)
  have : Ev (through k x) :=
    (List.finite_length_le Omega k).eventually_all.mpr fun l _ => hx.conorm l
  filter_upwards [this, ha, hd] with i hi ha hd
  exact height_interp hs hi (le_max_left ..) (ha.mono (le_max_right ..)) hd hj

omit [BaseAPI] [RoughAPI] [HPeriod] in
theorem little_cost (h : B ≺₀[b] A) (hs : 0 ≤ s) (hs' : s < 1) :
    |A| ^ s * |B| ^ (1 - s) ≺₀[b] A := by
  have hh (t : ℝ) (ht : 0 < t) : |B| ^ t ≺₀[b] |A| ^ t := by aprice [h, ht]
  refine GRel.post (GRel.mul_right .rfl (hh _ (sub_pos.mpr hs'))) ?_
  simp only [← Real.rpow_add_of_nonneg (abs_nonneg _) hs (sub_nonneg.mpr hs'.le),
    add_sub_cancel, Real.rpow_one]
  exact Budget.Bound.rfl.abs

theorem mix_little (hx : MotifOver k b A x) (hs : 0 ≤ s)
    (hv : RBall b.Little (temp (-s)) x A) (hj : j < k) :
    ∃ B : Hy ℝ, B ≺₀[b] A ∧ MotifOver j b B x := by
  obtain ⟨d, hd, hdc⟩ := hv
  have hk : 0 < k := by omega
  refine ⟨_, ?_, mix hx hs (.of_ball hd) hj.le⟩
  exact little_cost hdc (by positivity) ((div_lt_one (by positivity)).mpr (by gcongr))

end

public theorem interpolation [BaseAPI] [RoughAPI] : ConCore.Interpolation where
  interp_temp hx _ hs := mix hx hs
  interp_little_temp hx _ hs := mix_little hx hs
  interp hx hv hj := by
    simpa using mix hx (s := 0) le_rfl (B := _) (by simpa using hv) hj
  interp_little hx hv hj := mix_little hx (s := 0) le_rfl (by simpa using hv) hj

/-! ## Transport -/

section
variable [HPeriod] {X : Hy (COp I J)}

theorem commute_ap {P : Hy (COp I I)} {Q : Hy (COp J J)}
    (h : Ready Conorm Conorm X) (hx : Conorm x)
    (hp : Ready Conorm Conorm P) (hq : Ready Conorm Conorm Q) :
    Ev ((Q ⊚ X - X ⊚ P) x + X (P x) = Q (X x)) := by
  filter_upwards [hq.mul_ap h hx, h.mul_ap hp hx] with i e f
  rw [MatOp.sub_ap, e, f, sub_add_cancel]

variable [Fintype I] [Fintype J] [RoughAPI] [ConCore.Estimates]

theorem rough_order {n : ℕ} {m : ℝ} (hx : MotifOver (k+n) b A x)
    (h : Rough b B m .T .T X) (hm : m ≤ n) :
    MotifOver k b (B * A) (X x) := by
  induction k generalizing x X with
  | zero =>
    rw [zero_add] at hx
    exact MotifOver.zero_iff.mpr ⟨h.ready.ap hx.conorm, (h.shift.order hm).omb_one.ap hx.temp⟩
  | succ k ih =>
    rw [Nat.succ_add] at hx
    obtain ⟨hy, hz⟩ := succ.mp hx
    refine succ.mpr ⟨ih hy h, fun a => ?_⟩
    have hc : Rough b B m .T .T (omegaOp a ⊚ X - X ⊚ omegaOp a) := by
      simpa only [omegaOp, one_mul] using h.comm_momOp (coeff_omegaV a) (.of_forall (isTangent_omegaV a))
    exact ((ih hy hc).add (ih (hz a) h)).congr
      (commute_ap h.ready hx.conorm (ready_omegaOp a) (ready_omegaOp a))

theorem rough (hx : MotifOver k b A x) (h : Rough b B 0 .T .T X) :
    MotifOver k b (B * A) (X x) :=
  rough_order (n := 0) hx h (by simp)

variable {v : Hy (ESU → V 4)}

theorem mom (hx : MotifOver (k+1) b A x) (hv : Coeff b B v) (ht : Ev (IsTangent v)) :
    MotifOver k b (B * A) (momOp v x) := by
  obtain ⟨a, d, ha, hd, e⟩ := hv.mom_split (I := I) ht
  obtain ⟨hy, hz⟩ := succ.mp hx
  have hc (i) : MotifOver k b (B * A) ((scalarOp (a i) ⊚ omegaOp i) x) := by
    refine (rough (hz i) (ha i).rough_scalarOp).congr ?_
    exact (((ha i).rough_scalarOp (i := .T)).ready.mul_ap (ready_omegaOp i) hx.conorm).mono Eq.symm
  refine ((MotifOver.sum (s := Finset.univ) fun i _ => hc i).add (rough hy hd.rough_scalarOp)).congr ?_
  filter_upwards [e] with i e
  rw [e, MatOp.add_ap, MatOp.sum_ap]

omit [ConCore.Estimates] in
theorem half_div (hv : Coeff b B v) :
    Coeff b B (fun p => (vfDiv v p : ℂ) / 2) := by
  simpa only [div_eq_mul_inv, mul_one] using hv.div.ofReal.mul (.const_std (2 : ℂ)⁻¹)

theorem diff (hx : MotifOver (k+1) b A x) (hv : Coeff b B v) (ht : Ev (IsTangent v)) :
    MotifOver k b (B * A) (diffOp v x) := by
  have hm := (mom hx hv ht).smul (c := Complex.I) (.const _)
  simp only [one_mul] at hm
  refine (hm.sub (rough (succ.mp hx).1 (half_div hv).rough_scalarOp)).congr ?_
  filter_upwards [hv.per, hv.cm 1] with i hp hc
  rw [momOp_eq hp (by simpa using hc), MatOp.smul_ap, MatOp.add_ap, smul_smul]
  simp

omit [ConCore.Estimates] in
theorem via_bar (Q : CField I → CField I)
    (hc : ∀ y : Hy (CField I), Conorm y → Conorm (Q y))
    (hb : ∀ y r, Ball 1 y r → Ball 1 (Q y) r)
    (he : ∀ [Period] (a) (y : CField I), (-omegaOp a) (Q y) = Q (omegaOp a y))
    (hx : MotifOver k b A x) : MotifOver k b A (Q x) := by
  induction k generalizing x with
  | zero =>
    obtain ⟨r, hr, h⟩ := hx.ball
    exact MotifOver.zero_iff.mpr ⟨hc _ hx.conorm, _, hr.mono (hb _ _), h⟩
  | succ k ih =>
    obtain ⟨hy, hz⟩ := succ.mp hx
    refine succ.mpr ⟨ih hy, fun a => ?_⟩
    simpa only [← he, MatOp.neg_ap, neg_neg] using (ih (hz a)).neg

theorem via_mirror {M : Hy (COp I I)} (hs : Shift b 1 0 .T .T M)
    (hr : Ready Conorm Conorm M)
    (he : ∀ a, ∃ v : Hy (ESU → V 4), Coeff b 1 v ∧ Ev (IsTangent v) ∧
      Ev (M ⊚ momOp v = omegaOp a ⊚ M))
    (hx : MotifOver k b A x) : MotifOver k b A (M x) := by
  induction k generalizing x with
  | zero =>
    exact MotifOver.zero_iff.mpr ⟨hr.ap hx.conorm, by simpa using hs.l2.ap hx.ball⟩
  | succ k ih =>
    refine succ.mpr ⟨ih (succ.mp hx).1, fun a => ?_⟩
    obtain ⟨v, hv, ht, e⟩ := he a
    have hm := mom hx hv ht
    simp only [one_mul] at hm
    refine (ih hm).congr ?_
    filter_upwards [hr.mul_ap (hv.ready_momOp ht) hx.conorm,
      (ready_omegaOp a).mul_ap hr hx.conorm, e] with i h g e
    rw [← h, e, g]

variable [SeamAPI]

theorem mirror (hx : MotifOver k b A x) : MotifOver k b A (mirrorOp x) := by
  refine via_mirror shift_mirrorOp (ready_mirrorOp .T) (fun a => ?_) hx
  have hv := (coeff_omegaV (b := b) a).vfMirror
  refine ⟨_, hv, .of_forall (isTangent_omegaV a).mirror, ?_⟩
  filter_upwards [hv.cont] with i hi
  rw [mirrorOp_momOp hi, vfMirror_vfMirror, omegaOp]

theorem opposite (hx : MotifOver k b A x) : MotifOver k b A (oppositeOp x) := by
  refine via_mirror shift_oppositeOp (ready_oppositeOp .T) (fun a => ?_) hx
  have hv := (coeff_omegaV (b := b) a).opposite
  refine ⟨_, hv, .of_forall (isTangent_omegaV a).opposite, ?_⟩
  filter_upwards [hv.cont] with i hi
  rw [oppositeOp_momOp hi, omegaOp]
  simp only [ESU.opposite_opposite]

end

public theorem transport [BaseAPI] [RoughAPI] [SeamAPI] [ConCore.Estimates] :
    ConCore.Transport where
  rough := rough
  rough₁ hx h := by simpa using rough hx h
  rough_order := rough_order
  mom := mom
  diff := diff
  mirror := mirror
  opposite := opposite
  bar hx := by
    refine via_bar barOp (fun _ => Conorm.bar) (fun _ _ => bar_ball (fun _ _ _ => rfl)) ?_ hx
    intro _ a y
    rw [← barMat_ap_barOp (.of_rowFin (rowFin_omegaOp a)), omegaOp, barMat_momOp]
  cbar hx := by
    refine via_bar cbar (fun _ => Conorm.cbar) (fun _ _ h => h.cbar .one) ?_ hx
    intro _ a y
    rw [← cbarMat_ap_cbar (.of_rowFin (rowFin_omegaOp a)), omegaOp, cbarMat_momOp]

/-! ## Full regularity off the wall

One full derivative of a wall power times the field. Use the scalar
commutator identity and the tangential operator `Z D`, with `Z` the
wall multiplier. The matrix identities below can be applied exactly:
the outer frame derivative is row-finite, and the reorganized RHS
uses operators ready on the conormal domain.
-/

section

def Z (p : ESU) : ℂ := ESU.z p

def ZD (i : Fin 4) (p : ESU) : V 4 := ESU.z p • frameV i p

theorem diff_ZD [Period] (i : Fin 4) :
    diffOp (I := I) (ZD i) = scalarOp Z ⊚ frameOp i := by
  rw [diffOp_def, Finset.sum_eq_single i]
  · simp [ZD, frameV]; rfl
  · intro j _ h
    have e : (fun p => ((ZD i p j) : ℂ)) = 0 := by ext; simp [ZD, frameV, h]
    rw [e, map_zero, MatOp.zero_mul]
  · simp

theorem tangent_ZD (i : Fin 4) : IsTangent (ZD i) :=
  fun p hp => by simp [ZD, hp]

variable [HPeriod] [RoughAPI]

theorem ZDcoeff (i : Fin 4) : Coeff b 1 (ZD i) := by
  simpa only [mul_one] using! (coeff_z (b := b)).smul (coeff_frameV i)

theorem Zcoeff : Coeff b 1 Z := coeff_z.ofReal

theorem Zpow (k : ℕ) : Coeff b 1 (Z ^ k) := by
  simpa only [one_pow] using! (Zcoeff (b := b)).pow k

theorem dpow (b : Budget) (i : Fin 4) (k : ℕ) :
    ∃ d : Hy (ESU → ℂ), Coeff b 1 d ∧ Ev (Ederiv i (Z ^ (k+1)) = Z ^ k * d) := by
  have h := Zcoeff (b := b)
  induction k with
  | zero => exact ⟨_, h.ederiv i, .of_forall (by simp)⟩
  | succ k ih =>
    obtain ⟨d, hd, he⟩ := ih
    refine ⟨_, hd.add (h.ederiv i), ?_⟩
    filter_upwards [(Zpow (b := b) (k+1)).cm 1, h.cm 1, he] with n hk hz he
    funext p
    rw [pow_succ _ (_+1)]
    have e : Ederiv i (Z ^ (k+1) * Z) p =
        Ederiv i (Z ^ (k+1)) p * Z p + (Z ^ (k+1)) p * Ederiv i Z p :=
      frD_mul _ hk.cmAt hz.cmAt i
    rw [e, he, pow_succ]
    simp only [Pi.mul_apply]
    ring

variable [BaseAPI] [Fintype I]

omit [BaseAPI] in
theorem rscalar {a : Hy (ESU → ℂ)} (h : Coeff b B a) :
    Ready (Conorm (I := I)) Conorm (scalarOp a) :=
  (h.rough_scalarOp (i := .T)).ready

theorem sc_prod (hx : Conorm x) {a d : Hy (ESU → ℂ)}
    (h : Coeff b B a) (g : Coeff b A d) :
    Ev (scalarOp a (scalarOp d x) = scalarOp (a*d) x) := by
  filter_upwards [h.mul_scalarOp (I := I) g, (rscalar h).mul_ap (rscalar g) hx] with n e g
  rw [← g, e]
  rfl

theorem through_frame (hx : Conorm x) {d : Hy (ESU → ℂ)} (i : Fin 4)
    (hd : Coeff b 1 d) (he : Ev (Ederiv i (Z ^ (k+1)) = Z ^ k * d)) :
    Ev (frameOp i (scalarOp (Z ^ (k+1)) x) =
      scalarOp (Z ^ k) (scalarOp d x + diffOp (ZD i) x)) := by
  have h := Zpow (b := b) (k+1)
  have g := Zpow (b := b) k
  have r := (ZDcoeff (b := b) i).ready_diffOp (.of_forall (tangent_ZD i)) (I := I)
  filter_upwards [he, h.per, h.cm 1, sc_prod hx g hd, (rscalar g).mul_ap r hx,
    g.mul_scalarOp Zcoeff (I := I)] with n e hp hs ep er ez
  rw [← (rowFin_frameOp i).mul_ap, sub_eq_iff_eq_add.mp (comm_frameOp_scalarOp hp hs i), e,
    MatOp.add_ap, map_add, ep, ← er, diff_ZD, ← (colFin_frameOp i).mul_assoc, ez, pow_succ]
  rfl

theorem wall_eq (k : ℕ) :
    Ev ((wallOp (I := I)) ^ k = scalarOp (Z ^ k)) := by
  induction k with
  | zero => exact .of_forall (by intro; rw [MatOp.pow_zero, pow_zero, scalarOp_one])
  | succ k ih =>
    filter_upwards [ih, (Zcoeff (b := .base)).mul_scalarOp (Zpow k) (I := I)] with n ih e
    rw [MatOp.pow_succ, ih, pow_succ']
    exact e

theorem interior_pow [ConCore.Transport] (hx : MotifOver k b A x) :
    OBall b (full k) (scalarOp (Z ^ k) x) A := by
  induction k generalizing x with
  | zero =>
    simp only [Nat.cast_zero, SobWt.zero]
    exact hx.ball.congr (.of_forall (by intro; rw [pow_zero, scalarOp_one, MatOp.one_ap]))
  | succ k ih =>
    have hy := (succ.mp hx).1
    rw [Nat.cast_succ]
    refine by_energy (.of_forall (energy_full k)) ?_ fun i => ?_
    · refine (ih (hy.rough₁ Zcoeff.rough_scalarOp)).congr ?_
      simp only [pow_succ]
      exact sc_prod hx.conorm (Zpow (b := b) k) Zcoeff
    · obtain ⟨d, hd, he⟩ := dpow b i k
      have hv := hx.diff (ZDcoeff i) (.of_forall (tangent_ZD i))
      simp only [one_mul] at hv
      exact (ih ((hy.rough₁ hd.rough_scalarOp).add hv)).congr
        ((through_frame hx.conorm i hd he).mono Eq.symm)

variable [DivisionAPI] {a : Hy (ESU → ℂ)}

def Flat (a : ESU → ℂ) : Prop :=
  ∀ p, ESU.z p = 0 → ∀ᶠ q in 𝓝 p, a q = 0

omit [BaseAPI] in
theorem factor (ha : Coeff b B a) (hs : Ev (Flat a)) (k : ℕ) :
    ∃ d : Hy (ESU → ℂ), Coeff b B d ∧ Ev (a = Z ^ k * d) := by
  induction k generalizing a with
  | zero => exact ⟨_, ha, .of_forall (by simp)⟩
  | succ k ih =>
    have hz : Ev (∀ p, ESU.z p = 0 → a p = 0) :=
      hs.mono fun h p hp => (h p hp).self_of_nhds
    have h : Ev (Flat (wallDiv a)) := by
      filter_upwards [ha.cm 1, hz, hs] with i hc hz hs
      intro p hp
      filter_upwards [hs p hp] with q hq
      by_cases h : ESU.z q = 0
      · refine wallDiv_eq_zero hc hz h fun j => ?_
        exact (frD_congr ESU.frame j (show a =ᶠ[𝓝 q] fun _ => 0 from hs q h)).trans
          (frD_const ..)
      · simp [wallDiv, h, hq]
    obtain ⟨d, hd, e⟩ := ih (ha.divideWall hz) h
    refine ⟨_, hd, ?_⟩
    filter_upwards [e, hz] with i e hz
    rw [pow_succ', mul_assoc, ← e]
    funext p
    exact (smul_wallDiv (hz p)).symm

theorem off [ConCore.Transport] (hx : MotifOver k b A x) (ha : Coeff b B a)
    (hs : Ev (Flat a)) :
    OBall b (full k) (scalarOp a x) (B * A) := by
  obtain ⟨d, hd, e⟩ := factor ha hs k
  refine (interior_pow (hx.rough hd.rough_scalarOp)).congr ?_
  filter_upwards [sc_prod hx.conorm (Zpow k) hd, e] with i h e
  rw [h, e]

end

public theorem interior [BaseAPI] [RoughAPI] [DivisionAPI] [ConCore.Estimates] [ConCore.Transport] :
    ConCore.Interior where
  full_wall_pow hx := (interior_pow hx).congr ((wall_eq _).mono fun e => by rw [e])
  full_interior := off
  interior := by
    intro _ _ _ b _ _ _ hx ha hs s
    obtain ⟨k, hk⟩ := exists_nat_ge s
    obtain ⟨_, hx⟩ := hx.exists_motif k b
    exact (weaker (off hx ha hs) hk).fits

/-! ## Piecewise fields: compatibility of differentiation

Commute derivatives through coefficient multipliers so as to apply a
weak divergence formula across the wall (normal component matches by
tangency). Compare back to physical differentiation off the wall.
-/

open MeasureTheory

section
variable {v : ESU → V 4}

def vi (v : ESU → V 4) (i : Fin 4) (p : ESU) : ℂ := v p i

def div2 (v : ESU → V 4) (p : ESU) : ℂ := (vfDiv v p : ℂ) / 2

theorem vi_cm (hv : Cm ESU ∞ v) (i : Fin 4) : Cm ESU ∞ (vi v i) :=
  (hv.apply i).postcomp Complex.ofRealCLM.contDiff

theorem div2_cm (hv : Cm ESU ∞ v) : Cm ESU ∞ (div2 v) := by
  have : Cm ESU ∞ (vfDiv v) :=
    Cm.sum fun i _ => (hv.apply i).frD ESU.isDFrame _ (by simp)
  exact this.postcomp (Complex.ofRealCLM.contDiff.div_const 2)

theorem per_E {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Period]
    {f : ESU → E} (hf : Per f) (i : Fin 4) :
    Per (Ederiv i f) := by
  intro p
  rw [← Ederiv_shift, show (fun q => f (ESU.shift Period.len q)) = f from funext hf]

theorem per_vi [Period] (hp : Per v) (i : Fin 4) : Per (vi v i) :=
  fun p => by rw [vi, hp p]; rfl

theorem per_div2 [Period] (hp : Per v) : Per (div2 v) := by
  have h (i : Fin 4) : Per (fun p => v p i) := fun p => by simp only [hp p]
  have hd : Per (vfDiv v) := fun p => Finset.sum_congr rfl fun i _ => per_E (h i) i p
  intro p
  rw [div2, hd p]
  rfl

variable [Fintype I] {f : ESU → Arr I}

theorem Der_eq (v : ESU → V 4) (f : ESU → Arr I) :
    vfDer v f = ∑ i, fun p => vi v i p • Ederiv i f p := by
  funext p
  simp only [vfDer, Finset.sum_apply, vi, Complex.coe_smul]

theorem Mom_eq (v : ESU → V 4) (f : ESU → Arr I) :
    vfMom v f = (-Complex.I) • (vfDer v f + fun p => div2 v p • f p) := by
  funext p
  have e : div2 v p = (↑(vfDiv v p / 2) : ℂ) := by simp [div2]
  simp only [vfMom, Pi.smul_apply, Pi.add_apply, e, Complex.coe_smul]

theorem per_Mom [Period] (hv : Per v) (hp : Per f) : Per (vfMom v f) := by
  rw [Mom_eq, Der_eq]
  intro p
  simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, hp p, per_div2 hv p,
    per_vi hv _ p, per_E hp _ p]

variable [LocalPWAPI]

theorem pw_smul {u : ESU → ℂ} (hu : PW Set.univ u) (hf : PW Set.univ f) :
    PW Set.univ (fun p => u p • f p) :=
  (hu.prodMk hf).comp (φ := fun s => s.1 • s.2) (contDiff_fst.smul contDiff_snd)

theorem pw_Mom (hv : Cm ESU ∞ v) (hf : PW Set.univ f) : PW Set.univ (vfMom v f) := by
  rw [Mom_eq, Der_eq]
  refine pw_smul (.const _) (PW.add (PW.sum fun i _ => ?_) ?_)
  · exact pw_smul (.of_cm (vi_cm hv i)) (hf.ed isOpen_univ i)
  · exact pw_smul (.of_cm (div2_cm hv)) hf

variable [Period]

theorem weak_div (hv : Per v) (hs : Cm ESU ∞ v) (ht : IsTangent v)
    (hf : PW Set.univ f) (hp : Per f) :
    coeff (fun p => ∑ i, Ederiv i (fun q => vi v i q • f q) p) =
    ∑ i, frameOp i (coeff (fun q => vi v i q • f q)) := by
  obtain ⟨a, b, hf⟩ := hf
  have htw (i : Fin 4) :
      Twin Set.univ (fun q => vi v i q • f q) (fun q => vi v i q • a q) (fun q => vi v i q • b q) :=
    ((Twin.of_cm (vi_cm hs i)).prodMk hf).comp (φ := fun s => s.1 • s.2)
      (contDiff_fst.smul contDiff_snd)
  refine coeff_div_pw htw (fun i p => by simp only [per_vi hv i p, hp p]) ?_
  intro p h
  have hz : ∑ i, Ederiv i ESU.z p * v p i = 0 :=
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (ht p h)
  simp only [vi, Complex.coe_smul, smul_smul, ← Finset.sum_smul, hz, zero_smul]

variable [BaseAPI]

theorem one_comm {u : ESU → ℂ} (hu : Per u) (hs : Cm ESU ∞ u)
    (hf : PW Set.univ f) (i : Fin 4) :
    (scalarOp u ⊚ frameOp i) (coeff f) =
    frameOp i (coeff (fun p => u p • f p)) - coeff (fun p => Ederiv i u p • f p) := by
  have hd : Cm ESU ∞ (Ederiv i u) := hs.frD ESU.isDFrame _ (by simp)
  rw [← scalarOp_coeff (memLp_cylVol hs.continuous) hf.memLp_cyl,
    ← scalarOp_coeff (memLp_cylVol hd.continuous) hf.memLp_cyl,
    ← (rowFin_frameOp i).mul_ap, ← MatOp.sub_ap]
  rw [← comm_frameOp_scalarOp hu (hs.of_le (by simp)), sub_sub_cancel]

theorem diff_pw (hv : Per v) (hs : Cm ESU ∞ v) (ht : IsTangent v)
    (hf : PW Set.univ f) (hp : Per f) :
    diffOp v (coeff f) = coeff (vfDer v f) := by
  rw [diffOp_def, MatOp.sum_ap]
  refine (Finset.sum_congr rfl (fun i _ => one_comm (per_vi hv i) (vi_cm hs i) hf i)).trans ?_
  rw [Finset.sum_sub_distrib, ← weak_div hv hs ht hf hp, ← map_sum, ← map_sub, Der_eq]
  apply coeff_congr
  have hw : ∀ᵐ p ∂cylVol, ESU.z p ≠ 0 :=
    (ae_mono cylVol_le) (show ∀ᵐ p ∂volESU, ESU.z p ≠ 0 from by simpa [ae_iff] using SlabLaw.vol_wall)
  filter_upwards [hw] with p h
  rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  have hf' : CmAt ESU 1 f p := (hf.cmAt ⟨by simp [Slab], h⟩).of_le (by simp)
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : CmAt ESU 1 (vi v i) p := (vi_cm hs i).cmAt.of_le (by simp)
  exact (sub_eq_iff_eq_add').mpr (frD_smul ESU.frame hi hf' i)

theorem coeff_Mom (hs : Cm ESU ∞ v) (hf : PW Set.univ f) :
    coeff (vfMom v f) =
    (-Complex.I) • (coeff (vfDer v f) + scalarOp (div2 v) (coeff f)) := by
  rw [Mom_eq, map_smul, map_add, scalarOp_coeff (memLp_cylVol (div2_cm hs).continuous) hf.memLp_cyl]

theorem coeff_Der (hs : Cm ESU ∞ v) (hf : PW Set.univ f) :
    coeff (vfDer v f) =
    ∑ i, scalarOp (vi v i) (coeff (Ederiv i f)) := by
  rw [Der_eq, map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (scalarOp_coeff (memLp_cylVol (vi_cm hs i).continuous) (hf.ed isOpen_univ i).memLp_cyl).symm

theorem mom_pw [RoughAPI] (hv : Per v) (hs : Cm ESU ∞ v) (ht : IsTangent v)
    (hf : PW Set.univ f) (hp : Per f) :
    momOp v (coeff f) = coeff (vfMom v f) := by
  rw [momOp_eq hv (hs.of_le (by simp)), MatOp.smul_ap, MatOp.add_ap,
    diff_pw hv hs ht hf hp, coeff_Mom hs hf]
  rfl

end

/-! ## Piecewise fields: estimates

First, qualitative regularity by repeating the physical formula.
Next, quantitative induction through any fixed order.
Finally recover a constant uniform even in the period.
-/

section

variable [RoughAPI] [HPeriod]

theorem cm_omega (a : Omega) : Cm ESU ∞ (omegaV a) := by
  refine cm_infty.mpr fun k => ?_
  obtain ⟨_, h⟩ := ((coeff_omegaV (b := .base) a).cm k).exists_point
  exact h

variable [BaseAPI] [LocalPWAPI] [Fintype I] {f : Hy (ESU → Arr I)}

theorem conorm_pw (hf : Ev (PW Set.univ f)) (hp : Ev (Per f)) : Conorm (coeff f) := by
  intro l
  have h : Ev (∃ g : ESU → Arr I, PW Set.univ g ∧ Per g ∧
      wordsOp (l.map omegaOp) (coeff f) = coeff g) := by
    induction l with
    | nil =>
      filter_upwards [hf, hp] with i hf hp
      exact ⟨_, hf, hp, by simp⟩
    | cons a l ih =>
      filter_upwards [ih, (coeff_omegaV (b := .base) a).per] with i h hv
      obtain ⟨_, hf, hp, e⟩ := h
      have hs := cm_omega a
      refine ⟨_, pw_Mom hs hf, per_Mom hv hp, ?_⟩
      rw [List.map_cons, wordsOp_cons, (rowFin_omegaOp a).mul_ap, e]
      exact mom_pw hv hs (isTangent_omegaV a) hf hp
  filter_upwards [h] with i h
  obtain ⟨_, hf, _, e⟩ := h
  rw [e]
  exact fits_coeff hf.memLp_cyl

theorem of_pw [ConCore.Transport] (hf : Ev (PW Set.univ f)) (hp : Ev (Per f))
    (h : dNorm k cylVol f ≲[b] A) : MotifOver k b A (coeff f) := by
  induction k generalizing f with
  | zero =>
    have hy := conorm_pw hf hp
    simp only [dNorm_zero] at h
    refine MotifOver.zero_iff.mpr ⟨hy, RBall.iff.mpr ⟨hy.l2, ?_⟩⟩
    exact (Budget.Bound.of_le (.of_forall (wnorm_nonneg ..))
      (hf.mono fun hf => wnorm_coeff_le hf.memLp_cyl)).trans
        ((Budget.Bound.const _).mul_left h)
  | succ k ih =>
    have hx := ih hf hp ((Budget.Bound.of_le (.of_forall dNorm_nonneg)
      (.of_forall (dNorm_eds (l := k) (is := []) (by simp)))).trans h)
    refine succ.mpr ⟨hx, fun a => ?_⟩
    have hv := coeff_omegaV (b := b) a
    have hs := cm_omega a
    have hy (i : Fin 4) : MotifOver k b A
        (scalarOp (vi (omegaV a) i) (coeff (Ederiv i f))) := by
      refine (ih (hf.mono fun h => h.ed isOpen_univ i)
        (hp.mono fun h => per_E h i) ?_).rough₁ (hv.apply i).ofReal.rough_scalarOp
      exact (Budget.Bound.of_le (.of_forall dNorm_nonneg)
        (.of_forall (dNorm_eds (l := k) (is := [i]) (by simp)))).trans h
    have hd : Coeff b 1 (div2 (omegaV a)) := half_div hv
    have hz := ((MotifOver.sum (s := Finset.univ) (fun i _ => hy i)).add
      (hx.rough₁ hd.rough_scalarOp)).smul (c := -Complex.I) (.const _)
    simp only [one_mul] at hz
    refine hz.congr ?_
    filter_upwards [hf, hp, hv.per] with i hf hp hv
    rw [omegaOp, mom_pw hv hs (isTangent_omegaV a) hf hp, coeff_Mom hs hf, coeff_Der hs hf]

end

section

theorem relax {C r : Hy ℝ} (hc : Near atTop C) (hA : Ev (0 ≤ A))
    (h : r ≲[.base] A) : Ev (r ≤ C * A) := by
  obtain ⟨d, _, hd⟩ := Budget.bound_base.mp h
  filter_upwards [hA, hd, near_atTop.mp hc d] with i hA hd hi
  exact (le_abs_self r).trans (hd.trans (by
    rw [abs_of_nonneg hA]
    exact mul_le_mul_of_nonneg_right hi hA))

variable [BaseAPI] [RoughAPI] [LocalPWAPI] [ConCore.Transport] [ConCore.Estimates]

theorem pw_uniform (I : Type) [Fintype I] (k : ℕ) :
    ∀ᶠ C : ℝ in atTop, ∀ [Period] (f : ESU → Arr I), PW Set.univ f → Per f →
      Ball (temp k) (coeff f) (C * dNorm k cylVol f) ∧
      ∀ l : List Omega, l.length ≤ k →
        Ball 1 (wordsOp (l.map omegaOp) (coeff f)) (C * dNorm k cylVol f) := by
  refine eventually_iff_near.mpr fun C hc => ev_forall.mpr fun p =>
    ev_forall.mpr fun f => ev_imp.mpr fun hf => ev_imp.mpr fun hp => ?_
  let : HPeriod := ⟨p⟩
  have h := of_pw (b := .base) hf hp (k := k) .rfl
  refine Ev.and ?_ ((List.finite_length_le Omega k).eventually_all.mpr fun l hl => ?_)
  · obtain ⟨_, ht, he⟩ := h.temp
    filter_upwards [ht, relax hc (.of_forall dNorm_nonneg) he] with i ht he using ht.mono he
  · obtain ⟨_, ht, he⟩ := h.bound l hl
    filter_upwards [ht, relax hc (.of_forall dNorm_nonneg) he] with i ht he using ht.mono he

public theorem piecewise : ConCore.Piecewise where
  momOp_coeff_pw hv hs ht _ hf hp := mom_pw hv hs ht hf hp
  diffOp_coeff_pw hv hs ht _ hf hp := diff_pw hv hs ht hf hp
  conorm_pw := conorm_pw
  of_pw := of_pw
  ball_conorm_pw I _ k := by
    obtain ⟨C, hc, h⟩ := ((eventually_ge_atTop 1).and (pw_uniform I k)).exists
    exact ⟨C, hc, fun hf hp => (h _ hf hp).2⟩
  ball_temp_pw I _ k := by
    obtain ⟨C, hc, h⟩ := ((eventually_ge_atTop 1).and (pw_uniform I k)).exists
    exact ⟨C, hc, fun hf hp => (h _ hf hp).1⟩

end

end

/-!
# Width estimates including products and their adjoints

Proofs toward `ConAPI`, supposing the basic product estimate. We prove
an exact product-rule identity as matrices, and use iterated commutators
to propagate bounds on strings of derivatives. A factor from the common
width scale pays for two conormal derivatives on the multiplier field.
-/

open scoped Extensions.Matrix

open Ultra Micro
open scoped ContDiff ComplexConjugate Matrix.Norms.Elementwise

sb_fix_matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-! ## Product rule -/

section

open MeasureTheory

variable (i : I)

/- Put the vector into column i. -/

open Classical in
def place : Arr J →L[ℝ] Matrix J I ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun v => Matrix.of fun j k => if k = i then v j else 0
    map_add' := by
      intros
      ext j k
      simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
      split <;> simp
    map_smul' := by
      intros
      ext j k
      simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply]
      split <;> simp }

theorem place_mulVec (v : Arr J) (x : Arr I) : (place i v).mulVec x = x i • v := by
  classical
  funext j
  change ∑ k, (if k = i then v j else 0) * x k = x i * v j
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact mul_comm _ _

variable {f : ESU → Arr J} {v : ESU → V 4}

theorem vfDer_place (hf : Cm ESU 1 f) :
    vfDer v (fun p => place i (f p)) = fun p => place i (vfDer v f p) := by
  funext p
  unfold vfDer
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  exact congrArg _ (frD_clm ESU.frame hf.cmAt (place i) j)

omit [Fintype I] in
theorem cont_vfDer (hf : Cm ESU 1 f) (hv : Cm ESU 1 v) :
    Continuous (vfDer v f) :=
  (show Cm ESU 0 (vfDer v f) from Cm.sum fun j _ =>
    ((hv.apply j).of_le (by simp)).smul (hf.frD ESU.isDFrame _ (by simp))).continuous

variable [Period] [BaseAPI] {y : CField I}

/-- Exchange the role of multiplying factor and argument. -/
theorem exchange (hy : Fits 1 y) (hf : Continuous f) :
    mulY i y (coeff f) = matrixOp (fun p => place i (f p)) y := by
  have h := (CRep.to_fn hy).memLp
  have hi : MemLp (fun p => toFn y p i) 2 cylVol :=
    (ContinuousLinearMap.proj i : Arr I →L[ℝ] ℂ).comp_memLp' h
  rw [mulY, scalarOp_coeff hi (memLp_cylVol hf)]
  conv => rhs; arg 2; rw [← coeff_toFn hy]
  rw [matrixOp_coeff _ h]
  · simp_rw [place_mulVec]
  · exact memLp_cylVol ((place i).continuous.comp hf)

theorem leibniz [RoughAPI] (hp : Per v) (hv : Cm ESU 1 v)
    (hI : MMaps 1 (full (-1)) (momOp (I := I) v))
    (hJ : MMaps 1 (full (-1)) (momOp (I := J) v))
    (hy : Fits 1 y) (hdy : Fits 1 (momOp v y)) :
    momOp (I := J) v ⊚ mulY i y =
      mulY i (momOp v y) + mulY i y ⊚ ((-Complex.I) • diffOp v) := by
  refine MatOp.ext_col fun q => ?_
  have hf : Cm ESU 1 (cWave q) := (cm_cWave q).of_le (by simp)
  have hfp := (CRep.wave q).per
  have hg := hf.postcomp (place i).contDiff
  simp only [Function.comp_def] at hg
  have hgp : Per (fun p => place i (cWave q p)) := fun p => by simp only [hfp p]
  have h0 := mmaps_matrixOp (memLp_cylVol hg.continuous)
  have hn := mmaps_matrixOp_full hgp (n := 1) hg (s := -1) (by simp)
  rw [MatOp.add_col, MatOp.mul_col, MatOp.mul_col, ← MatOp.ap_unit, ← MatOp.ap_unit,
    ← MatOp.ap_unit, ← coeff_cWave, MatOp.smul_ap, diffOp_coeff hv.continuous hfp hf, map_smul,
    exchange i hy hf.continuous, exchange i hdy hf.continuous,
    exchange i hy (cont_vfDer hf hv)]
  rw [← hJ.mul_ap h0 hy, ← hn.mul_ap hI hy, ← vfDer_place i hf, ← MatOp.smul_ap,
    ← momOp_comm_matrixOp hp hv hgp hg, MatOp.sub_ap, add_sub_cancel]

end

variable {k : ℕ} {b : Budget} {A B C p : Hy ℝ} {y : Hy (CField I)}
  {T : Hy (COp J K)}

omit [Fintype I] [Fintype J] in
theorem mulY_smul [Period] (i : I) (y : CField I) (s : ℂ) :
    mulY (J := J) i (s • y) = s • mulY i y := by
  rw [mulY, mulY, ← map_smul, map_smul]
  rfl

section
variable [HPeriod] [RoughAPI] {v : Hy (ESU → V 4)}

theorem gain_one (h : Smooth b B (-1) T) : OMB b 1 (full 1) T B := by
  simpa using h.shift.one_omb

theorem corrected (h : Smooth b B (-1) T) (hv : Coeff b 1 v) :
    Smooth b B (-1) (((-Complex.I) • diffOp v) ⊚ T - T ⊚ momOp v) := by
  have h₁ := h.comm_momOp hv
  have h₂ := ((half_div hv).smooth_scalarOp.smul (-Complex.I)).mul h
  simp only [one_mul, zero_add, norm_neg, Complex.norm_I] at h₁ h₂
  apply (h₁.sub h₂).congr
  filter_upwards [hv.mom_eq (I := K)] with n e
  rw [e, smul_add, MatOp.add_mul]
  abel

variable [BaseAPI] [ConCore.Product]

theorem product_comm (hy : Conorm y) (i : I) (h : Smooth b B (-1) T)
    (hv : Coeff b 1 v) (ht : Ev (IsTangent v)) :
    Ev (momOp v ⊚ (mulY i y ⊚ T) - (mulY i y ⊚ T) ⊚ momOp v =
      mulY i (momOp v y) ⊚ T + mulY i y ⊚ (((-Complex.I) • diffOp v) ⊚ T - T ⊚ momOp v)) := by
  have h2 := h.shift.omb (s := 1) (t := 2) (by norm_num)
  have hd := (hv.shift_diffOp (I := K)).omb (s := 2) (t := 1) (by norm_num)
  filter_upwards [hv.per, hv.cm 1, hy.l2, ((hv.ready_momOp ht).ap hy).l2,
    (hv.shift_momOp (I := I)).one_omb.maps,
    (hv.shift_momOp (I := K)).one_omb.maps,
    (hv.shift_momOp (I := J)).omb_one.maps,
    hd.maps, hy.mmaps_mulY (J := K) i, (gain_one h).maps, h2.maps]
    with n hp hv hy hdy mi mk mj d hm h₁ h₂
  rw [← mk.mul_assoc hm h₁, leibniz i hp hv mi mk hy hdy, MatOp.add_mul,
    add_sub_assoc, hm.mul_assoc (d.smul _) h₂, hm.mul_assoc h₁ mj, MatOp.mul_sub]

end

/-! ## A finite-order width calculus

`Narrow`: width through k. Its operator counterpart `Thin`
tests a commutator at a time, always with direct operator bounds
on the raw matrices.
-/

variable {α : Type} [HPeriod] {s : Hy (α → ℂ)} {v : Hy (α → ESU → V 4)}
  {x : Hy (CField J)} {X Y : Hy (COp J K)}

section

omit [Fintype I] [Fintype J] [Fintype K]

def Thin (b : Budget) (A : Hy ℝ) (s : Hy (α → ℂ)) (v : Hy (α → ESU → V 4)) :
    ℕ → Hy (COp J K) → Prop
  | 0, X => OMB b 1 1 X A
  | k+1, X => Thin b A s v k X ∧
      ∀ a, Thin b A s v k (chainFam s v a ⊚ X - X ⊚ chainFam s v a)

theorem Thin.congr (h : Thin b A s v k X) (e : Ev (X = Y)) : Thin b A s v k Y := by
  induction k generalizing X Y with
  | zero => exact RMB.congr h e
  | succ k ih =>
    refine ⟨ih h.1 e, fun a => ih (h.2 a) ?_⟩
    filter_upwards [e] with n e
    rw [e]

theorem Thin.add (h : Thin b A s v k X) (g : Thin b A s v k Y) :
    Thin b A s v k (X + Y) := by
  induction k generalizing X Y with
  | zero => exact RMB.add h g
  | succ k ih =>
    refine ⟨ih h.1 g.1, fun a => (ih (h.2 a) (g.2 a)).congr (.of_forall ?_)⟩
    intro n
    rw [MatOp.mul_add, MatOp.add_mul]
    abel

theorem Thin.smul {c : Hy ℂ} (h : Thin b A s v k X) (hc : ‖c‖ ≲[b] 1) :
    Thin b A s v k (c • X) := by
  induction k generalizing X with
  | zero => simpa [Thin] using RMB.smul h hc
  | succ k ih =>
    refine ⟨ih h.1, fun a => (ih (h.2 a)).congr (.of_forall ?_)⟩
    intro n
    rw [MatOp.mul_smul, MatOp.smul_mul, smul_sub]

theorem Thin.dag (h : Thin b A s v k X) :
    Thin b A s v k X† := by
  induction k generalizing X with
  | zero => simpa [Thin] using RMB.dag h
  | succ k ih =>
    refine ⟨ih h.1, fun a => ?_⟩
    have hc : ‖-(s a / conj (s a))‖ ≲[b] 1 :=
      .of_le (.of_forall (norm_nonneg _)) (.of_forall (by
        intro _
        simp only [norm_neg, norm_div, Complex.norm_conj]
        exact div_self_le_one _))
    refine ((ih (h.2 a)).smul hc).congr (.of_forall ?_)
    intro _
    have e : s a / conj (s a) * conj (s a) = s a := by
      by_cases h : s a = 0
      · simp [h]
      · exact div_mul_cancel₀ _ (by simpa)
    simp only [chainFam, MatOp.dag_sub, MatOp.dag_mul, MatOp.dag_smul, dag_momOp,
      MatOp.smul_mul, MatOp.mul_smul, smul_sub, neg_smul, smul_smul, neg_mul, e]
    abel

end

section
variable [RoughAPI] {D : Hy (α → COp J J)} {z : Hy (CField J)}

theorem Narrow.congr (hx : Narrow k b A D x) (e : Ev (x = z)) : Narrow k b A D z :=
  ⟨hx.1.congr e, fun l hl => (hx.2 l hl).congr (e.mono fun e => congrArg _ e)⟩

theorem Narrow.add (hx : Narrow k b A D x) (hz : Narrow k b A D z) :
    Narrow k b A D (x + z) :=
  ⟨hx.1.add hz.1, fun l hl => by
    simp only [map_add]
    exact (hx.2 l hl).add (hz.2 l hl)⟩

theorem r_chain (hc : ChainValid b s v) (a : α) :
    Ready (Conorm (I := J)) Conorm (chainFam s v a) :=
  ((hc.coeff a).ready_momOp (hc.tangent a)).smul (s a)

theorem Thin.ap (h : Thin b B s v k X) (r : Ready Conorm Conorm X)
    (hc : ChainValid b s v) (hx : Narrow k b C (chainFam s v) x) :
    Narrow k b (B * C) (chainFam s v) (X x) := by
  induction k generalizing X x with
  | zero =>
    exact narrow_zero.mpr ⟨r.ap hx.1, RMB.ap h hx.ball⟩
  | succ k ih =>
    obtain ⟨hx, hz⟩ := (narrow_succ (r_chain hc)).mp hx
    refine (narrow_succ (r_chain hc)).mpr ⟨ih h.1 r hx, fun a => ?_⟩
    have hu := ih (h.2 a) (((r_chain hc a).mul r).sub (r.mul (r_chain hc a))) hx
    exact (hu.add (ih h.1 r (hz a))).congr (commute_ap r hx.1 (r_chain hc a) (r_chain hc a))

theorem thin_rough (hc : ChainValid b s v) (h : Rough b B 0 .T .T X) (k : ℕ) :
    Thin b B s v k X := by
  induction k generalizing X with
  | zero => exact h.shift.l2
  | succ k ih =>
    refine ⟨ih h, fun a => ih ?_⟩
    have hc' := (h.comm_momOp (hc.coeff a) (hc.tangent a)).smul (s a)
    simp only [one_mul] at hc'
    simp only [chainFam, MatOp.smul_mul, MatOp.mul_smul, ← smul_sub]
    exact hc'.mono ((hc.scalar a).mul_left .rfl)

theorem Narrow.motif (hx : Narrow k b A (chainFam s v) x)
    (hc : ChainValid b s v) (hp : 1 ≲[b] p) (hw : ChainCovers J s v p) :
    MotifOver k b (p^k * A) x := by
  induction k generalizing x with
  | zero =>
    simpa using (MotifOver.zero_iff.mpr ⟨hx.1, hx.ball⟩)
  | succ k ih =>
    obtain ⟨hx, hz⟩ := (narrow_succ (r_chain hc)).mp hx
    simp only [pow_succ', mul_assoc, ← narrow_omega, narrow_succ ready_omegaOp]
    refine ⟨narrow_omega.mpr ((ih hx).mono ?_), fun w => narrow_omega.mpr ?_⟩
    · convert hp.mul (Budget.Bound.rfl (x := p^k * A)) using 1
      simp
    obtain ⟨a, ha⟩ := hw w
    refine ((ih (hz a)).rsmul (c := p) .rfl).congr ?_
    obtain ⟨_, _, _, h⟩ := hp
    filter_upwards [ha, h] with i ha h
    have h0 : p ≠ 0 := by intro e; norm_num [e] at h
    rw [ha, MatOp.smul_ap, ← Complex.coe_smul, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr h0)]

end

/-! ## Products -/

section
variable [RoughAPI] [ConCore.Product]

theorem prod_omb (hy : MotifOver 2 b A y) (i : I) (h : Smooth b B (-1) T) :
    OMB b 1 1 (mulY i y ⊚ T) (A * B) :=
  (hy.omb_mulY i).mul (gain_one h)

theorem prod_ap (hy : Conorm y) (i : I) (h : Smooth b B (-1) T) (hx : Ev (Fits 1 x)) :
    Ev ((mulY i y ⊚ T) x = mulY i y (T x)) := by
  filter_upwards [hy.mmaps_mulY (J := K) i, (gain_one h).maps, hx]
    with n hy h hx using hy.mul_ap h hx

variable [BaseAPI]

theorem thin_prod (hc : ChainValid b s v) (hp : 1 ≲[b] p) (hw : ChainCovers I s v p)
    (hy : Narrow (k+2) b A (chainFam s v) y) (i : I) (h : Smooth b B (-1) T) :
    Thin b (p^2 * A * B) s v k (mulY i y ⊚ T) := by
  induction k generalizing y T with
  | zero => exact prod_omb (hy.motif hc hp hw) i h
  | succ k ih =>
    obtain ⟨hy₁, hz⟩ := (narrow_succ (r_chain hc)).mp hy
    refine ⟨ih hy₁ h, fun a => ?_⟩
    have hg := corrected h (hc.coeff a)
    refine ((ih (hz a) h).add ((ih hy₁ hg).smul (hc.scalar a))).congr ?_
    filter_upwards [product_comm hy.1 i h (hc.coeff a) (hc.tangent a)] with n e
    rw [chainFam, chainFam, chainFam, MatOp.smul_ap, mulY_smul,
      MatOp.smul_mul, MatOp.smul_mul (r := s a), MatOp.mul_smul, ← smul_sub, e, smul_add]

end

/-! ## Return to conormal words -/

section
omit [Fintype I] [Fintype J] [Fintype K]

theorem omega_chain [UIdx] :
    chainFam (I := I) 1 omegaV = omegaOp := by
  funext a
  simp [chainFam, omegaOp]

theorem omega_valid [RoughAPI] : ChainValid b 1 omegaV :=
  ⟨fun _ => .const _, coeff_omegaV, fun a => .of_forall (isTangent_omegaV a)⟩

theorem omega_cover : ChainCovers I 1 omegaV 1 :=
  fun w => ⟨w, .of_forall (by simp [omega_chain])⟩

theorem omega_narrow : Narrow k b A (chainFam 1 omegaV) y ↔ MotifOver k b A y := by
  simp only [omega_chain, narrow_omega]

theorem thin_omb (l : List Omega) (h : Thin b B 1 omegaV l.length X) :
    OMB b 1 1 (adWord (l.map omegaProbe) X) B := by
  induction l using List.reverseRecOn generalizing X with
  | nil =>
    simp only [List.map_nil, adWord_nil]
    exact h
  | append_singleton l a ih =>
    simp only [List.length_append, List.length_singleton] at h
    have g := ih (h.2 a)
    simp only [List.map_append, List.map_cons, List.map_nil, adWord_append,
      adWord_cons, adWord_nil]
    simp only [omega_chain] at g
    exact g

end

section
variable [BaseAPI] [RoughAPI] [ConCore.Product]

theorem thin_omega (hy : MotifOver (k+2) b A y) (i : I) (h : Smooth b B (-1) T) :
    Thin b (A * B) 1 omegaV k (mulY i y ⊚ T) := by
  simpa only [one_pow, one_mul] using
    thin_prod omega_valid .rfl omega_cover (omega_narrow.mpr hy) i h

variable [ConCore.Estimates]

theorem ready_prod (hy : Conorm y) (i : I) (h : Smooth b B (-1) T) :
    Ready Conorm Conorm (mulY i y ⊚ T) := by
  refine ready_conorm_of_omega fun l => ?_
  obtain ⟨_, hmot⟩ := hy.exists_motif (l.length + 2) b
  exact (thin_omb l (thin_omega hmot i h)).maps

theorem mot_prod (hy : MotifOver (k+2) b A y) (i : I) (h : Smooth b B (-1) T)
    (hx : MotifOver k b C x) :
    MotifOver k b (A * B * C) ((mulY i y ⊚ T) x) :=
  omega_narrow.mp ((thin_omega hy i h).ap
    (ready_prod hy.conorm i h) omega_valid (omega_narrow.mpr hx))

end

omit [HPeriod] in
public theorem action [BaseAPI] [RoughAPI] [ConCore.Product] [ConCore.Estimates] :
    ConCore.ProductAction where
  ready_mulY := ready_prod
  mulY_mul_ap := prod_ap
  omb_mulY_mul := prod_omb
  mulY_mul := mot_prod
  mulY_ap hy i h hx := (mot_prod hy i h hx).congr (prod_ap hy.conorm i h hx.conorm.l2)
  dag_mulY_mul hy i h hx :=
    omega_narrow.mp ((thin_omega hy i h).dag.ap
      (ready_prod hy.conorm i h).dag omega_valid (omega_narrow.mpr hx))

theorem width_ap [RoughAPI] (hc : ChainValid b s v)
    (r : Ready Conorm Conorm X) (h : ∀ k, Thin b B s v k X)
    (hx : Width b C (chainFam s v) x) (cx : Conorm x) :
    Width b (B * C) (chainFam s v) (X x) :=
  fun l => ((h l.length).ap r hc ⟨cx, fun l _ => hx l⟩).2 l le_rfl

omit [HPeriod] in
public theorem width [BaseAPI] [RoughAPI] [ConCore.Product] [ConCore.Estimates] :
    ConCore.WidthAction where
  rough hx cx h hc := width_ap hc h.ready (thin_rough hc h) hx cx
  mulY_mul hy cy i h hx cx hc _ hp hw := by
    have ht := fun k => thin_prod (k := k) hc hp hw ⟨cy, fun l _ => hy l⟩ i h
    simpa only [mul_comm, mul_left_comm, mul_assoc] using width_ap hc (ready_prod cy i h) ht hx cx
  dag_mulY_mul hy cy i h hx cx hc _ hp hw := by
    have ht := fun k => (thin_prod (k := k) hc hp hw ⟨cy, fun l _ => hy l⟩ i h).dag
    simpa only [mul_comm, mul_left_comm, mul_assoc] using
      width_ap hc (ready_prod cy i h).dag ht hx cx

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.ConProof

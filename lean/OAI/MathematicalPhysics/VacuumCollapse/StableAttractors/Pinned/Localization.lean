module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.PinnedWorld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.PolyAt

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WorldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Chop -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSmoothMul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Polynomial

-- internal

/-!
# Spatial localization [V M2.2, M6]

We work with actual witnesses for activity, localized in the ordinary
standard-part sense. One can localize down to any inverse-polynomial
scale as well (useful for source excision).

Start with a polynomial high test with zero slots and non-negligible
pairing; narrow its spatial support while preserving all this (`focus`).
Use cutoffs costing only polynomial growth. In each coordinate we
sweep a smooth transition across the unit ball; the detected pairing
splits telescopically into local readings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false

noncomputable section

open Focus Aug Set Filter Topology

variable {c : Source.Config} {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)} {D : Shade j K p}

/-! ## Cutting off high tests -/

public theorem cMod_poly {d k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X d → E)} (hf : ∀ x : ℋ (X d), K.PolyAt k f x) :
    Tail.CMod K k f := /-impl-/ by
  let F : ℋ (X d → ℝ) := fun x => ∑ i ∈ Finset.Iic k, ‖iteratedFDeriv ℝ i f x‖
  obtain ⟨b, hb⟩ := Scale.Modt.uniform (K := K) (f := F) (.ev (fun _ => True)) fun x _ =>
    Scale.Modt.sum _ fun i hi => ((hf x).iter _ (by exact_mod_cast Finset.mem_Iic.mp hi)).norm
  refine ⟨K.val ^ b, (K.pow_mag b).1.modt, ?_⟩
  have h : Ev (∀ x, ContDiffAt ℝ k f x ∧ ‖F x‖ ≤ K.val ^ b) :=
    Ev.forall_iff.mpr fun x => ((hf x).reg k le_rfl).and (hb x (Ev.all trivial))
  evt [h]
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => (h x).1), fun w hw x => ?_⟩
  have ax (i : Fin d) : ‖axis (X d) i‖ = 1 := by
    change ‖Pi.single (M := fun _ => ℝ) i 1‖ = 1
    rw [Pi.norm_single, Real.norm_eq_abs, abs_one]
  rw [pds_eq_iter _ ((h x).1.of_le (by exact_mod_cast hw))]
  apply (ContinuousMultilinearMap.le_opNorm ..).trans
  simp only [ax, Finset.prod_const_one, mul_one]
  exact (Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_Iic.mpr hw)).trans
      ((le_abs_self _).trans (h x).2)

-- begin internal

open Torus HScale
open scoped ContDiff
variable {k : ℕ}

private def bump : ContDiffBump (0 : X 3) := ⟨1, 1.5, by norm_num, by norm_num⟩

private def prep (f : X 3 → ℝ) (x : X 3) : ℂ := (bump x * f x : ℝ)

/-- Multiply on unit ball, passing through torus. -/
private def tint (f : X 3 → ℝ) (y : State c) : State c :=
  chop false (roll (prep f)) y

open Metric Scale

private lemma prep_support (f : X 3 → ℝ) :
    Function.support (prep f) ⊆ closedBall 0 1.5 := by
  refine fun x hx => ball_subset_closedBall ?_
  change x ∈ ball 0 bump.rOut
  rw [← bump.support_eq]
  intro h
  exact hx (by simp [prep, h])

private lemma tint_ok (hk : 5 ≤ k) {f : ℋ (X 3 → ℝ)} {y : ℋ (State c)}
    (hf : ∀ x : ℋ (X 3), ∀ x₀, Cv x x₀ → K.PolyAt k f x)
    (hy : Test K k y) :
    Test K k (tint f y) ∧ Ev (∀ x, ‖x‖ ≤ 1 →
      (tint f y).decode.pair x = (f x : ℂ) • y.decode.pair x) := by
  have hp : Tail.CMod K k (prep f) := by
    refine cMod_poly fun x => ?_
    by_cases hc : ∃ x₀, Cv x x₀
    · obtain ⟨x₀, hc⟩ := hc
      have hb := PolyAt.of_cv (n := k) (K := K) bump.contDiff.contDiffAt hc
      exact (hb.mul (hf _ _ hc)).clm (L := Complex.ofRealCLM) (.of_cv cv_const)
    · refine PolyAt.zero.congr fun z hz => ?_
      by_contra h
      obtain ⟨z₀, -, cv⟩ := exists_cv_mem (isCompact_closedBall 0 1.5)
        ((Ev.not_iff.mpr h).mono fun h => prep_support f (a := z) (Ne.symm h))
      exact hc ⟨_, cv_transfer cv hz.symm⟩
  obtain ⟨r, hr, hp⟩ := hp
  obtain ⟨C, -, hC⟩ := cBd_roll (E := ℂ) 3 (isBounded_closedBall (x := 0) (r := 1.5))
  have hkr : (5 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · obtain ⟨B, hB⟩ := chop_op false c (k := k) k
      (abs_of_nonneg (Nat.cast_nonneg k)).le (abs_le.mpr (by constructor <;> linarith only [hkr]))
    refine Test.of_bd (b := B * (C*r) * y.norm k)
      (.mul (.mul (.of_cv cv_const) (.mul (.of_cv cv_const) hr)) hy.norm) ?_
    evt [hp, hy.has] with hp has
    have h := hB (CBdD.of_fc (per_roll _) (hC (prep_support f) hp))
    rw [ite_eq_right (by decide), zero_add] at h
    exact h.bd has.bd
  evt [hp, hy.has] with hp has
  have hc : closedBall 0 1.5 ⊆ cube 3 :=
    (closedBall_subset_ball (lt_of_lt_of_le (by norm_num) Real.two_le_pi)).trans
      (ball_subset_cube _)
  intro x hx
  have hb := hC (prep_support f) hp
  have he := chop_pair false (per_roll _) hb.continuous
    ((CBdD.of_fc (per_roll _) hb).has.tor_summable (by norm_num; linarith only [hkr])) hk has x
  have hx' : x ∈ closedBall 0 1 := by simpa
  rw [roll_eqOn_cube ((prep_support f).trans hc)
    (hc (closedBall_subset_closedBall (by norm_num) hx'))] at he
  rwa [prep, bump.one_of_mem_closedBall hx', one_mul] at he

-- end internal

/-- Cut by a standard scalar multiplier on the unit ball (and clear slots). -/
public theorem Test.cut {k₀ : ℕ} (hk : 5 ≤ k₀) {y : ℋ (State c)} (hy : Test K k₀ y)
    {f : X 3 → ℝ} (hf : COn k₀ f univ) :
    ∃ z : ℋ (State c), Test K k₀ z ∧ Ev (z.slots = 0 ∧ ∀ x, ‖x‖ ≤ 1 →
      z.decode.pair x = (f x : ℂ) • y.decode.pair x) := /-impl-/ by
  obtain ⟨h, h'⟩ := tint_ok hk (f := f)
    (fun _ _ cv => .of_cv (hf _ (mem_univ _)) cv) hy
  exact ⟨_, h, h'.mono fun h => ⟨rfl, h⟩⟩

/-! ## Narrowing -/

-- begin internal
-- Cutoffs swept through the i-th coordinate.

private def fan (i : Fin 3) (R : ℝ) (n : ℕ) (x : X 3) : ℝ :=
  Real.smoothTransition (n - R*(x i+1))

open Ode.Polynomial in
private lemma fan_poly (i : Fin 3) {R : ℋ ℝ} {n : ℋ ℕ} (hR : K.Modt R)
    (x : ℋ (X 3)) (x₀) (cv : Cv x x₀) :
    K.PolyAt k (fan i R n) x := by
  have h : K.PolyAt k (fun z : X 3 => R*(z i+1)) x :=
    .mul (.const hR) (.of_cv (by fun_prop) cv)
  refine poly_of_boost fun _ hy _ hL => ?_
  apply Gauge.Drift.smoothTransition
  exact (Gauge.Drift.const (fun [Cur] => (n : ℝ))).sub (poly_sym hL (h.transfer hy)).drift

-- An appreciable pairing can be localized in one coordinate
-- by a telescoping sum of smooth transition differences.

private lemma step_norm (g : ℕ → ℂ) (N : ℕ) :
    ∃ n : ℕ, n ≤ N ∧ ‖g N - g 0‖ ≤ N * ‖g (n+1)-g n‖ := by
  rcases N.eq_zero_or_pos with rfl | hN
  · exact ⟨0, by simp⟩
  obtain ⟨n, hn, max⟩ := Finset.exists_max_image (Finset.range N)
    (fun n => ‖g (n+1)-g n‖) ⟨0, by simpa⟩
  refine ⟨n, (Finset.mem_range.mp hn).le, ?_⟩
  rw [← Finset.sum_range_sub]
  simpa using norm_sum_le_of_le _ max

-- end internal

/-- Across polynomially many steps, non-negligible net change requires a loud step. -/
public lemma loud_step (g : ℋ (ℕ → ℂ)) {N : ℋ ℕ}
    (hm : K.Modt (fun [Cur] => (N : ℝ))) (h : ¬ K.Negl (g N - g 0)) :
    ∃ n : ℋ ℕ, Ev (n ≤ N) ∧ ¬ K.Negl (g (n+1)-g n) := /-impl-/ by
  obtain ⟨n, hn⟩ := Ev.exists_iff.mp (Ev.all (step_norm g N))
  refine ⟨n, hn.mono And.left, fun he => h ?_⟩
  exact (hm.mul_negl he.norm).mono_norm (hn.mono And.right)

/-- High test, slot-free, with non-negligible reading. -/
public structure Hearable (D : Shade j K p) (t : ℋ ℝ) (y : ℋ (State c)) : Prop where
  ok : Test K (workHi c) y
  slots : Ev (y.slots = 0)
  heard : ¬ K.Negl (D.ℓ t y)

-- begin internal
-- The two ends of the sweep, and a bound on the overlap.

private lemma fan_zero {x : X 3} (i : Fin 3) {R : ℝ} (hR : 0 < R) (hx : ‖x‖ ≤ 1) :
    fan i R 0 x = 0 := by
  have h := (abs_le.mp ((norm_le_pi_norm x i).trans hx)).1
  apply Real.smoothTransition.zero_of_nonpos
  rw [Nat.cast_zero, sub_nonpos]
  exact mul_nonneg hR.le (by linarith)

private lemma fan_one {x : X 3} (i : Fin 3) {R : ℝ} (hR : 0 < R) {N : ℕ}
    (hN : 2*R+1 ≤ N) (hx : ‖x‖ ≤ 1) :
    fan i R N x = 1 := by
  have h := (abs_le.mp ((norm_le_pi_norm x i).trans hx)).2
  apply Real.smoothTransition.one_of_one_le
  linarith [mul_le_mul_of_nonneg_left h hR.le]

private lemma fan_ne {x : X 3} {i : Fin 3} {R : ℝ} {n : ℕ}
    (hne : fan i R (n+1) x ≠ fan i R n x) :
    |n - R*(x i+1)| ≤ 1 := by
  unfold fan at hne
  push_cast at hne
  rw [abs_le]
  constructor
  · by_contra! h
    exact hne ((Real.smoothTransition.zero_of_nonpos (by linarith)).trans
      (Real.smoothTransition.zero_of_nonpos (by linarith)).symm)
  · by_contra! h
    exact hne ((Real.smoothTransition.one_of_one_le (by linarith)).trans
      (Real.smoothTransition.one_of_one_le (by linarith)).symm)

private def region (j : Job c) (t : ℝ) (y : State c) : Set (X 3) :=
  {x ∈ j.base.slice t | y.decode.pair x ≠ 0}

section

variable (h : D.Valid v) {t : ℋ ℝ} {y : ℋ (State c)} (hy : Hearable D t y)

include h hy

private lemma retain {z : ℋ (State c)} (hz : Test K (workHi c) z)
    (he : Ev (Snap.Agree (j.base.slice t) z.decode y.decode)) :
    ¬ K.Negl (D.ℓ t z) := by
  have le : work c ≤ workHi c := Nat.add_le_add_left (by decide) _
  refine fun hf => hy.heard (hf.congr ?_)
  evt [he, h.agree, (hz.lower le).has, (hy.ok.lower le).has] with he agree hz hy
  exact agree _ _ _ hz hy he

private lemma point : ∃ x : ℋ (X 3), Ev (x ∈ region j t y) := by
  apply Ev.exists_iff.mp
  by_contra hh
  refine retain h hy Test.zero ?_ (.congr .zero (Ev.all (map_zero _).symm))
  evt [Ev.not_iff.mpr hh, hy.slots] with hh hz
  rw [State.decode_zero]
  exact ⟨hz.symm, fun x hx => (not_not.mp fun hn => hh ⟨x, hx, hn⟩).symm⟩

variable [c.Ready] {R : ℋ ℝ} (hr : Ev (0 < R)) (hm : K.Modt R)
include hr hm

/-- Narrow an audible state in coordinate i. -/
private lemma narrow (i : Fin 3) :
    ∃ z : ℋ (State c), Hearable D t z ∧
      Ev (region j t z ⊆ region j t y ∧
        ∀ x ∈ region j t z, ∀ w ∈ region j t z, dist (x i) (w i) ≤ 2/R) := by
  have hk : 5 ≤ workHi c := by unfold workHi; omega
  let N : ℋ ℕ := ⌈2*R+1⌉₊
  have hNm : K.Modt (fun [Cur] => (N : ℝ)) := by
    have h : K.Modt (2*R+1+1) := .add (.add (.mul (.of_cv cv_const) hm)
      (.of_cv cv_const)) (.of_cv cv_const)
    refine h.mono_norm (hr.mono fun h => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (N : ℝ))]
    exact (Nat.ceil_lt_add_one (by positivity)).le

  -- Differences of cutoffs.
  let z : ℋ (ℕ → State c) := fun n => tint (fan i R n) y
  have diff (n m : ℋ ℕ) :
      Test K (workHi c) (z n - z m) ∧ Ev ((z n - z m).slots = 0 ∧
        ∀ x ∈ j.base.slice t, (z n - z m).decode.pair x =
          ((fan i R n x : ℂ) - fan i R m x) • y.decode.pair x) := by
    obtain ⟨pn, en⟩ := tint_ok hk (fan_poly (n := n) i hm) hy.ok
    obtain ⟨pm, em⟩ := tint_ok hk (fan_poly (n := m) i hm) hy.ok
    refine ⟨pn.sub pm, ?_⟩
    evt [pn.has, pm.has, en, em] with pn pm en em
    refine ⟨sub_self _, fun x hx => ?_⟩
    have sx := norm_slice h.toWorld.valid.small hx
    rw [sub_smul, ← en x sx, ← em x sx]
    change (z n).Has _ at pn
    change (z m).Has _ at pm
    rw [State.decode_sub hk pn pm]; rfl

  -- The full sweep detects, so some step detects.
  have lo : ¬ K.Negl (D.ℓ t (z N) - D.ℓ t (z 0)) := by
    obtain ⟨p, e⟩ := diff N 0
    intro low
    refine retain h hy p ?_ (low.congr (Ev.all (map_sub ..).symm))
    evt [hr, e, hy.slots] with hr e slots
    refine ⟨e.1.trans slots.symm, fun x hx => ?_⟩
    have sx := norm_slice h.toWorld.valid.small hx
    rw [e.2 x hx, fan_zero _ hr sx, fan_one _ hr (Nat.le_ceil _) sx]
    simp
  obtain ⟨n, -, l⟩ := loud_step (fun m => D.ℓ t (z m)) hNm lo
  obtain ⟨pd, ed⟩ := diff (n+1) n
  refine ⟨_, ⟨pd, ed.mono And.left, fun hs => l (hs.congr (Ev.all (map_sub ..)))⟩, ?_⟩

  -- Region estimate from fan_ne.
  evt [ed, hr]
  refine ⟨fun x hx => ⟨hx.1, fun he => hx.2 ?_⟩, ?_⟩
  · rw [ed.2 x hx.1, he, smul_zero]
  have loc (x) (hx : x ∈ region j t (z (n+1) - z n)) :
      |n - R*(x i+1)| ≤ 1 := by
    refine fan_ne fun he => hx.2 ?_
    rw [ed.2 x hx.1, he, sub_self, zero_smul]
  intro x hx w hw
  rw [Real.dist_eq, le_div_iff₀ hr, ← abs_of_pos hr, ← abs_mul]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (loc x hx), abs_le.mp (loc w hw)]

private lemma narrow_many (I : Finset (Fin 3)) :
    ∃ z : ℋ (State c), Hearable D t z ∧
      Ev (region j t z ⊆ region j t y ∧
        ∀ x ∈ region j t z, ∀ w ∈ region j t z, ∀ i ∈ I, dist (x i) (w i) ≤ 2/R) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨y, hy, Ev.all (by simp)⟩
  | @insert i I _ ih =>
    obtain ⟨z, hz, e⟩ := ih
    obtain ⟨w, hw, f⟩ := narrow h hz hr hm i
    refine ⟨w, hw, ?_⟩
    evt [e, f]
    refine ⟨f.1.trans e.1, fun x hx y hy k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact f.2 x hx y hy
    · exact e.2 x (f.1 hx) y (f.1 hy) k hk

end

-- end internal

public section

namespace Shade.Valid

variable [c.Ready]
variable (h : D.Valid v) {t : ℋ ℝ} {y : ℋ (State c)}
  (hy : Test K (workHi c) y) (hz : Ev (y.slots = 0))
  (hn : ¬ K.Negl (D.ℓ t y))
include h hy hz hn

/-- Focus a high test with zero slots and non-negligible pairing.
Only concerned with the nonzero region of the decoded pair on the slice. -/
theorem focus (d : ℝ) :
    ∃ (z : ℋ (X 3)) (y' : ℋ (State c)),
      Test K (workHi c) y' ∧
      Ev (y'.slots = 0 ∧ z ∈ j.base.slice t ∧ y'.decode.pair z ≠ 0 ∧
        ∀ x ∈ j.base.slice t, y'.decode.pair x ≠ 0 →
          y.decode.pair x ≠ 0 ∧ dist x z ≤ K.val ^ (-d)) ∧
      ¬ K.Negl (D.ℓ t y') := /-impl-/ by
  have ha : Hearable D t y := ⟨hy, hz, hn⟩
  have hr : Ev (0 < 2*K.val^d) := Ev.all (mul_pos (by norm_num) (Real.rpow_pos_of_pos K.pos _))
  obtain ⟨w, hw, e⟩ := narrow_many h ha hr (.mul (.of_cv cv_const) (K.pow_mag d).1.modt)
    Finset.univ
  obtain ⟨z, hz⟩ := point h hw
  refine ⟨z, w, hw.ok, ?_, hw.heard⟩
  evt [hz, e, hw.slots] with hz e hs
  refine ⟨hs, hz.1, hz.2, fun x hx hne => ⟨(e.1 ⟨hx, hne⟩).2, ?_⟩⟩
  apply (dist_pi_le_iff (Real.rpow_pos_of_pos K.pos _).le).mpr
  intro i
  refine (e.2 x ⟨hx, hne⟩ z hz i (Finset.mem_univ _)).trans ?_
  rw [Real.rpow_neg K.pos.le, div_mul_eq_div_div, div_self (by norm_num : (2 : ℝ) ≠ 0), one_div]

/-- Detect possible activity by focusing and taking standard part:
the limiting point must be on the source or active. -/
theorem localize_time {s : ℝ} (ht : Cv t s) :
    ∃ (x : X 4) (z : ℋ (X 3)), x 0 = s ∧ Cv z x.tail ∧
      Ev (z ∈ j.base.slice t ∧ y.decode.pair z ≠ 0) ∧
      (x ∈ j.D.punct → x ∈ j.arena ∧ D.Tapped x t) := /-impl-/ by
  obtain ⟨z, w, hw, e, ne⟩ := h.focus hy hz hn 1
  have hs := h.toWorld.valid
  obtain ⟨q, -, cv⟩ := exists_cv_mem (isCompact_closedBall 0 1) (x := z)
    (e.mono fun he => by simpa using norm_slice hs.small he.2.1)
  refine ⟨X.cons s q, z, rfl, by simpa, ?_, ?_⟩
  · exact e.mono fun ⟨_, hx, hne, h⟩ => ⟨hx, (h _ hx hne).1⟩
  intro hx
  have cm : Cv (X.cons t z) (X.cons s q) :=
    X.continuous_cons.continuousAt.tendsto.comp (ht.prodMk_nhds cv)
  have mem := cm.mem_closed hs.closed (e.mono fun he => he.2.1)
  refine ⟨⟨mem, hx⟩, w, ht, hw, e.mono And.left, fun x he => ?_, ne⟩
  rw [X.tail_cons]
  have large : Tendsto (fun (_ : Cur) => K.val) _ atTop :=
    tendsto_atTop.2 K.large
  apply cv.congr_dist
  refine squeeze_zero' (Ev.all dist_nonneg) ?_ (tendsto_inv_atTop_zero.comp large)
  evt [e, he]
  rw [dist_comm]
  simpa [Real.rpow_neg K.pos.le] using (e.2.2.2 x he.1 he.2).2

end Shade.Valid

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

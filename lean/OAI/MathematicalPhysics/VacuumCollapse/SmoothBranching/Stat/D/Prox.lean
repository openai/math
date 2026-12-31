module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.CapAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Integrals

/-!
# Intrinsic density at a newly constructed vacuum

The contraction construction (V.D11–12) yields a gauged solution on the entire
cylinder. The homogeneous gauge equation at a fixed point involves perturbed
coefficients, hence we need gauge injectivity for **rough** perturbations.

To obtain intrinsic density we need an infinitesimal version. Instead of additionally
building a parametrix, use and linearize the same nonlinear solver. It works also
for sufficiently small right-hand sides. We don't differentiate the *map* producing
solutions: take a subnet of difference quotients; mere size proportional to
the right-hand side suffices. Gauge elimination runs on the linearized equation.
Finally pass to twist sectors by Cesàro averaging and compactness once more.
All this is post-contraction, with no uniformity of constants needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cyl Render _root_.Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut Topology

local notation "T" => V 4
local notation "J" => densityLevel

/-- Solve the gauged system with prescribed right-hand side `r`. Base metric `g`,
gauge block `b`, metric update `h`, cap stress `S`, command `a`. -/
public structure Gauged (α : ℝ) (g : Tensor) (b : BlockField)
    (h S : Tensor) (a : VField) (r : Tensor) : Prop where
  good : Good (g + h)
  cap : Cap α S
  top : grav (g + h) - S + gaugeZ b (gaugeC b h - a) = r
  div : divert (g + h) S = 0

namespace Prox

/-! ## Twisted solutions by averaging -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type} {l : Filter ι} {k : ℕ}

theorem compact [FiniteDimensional ℝ E] {r : ℝ} {f : ι → T → E}
    {u : Ultrafilter ι} (hf : ∀ᶠ i in (u : Filter ι), CdBall (k + 1) (f i) r) :
    ∃ g, CdBall k g r ∧ TendsCOn k u f g {0}ᶜ ∧ Tendsto f u (𝓝 g) := by
  have h (x : T) : ∃ z, Tendsto (fun i => f i x) u (𝓝 z) := by
    obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : E) r).ultrafilter_le_nhds
      (u.map (fun i => f i x)) (le_principal_iff.mpr (hf.mono fun i hi =>
        Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hi.eval x)))
    exact ⟨z, hz⟩
  choose g hg using h
  have ht := tendsto_pi_nhds.mpr hg
  have h₀ : g 0 = 0 := tendsto_nhds_unique_of_eventuallyEq (hg 0) tendsto_const_nhds
    (hf.mono fun i hi => hi.isCd.at_zero)
  have hc := cd_ascoli ht hf
  exact ⟨g, cdBall_of_tendsCOn hc h₀ (hf.mono fun i hi => hi.lower (Nat.le_succ k)), hc, ht⟩

variable {p : ℕ} {z : Circle} {α : ℝ}

def mean (p : ℕ) (z : Circle) (v : Fin 2 → T → E) (n : ℕ) :=
  (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, twShift p z j v

theorem tendsto_twShift {v : ι → Fin 2 → T → E} {w} (h : Tendsto v l (𝓝 w)) (m : ℤ) :
    Tendsto (fun i => twShift p z m (v i)) l (𝓝 (twShift p z m w)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun x => ?_
  simp only [twShift_def, recenter_apply]
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_cscale tendsto_const_nhds h) i) _

theorem gap_mean (p : ℕ) (z : Circle) (v : Fin 2 → T → E) (n : ℕ) :
    twShift p z 1 (mean p z v n) - mean p z v n =
      (n : ℝ)⁻¹ • (twShift p z n v - twShift p z 0 v) := by
  simp only [mean, map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib, ← twShift_add]
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_comm _ (1 : ℤ)] using
    congrArg ((n : ℝ)⁻¹ • ·)
      (Finset.sum_range_sub (fun j : ℕ => twShift p z j v) n)

local notation "uℕ" => (Ultrafilter.of (atTop : Filter ℕ))
local notation "ωℕ" => (uℕ : Filter ℕ)

/-- Ultralimit of twist averages. Boundedness through level k+1 gives compactness at k. -/
theorem mean_limit [FiniteDimensional ℝ E] (p : ℕ) (z : Circle) {v : Fin 2 → T → E} {r}
    (hv : ∀ i, CdBall (k + 1) (v i) r) :
    ∃ w, LoopTwist p z w ∧ ∀ i, CdBall k (w i) (2 * r) ∧
      TendsCOn k ωℕ (fun n => mean p z v n i) (w i) {0}ᶜ := by
  have hm (i) : ∀ᶠ n in ωℕ, CdBall (k + 1) (mean p z v n i) (2 * r) := by
    apply Ultrafilter.of_le
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h := (cdGauge_valid (k + 1)).smul (n : ℝ)⁻¹
      ((cdGauge_valid _).sum (t := Finset.range n) fun j _ => cdBall_twShift p z j hv i)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, abs_of_pos (by positivity),
      inv_mul_cancel_left₀ (by positivity)] at h
    simpa only [mean, Pi.smul_apply, Finset.sum_apply]
  choose w wb wc wt using fun i => compact (hm i)
  refine ⟨w, twists_iff_fixed.mpr (sub_eq_zero.mp ?_), fun i => ⟨wb i, wc i⟩⟩
  have ht : Tendsto (mean p z v) ωℕ (𝓝 w) := tendsto_pi_nhds.mpr wt
  apply tendsto_nhds_unique ((tendsto_twShift ht 1).sub ht)
  simp only [gap_mean]
  choose y _ _ hy using fun i => compact (u := uℕ)
    (.of_forall fun n => cdBall_twShift p z n hv i)
  have h : Tendsto (fun n : ℕ => twShift p z n v) ωℕ (𝓝 y) := tendsto_pi_nhds.mpr hy
  have h' : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) ωℕ (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _)).inv_tendsto_atTop
  simpa only [zero_smul] using h'.smul (h.sub_const (twShift p z 0 v))

variable {x : T} {f : ι → T → E} {f₀ : T → E}

open scoped _root_.ContDiff

theorem tpd {m n : ℕ∞ω} (h : TendsCAt m l f f₀ x) (hn : n + 1 ≤ m) (i) :
    TendsCAt n l (fun j => pd i (f j)) (pd i f₀) x :=
  (h.fderiv_right hn).clm_apply tendsCAt_fixed

theorem tj1 (h : TendsCAt 1 l f f₀ x) :
    Tendsto (fun j => rj1 (f j) x) l (𝓝 (rj1 f₀ x)) := by
  refine (h.tendsto_apply tendsto_const_nhds).prodMk_nhds (.smul tendsto_const_nhds ?_)
  exact tendsto_pi_nhds.mpr fun i =>
    (tpd (n := 0) h le_rfl i).tendsto_apply tendsto_const_nhds

theorem tj2 (h : TendsCAt 2 l f f₀ x) :
    Tendsto (fun j => rj2 (f j) x) l (𝓝 (rj2 f₀ x)) := by
  refine (tj1 (h.of_le (by decide))).prodMk_nhds (.smul tendsto_const_nhds ?_)
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    (tpd (n := 0) (tpd (n := 1) h le_rfl j) le_rfl i).tendsto_apply tendsto_const_nhds

variable {g : Tensor}

theorem periodOp (hg : Loops p g) : PeriodOp 2 p (gravLin g) where
  at_zero _ := gravLin_at_zero ..
  congr _ _ _ := gravLin_congr .rfl
  map_add := (gravLin_linear g).add
  map_smul a _ := (gravLin_linear g).smul a _
  comm {h} _ := by
    have := gravLin_dilate (show (0 : ℝ) < 2 ^ (p : ℤ) by positivity) g h
    rwa [show dilate _ g = g from hg] at this

theorem mean_sol (hg : Loops p g) {R v : Fin 2 → Tensor}
    (ht : Twists p z R) (hv : ∀ i, IsCd 2 (v i))
    (hc : ∀ i, Cap α (gravLin g (v i) - R i))
    {n : ℕ} (hn : 0 < n) (i : Fin 2) (hx : x ∈ region α) :
    gravLin g (mean p z v n i) x = R i x := by
  have one (m : ℤ) : gravLin g (twShift p z m v i) x = R i x := by
    rw [(periodOp hg).map_twShift hv, ← ht.fixed m]
    simp only [twShift_def, recenter_apply, cscale_apply, Finset.sum_apply, Pi.smul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [show gravLin g (v j) _ = _ from sub_eq_zero.mp (hc j _ ((dy_mem_region _).mpr hx))]
  rw [mean, Pi.smul_apply, Finset.sum_apply, (gravLin_linear g).smul,
    (periodOp hg).map_sum (fun _ _ => isCd_twShift _ _ _ hv _)]
  simp only [Pi.smul_apply, Finset.sum_apply, one, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)]

/-- Reduce to real solutions on the cover, with no periodicity requirement but
one level extra regularity. -/
theorem intrinsic_of_cover (hp : 0 < p) (hg : Loops p g)
    (solve : ∀ r : Tensor, (cdGauge (J + 20)).mem r → divert g r = 0 →
      ∃ v, (cdGauge (J + 1)).mem v ∧ Cap α (gravLin g v - r)) :
    Intrinsic α p g := by
  intro z R ht hm hd
  choose v hv hc using fun i => solve (R i) (Twists.cd_mem ht hp hm i) (hd i)
  choose r hr using hv
  obtain ⟨M, hM⟩ := Set.finite_range r |>.bddAbove
  obtain ⟨w, tw, hw⟩ := mean_limit p z (r := M) fun i =>
    CdBall.mono (hr i) (hM (Set.mem_range_self i))
  refine ⟨w, tw, fun i => (hw i).1.isCd, fun i x hx => sub_eq_zero.mpr ?_⟩
  have le : (2 : ℕ∞ω) ≤ J := by
    exact_mod_cast (show 2 ≤ J by rw [densityLevel_eq']; omega)
  have hv₂ (j) : IsCd 2 (v j) :=
    (hr j).1.of_le (le.trans (Nat.cast_le.mpr (Nat.le_succ J)))
  have h := tj2 (((hw i).2 x hx.1).of_le le)
  have ht' : Tendsto (fun n => gravLin g (mean p z v n i) x) ωℕ (𝓝 (gravLin g (w i) x)) := by
    simp only [gravLin, puncture_eq _ (ne_zero_of_mem_region hx)]
    exact (ContinuousLinearMap.continuous _).continuousAt.tendsto.comp h
  exact tendsto_nhds_unique_of_eventuallyEq ht' tendsto_const_nhds
    (Ultrafilter.of_le atTop ((eventually_gt_atTop 0).mono fun n hn =>
      mean_sol hg ht hv₂ hc hn i hx))

/-! ## Gauge equation -/

variable {n : ℕ∞ω} {b : BlockField}

theorem tpunc (hx : x ≠ 0) (h : TendsCAt n l f f₀ x) :
    TendsCAt n l (fun j => puncture (f j)) (puncture f₀) x :=
  h.congr ((tendsto_snd.eventually (eventually_ne_nhds hx)).mono
    fun _ hy => (puncture_eq _ hy).symm) (puncture_ev _ hx).symm

theorem trj (hx : x ≠ 0) (h : TendsCAt (n + 1) l f f₀ x) :
    TendsCAt n l (fun j => rj1 (f j)) (rj1 f₀) x :=
  (h.of_le (le_self_add ..)).prodMk ((contDiffAt_rad hx).tendsCAt.smul
    (TendsCAt.pi (fun i => tpd h le_rfl i)))

open Render.Gravity

theorem tC {bs : ι → BlockField} {gs : ι → Tensor}
    (hx : x ≠ 0) (hb : TendsCAt (n + 1) l bs b x) (hg : TendsCAt (n + 1) l gs g x) :
    TendsCAt n l (fun j => gaugeC (bs j) (gs j)) (gaugeC b g) x := by
  unfold gaugeC
  exact tpunc hx (((trj hx hb).prodMk (trj hx hg)).post
    (cJet_cd contDiffAt_fst contDiffAt_snd))

theorem tZ {u : ι → VField} {w}
    (hx : x ≠ 0) (hb : ContDiffAt ℝ n b x) (hu : TendsCAt (n + 1) l u w x) :
    TendsCAt n l (fun j => gaugeZ b (u j)) (gaugeZ b w) x := by
  unfold gaugeZ
  exact tpunc hx ((((contDiffAt_dir hx).tendsCAt.prodMk hb.tendsCAt).prodMk (trj hx hu)).post
    (zJet_cd contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd))

theorem cd_of_mem {v : T → E} (hv : (cdGauge k).mem v) (hle : n ≤ k) : IsCd n v :=
  let ⟨_, h⟩ := hv; h.1.of_le hle

theorem gaugeC_mem (hb : (cdGauge 5).mem b) (hg : (cdGauge 5).mem g) :
    (cdGauge 3).mem (gaugeC b g) := by
  have hc : IsCd 3 (gaugeC b g) :=
    gaugeC_isCd (cd_of_mem hb (by decide)) (cd_of_mem hg (by decide))
  suffices ∃ r, ∀ j, ∀ y ∈ band 0 (0 + shift 1), cnorm 3 (recenter j (gaugeC b g)) y ≤ r by
    obtain ⟨r, hr⟩ := this
    exact ⟨_, cdBall_of_band zero_lt_one hc.at_zero (le_max_left 0 r) fun j y hy =>
      ⟨(hc.recenter _).contDiffAt hy.1, (hr _ y hy).trans (le_max_right ..)⟩⟩
  -- Otherwise take a limit of recentered inputs through level 4.
  by_contra! hf
  let u := Ultrafilter.of (atTop : Filter ℝ)
  choose j y hy hh using hf
  obtain ⟨x, hx, ht⟩ := (isCompact_band ..).ultrafilter_le_nhds (u.map y)
    (le_principal_iff.mpr (show ∀ᶠ r in (u : Filter ℝ), _ from .of_forall hy))
  obtain ⟨_, hb⟩ := hb
  obtain ⟨_, hg⟩ := hg
  obtain ⟨_, _, tb, _⟩ := compact (k := 4) (u := u) (.of_forall fun r => CdBall.recenter hb (j r))
  obtain ⟨_, _, tg, _⟩ := compact (k := 4) (u := u) (.of_forall fun r => CdBall.recenter hg (j r))
  have c := tendsto_cnorm (k := 3) hx.1 (l := (u : Filter ℝ)) (y := y) ht
    (tC hx.1 (tb x hx.1) (tg x hx.1))
  have e (r) : gaugeC (recenter (j r) b) (recenter (j r) g) = recenter (j r) (gaugeC b g) :=
    gaugeC_dilate (show (0 : ℝ) < 2 ^ j r by positivity) _ _
  simp only [e] at c
  exact not_tendsto_atTop_of_tendsto_nhds c
    (tendsto_atTop_mono (f := id) (fun r => (hh r).le) (tendsto_id'.mpr (Ultrafilter.of_le _)))

theorem gauge_equation [Gravity.API] {h S r : Tensor} {a : VField}
    (hg : IsCd 3 (g + h)) (hb : IsCd 1 b) (hw : IsCd 2 (gaugeC b h - a)) (hr : IsCd 1 r)
    (H : Gauged α g b h S a r) :
    divert (g + h) (gaugeZ b (gaugeC b h - a)) = divert (g + h) r := by
  have hz : IsCd 1 (gaugeZ b (gaugeC b h - a)) := gaugeZ_isCd hb hw
  have e : gaugeZ b (gaugeC b h - a) - r + grav (g + h) = S := by
    rw [← H.top]; abel
  apply sub_eq_zero.mp
  rw [← (divert_linear _).sub hz hr]
  have he : IsCd 1 (grav (g + h)) := grav_isCd H.good hg
  simpa only [(divert_linear _).add (hz.sub hr) he, API.bianchi H.good hg, add_zero] using
    ((congrArg (divert (g + h)) e).trans H.div)

end Prox
open Prox

variable {α : ℝ} {g h S : Tensor} {a : VField} {b : BlockField}

/-- Recover the vacuum solution on `region α`, and identify the cap stress. -/
public theorem close_vacuum [Gravity.API]
    (hg : (cdGauge 6).mem g) (hb : (cdGauge 6).mem b)
    (hh : (cdGauge 6).mem h) (ha : (cdGauge 6).mem a)
    (H : Gauged α g b h S a 0) (ht : Triker (g + h) b) :
    gaugeC b h = a ∧ grav (g + h) = S ∧ Vac α (g + h) := by
  have hw := (cdGauge_valid _).sub_mem
    (gaugeC_mem ((cdGauge_drop (by decide)).mem hb) ((cdGauge_drop (by decide)).mem hh))
    ((cdGauge_drop (by decide)).mem ha)
  have eqn := gauge_equation (cd_of_mem ((cdGauge_valid _).add_mem hg hh) (by decide))
    (cd_of_mem hb (by decide)) (cd_of_mem hw (by decide)) .zero H
  have he := ht hw (eqn.trans (divert_linear _).zero)
  have hc := H.top
  rw [he, (gaugeZ_linear _).zero, add_zero, sub_eq_zero] at hc
  exact ⟨sub_eq_zero.mp he, hc, by rw [Vac, hc]; exact H.cap⟩

/-! ## Secants -/

namespace Prox

def fixup (b : BlockField) (v : Tensor) (c : VField) := gaugeZ b (gaugeC b v - c)

/-- The metric and command secants when solving with source `t • r`.
Keep just the first equation off the cap, and its divergence globally. -/
structure Secant (α : ℝ) (g : Tensor) (b : BlockField) (r : Tensor)
    (C t : ℝ) (v : Tensor) (c : VField) : Prop where
  top : Cap α (t⁻¹ • (grav (g + t • v) - grav g) + fixup b v c - r)
  div : divert (g + t • v) (fixup b v c) = divert (g + t • v) r
  bv : CdBall (J + 2) v C
  bc : CdBall 6 c C

variable {r : Tensor} {C : ℝ}

theorem six_le : 6 ≤ J := by rw [densityLevel_eq']; omega

theorem toSecant [Gravity.API]
    (hg : IsCd 3 (g + h)) (hb : IsCd 3 b) (hh : IsCd 1 h) (hr : IsCd 1 r)
    (hv : Vac α (g + h)) (he : gaugeC b h = a)
    {t : ℝ} (ht : t ≠ 0) {v : Tensor} {c : VField}
    (H : Gauged α g b (h + t • v) S (a + t • c) (t • r))
    (bv : CdBall (J + 2) v C) (bc : CdBall 6 c C) :
    Secant α (g + h) b r C t v c := by
  have vd : IsCd 3 v := by
    apply bv.isCd.of_le
    have := six_le
    exact_mod_cast (show 3 ≤ J + 2 by omega)
  have e : gaugeC b (h + t • v) - (a + t • c) = t • (gaugeC b v - c) := by
    rw [(gaugeC_linear b).add hh ((vd.of_le (by decide)).const_smul _),
      he, (gaugeC_linear b).smul, smul_sub, add_sub_add_left_eq_sub]
  have hw : IsCd 2 (gaugeC b (h + t • v) - (a + t • c)) := by
    rw [e]
    exact ((gaugeC_isCd hb vd).sub (bc.isCd.of_le (by decide))).const_smul _
  refine ⟨?_, ?_, bv, bc⟩
  · intro x hx
    have htop := H.top
    rw [e, (gaugeZ_linear b).smul, ← add_assoc] at htop
    have eq := congrFun htop x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, H.cap x hx, sub_zero] at eq
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hv x hx, sub_zero, fixup]
    rw [← inv_smul_smul₀ ht (gaugeZ _ _ _), ← smul_add, eq, inv_smul_smul₀ ht, sub_self]
  · have eqn := gauge_equation (by rw [← add_assoc]; exact hg.add (vd.const_smul _))
      (hb.of_le (by decide)) hw (hr.const_smul _) H
    rw [e, (gaugeZ_linear b).smul, (divert_linear _).smul, (divert_linear _).smul,
      ← add_assoc] at eqn
    exact smul_right_injective _ ht eqn

open Render.Gravity

variable {l : Filter ℝ} {x : T}

theorem grav_sec {v : ℝ → Tensor} {v₀ : Tensor} (hx : x ≠ 0)
    (hg : IsCd 2 g) (hd : Good g)
    (hl : Tendsto (fun t => t) l (𝓝 0)) (ne : ∀ᶠ t in l, t ≠ 0)
    (bv : ∀ᶠ t in l, IsCd 2 (v t)) (hv : TendsCAt 2 l v v₀ x) :
    Tendsto (fun t => t⁻¹ • (grav (g + t • v t) x - grav g x)) l (𝓝 (gravLin g v₀ x)) := by
  simp only [gravLin, grav, puncture_eq _ hx]
  let d := fun t => t • rj2 (v t) x
  have h : Tendsto d l (𝓝 0) := by simpa only [zero_smul] using hl.smul (tj2 hv)
  have h₁ : Tendsto (fun t => t⁻¹ • d t) l (𝓝 (rj2 v₀ x)) :=
    (tj2 hv).congr' (ne.mono fun _ ht => (inv_smul_smul₀ ht _).symm)
  have he := (ein_diff (g := rj2 g x) (det_ne_of_good hd hx)).hasFDerivAt
  apply (he.hasFDerivWithinAt (s := Set.univ) |>.lim h (.of_forall fun _ => trivial) h₁).congr'
  filter_upwards [bv] with t ht
  rw [rj2_linear.add hg (ht.const_smul _), rj2_linear.smul, Pi.add_apply, Pi.smul_apply]

theorem post₂ {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (D : A → A → B) {f g : ℝ → A} {a b}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (hc : ContinuousAt (fun p : A × A => D p.1 p.2) (a, b)) :
    Tendsto (fun t => D (f t) (g t)) l (𝓝 (D a b)) :=
  hc.tendsto.comp (hf.prodMk_nhds hg)

theorem divert_lim {gs s : ℝ → Tensor} (hx : x ≠ 0)
    (hd : Good g) (hg : TendsCAt 1 l gs g x) (hs : TendsCAt 1 l s S x) :
    Tendsto (fun t => divert (gs t) (s t) x) l (𝓝 (divert g S x)) := by
  simp only [divert, puncture_eq _ hx]
  have hc : ContDiffAt ℝ 0 (fun p => dJet (dir x) p.1 p.2) (rj1 g x, rj1 S x) :=
    dJet_cd contDiffAt_const contDiffAt_fst contDiffAt_snd (det_ne_of_good hd hx)
  exact post₂ (dJet (dir x)) (tj1 hg) (tj1 hs) hc.continuousAt

theorem secant_limit (hg : IsCd 2 g) (hd : Good g) (hb : (cdGauge 5).mem b)
    (hr : IsCd 1 r) (hdiv : divert g r = 0) (ht : Triker g b)
    (H : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ v c, Secant α g b r C t v c) :
    ∃ v, (cdGauge (J + 1)).mem v ∧ Cap α (gravLin g v - r) := by
  let L := Ultrafilter.of (𝓝[>] (0 : ℝ))
  let l : Filter ℝ := L
  have le : l ≤ 𝓝[>] (0 : ℝ) := Ultrafilter.of_le _
  have hl : Tendsto (fun t => t) l (𝓝 0) :=
    tendsto_id.mono_left (le.trans nhdsWithin_le_nhds)
  have ne : ∀ᶠ t in l, t ≠ 0 :=
    le ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).mono fun _ h => ne_of_gt h)
  obtain ⟨vs, hvs⟩ := (H.filter_mono le).choice
  obtain ⟨cs, H⟩ := hvs.choice
  obtain ⟨v, bv, tv, _⟩ := compact (u := L) (H.mono fun _ h => h.bv)
  obtain ⟨c, bc, tc, _⟩ := compact (u := L) (H.mono fun _ h => h.bc)
  have five : 5 ≤ J + 1 := by have := six_le; omega
  have hb₃ : IsCd 3 b := cd_of_mem hb (by decide)
  have tv₃ {x : T} (hx : x ≠ 0) : TendsCAt 3 l vs v x :=
    (tv x hx).of_le (by exact_mod_cast (show 3 ≤ J + 1 by omega))
  have tz {x : T} (hx : x ≠ 0) :
      TendsCAt 1 l (fun t => fixup b (vs t) (cs t)) (fixup b v c) x :=
    tZ hx ((hb₃.contDiffAt hx).of_le (by decide))
      ((tC hx (hb₃.contDiffAt hx).tendsCAt (tv₃ hx)).sub ((tc x hx).of_le (by decide)))
  -- Pass to limit in the gauge equation: w = C v - c, D Z w = D r = 0.
  have hz : gaugeC b v - c = 0 := by
    apply ht ((cdGauge_valid _).sub_mem (gaugeC_mem hb ⟨_, bv.lower five⟩)
      ⟨_, bc.lower (by decide)⟩)
    rw [← hdiv]
    funext x
    by_cases hx : x = 0
    · rw [hx, divert_at_zero, divert_at_zero]
    have tg : TendsCAt 1 l (fun t => g + t • vs t) g x := by
      simpa only [zero_smul, add_zero] using!
        ((hg.contDiffAt hx).of_le (by decide)).tendsCAt.add
          ((tendsCAt_const hl).smul ((tv₃ hx).of_le (by decide)))
    exact tendsto_nhds_unique_of_eventuallyEq (divert_lim hx hd tg (tz hx))
      (divert_lim hx hd tg (hr.contDiffAt hx).tendsCAt)
      (H.mono fun _ h => congrFun h.div x)
  have zz : fixup b v c = 0 := by rw [fixup, hz, (gaugeZ_linear b).zero]
  refine ⟨v, ⟨_, bv⟩, fun x hx => ?_⟩
  have hn := ne_zero_of_mem_region hx
  have tg := grav_sec hn hg hd hl ne
    (H.mono fun _ h => h.bv.isCd.of_le
      (by exact_mod_cast (show 2 ≤ J + 2 by omega)))
    ((tv₃ hn).of_le (by decide))
  have e := ((tg.add ((tz hn).tendsto_apply tendsto_const_nhds)).sub_const (r x))
  rw [zz, Pi.zero_apply, add_zero] at e
  exact tendsto_nhds_unique_of_eventuallyEq e tendsto_const_nhds (H.mono fun _ h => h.top _ hx)

theorem slope_ball {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E} (hp : p.Valid)
    {t C : ℝ} (ht : 0 < t) {x : E} (h : p x (C * t)) : p (t⁻¹ • x) C := by
  have := hp.smul t⁻¹ h
  rwa [abs_of_pos (by positivity), mul_comm C, inv_mul_cancel_left₀ ht.ne'] at this

end Prox

/-- Intrinsic density at the updated metric. -/
public theorem close_intrinsic [Gravity.API]
    (hg : (cdGauge 6).mem g) (hb : (cdGauge 6).mem b)
    (hh : (cdGauge 6).mem h) (ha : (cdGauge 6).mem a)
    (H : Gauged α g b h S a 0) (ht : Triker (g + h) b)
    {p : ℕ} (hp : 0 < p) (he : Loops p (g + h))
    (prox : ∀ r : Tensor, (cdGauge (J + 20)).mem r →
      ∃ ε > 0, ∃ C > 0, ∀ t : ℝ, 0 < t → t ≤ ε →
        ∃ h' S' a', Gauged α g b h' S' a' (t • r) ∧
          cdGauge (J + 2) (h' - h) (C * t) ∧ cdGauge 6 (a' - a) (C * t)) :
    Intrinsic α p (g + h) := by
  refine intrinsic_of_cover hp he fun r hr hd => ?_
  obtain ⟨e, _, vac⟩ := close_vacuum hg hb hh ha H ht
  obtain ⟨ε, hε, C, _, close⟩ := prox r hr
  have rd : IsCd 1 r := cd_of_mem hr (by exact_mod_cast (show 1 ≤ J + 20 by omega))
  have gd : IsCd 3 (g + h) := cd_of_mem ((cdGauge_valid _).add_mem hg hh) (by decide)
  apply secant_limit (C := C) (gd.of_le (by decide)) H.good
    ((cdGauge_drop (by decide)).mem hb) rd hd ht
  filter_upwards [Ioc_mem_nhdsGT hε] with t ht
  obtain ⟨h', S', a', H', bh, ba⟩ := close t ht.1 ht.2
  refine ⟨_, _, toSecant gd (cd_of_mem hb (by decide)) (cd_of_mem hh (by decide)) rd vac e
    ht.1.ne' (S := S') ?_ (slope_ball (cdGauge_valid _) ht.1 bh)
    (slope_ball (cdGauge_valid _) ht.1 ba)⟩
  rwa [smul_inv_smul₀ ht.1.ne', smul_inv_smul₀ ht.1.ne', add_sub_cancel, add_sub_cancel]

/-- Gauge injectivity threshold, uniform over a compact family of background data.
Smallness of both δ and δ m is suited to high-frequency updates. -/
public theorem compact_triker [Cap.DZAPI]
    {c : Mode} {p k : ℕ} {K : Set Data} (hK : Setup c p k K)
    (ha : ∀ d ∈ K, d.2.2.Adapted d.1.1) :
    ∃ ε > 0, ∀ d ∈ K, ∀ h δ m, cdGauge 0 h δ → cdGauge 1 h m → δ ≤ ε → δ * m ≤ ε →
      Triker (d.1.1 + h) d.2.2 := by
  by_contra! hf
  let u := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have hu : ∀ᶠ t in (u : Filter ℝ), 0 < t := Ultrafilter.of_le _ self_mem_nhdsWithin
  obtain ⟨d, hd⟩ := (hu.mono hf).choice
  obtain ⟨e, he, ht⟩ := hK.compact.lim (hd.mono fun _ h => h.left)
  have le := hK.le_baseReg
  have le' : (50 : WithTop ℕ∞) ≤ baseReg c k := by
    exact_mod_cast (show 50 ≤ baseReg c k by omega)
  obtain ⟨_, hb⟩ := hK.mem he
  have ref : Cap.Reference c.α p e.1.1 e.2.2 :=
    ⟨(hK.loops he).fst.fst, (hK.loops he).snd.snd, hb.1.1.1.of_le le', hb.2.2.1.of_le le',
      hK.good he, hK.pos he, ha e he, .inr ((hK.damped he).of_le (by omega))⟩
  obtain ⟨ε, hε, ok⟩ := Cap.DZAPI.rough hK.hp ref
  have hev : ∀ᶠ t in (u : Filter ℝ), t ≤ ε :=
    Ultrafilter.of_le _ (nhdsWithin_le_nhds (Iic_mem_nhds hε))
  obtain ⟨t, hle, hq, _, h, δ, m, h₀, h₁, hδ, hm, hn⟩ :=
    (hev.and ((ht ε hε).and hd)).exists
  have one : 1 ≤ baseReg c k := by omega
  exact hn (ok (CdBall.lower hq.1.1 one) (CdBall.lower hq.2.2 one) h₀ h₁
    (hδ.trans hle) (hm.trans hle))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

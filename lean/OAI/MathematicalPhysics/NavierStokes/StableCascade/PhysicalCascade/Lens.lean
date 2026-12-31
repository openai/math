module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Site
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Film
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.ResidualAims


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace StableCascade.PhysicalCascade

open Analysis.AsymptoticField Set
open scoped FastVector

/-! ## Prices, footprints and the inward forecast -/

@[expose] section

open Calendar
variable [Scale] [wages : Params] [Calendar]

/-- Prices used by a panel. The amplification through the large
derivative payroll and the age cutoff have spare. -/
structure Cost (i : ℕ) (p : GeoBudget) : Prop where
  k : p.k = m + 8
  J : p.J = high 950.05 i
  ν : p.ν = (scalePower Expo.visc i ^ 2)⁻¹
  n : p.n = ratio i
  P : p.P = high 949.8 i
  R : p.R = scalePower (1.5 * HarmonicTransfer.Ex.N * (wages.B 1120 + 1)) i
  h : p.h = (high 960 i)⁻¹
  A : p.A = big 1106 i
  δ : p.δ = (high 959 i)⁻¹
  Q : p.Q = big 885 i
  B : p.B = big 300 i
  W : p.W = maxAge
  D : p.D = active
  K : p.K = Calendar.K i
  fine : p.fine = (high 958 i)⁻¹
  Lmesh : p.Lmesh = chilly 1 i
  ε : p.ε = chilly 0.1 i
  slack : p.slack = chilly 0.007 i

lemma positive_zero (i) : Positive i 0 :=
  positive_iff.mpr (by have := marker_order i; omega)

variable [Almanac]

namespace Lens

def room (i a j : ℕ) : Set R3 :=
  {x | 0.5 ≤ Q i (time i a j) x}

def shell (i a j : ℕ) : Set R3 :=
  {x | x ∈ room i a j ∧ (0 < a → E i (time i a j) x ≤ 0.6)}

def cabin (i : ℕ) : Set R3 :=
  {x | ‖x‖ ≤ acr 1068 i}

def inside (i a j : ℕ) : Set R3 :=
  {x | 0.01 ≤ Q i (time i a j) x}

def outside (i a j : ℕ) : Set R3 :=
  {x | 0 < a → radius i ≤ dist x (star i a j)}

def zone (i a j : ℕ) : Set R3 :=
  inside i a j ∩ outside i a j

def arena (i a j : ℕ) : Set R3 :=
  {x | 0.02 ≤ Q i (time i a j) x ∧
    (0 < a → 2 * radius i ≤ dist x (star i a j))}

def work (i a j : ℕ) : Set R3 :=
  {x | x ∈ cabin i ∧
    (0 < a → 2 * radius i ≤ dist x (star i a j))}

def base (i a j : ℕ) : Set R3 :=
  if a = 0 then {0} else Metric.closedBall (star i a j) (radius i / 2)

end Lens

namespace Spot

variable (s : Spot)

/-- Inward velocity from this site, in child coordinates. -/
def forward (i : ℕ) : Flow :=
  s.arm.vel (s.reg i + s.body)

end Spot

end

section
open Filter

variable [Scale] [p : Params] [Calendar] [Separated p]

/-- Spare for the outer budget. -/
theorem Cost.finance {i g} (c : Cost i g) {N : ℕ → ℕ} (h : N (m + 8) ≤ p.K 950) :
    g.P ^ N g.k ≤ g.J := by
  rw [c.k]
  apply (pow_le_pow_right₀ g.one_le_P h).trans
  rw [c.P, c.J]
  have pay : high 949.8 i ^ p.K 950 = scalePower (Expo.visc * p.B 949.8 * p.B 950) i := by
    rw [show p.B 950 = (p.K 950 : ℝ) from rfl, scalePower_mul_natCast, Pi.pow_apply]
  rw [pay]
  exact scalePower_mono (by separate) i

theorem Cost.payroll {i g} (c : Cost i g) : g.reserve ≤ high 950.1 i := by
  rw [GeoBudget.reserve, c.J, c.P]
  exact (show _ = scalePower _ i from ((congrFun (scalePower_add ..) i).symm)).trans_le
    (scalePower_mono (by separate) i)

theorem priced : Ev i, ∃ g, Cost i g := by
  have wide : Ev i, 2 ^ maxAge ≤ big 300 i :=
    holds_le_scalePower (p.B_pos _) _
  filter_upwards [eventually_funded, wide] with i _ hw
  have strict : active < maxAge := Nat.lt_succ_of_le <| Nat.cast_le (α := ℝ) |>.mp (by separate)
  have units (a : ℝ) (q) : scalePower a i ^ p.K q = scalePower (a * p.B q) i := by
    rw [Params.B, scalePower_mul_natCast, Pi.pow_apply]
  have day : ratio i ^ active = scalePower (HarmonicTransfer.Ex.N * p.B 1105) i := units ..
  have year : ratio i ^ maxAge = scalePower (HarmonicTransfer.Ex.N * p.B 1120) i * ratio i := by
    rw [maxAge, pow_succ, ← units]
  let g : GeoBudget := {
    k := m + 8
    Q := big 885 i
    J := high 950.05 i
    ν := (scalePower Expo.visc i ^ 2)⁻¹
    P := high 949.8 i
    A := big 1106 i
    R := scalePower (1.5 * HarmonicTransfer.Ex.N * (p.B 1120 + 1)) i
    h := (high 960 i)⁻¹
    δ := (high 959 i)⁻¹
    coarse := by bank []
    large := by bank []
    visc := ⟨by bank [], by bank []⟩
    active := by bank []
    giant := by bank []
    curl_pos := by bank []
    delta_pos := by bank []
    small := by bank []
    delta_le := by bank []
    n := ratio i
    B := big 300 i
    w := Expo.portWidth
    D := active
    K := Calendar.K i
    fine := (high 958 i)⁻¹
    Lmesh := chilly 1 i
    ε := chilly 0.1 i
    slack := chilly 0.007 i
    slack_pos := by bank []
    slack_le := by bank []
    order := by decide
    D_lt := strict
    n_lb := by bank []
    B_lb := by bank []
    n_le := by bank []
    width := hw
    capacity := by bank []
    fine_pos := by bank []
    fine_le := by bank []
    vel_tol := by bank []
    active_large := by rw [day]; bank []
    trace_large := by rw [year]; bank []
    cover := by rw [year]; bank []
    tail := by rw [day, year]; bank []
    mesh_pos := by bank []
    ε_pos := by bank []
    ε_le_one := by bank []
    mesh := by bank []
  }
  exact ⟨g, by constructor <;> rfl⟩

end

/-!
## Inner predictions

At positive knots, the velocity *before* consumption has a cheap
prediction with exact curl on the work area (for receipt of the live
measurement). For billing through the slice we include replacement
estimates for both parts: harmonic and body.

The estimates here use just the claims on a single spot, not e.g.
through a tie. They don't involve downstream velocity tests.
-/

@[expose] section

open Calendar Metric Lens
open scoped ContDiff

variable [Scale] [Params] [Calendar]

/-- Work area profile of a positive spot. -/
structure Focused (i a j : ℕ) (s : Spot) : Prop where
  smooth : ContDiff ℝ ∞ (s.inner i a)
  sol : coordDivergence (s.inner i a) = 0
  curl {x} : x ∈ work i a j → curl (s.inner i a) x = s.q x
  cheap {x} : x ∈ work i a j →
    JetBoundAt 1 1 1 (s.inner i a) x (vpow 0.0001 i)
  air {A k j' x} :
    ‖k - s.K‖ ≤ chilly 0.05 i →
    (0 < a → ‖j' - s.J‖ ≤ chilly 0.05 i) →
    (0 < a → Aligned A s.arm (chilly 0.05 i)) →
    x ∈ fit i a j →
    JetBoundAt 1 1 1 (regular i k + arriving i a A j' - (s.reg i + s.sing i a)) x (chilly 0.01 i)

abbrev microRadius (i : ℕ) := (high 951 i)⁻¹

/-- Small velocity error on buffers in the work area, for measurement. -/
def VentPrice (i a j k : ℕ) (v : Flow) : Prop :=
  ∀ ⦃x⦄, ball x (microRadius i) ⊆ work i a j → JetBoundAt k 1 1 v x (high 956.6 i)⁻¹

/-- Elliptic lift used on small velocity remainders. Tiny values suffice
if the curl has even a coarse bound at the desired jet order. -/
def LocalPrice (i : ℕ) : Prop :=
  ∀ {k}, k ≤ m + 2 →
  ∀ {u : Flow}, ContDiff ℝ ∞ u → coordDivergence u = 0 →
  ∀ {x A}, 0 ≤ A →
  (∀ y ∈ ball x (microRadius i), ‖u y‖ ≤ A / high 957 i) →
  JetBoundOn k 1 1 (curl u) (ball x (microRadius i)) (A * high 953 i) →
  JetBoundAt k 1 1 u x (A / high 956.8 i)

variable [Cinema]

class Profile (i : ℕ) : Prop where
  focus {a j s} : Seen i a j s → Positive i j → Focused i a j s
  change {q q' x} : Stored i q → Stored i q' →
    (∀ y, ‖q' y - q y‖ ≤ chilly 0.05 i) →
    JetBoundAt 1 1 1 (biotSavart 0 q' - biotSavart 0 q) x (chilly 0.01 i)
  elliptic : LocalPrice i

class Profiled : Prop where
  good : Ev i, Profile i

end

/-!
## Full physical displays through the experiment

Forecast data, aims and measurement. Testing is against the raw
control symbols; we don't need to modify them to account for
filtering here.

Work in a coverage setting (Cinema), allowing plans to charge the
results in different order than solving through the slot.

-/

@[expose] section

variable [Scale] [Params]

open Calendar

variable [Calendar] [Almanac] [Markers] [Cinema]

/-- Site at a node, ready even at an instantaneous action. -/
def Spot.site (s : Spot) (i a j : ℕ) : Site Ctrl where
  toKnot := s.toKnot
  q := s.q
  r := s.reg i
  eligible w := ∃ t, Seen i (a + 1) j t ∧ w = t.forward i
  s := s.sing i a
  room := Lens.room i a j
  shell := Lens.shell i a j
  cabin := Lens.cabin i
  inside := Lens.inside i a j
  outside := Lens.outside i a j
  arena := Lens.arena i a j
  base := Lens.base i a j
  measure := s.assay i a j
  aim := aim i a j

/-- Site by its address on a film. -/
abbrev Film.site (f : Film) (i a j : ℕ) :=
  (f a j).site i a j

/-- The geometry and aperture transfer side of the obligations. -/
class Shown (i : ℕ) : Prop where
  ok {p} : Cost i p → ∀ {a j s}, Seen i a j s → (s.site i a j).OK p a
  preload {p} : Cost i p → ∀ {a s}, Seen i a 0 s →
    JetBoundOn (m + 10) 1 1 s.q univ (high 948 i) → (s.site i a 0).Preloaded p
  adjacent {p} : Cost i p →
    ∀ {a j s t}, Seen i (a + 1) j s → Seen i a j t → Joined i a j s t →
      Site.Adjacent p (s.site i (a + 1) j) (t.site i a j)
  start {s} : Seen i 0 0 s → ∀ x, ‖s.q x‖ ≤ 0.001
  peak : ∃ j, Positive i j ∧ ∀ {s}, Seen i 0 j s →
    ∃ x ∈ Lens.zone i 0 j ∩ Lens.cabin i, ∃ y ∈ Lens.zone i 0 j ∩ Lens.cabin i,
      scalePower (-4) i ≤ ‖(s.site i 0 j).pred x - (s.site i 0 j).pred y‖

/-- The renewal and passive test side of the obligations. -/
class Guarded (i : ℕ) : Prop where
  survives {a f} : paid i f → a < maxAge →
    (f.site i a (K i)).Survives (f.site i (a + 1) 0)
  issues {f g} : paid i f → relayed i f g →
    (f.site i 0 (K i)).Issues (g.site i 0 0)
  tests {p} : Cost i p → ∀ {a f}, Roll i a f → ∀ j ∈ Ioc 0 (K i),
    Site.Renews p a (f.site i a) (f.raw a) j

class Rendered : Prop where
  good : Ev i, Shown i

class Patrolled : Prop where
  good : Ev i, Guarded i

end

section

open Calendar
variable [Scale] [p : Params] [Calendar] [Almanac] [Markers] [Cinema]
variable {i : ℕ} [Separated p] [Funded i] [Snapshots i]

theorem epoch_duration {f : ℕ → Spot} (hf : ∀ j < K i, Seen i 0 j (f j)) :
    (∑ j ∈ Finset.range (K i), (f j).duration) ∈ Icc (1 / 2) 2 := by
  have hv : 2 ≤ vpow 0.1 i := by bank []
  have h j (hj : j ∈ Finset.range (K i)) :=
    duration_cost (Snapshots.armed (hf _ (Finset.mem_range.mp hj))).duration_price hv
  have ht : ∑ j ∈ Finset.range (K i), delta i 0 j = 1 := by
    unfold delta
    rw [Finset.sum_range_sub, time_issue, time_origin, sub_zero]
  constructor
  · have hsum := Finset.sum_le_sum fun j hj => (h j hj).1
    rwa [← Finset.sum_div, ht] at hsum
  · have hsum := Finset.sum_le_sum fun j hj => (h j hj).2
    rwa [← Finset.mul_sum, ht, mul_one] at hsum

end

/-!
## The nested aperture

Generic placement lemmas (Paper IV, GH) valid regardless of mesh
choices and year's kinetic billing. The opening tracks a whole stamp,
not merely the support of the next vortical source. The star/pole
is nominal; through measurement, even the real frame can safely use
the fixed trimming radii around this pole.
-/

section

namespace Aligned

variable {f g : Frame} {e : ℝ}

theorem space (h : Aligned f g e) (x : R3) :
    ‖f.space x - g.space x‖ ≤ e + e * ‖x‖ + g.l * (e * ‖x‖) := by
  have : f.space x - g.space x =
      (f.c - g.c) + (f.l - g.l) • f.R x + g.l • (f.R - g.R) x := by
    simp only [Frame.space, sub_smul, sub_apply, smul_sub]
    abel
  rw [this]
  apply norm_add_le_of_le
  · refine norm_add_le_of_le h.center ?_
    rw [norm_smul, Real.norm_eq_abs, f.rot.norm]
    gcongr
    exact h.scale
  · rw [norm_smul_of_nonneg g.pos.le]
    exact mul_le_mul_of_nonneg_left
      ((f.R - g.R).le_of_opNorm_le h.axes x) g.pos.le

variable {f' g' : Frame} {a b : ℝ}

theorem mono (h : Aligned f g a) (le : a ≤ b) : Aligned f g b :=
  ⟨h.scale.trans le, h.axes.trans le, h.center.trans le⟩

theorem symm (h : Aligned f g a) : Aligned g f a :=
  ⟨by rw [abs_sub_comm]; exact h.scale,
    by rw [norm_sub_rev]; exact h.axes,
    by rw [norm_sub_rev]; exact h.center⟩

theorem same (h : Aligned f g a) (hf : f'.still = f.still) (hg : g'.still = g.still) :
    Aligned f' g' a := by
  have h : Aligned f.still g.still a := ⟨h.scale, h.axes, h.center⟩
  rw [← hf, ← hg] at h
  exact ⟨h.scale, h.axes, h.center⟩

end Aligned

namespace Eyelet

variable [Scale] [p : Params] {i : ℕ} {t : ℝ}

omit p in
theorem up_season (ht : t ∈ pockets i) : Age.R.up i t ∈ season i :=
  ⟨(IV.Age.Clock.up_one _).ge.trans ((Age.R.good i).up_strict.monotone ht.1),
    ((Age.R.good i).up_strict.monotone ht.2).trans (Age.R.good i).up_last.le⟩

theorem nominal_position (i t) : Position i t (nominal i t) :=
  have hn : 0 ≤ (vpow 0.1 i)⁻¹ := inv_nonneg_of_nonneg (scalePower_pos ..).le
  ⟨by simpa using hn, by simpa using hn, by simpa using hn⟩

theorem pocket_nominal [Almanac] (x : R3) :
    E i t ((nominal i t).space x) = Q i (Age.R.up i t) x := by
  have hr : ratio i ≠ 0 := (scalePower_pos ..).ne'
  unfold E Frame.space
  change Q _ _ (ratio i • (pole i t + (ratio i)⁻¹ • x - pole i t)) = _
  rw [add_sub_cancel_left, smul_inv_smul₀ hr]

variable [sep : Separated p]

include sep in
omit [Scale] in
theorem pad_le : pad ≤ 0.00001 := by separate

variable [Funded i] {f : Frame} {x : R3}

omit [Funded i] in
theorem nominal_u (t : ℝ) : ‖(nominal i t).u‖ ≤ big 260 i := by
  simp only [nominal, boost, norm_neg]
  rw [norm_smul_of_nonneg (scalePower_pos ..).le, norm_unitVec, mul_one]
  exact scalePower_mono (by separate) i

theorem u (h : Bearing i t f) : ‖f.u‖ ≤ big 261 i := by
  apply (norm_le_norm_sub_add f.u (nominal i t).u).trans
  bank [h.boost, nominal_u (i := i) t]

theorem length (hp : Position i t f) :
    (ratio i)⁻¹ * 0.99 ≤ f.l ∧ f.l ≤ (ratio i)⁻¹ * 1.01 := by
  have h : |f.l - (ratio i)⁻¹| ≤ _ := hp.scale
  have e : (vpow 0.1 i)⁻¹ ≤ (ratio i)⁻¹ * 0.01 := by bank []
  constructor <;> linarith only [abs_le.mp (h.trans e)]

theorem near (hp : Position i t f) (hx : ‖x‖ ≤ big 285 i) :
    ‖f.space x - (nominal i t).space x‖ ≤ (vpow 0.09 i)⁻¹ :=
  (hp.space x).trans (by have : (nominal i t).l = (ratio i)⁻¹ := rfl; rw [this]; bank [hx])

variable [Almanac] [Stamped i]

theorem pocket_near (ht : t ∈ pockets i) (hp : Position i t f) (hx : ‖x‖ ≤ big 285 i) :
    |E i t (f.space x) - Q i (Age.R.up i t) x| ≤ pad := by
  rw [← pocket_nominal]
  exact Stamped.e.near ht ht (by rw [sub_self, abs_zero]; bank [])
    ((near hp hx).trans (by bank []))

theorem forward (ht : t ∈ pockets i) (hp : Position i t f)
    (hx : 0.01 ≤ Q i (Age.R.up i t) x) :
    0.009 ≤ E i t (f.space x) := by
  have hx' := Stamped.q.small (up_season ht) (le_trans (by norm_num) hx)
  have h := (pocket_near ht hp (hx'.trans (by bank []))).trans pad_le
  linarith only [(abs_le.mp h).1, hx]

theorem tap (ht : t ∈ pockets i) (hp : Position i t f)
    (hx : ‖x‖ ≤ acr 1178 i) :
    0.998 ≤ E i t (f.space x) := by
  have hq := Stamped.inscribed (up_season ht) (hx.trans (by bank []))
  have h := (pocket_near ht hp (hx.trans (by bank []))).trans pad_le
  linarith only [(abs_le.mp h).1, hq]

theorem starry (ht : t ∈ pockets i)
    (hx : dist x (pole i t) ≤ 10 * (acr 1177 i / ratio i)) :
    0.999 ≤ E i t x := by
  refine Stamped.inscribed (up_season ht) ?_
  rw [norm_smul_of_nonneg (scalePower_pos ..).le, ← dist_eq_norm]
  bank [hx]

theorem pole_small (ht : t ∈ pockets i) : ‖pole i t‖ ≤ acr 1062 i :=
  Stamped.e.small ht (le_trans (by norm_num) (starry ht (by rw [dist_self]; bank [])))

omit [Almanac] [Stamped i] sep [Funded i] [Scale] p in
theorem inverse_gap (x : R3) :
    ‖f.symm.space x‖ = f.l⁻¹ * dist x f.c := by
  rw [← f.space_zero]
  simpa only [Frame.space_symm_space, Frame.l_symm, dist_zero_right]
    using f.symm.dist_space x (f.space 0)

omit [Almanac] [Stamped i] in
theorem inverse_far (hp : Position i t f) (hx : acr 1177 i / ratio i ≤ dist x (pole i t)) :
    0.9 * acr 1177 i ≤ ‖f.symm.space x‖ := by
  have hc : dist f.c (pole i t) ≤ (vpow 0.1 i)⁻¹ := by rw [dist_eq_norm]; exact hp.center
  have hd : 0.99 * (acr 1177 i / ratio i) ≤ dist x f.c := by
    have hs : (vpow 0.1 i)⁻¹ ≤ 0.01 * (acr 1177 i / ratio i) := by bank []
    linarith only [dist_triangle x f.c (pole i t), hc.trans hs, hx]
  rw [inverse_gap, ← div_eq_inv_mul, le_div_iff₀ f.pos]
  apply le_trans (mul_le_mul_of_nonneg_left (length hp).2 (by bank []))
  refine le_trans ?_ hd
  rw [div_eq_mul_inv]
  linarith only [show 0 ≤ acr 1177 i * (ratio i)⁻¹ by bank []]

theorem center_small (ht : t ∈ pockets i) (hp : Position i t f) :
    ‖f.c‖ ≤ acr 1062 i := by
  rw [← f.space_zero]
  exact Stamped.e.small ht (le_trans (by norm_num) (tap ht hp (by rw [norm_zero]; bank [])))

theorem backward (ht : t ∈ pockets i) (hp : Position i t f)
    (hx : 0.6 ≤ E i t x) :
    0.5 ≤ Q i (Age.R.up i t) (f.symm.space x) := by
  have hx' := Stamped.e.small ht (le_trans (by norm_num) hx)
  have : ‖f.symm.space x‖ ≤ big 285 i := by
    rw [inverse_gap, dist_eq_norm]
    bank [hx', center_small ht hp, f.pos, (length hp).1]
  have h := (pocket_near ht hp this).trans pad_le
  rw [Frame.space_space_symm] at h
  linarith only [(abs_le.mp h).2, hx]

end Eyelet

end

/-!
## Footprint geometry at knots

Buffers leaving room for packet motion and measurements.
The panel walk will use that the shell belongs to the bay and that
bay points have ample accuracy.
-/

section

namespace Lens

open Metric Calendar
variable [Scale] [p : Params] [Calendar]

variable {i a j : ℕ} {x : R3}

variable [Almanac]

theorem shell_bay : shell i a j ⊆ bay i a j 0.2 :=
  fun _ hx => ⟨le_trans (by norm_num : (0.2 : ℝ) ≤ 0.5) hx.1,
    fun ha => (hx.2 (Nat.pos_of_ne_zero ha)).trans (by norm_num)⟩

omit [Almanac] [Calendar] in
theorem radius_pos (i) : 0 < radius i := div_pos (scalePower_pos ..) (scalePower_pos ..)

omit [Almanac] in
theorem fit_work : fit i a j ⊆ work i a j := by
  intro x hx
  refine ⟨hx.1.trans ?_, fun ha => le_trans ?_ (hx.2 ha)⟩
  · exact div_le_self (scalePower_pos ..).le (by norm_num)
  · exact mul_le_mul_of_nonneg_right (by norm_num) (radius_pos i).le

theorem arena_zone : arena i a j ⊆ zone i a j :=
  fun _ hx => ⟨le_trans (by norm_num) hx.1, fun ha =>
    le_trans (le_mul_of_one_le_left (radius_pos i).le (by norm_num)) (hx.2 ha)⟩

variable [sep : Separated p] [Funded i] [Stamped i]

theorem totally_clear (ha : 0 < a) (hx : E i (time i a j) x ≤ 0.96) :
    10 * radius i ≤ dist x (star i a j) :=
  le_of_not_ge fun he =>
    (by norm_num : ¬(0.999 : ℝ) ≤ 0.96) ((Eyelet.starry (time_pockets ha.ne') he).trans hx)

theorem bay_arena : bay i a j 0.04 ⊆ arena i a j :=
  fun _ hx => ⟨le_trans (by norm_num) hx.1, fun ha =>
    (mul_le_mul_of_nonneg_right (by norm_num) (radius_pos i).le).trans
      (totally_clear ha ((hx.2 ha.ne').trans (by norm_num)))⟩

-- Use the same hypotheses across the clearance arguments.

section

omit [Funded i]

theorem cabin_q (hx : x ∈ cabin i) : 0.999 ≤ Q i (time i a j) x :=
  Stamped.inscribed (time_season ..)
    ((show ‖x‖ ≤ acr 1068 i from hx).trans (by bank []))

theorem cabin_inside : cabin i ⊆ inside i a j :=
  fun _ hx => le_trans (by norm_num) (cabin_q hx)

theorem work_arena : work i a j ⊆ arena i a j :=
  fun _ hx => ⟨le_trans (by norm_num) (cabin_q hx.1), hx.2⟩

end

theorem shell_arena : shell i a j ⊆ arena i a j :=
  fun _ hx => bay_arena ⟨le_trans (by norm_num) (shell_bay hx).1,
    fun ha => ((shell_bay hx).2 ha).trans (by norm_num)⟩

omit sep [Funded i] in
theorem small (hx : x ∈ inside i a j) : ‖x‖ ≤ big 282 i :=
  Stamped.q.small (time_season i a j) (le_trans (by norm_num : (0.001 : ℝ) ≤ 0.01) hx)

theorem fit_d (ht : time i a j ∈ wakes i) (hx : 0.001 ≤ D i (time i a j) x) :
    x ∈ fit i a j := by
  refine ⟨(Stamped.d.small ht hx).trans (by bank []), fun ha => ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 10) (radius_pos i).le)
  exact totally_clear ha ((Stamped.separate (time_pockets ha.ne') hx).le.trans (by norm_num))

theorem fit_s (hx : 0.001 ≤ S i (time i 0 j) x) :
    x ∈ fit i 0 j :=
  ⟨(Stamped.s.small trivial hx).trans (by bank []), by simp⟩

theorem small_star (ha : 0 < a) : ‖star i a j‖ ≤ acr 1062 i :=
  Eyelet.pole_small (time_pockets ha.ne')

/-! ### Buffers -/

omit [Almanac] [Stamped i] in
theorem buffer (hx : ‖x‖ ≤ 0.93 * acr 1068 i)
    (hx' : 0 < a → 2.7 * radius i ≤ dist x (star i a j)) :
    closedBall x (high 951 i)⁻¹ ⊆ work i a j := by
  intro y hy
  have hd := mem_closedBall'.mp hy
  constructor
  · have : ‖y‖ ≤ ‖x‖ + dist x y := by
      simpa only [dist_zero_left] using dist_triangle 0 x y
    apply this.trans
    have hr : (high 951 i)⁻¹ ≤ 0.07 * acr 1068 i := by bank []
    linarith only [hx, hd.trans hr]
  · intro ha
    have hr : (high 951 i)⁻¹ ≤ 0.7 * radius i := by bank []
    linarith only [dist_triangle x y (star i a j), hx' ha, hd.trans hr]

omit [Funded i] in
theorem near_q {y} (hy : dist x y ≤ (big 286 i)⁻¹) :
    Q i (time i a j) x ≤ Q i (time i a j) y + 0.00001 := by
  rw [dist_eq_norm] at hy
  have h := (Stamped.q.near (time_season i a j) (time_season ..)
    (by rw [sub_self, abs_zero]; bank []) hy).trans Eyelet.pad_le
  exact sub_le_iff_le_add'.mp (abs_le.mp h).2

omit [Funded i] in
theorem arena_buffer (hx : x ∈ arena i a j) :
    closedBall x (big 286 i)⁻¹ ⊆ zone i a j := by
  intro y hy
  have hd := mem_closedBall'.mp hy
  constructor
  · show 0.01 ≤ Q i _ y
    linarith only [hx.1.trans (near_q hd)]
  · intro ha
    have hr : dist x y ≤ radius i := hd.trans (by bank [])
    linarith only [dist_triangle x y (star i a j), hr, hx.2 ha]

theorem bay_buffer (hx : x ∈ bay i a j 0.04) :
    closedBall x (big 286 i)⁻¹ ⊆ arena i a j := by
  intro y hy
  have hd := mem_closedBall'.mp hy
  constructor
  · linarith only [hx.1.trans (near_q hd)]
  · intro ha
    have hr : dist x y ≤ radius i := hd.trans (by bank [])
    have hc := totally_clear ha ((hx.2 ha.ne').trans (by norm_num))
    linarith only [dist_triangle x y (star i a j), hc, hr, radius_pos i]

/-! ### Base, covering and edge geometry -/

theorem base_cabin : base i a j ⊆ cabin i := by
  intro x hx
  show ‖x‖ ≤ acr 1068 i
  rcases a.eq_zero_or_pos with rfl | ha
  · have : x = 0 := by simpa [base] using hx
    rw [this, norm_zero]; bank []
  rw [base, ite_eq_right ha.ne', mem_closedBall, dist_eq_norm] at hx
  have : ‖x‖ ≤ ‖x - star i a j‖ + ‖star i a j‖ := norm_le_norm_sub_add _ _
  exact this.trans (by bank [hx, small_star (i := i) (j := j) ha])

theorem protect (hx : x ∈ base i a j) :
    closedBall x (big 286 i)⁻¹ ⊆ room i a j := by
  intro y hy
  show 0.5 ≤ Q i (time i a j) y
  linarith only [(cabin_q (a := a) (j := j) (base_cabin hx)).trans
    (near_q (mem_closedBall'.mp hy))]

omit sep [Funded i] [Stamped i] in
theorem base_far (ha : 0 < a) {z} (hz : z ∈ base i a j) (hx : x ∈ zone i a j) :
    radius i / 2 ≤ dist x z := by
  rw [base, ite_eq_right ha.ne', mem_closedBall] at hz
  linarith only [dist_triangle x z (star i a j), hz, hx.2 ha]

variable {f : Frame}

theorem nest (hp : Position i (time i (a + 1) j) f) :
    MapsTo f.space (base i a j) (base i (a + 1) j) := by
  intro x hx
  have h : ‖x‖ ≤ acr 1068 i := base_cabin hx
  rw [base, ite_eq_right (Nat.succ_ne_zero a), mem_closedBall]
  have d : dist (f.space 0) (star i (a + 1) j) ≤ (vpow 0.1 i)⁻¹ := by
    rw [Frame.space_zero, dist_eq_norm]
    exact hp.center
  apply (dist_triangle _ (f.space 0) _).trans
  rw [Frame.dist_space, dist_zero_right]
  bank [h, d, (Eyelet.length hp).2, f.pos]

theorem through (hp : Position i (time i (a + 1) j) f) (hx : x ∈ inside i a j) :
    0.009 ≤ E i (time i (a + 1) j) (f.space x) :=
  Eyelet.forward (time_pockets (Nat.succ_ne_zero a)) hp (by rw [time_up_succ]; exact hx)

theorem inward_map (hp : Position i (time i (a + 1) j) f) :
    MapsTo f.space (inside i a j) (cabin i) := by
  intro x hx
  exact (Stamped.e.small (time_pockets (Nat.succ_ne_zero a))
    (le_trans (by norm_num) (through hp hx))).trans (by bank [])

theorem outward_map (hp : Position i (time i (a + 1) j) f) :
    MapsTo f.symm.space (outside i (a + 1) j) (outside i a j) := by
  intro x hx ha
  have h := (Eyelet.inverse_far hp (hx (Nat.succ_pos a))).trans
    (norm_le_norm_sub_add _ (star i a j))
  rw [dist_eq_norm]
  refine le_of_add_le_add_right (le_trans ?_ h)
  bank [small_star (i := i) (j := j) ha]

theorem cover (hp : Position i (time i (a + 1) j) f) (hx : x ∈ room i (a + 1) j) :
    x ∈ shell i (a + 1) j ∨ f.symm.space x ∈ room i a j := by
  rcases le_total (E i (time i (a + 1) j) x) 0.6 with h | h
  · exact .inl ⟨hx, fun _ => h⟩
  · have := Eyelet.backward (time_pockets (Nat.succ_ne_zero a)) hp h
    rw [time_up_succ] at this
    exact .inr this

/-! ### Issue apertures -/

omit [Calendar] in
theorem send (hp : Position i 1 f) (hx : 0.06 ≤ Q i 0 x) :
    f.space x ∈ Score.send i := by
  have h0 : (0 : ℝ) ∈ season i := ⟨le_rfl, (Age.R.good i).last_pos.le⟩
  have h1 : (1 : ℝ) ∈ pockets i := ⟨le_rfl, (Age.R.good i).one_lt_last.le⟩
  have hx' := Stamped.q.small h0 (le_trans (by norm_num) hx)
  have e := (Eyelet.pocket_near h1 hp (hx'.trans (by bank []))).trans Eyelet.pad_le
  rw [show Age.R.up i 1 = 0 from IV.Age.Clock.up_one _] at e
  show 0.03 ≤ E i 1 (f.space x)
  linarith only [(abs_le.mp e).1, hx]

variable [Reserves i]

omit [Calendar] in
theorem packet (hp : Position i 1 f) (hx : x ∈ launchBall i) :
    f.space x ∈ Score.packet i := by
  refine ⟨send hp (le_trans (by norm_num) (Reserves.room hx).2), ?_⟩
  rw [mem_closedBall, two_mul]
  refine (dist_triangle _ x _).trans (add_le_add ?_ (mem_closedBall.mp hx))
  have hx' := (Reserves.room hx).1
  have h := Eyelet.near hp (hx'.trans (by bank []))
  have ha : ratio i • (nominal i 1).space x = x := by
    simp [nominal, Frame.space, pole, (scalePower_pos HarmonicTransfer.Ex.N i).ne']
  nth_rw 2 [← ha]
  rw [dist_eq_norm, ← smul_sub, norm_smul_of_nonneg (scalePower_pos ..).le]
  bank [h]

end Lens
end

end StableCascade.PhysicalCascade

end

end OAI.MathematicalPhysics.NavierStokes

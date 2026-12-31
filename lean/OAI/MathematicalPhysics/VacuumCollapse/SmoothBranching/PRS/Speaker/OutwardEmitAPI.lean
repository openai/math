module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardSpeaker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cold.Basic

/-!
# The response theorem for speakers

For PRS VI.D.1–2. Transport and thickening are applications of one result
(`Pitch.respond`). An old baseline has a C¹ family of
emissions. New baselines converge to the old one on finite windows,
and track a path of stationary models adiabatically into the past.
Then new families converging to the old can be made on the new
baselines. Moreover:

* First choose a sufficiently early seam to read the fast modes.
  Then one can prescribe **any** uniformly convergent C¹ modifications
  to the old readings.
* One can restore regularity to a level depending on the baselines
  (not the old emissions).

All fields here are single chamber. The whole-spacetime construction
uses this on the two sides, also allowing zero-dimensional label disks.

`Pitch.distinct`: readings detect tangent vectors of the old family itself; needed
at a rate change *before* thickening, when one has coordinates adapted to
two different gaps on the same period.

A companion result on these tangent vectors and their geometric
distinguishability is separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Ground
open scoped Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

abbrev Fast (S : Speaker) (P β : ℝ) :=
  Cold.Fast S.band hall P β

/-- Read the metric increment (or its time derivative) in the chosen
coordinates at time t. -/
def hear {F : Submodule ℝ (Phase (EAlg.Ten ℝ))} {n : ℕ}
    (m : Cold.Mic F n) (t : ℝ) (d : Delta) : V n :=
  m.read (d.pair t)

section

variable {F : Submodule ℝ (Phase (EAlg.Ten ℝ))} {n : ℕ} {d e : Delta} {T : Set ℝ} {a : ℝ}

theorem hear_sub (m : Cold.Mic F n) (hd : d.Class 1 T) (he : e.Class 1 T) (ht : a ∈ T) :
    hear m a (d-e) = hear m a d - hear m a e := by
  have h := (hd.sub he).pair_add he ht
  rw [sub_add_cancel] at h
  unfold hear
  rw [h, map_add, add_sub_cancel_right]

theorem hear_smul (m : Cold.Mic F n) (hd : d.Class 1 T) (b : ℝ) (ht : a ∈ T) :
    hear m a (b • d) = b • hear m a d := by rw [hear, hd.pair_smul b ht, map_smul]; rfl

theorem hear_shift (m : Cold.Mic F n) (d : Delta) (a : ℝ) :
    m.read ((d.advance a).pair 0) = hear m a d := by rw [pair_advance, zero_add]; rfl

theorem hear_congr (m : Cold.Mic F n) (h : EqOn d e T) (ho : IsOpen T) (ht : a ∈ T) :
    hear m a d = hear m a e := by
  apply congrArg m.read
  refine Prod.ext (h ht) (funext fun x => ?_)
  exact (show (fun t => d t x) =ᶠ[𝓝 a] (fun t => e t x) from
    (ho.eventually_mem ht).mono fun _ ht => congrFun (h ht) x).deriv_eq

theorem hear_zero (m : Cold.Mic F n) (a : ℝ) : hear m a 0 = 0 := by
  have p : (0 : Delta).pair a = 0 :=
    Prod.ext rfl (funext fun _ => (hasDerivAt_const _ 0).deriv)
  rw [hear, p, map_zero]

end

structure Baseline (S : Speaker) (k : ℕ) (T : ℝ) : Prop where
  valid : S.Valid k (Iio T)
  vac : S.Vac (Iio T)

/-- Translates by early periods converge locally to a specified station. -/
def Asym (S : Speaker) (k : ℕ) (P : ℝ) (W : Speaker) : Prop :=
  Converge k atBot (fun j : ℤ => S.advance (j * P)) W univ

section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform decay into the past. -/
def Fade (k : ℕ) (β : ℝ) (f : ι → Ground E) : Prop :=
  ∃ a B : ℝ, ∀ i, ∀ z : V 4, z 0 ≤ a →
    jnorm k (f i).uncurry z ≤ B * Real.exp (β * z 0)

variable {k l : ℕ} {β γ : ℝ} {f : ι → Ground E}

theorem Fade.of_le (h : Fade k β f) (s : l ≤ k) : Fade l β f :=
  let ⟨a, B, g⟩ := h
  ⟨a, B, fun i z hz => (jnorm_mono s).trans (g i z hz)⟩

theorem Fade.slower (h : Fade k β f) (s : γ ≤ β) : Fade k γ f := by
  obtain ⟨a, B, g⟩ := h
  refine ⟨min a 0, max B 0, fun i z hz => (g i z (le_min_iff.mp hz).1).trans ?_⟩
  exact mul_le_mul (le_max_left ..)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right s (le_min_iff.mp hz).2))
    (Real.exp_pos _).le (le_max_right ..)

theorem Fade.comp (h : Fade k β f) {κ : Type} (p : κ → ι) : Fade k β (f ∘ p) :=
  let ⟨a, B, g⟩ := h
  ⟨a, B, fun _ => g _⟩

theorem Fade.zero : Fade k β (fun _ : ι => (0 : Ground E)) := by
  refine ⟨0, 0, fun _ _ _ => ?_⟩
  rw [zero_mul]
  exact jnorm_zero_fun.le

end

variable {X : Type} [TopologicalSpace X]

/-- A family (no injectivity required). Decay uniform in labels. -/
structure Disk (S : Speaker) (k : ℕ) (T β : ℝ) (d : X → Delta) : Prop where
  emits : ∀ x, S.Emits k (Iio T) (d x)
  cont : ∀ x, TendsCOn k (𝓝 x) (fun y => (d y).uncurry) (d x).uncurry {z | z 0 < T}
  rate : Fade k β d

/-- Continuous arc of stations. -/
structure Score (k : ℕ) (P : ℝ) (W : unitInterval → Speaker)
    (β : unitInterval → ℝ) : Prop where
  station : ∀ a, (W a).Station k P (β a)
  cont : ∀ a, Converge k (𝓝 a) W (W a) univ
  tempo : Continuous β

/-- Moving and fixed window convergence of new baselines.
The slow schedule starts (reading into the past) at 0 in the limit
on fixed windows, ends at 1 on tails. -/
structure Swap (k : ℕ) (P T : ℝ) (W : unitInterval → Speaker)
    (S : Speaker) (A : ℕ → Speaker) (σ : ℕ → ℤ → unitInterval) : Prop where
  old : S.Baseline k T
  oldAsym : S.Asym k P (W 0)
  new : ∀ i, (A i).Baseline k T
  newAsym : ∀ i, (A i).Asym k P (W 1)
  converges : Converge k atTop A S (Iio T)
  fixed (j : ℤ) : Tendsto (fun i => σ i j) atTop (𝓝 0)
  tail (i : ℕ) : ∀ᶠ j in atBot, σ i j = 1
  step (j : ℕ → ℤ) : Tendsto (fun i => dist (σ i (j i + 1)) (σ i (j i))) atTop (𝓝 0)
  tracks (s : ℕ → ℕ) : Tendsto s atTop atTop →
    ∀ (j : ℕ → ℤ), Tendsto j atTop atBot →
    ∀ a, Tendsto (fun i => σ (s i) (j i)) atTop (𝓝 a) →
      Converge k atTop (fun i => (A (s i)).advance (j i * P)) (W a) univ

/-- Convergence of modified emissions, with compact and moving-window parts. -/
structure Follow (k : ℕ) (P T : ℝ) (d : X → Delta) (e : ℕ → X → Delta) : Prop where
  fixed (s : ℕ → ℕ) : Tendsto s atTop atTop →
    ∀ (x : ℕ → X) x₀, Tendsto x atTop (𝓝 x₀) →
      TendsCOn k atTop (fun i => (e (s i) (x i)).uncurry) (d x₀).uncurry {z | z 0 < T}
  moving (s : ℕ → ℕ) : Tendsto s atTop atTop →
    ∀ (x : ℕ → X) (j : ℕ → ℤ), Tendsto j atTop atBot →
      TendsCOn k atTop (fun i => ((e (s i) (x i)).advance (j i * P)).uncurry) 0 univ

/-! ## Chords

For C¹-regularity we track extended secant slopes. This avoids parameter
smoothness and even derivatives on a specific label space, yet implies
strict differentiability in the applications.
-/

structure Chords (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] where
  p : Y → X
  q : Y → X
  t : Y → ℝ
  cp : Continuous p
  cq : Continuous q
  ct : Continuous t
  same : ∀ y, t y = 0 → p y = q y
  dense : Dense {y | t y ≠ 0}

section

variable {Y : Type} [TopologicalSpace Y]

/-- Emission disk with extended slope family. -/
structure Album (S : Speaker) (k : ℕ) (T β : ℝ) (c : Chords X Y)
    (d : X → Delta) (v : Y → Delta) : Prop where
  disk : S.Disk k T β d
  cont : ∀ y, TendsCOn k (𝓝 y) (fun b => (v b).uncurry) (v y).uncurry {z | z 0 < T}
  rate : Fade k β v
  slope : ∀ y, EqOn (d (c.q y) - d (c.p y)) (c.t y • v y) (Iio T)

/-- Terminal coordinates with extended slopes. -/
structure Notes {n : ℕ} (c : Chords X Y) (f : X → V n) (g : Y → V n) : Prop where
  cont : Continuous f
  cont' : Continuous g
  slope : ∀ y, f (c.q y) - f (c.p y) = c.t y • g y

/-! ## The response theorem -/

class Pitch : Prop where
  fd {W : Speaker} {k : ℕ} {P β : ℝ} :
    W.Station k P β → 1000000 ≤ k → FiniteDimensional ℝ (W.Fast P β)

  distinct {X Y : Type}
      [TopologicalSpace X] [TopologicalSpace Y]
      {c : Chords X Y} {d : X → Delta} {v : Y → Delta}
      {W S : Speaker} {k n : ℕ} {P T β : ℝ}
      (m : Cold.Mic (W.Fast P β) n) :
    1000000 ≤ k → W.Station k P β → S.Baseline k T → S.Asym k P W →
    S.Album k T β c d v → W.rank P β = n →
    ∀ᶠ j : ℤ in atBot,
      Notes c (fun x => hear m (j * P) (d x)) (fun y => hear m (j * P) (v y)) ∧
      ∀ y, c.t y = 0 → hear m (j * P) (v y) = 0 → EqOn (v y) 0 (Iio T)

  respond {X Y : Type}
      [TopologicalSpace X] [TopologicalSpace Y]
      [CompactSpace X] [CompactSpace Y]
      {c : Chords X Y} {d : X → Delta} {v : Y → Delta}
      {k H n : ℕ} {P T T' : ℝ} {W : unitInterval → Speaker} {β : unitInterval → ℝ}
      {S : Speaker} {A : ℕ → Speaker} {σ : ℕ → ℤ → unitInterval}
      (m : Cold.Mic ((W 0).Fast P (β 0)) n) :
    1000000 ≤ k → k ≤ H → T' < T →
    Score H P W β → Swap H P T W S A σ → S.Album k T (β 0) c d v →
    (W 0).rank P (β 0) = n →
    ∀ᶠ j : ℤ in atBot, ∀ (f : ℕ → X → V n) (g : ℕ → Y → V n),
      (∀ i, Notes c (f i) (g i)) →
      TendstoUniformly f (fun x => hear m (j * P) (d x)) atTop →
      TendstoUniformly g (fun y => hear m (j * P) (v y)) atTop →
      ∃ (e : ℕ → X → Delta) (u : ℕ → Y → Delta),
        Follow (k - 10000) P T' d e ∧ Follow (k - 10000) P T' v u ∧
        ∀ᶠ i in atTop,
          (A i).Album (H - 10000) T' (β 1) c (e i) (u i) ∧
          (∀ x, hear m (j * P) (e i x) = f i x) ∧
          (∀ y, hear m (j * P) (u i y) = g i y) ∧
          (∀ x, f i x = 0 → EqOn (e i x) 0 (Iio T')) ∧
          (∀ y, c.t y = 0 → ∀ t, EqOn (u i y) 0 (Iio t) → g i y = 0)

end

/-! ## Constant and lower-order data -/

variable {k l : ℕ} {P T T' β γ : ℝ} {S W : Speaker} {d : X → Delta}

theorem Valid.converge {J : Set ℝ} {ι : Type} {L : Filter ι} (h : S.Valid k J) :
    Converge k L (fun _ => S) S J :=
  ⟨fun _ hz => (h.cd.at hz).tendsCAt, fun _ hz => (h.pcd.at hz).tendsCAt⟩

theorem Station.score (h : W.Station k P β) :
    Score k P (fun _ => W) (fun _ => β) :=
  ⟨fun _ => h, fun _ => h.valid.converge, continuous_const⟩

theorem Baseline.swap (h : S.Baseline k T) (ha : S.Asym k P W) :
    ∃ σ, Swap k P T (fun _ => W) S (fun _ => S) σ := by
  let r : ℕ → ℤ → ℝ := fun i j => -j / (i + 1)
  have hs : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let q : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hq : LipschitzWith 1 q := LipschitzWith.projIcc _
  refine ⟨fun i j => q (r i j),
    h, ha, fun _ => h, fun _ => ha, h.valid.converge, ?_, ?_, ?_,
    fun _ _ _ hj _ _ => Converge.reindex ha hj⟩
  · intro j
    have hr : Tendsto (fun i => r i j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
    rw [← show q 0 = 0 from projIcc_of_mem _ (left_mem_Icc.mpr zero_le_one)]
    exact (hq.continuous.tendsto 0).comp hr
  · intro i
    filter_upwards [eventually_le_atBot (-((i : ℤ) + 1))] with j hj
    have hr : 1 ≤ r i j := by
      apply (le_div_iff₀ (by positivity : 0 < (i : ℝ) + 1)).mpr
      rw [one_mul]
      exact_mod_cast le_neg.mpr hj
    exact projIcc_of_right_le _ hr
  · intro j
    refine squeeze_zero (fun _ => dist_nonneg) ?_
      (show Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) _ _ from tendsto_const_nhds.div_atTop hs)
    intro i
    refine (hq.dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    unfold r
    rw [← sub_div, Int.cast_add, Int.cast_one,
      show -((j i : ℝ) + 1) - -(j i : ℝ) = -1 by ring, neg_div, abs_neg,
      abs_of_pos (by positivity : 0 < 1 / ((i : ℝ) + 1))]

theorem Baseline.of_le (h : S.Baseline k T) (s : l ≤ k) : S.Baseline l T :=
  ⟨h.valid.of_le s, h.vac⟩

theorem Baseline.mono (h : S.Baseline k T) (s : T' ≤ T) : S.Baseline k T' :=
  ⟨h.valid.mono (Iio_subset_Iio s), h.vac.mono (Iio_subset_Iio s)⟩

theorem Asym.of_le (h : S.Asym k P W) (s : l ≤ k) : S.Asym l P W :=
  Converge.of_le h s

theorem Disk.of_le (h : S.Disk k T β d) (s : l ≤ k) : S.Disk l T β d :=
  ⟨fun x => (h.emits x).of_le s,
   fun x z hz => (h.cont x z hz).of_le (by exact_mod_cast s), h.rate.of_le s⟩

theorem Disk.mono (h : S.Disk k T β d) (s : T' ≤ T) : S.Disk k T' β d :=
  ⟨fun x => (h.emits x).mono (Iio_subset_Iio s),
   fun x z hz => h.cont x z (lt_of_lt_of_le hz s), h.rate⟩

theorem Disk.slower (h : S.Disk k T β d) (s : γ ≤ β) : S.Disk k T γ d :=
  ⟨h.emits, h.cont, h.rate.slower s⟩

theorem Disk.comp (h : S.Disk k T β d) {Y : Type} [TopologicalSpace Y] {p : Y → X}
    (hp : Continuous p) : S.Disk k T β (d ∘ p) :=
  ⟨fun _ => h.emits _, fun y z hz => (h.cont _ z hz).reindex (hp.tendsto y), h.rate.comp p⟩

theorem Baseline.disk_zero (h : S.Baseline k T) : S.Disk k T β (fun _ : X => 0) :=
  ⟨fun _ => emits_zero h.valid h.vac, fun _ _ _ => contDiffAt_const.tendsCAt, .zero⟩

variable {Y : Type} [TopologicalSpace Y] {c : Chords X Y} {v : Y → Delta}

theorem Album.of_le (h : S.Album k T β c d v) (s : l ≤ k) : S.Album l T β c d v :=
  ⟨h.disk.of_le s, fun y z hz => (h.cont y z hz).of_le (by exact_mod_cast s),
   h.rate.of_le s, h.slope⟩

theorem Album.mono (h : S.Album k T β c d v) (s : T' ≤ T) : S.Album k T' β c d v :=
  ⟨h.disk.mono s, fun y z hz => h.cont y z (lt_of_lt_of_le hz s), h.rate,
   fun y => (h.slope y).mono (Iio_subset_Iio s)⟩

theorem Album.slower (h : S.Album k T β c d v) (s : γ ≤ β) : S.Album k T γ c d v :=
  ⟨h.disk.slower s, h.cont, h.rate.slower s, h.slope⟩

theorem Baseline.album_zero (h : S.Baseline k T) :
    S.Album k T β c (fun _ => 0) (fun _ => 0) :=
  ⟨h.disk_zero, fun _ _ _ => contDiffAt_const.tendsCAt, .zero,
   fun _ => by rw [sub_zero, smul_zero]; exact fun _ _ => rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker

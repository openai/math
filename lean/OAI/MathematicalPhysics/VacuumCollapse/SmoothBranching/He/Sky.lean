module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRayDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Compact phase space for the renewal argument

Geometry and rates for the high-pass renewal estimates (He).
We use cosphere dynamics on the torus. To discuss the trapping
and amplitude bounds it suffices to use the seam dynamics:

* `hop`, `pay`: step and transport across a slab.
* `Trapped`: seam points along the orbit belong to E, both ways forever.
* `Captured` and `Decays`, strict growth-rate hypotheses on the trapped
  set. In the former the forward orbit approaches a fixed direction
  where there is a bound on powers. In the latter one instead has
  pointwise exponential bounds already. No uniformity assumed.
* `Channel`, for the renewal argument in presence of bridges:
  a red block as in Hb, capture and rate there as above,
  and outside it capture by bridges (with weaker rate),
  plus network window laws. `Aligned`, for the actual medium:
  availability of observables obeying local contractions,
  a bracket condition and the wall law near bridges, limiting onto
  those of the reference medium.

Also some lemmas on the cosphere projection (we use explicit
`sky` coordinates rather than quotient types).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter Micro Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "Z" => V 3 × V 3

/-- Ambient space for the cosphere over the torus. -/
abbrev Sky := V 3 × V 3 × V 3

/-- Cosphere projection. -/
def sky (z : Z) : Sky :=
  (fun i => Real.cos (2 * Real.pi * z.1 i),
   fun i => Real.sin (2 * Real.pi * z.1 i),
   (rad z.2)⁻¹ • z.2)

def Live : Set Sky := sky '' {z : Z | z.2 ≠ 0}

/-! ## Reference geometry and growth rates -/

section

variable {I : Type} [Fintype I] [DecidableEq I]
variable (P : ℝ) (p : ℝ → Z → ℝ) (l : ℝ → Z → Matrix I I ℂ)

def hop (z : Z) := ray p 0 z P
def hopBack (z : Z) := ray p P z 0
def pay (z : Z) := rayAmp p l 0 z P

structure Rate (r : ℝ) (z : Z) : Prop where
  nz : z.2 ≠ 0
  fixed : sky (hop P p z) = sky z
  bound : ∃ r' < r, ∃ C : ℝ, ∀ n : ℕ,
    ‖pay P p l z ^ n‖ ≤ C * Real.exp (r' * n * P)

/-- Entire orbit (of seam points) in a closed set of interest. -/
structure Trapped (E : Set Sky) (z : Z) : Prop where
  nz : z.2 ≠ 0
  forward (n : ℕ) : sky ((hop P p)^[n] z) ∈ E
  back (n : ℕ) : sky ((hopBack P p)^[n] z) ∈ E

def Lands (z y : Z) : Prop :=
  Tendsto (fun n : ℕ => sky ((hop P p)^[n] z)) atTop (𝓝 (sky y))

/-- Every trapped ray approaches a fixed direction with strict growth rate.
No uniformity assumed. -/
structure Captured (E : Set Sky) (r : ℝ) : Prop where
  compact : IsCompact E
  lands {z} (hz : Trapped P p E z) : ∃ y, Rate P p l r y ∧ Lands P p z y

/-- Cumulative transport over n steps. -/
def haul (z : Z) : ℕ → Matrix I I ℂ
  | 0 => 1
  | n+1 => pay P p l ((hop P p)^[n] z) * haul z n

/-- Alternative growth-rate hypothesis, without requiring convergence
to fixed directions. No uniformity assumed. -/
structure Decays (E : Set Sky) (r : ℝ) : Prop where
  compact : IsCompact E
  decay {z} (hz : Trapped P p E z) : ∃ r' < r, ∃ C : ℝ, ∀ n : ℕ,
    ‖haul P p l z n‖ ≤ C * Real.exp (r' * n * P)

/-! ## Channels -/

/-- Real scalar observables on phase space. -/
structure Vanes where
  f : Fin 2 → Z → ℝ
  g : Fin 2 → Z → ℝ
  left : Fin 2 → Fin 2 → Z → ℝ
  right : Fin 2 → Fin 2 → Z → ℝ
  wall : Z → ℝ

structure Vanes.Good (v : Vanes) : Prop where
  f (i) : HClass 50000 0 (v.f i)
  g (i) : HClass 50000 0 (v.g i)
  left (i j) : HClass 50000 0 (v.left i j)
  right (i j) : HClass 50000 0 (v.right i j)
  wall : HClass 50000 0 v.wall

/-- Sign of the wall coordinate at exits to and entries from excursions
outside a window `C`. -/
def Gap (O C : Set Sky) (w : Z → ℝ) : Prop :=
  ∀ (z : Z), z.2 ≠ 0 → ∀ n : ℕ, 2 ≤ n →
    (∀ i ≤ n, sky ((hop P p)^[i] z) ∈ O) →
    sky z ∈ C → sky ((hop P p)^[n] z) ∈ C →
    (∀ i, 0 < i → i < n → sky ((hop P p)^[i] z) ∉ interior C) →
    w z < 0 ∧ 0 < w ((hop P p)^[n] z)

/-- Renewal hypothesis on the **reference** medium.
`E`: masking region; `R`: red block; `B`: representative bridges.
For a local estimate one may take `E` contained in the bridge set (projected),
an empty red block, and wall coordinate identically zero. -/
structure Channel (E R : Set Sky) (B : Set Z) (v : Vanes) (r : ℝ) : Prop where
  compact : IsCompact E
  redClosed : IsClosed R
  entry {z : Z} (hn : z.2 ≠ 0) (hz : sky z ∈ E)
      (hz' : sky (hop P p z) ∈ E ∩ R) : sky z ∈ interior R
  red : Captured P p l (E ∩ R) r
  lands {z} (hz : Trapped P p (E \ interior R) z) : ∃ y ∈ B, Lands P p z y
  finite : B.Finite
  rate {y} (hy : y ∈ B) : Rate P p l (3/2) y
  freq {y} (hy : y ∈ B) : (hop P p y).2 = y.2
  good : v.Good
  bracket {y} (hy : y ∈ B) : hamApply (v.f 0) (v.g 0) y ≠ 0
  zero {y} (hy : y ∈ B) : v.f 0 y = 0
  wall {y} (hy : y ∈ B) : v.wall y = 0
  windows (U : Set Sky) (hu : IsOpen U) (hb : sky '' B ⊆ U) :
    ∃ C, IsClosed C ∧ C ⊆ U ∧ sky '' B ⊆ interior C ∧
      Gap P p (E \ interior R) C v.wall

structure VaneStep (v : Vanes) (L D : ℝ) (z : Z) : Prop where
  f (i) : v.f i (hop P p z) = ∑ j, v.left i j z * v.f j z
  g (i) : v.g i z = ∑ j, v.right i j z * v.g j (hop P p z)
  left (i j) : |v.left i j z| ≤ Real.exp (-0.8 * L * P)
  right (i j) : |v.right i j z| ≤ Real.exp (-0.8 * L * P)
  wall : v.wall z - 2 * v.wall z ^ 2 - D ^ 2 ≤ v.wall (hop P p z)

structure Vanes.Approx (v : Vanes) (a : Hy Vanes) (z : Z) : Prop where
  f (i) : TendsCAt 50000 uf (fun t => (@a t).f i) (v.f i) z
  g (i) : TendsCAt 50000 uf (fun t => (@a t).g i) (v.g i) z
  left (i j) : TendsCAt 50000 uf (fun t => (@a t).left i j) (v.left i j) z
  right (i j) : TendsCAt 50000 uf (fun t => (@a t).right i j) (v.right i j) z
  wall : TendsCAt 50000 uf (fun t => (@a t).wall) (v.wall) z

/-- Renewal chart alignment and laws for the actual medium (Hamiltonian `q`).
`L`: large exponent Λ. `D`: detuning-root bound. -/
structure Aligned (B : Set Z) (v : Vanes) (L : ℝ) (D : Hy ℝ)
    (q : Hy (ℝ → Z → ℝ)) (a : Hy Vanes) : Prop where
  large : 10^12 ≤ L
  nonneg : Ev (0 ≤ D)
  tiny : Near (𝓝 0) D
  ham {z : Z} (hn : z.2 ≠ 0) (hz : sky z ∈ sky '' B) {t} (ht : t ∈ Icc 0 P) :
    TendsCAt 100000 uf (fun i => Function.uncurry (@q i)) (Function.uncurry p)
      (t, ray p 0 z t)
  good : Ev a.Good
  approx {z : Z} (hn : z.2 ≠ 0) : v.Approx a z
  step {z : Z} (hn : z.2 ≠ 0) (hz : sky z ∈ sky '' B)
      {x : Hy Z} (hx : Near (𝓝 z) x) : Ev (VaneStep P q a L D x)

end

/-! ## The cosphere projection -/

section
open Ultra.Extensions
variable {z y : Z}

lemma sky_dir (z : Z) : (sky z).2.2 = dir z.2 := rfl

lemma contDiffAt_sky {k : ℕ∞ω} (hz : z.2 ≠ 0) : ContDiffAt ℝ k sky z := by
  have h (i) : ContDiffAt ℝ k (fun z : Z => 2 * Real.pi * z.1 i) z :=
    contDiffAt_const.mul (contDiffAt_pi.mp contDiffAt_fst i)
  exact (contDiffAt_pi.mpr (fun i => (h i).cos)).prodMk
    ((contDiffAt_pi.mpr (fun i => (h i).sin)).prodMk
      ((contDiffAt_dir hz).comp z contDiffAt_snd))

lemma continuousAt_sky (hz : z.2 ≠ 0) : ContinuousAt sky z :=
  (contDiffAt_sky (k := 0) hz).continuousAt

lemma live (hz : z.2 ≠ 0) : sky z ∈ Live := ⟨z, hz, rfl⟩

@[simp] lemma sky_mem_live : sky z ∈ Live ↔ z.2 ≠ 0 := by
  refine ⟨?_, live⟩
  rintro ⟨y, hy, he⟩ h0
  have hd : dir y.2 = dir z.2 := congrArg (fun x => x.2.2) he
  exact hy (dir_eq_zero.mp (by rw [hd, h0, dir_zero]))

lemma sky_dil (z : Z) {r : ℝ} (hr : 0 < r) : sky (dilPhase r z) = sky z :=
  Prod.ext rfl (Prod.ext rfl (dir_smul hr z.2))

lemma sky_deck (z : Z) (k : Λ 3) : sky (deckPhase k z) = sky z := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
  · change Real.cos (2 * Real.pi * (z.1 i + (k i : ℝ))) = _
    rw [mul_add, mul_comm _ (↑(k i) : ℝ), Real.cos_add_int_mul_two_pi]
    rfl
  · change Real.sin (2 * Real.pi * (z.1 i + (k i : ℝ))) = _
    rw [mul_add, mul_comm _ (↑(k i) : ℝ), Real.sin_add_int_mul_two_pi]
    rfl

lemma sky_hclass (k : ℕ) : HClass k 0 sky where
  cd := contDiffAt_sky
  dil _ _ hr := by rw [sky_dil _ hr, Real.rpow_zero, one_smul]
  deck _ := sky_deck _

lemma of_sky_eq (h : sky y = sky z) :
    dir y.2 = dir z.2 ∧ ∃ k : Λ 3, y.1 = z.1 + grid k := by
  refine ⟨congrArg (fun x => x.2.2) h, ?_⟩
  have hint (i) : ∃ n : ℤ, y.1 i = z.1 i + n := by
    have hc : Real.cos (2 * Real.pi * y.1 i) = Real.cos (2 * Real.pi * z.1 i) :=
      congrArg (fun x => x.1 i) h
    have hs : Real.sin (2 * Real.pi * y.1 i) = Real.sin (2 * Real.pi * z.1 i) :=
      congrArg (fun x => x.2.1 i) h
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff
        (2 * Real.pi * y.1 i - 2 * Real.pi * z.1 i)).mp (by
      rw [Real.cos_sub, hc, hs, ← sq, ← sq, add_comm, Real.sin_sq_add_cos_sq])
    refine ⟨n, mul_left_cancel₀ (show (2 * Real.pi) ≠ 0 by positivity) ?_⟩
    rw [mul_add, mul_comm _ (↑n : ℝ), hn, add_sub_cancel]
  choose k hk using hint
  exact ⟨k, funext hk⟩

/-- The fibers on nonzero frequencies are exactly the deck/dilation orbits. -/
lemma sky_eq_iff (hz : z.2 ≠ 0) :
    sky y = sky z ↔ ∃ r > 0, ∃ k, y = deckPhase k (dilPhase r z) := by
  constructor
  · intro h
    have hy : y.2 ≠ 0 := sky_mem_live.mp (h.symm ▸ live hz)
    obtain ⟨hd, k, hk⟩ := of_sky_eq h
    refine ⟨rad y.2 * (rad z.2)⁻¹, mul_pos (rad_pos_iff.mpr hy)
      (inv_pos.mpr (rad_pos_iff.mpr hz)), k, Prod.ext hk ?_⟩
    change y.2 = _ • z.2
    rw [mul_smul, ← dir, ← hd, rad_smul_dir]
  · rintro ⟨r, hr, k, rfl⟩
    rw [sky_deck, sky_dil _ hr]

lemma fst_eq_of_sky_eq (h : sky y = sky z) (hsmall : dist y.1 z.1 < 1) :
    y.1 = z.1 := by
  obtain ⟨k, hk⟩ := (of_sky_eq h).2
  rw [hk, dist_eq_norm_sub, add_sub_cancel_left] at hsmall
  have h0 : grid k = 0 := by
    funext i
    have hi : |(k i : ℝ)| < 1 := (norm_le_pi_norm (grid k) i).trans_lt hsmall
    change (k i : ℝ) = 0
    exact_mod_cast Int.abs_lt_one_iff.mp (by exact_mod_cast hi : |k i| < 1)
  rw [hk, h0, add_zero]

lemma eq_of_sky_eq (h : sky y = sky z) (hsmall : dist y.1 z.1 < 1)
    (hr : rad y.2 = rad z.2) : y = z :=
  Prod.ext (fst_eq_of_sky_eq h hsmall) ((rad_smul_dir _).symm.trans
    (by rw [hr, (of_sky_eq h).1, rad_smul_dir]))

/-- Compact representative set at any center and radius. -/
def reps (x : V 3) (r : ℝ) : Set Z :=
  Metric.closedBall x (1/2) ×ˢ {ξ | rad ξ = r}

lemma compact_reps (x : V 3) (r : ℝ) : IsCompact (reps x r) :=
  (isCompact_closedBall _ _).prod (isCompact_rad_eq _)

variable {x : V 3} {r : ℝ}

lemma nz_reps (hr : 0 < r) (hz : z ∈ reps x r) : z.2 ≠ 0 :=
  rad_pos_iff.mp ((show rad z.2 = r from hz.2).symm ▸ hr)

lemma continuousOn_sky_reps (hr : 0 < r) : ContinuousOn sky (reps x r) :=
  fun _ hz => (continuousAt_sky (nz_reps hr hz)).continuousWithinAt

lemma sky_image_reps (x : V 3) (hr : 0 < r) : sky '' reps x r = Live := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact live (nz_reps hr hz)
  · rintro _ ⟨z, hz, rfl⟩
    let k : Λ 3 := fun i => round (x i - z.1 i)
    have hr' : 0 < r * (rad z.2)⁻¹ :=
      mul_pos hr (inv_pos.mpr (rad_pos_iff.mpr hz))
    refine ⟨deckPhase k (dilPhase _ z), ⟨?_, ?_⟩, (sky_deck _ _).trans (sky_dil z hr')⟩
    · change dist (z.1 + grid k) x ≤ 1/2
      rw [dist_comm, dist_eq_norm_sub, ← sub_sub,
        pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      exact fun i => abs_sub_round (x i - z.1 i)
    · change rad (_ • z.2) = r
      rw [mul_smul, ← dir, rad_smul, abs_of_pos hr, rad_dir hz, mul_one]

lemma compact_live : IsCompact Live := by
  rw [← sky_image_reps 0 (show (0:ℝ) < 1 from zero_lt_one)]
  exact (compact_reps ..).image_of_continuousOn (continuousOn_sky_reps zero_lt_one)

/-- Lift from the cosphere with spatial center x, at frequency radius r. -/
def liftSky (x : V 3) (r : ℝ) (a : Sky) : Z :=
  Classical.epsilon fun y => y ∈ reps x r ∧ sky y = a

lemma liftSky_spec (x : V 3) (hr : 0 < r) {a} (ha : a ∈ Live) :
    liftSky x r a ∈ reps x r ∧ sky (liftSky x r a) = a :=
  Classical.epsilon_spec (show a ∈ sky '' reps x r from by rwa [sky_image_reps x hr])

lemma liftSky_sky (hz : z.2 ≠ 0) (h : dist z.1 x < 1/2) :
    liftSky x (rad z.2) (sky z) = z := by
  obtain ⟨⟨hd, hr⟩, he⟩ := liftSky_spec x (rad_pos_iff.mpr hz) (live hz)
  apply eq_of_sky_eq he _ hr
  exact (dist_triangle_right _ _ x).trans_lt
    ((add_lt_add_of_le_of_lt hd h).trans_eq (add_halves _))

lemma tendsto_liftSky (hz : z.2 ≠ 0) (h : dist z.1 x < 1/2) :
    Tendsto (liftSky x (rad z.2)) (𝓝[Live] (sky z)) (𝓝 z) := by
  intro U hU
  let C := reps x (rad z.2) \ interior U
  have hr := rad_pos_iff.mpr hz
  have hc : IsClosed (sky '' C) :=
    (((compact_reps ..).diff isOpen_interior).image_of_continuousOn
      ((continuousOn_sky_reps hr).mono sdiff_subset)).isClosed
  have hs : sky z ∉ sky '' C := by
    rintro ⟨y, ⟨⟨hd, hr'⟩, hn⟩, he⟩
    have heq : y = z :=
      eq_of_sky_eq he ((dist_triangle_right _ _ x).trans_lt
        ((add_lt_add_of_le_of_lt hd h).trans_eq (add_halves _))) hr'
    exact hn (heq.symm ▸ mem_interior_iff_mem_nhds.mpr hU)
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  refine ⟨_, hc.isOpen_compl.mem_nhds hs, fun a ha => ?_⟩
  obtain ⟨hy, he⟩ := liftSky_spec x hr ha.2
  change liftSky x (rad z.2) a ∈ U
  exact interior_subset (by_contra fun hn => ha.1 ⟨_, ⟨hy, hn⟩, he⟩)

/-- Cosphere projection is open and continuous. -/
lemma map_sky_nhds (hz : z.2 ≠ 0) : map sky (𝓝 z) = 𝓝[Live] (sky z) := by
  apply le_antisymm
  · exact tendsto_nhdsWithin_iff.mpr ⟨continuousAt_sky hz,
      (continuousAt_snd.eventually_ne hz).mono (fun _ => live)⟩
  · intro U hU
    have ht := tendsto_liftSky hz (x := z.1) (by rw [dist_self]; norm_num)
    exact mem_of_superset (inter_mem (ht (show sky ⁻¹' U ∈ _ from hU)) self_mem_nhdsWithin)
      (fun _ ha => (liftSky_spec z.1 (rad_pos_iff.mpr hz) ha.2).2 ▸ ha.1)

lemma sky_nz {ι : Type*} {l : Filter ι} {w : ι → Z}
    (hz : z.2 ≠ 0) (hw : Tendsto (fun i => sky (w i)) l (𝓝 (sky z))) :
    ∀ᶠ i in l, (w i).2 ≠ 0 :=
  (hw.snd_nhds.snd_nhds.eventually_ne (show dir z.2 ≠ 0 by simpa using hz)).mono
    fun _ h => mt dir_eq_zero.mpr h

lemma exists_near_sky {w : Hy Z} (hw : Ev (w.2 ≠ 0)) :
    ∃ z : Z, z.2 ≠ 0 ∧ Near (𝓝 (sky z)) (sky w) := by
  obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := compact_live.exists_near (x := sky w)
    (hw.mono live)
  exact ⟨z, hz, h⟩

lemma near_sky_lift (hz : z.2 ≠ 0) {a : Hy Sky}
    (ha : Near (𝓝 (sky z)) a) (hl : Ev (a ∈ Live)) :
    ∃ y : Hy Z, Near (𝓝 z) y ∧ Ev (sky y = a) :=
  ⟨_, (ha.within hl).map (tendsto_liftSky hz (x := z.1) (by rw [dist_self]; norm_num)),
    hl.mono fun h => (liftSky_spec _ (rad_pos_iff.mpr hz) h).2⟩

end

/-! ## Continuous data on the cosphere -/

section
variable {X : Type*} [TopologicalSpace X]

/-- Descend an observable to the cosphere. -/
def onSky (f : Z → X) (a : Sky) := f (liftSky 0 1 a)

/-- Continuous data on phase space constant on the fibers. -/
structure Descends (f : Z → X) : Prop where
  cont {z : Z} (hz : z.2 ≠ 0) : ContinuousAt f z
  eq {z y : Z} (hz : z.2 ≠ 0) (hy : sky y = sky z) : f y = f z

namespace Descends
variable {f : Z → X} {z : Z}

lemma of_deck_dil
    (hc : ∀ {z : Z}, z.2 ≠ 0 → ContinuousAt f z)
    (ht : ∀ {z : Z}, z.2 ≠ 0 → ∀ k, f (deckPhase k z) = f z)
    (hd : ∀ {z : Z}, z.2 ≠ 0 → ∀ {r}, 0 < r → f (dilPhase r z) = f z) :
    Descends f where
  cont := hc
  eq hz hy := by
    obtain ⟨r, hr, k, rfl⟩ := (sky_eq_iff hz).mp hy
    rw [ht, hd hz hr]
    exact smul_ne_zero hr.ne' hz

lemma val (h : Descends f) (hz : z.2 ≠ 0) : onSky f (sky z) = f z :=
  h.eq hz (liftSky_spec _ zero_lt_one (live hz)).2

lemma continuousOn (h : Descends f) : ContinuousOn (onSky f) Live := by
  rintro _ ⟨z, hz, rfl⟩
  rw [ContinuousWithinAt, ← map_sky_nhds hz, tendsto_map'_iff, h.val hz]
  exact (h.cont hz).tendsto.congr' ((continuousAt_snd.eventually_ne hz).mono
    (fun _ hy => (h.val hy).symm))

lemma tendsto (h : Descends f) (hz : z.2 ≠ 0)
    {ι : Type*} {l : Filter ι} {w : ι → Z}
    (hl : Tendsto (fun i => sky (w i)) l (𝓝 (sky z))) :
    Tendsto (fun i => f (w i)) l (𝓝 (f z)) := by
  rw [← h.val hz]
  have hw := sky_nz hz hl
  exact ((h.continuousOn _ (live hz)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hl, hw.mono (fun _ => live)⟩)).congr'
      (hw.mono (fun _ => h.val))

lemma near (h : Descends f) (hz : z.2 ≠ 0)
    {w : Hy Z} (hw : Near (𝓝 (sky z)) (sky w)) :
    Near (𝓝 (f z)) (f w) :=
  h.tendsto hz hw

end Descends
end

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}

lemma descends_hclass {f : Z → X} (h : HClass k 0 f) : Descends f :=
  .of_deck_dil (fun hz => (h.cd hz).continuousAt) h.deck
    (fun hz _ hr => by rw [h.dil hz hr, Real.rpow_zero, one_smul])

lemma hclass_comp_sky {f : Sky → X} (h : ∀ a ∈ Live, ContDiffAt ℝ k f a) :
    HClass k 0 (fun z => f (sky z)) where
  cd hz := (h _ (live hz)).comp _ (contDiffAt_sky hz)
  dil _ _ hr := by rw [sky_dil _ hr, Real.rpow_zero, one_smul]
  deck _ _ := by rw [sky_deck]

end

lemma sky_fst (z : Z) :
    (sky z).1 = fun i => Real.cos (2 * Real.pi * z.1 i) := rfl

lemma sky_snd_fst (z : Z) :
    (sky z).2.1 = fun i => Real.sin (2 * Real.pi * z.1 i) := rfl

attribute [irreducible] sky liftSky

/-! ## Basic lemmas on rates -/

section
variable {I : Type} [Fintype I] [DecidableEq I]
variable {P : ℝ} {p : ℝ → Z → ℝ} {l : ℝ → Z → Matrix I I ℂ}
variable {z : Z} {E E' : Set Sky} {r r' : ℝ}

@[simp] lemma haul_zero : haul P p l z 0 = 1 := rfl

lemma haul_succ (n : ℕ) :
    haul P p l z (n+1) = pay P p l ((hop P p)^[n] z) * haul P p l z n := rfl

attribute [irreducible] haul

lemma haul_add (n m : ℕ) :
    haul P p l z (n + m) = haul P p l ((hop P p)^[n] z) m * haul P p l z n := by
  induction m with
  | zero => rw [Nat.add_zero, haul_zero, one_mul]
  | succ m ih =>
    rw [Nat.add_succ, haul_succ, haul_succ m, ih, mul_assoc,
      ← Function.iterate_add_apply, Nat.add_comm m n]

lemma haul_cons (n : ℕ) :
    haul P p l z (n + 1) = haul P p l (hop P p z) n * pay P p l z := by
  rw [Nat.add_comm, haul_add, haul_succ 0, haul_zero, mul_one]
  rfl

lemma Rate.mono (h : Rate P p l r z) (hr : r ≤ r') : Rate P p l r' z := by
  obtain ⟨hn, hf, r₀, h₀, hb⟩ := h
  exact ⟨hn, hf, r₀, h₀.trans_le hr, hb⟩

lemma Trapped.subset (h : Trapped P p E z) (he : E ⊆ E') : Trapped P p E' z :=
  ⟨h.nz, fun n => he (h.forward n), fun n => he (h.back n)⟩

lemma Trapped.mem (h : Trapped P p E z) : sky z ∈ E :=
  h.forward 0

lemma Captured.mono (h : Captured P p l E r) (hr : r ≤ r') : Captured P p l E r' where
  compact := h.compact
  lands hz := by
    obtain ⟨y, hy, hl⟩ := h.lands hz
    exact ⟨y, hy.mono hr, hl⟩

lemma Captured.subset (h : Captured P p l E r) (hc : IsClosed E') (he : E' ⊆ E) :
    Captured P p l E' r :=
  ⟨h.compact.of_isClosed_subset hc he, fun hz => h.lands (hz.subset he)⟩

lemma Decays.mono (h : Decays P p l E r) (hr : r ≤ r') : Decays P p l E r' where
  compact := h.compact
  decay hz := by
    obtain ⟨r₀, h₀, hb⟩ := h.decay hz
    exact ⟨r₀, h₀.trans_le hr, hb⟩

lemma Decays.subset (h : Decays P p l E r) (hc : IsClosed E') (he : E' ⊆ E) :
    Decays P p l E' r :=
  ⟨h.compact.of_isClosed_subset hc he, fun hz => h.decay (hz.subset he)⟩

lemma Captured.empty : Captured P p l ∅ r :=
  ⟨isCompact_empty, fun hz => hz.mem.elim⟩

lemma Trapped.lands_singleton {y : Z} (h : Trapped P p {sky y} z) : Lands P p z y :=
  tendsto_const_nhds.congr fun n => (mem_singleton_iff.mp (h.forward n)).symm

lemma Rate.captured (h : Rate P p l r z) : Captured P p l {sky z} r :=
  ⟨isCompact_singleton, fun ht => ⟨_, h, ht.lands_singleton⟩⟩

variable {R : Set Sky} {B : Set Z} {v : Vanes}

lemma Channel.mono (h : Channel P p l E R B v r) (hr : r ≤ r') :
    Channel P p l E R B v r' :=
  { h with red := h.red.mono hr }

lemma Gap.subset {w : Z → ℝ} {C : Set Sky} (h : Gap P p E C w) (he : E' ⊆ E) :
    Gap P p E' C w :=
  fun z hz n hn ho => h z hz n hn (fun i hi => he (ho i hi))

lemma Channel.subset (h : Channel P p l E R B v r)
    (hc : IsClosed E') (he : E' ⊆ E) : Channel P p l E' R B v r := by
  have ho : E' \ interior R ⊆ E \ interior R := fun _ hx => ⟨he hx.1, hx.2⟩
  refine { h with
    compact := h.compact.of_isClosed_subset hc he
    entry := fun hn hz hz' => h.entry hn (he hz) ⟨he hz'.1, hz'.2⟩
    red := h.red.subset (hc.inter h.redClosed) (inter_subset_inter_left _ he)
    lands := fun ht => h.lands (ht.subset ho)
    windows := fun U hu hb => ?_ }
  obtain ⟨C, hC, hCU, hBC, hg⟩ := h.windows U hu hb
  exact ⟨C, hC, hCU, hBC, hg.subset ho⟩

/-- Local renewal, near a single bridge. One may just use zero as wall
coordinate. -/
lemma Channel.singleton (hr : Rate P p l (3/2) z) (hf : (hop P p z).2 = z.2)
    (hv : v.Good) (hb : hamApply (v.f 0) (v.g 0) z ≠ 0)
    (hz : v.f 0 z = 0) (hw : v.wall z = 0) :
    Channel P p l {sky z} ∅ {z} v r where
  compact := isCompact_singleton
  redClosed := isClosed_empty
  entry _ _ h := h.2.elim
  red := by rw [inter_empty]; exact .empty
  lands ht := ⟨_, rfl, (ht.subset sdiff_subset).lands_singleton⟩
  finite := finite_singleton _
  rate hy := mem_singleton_iff.mp hy ▸ hr
  freq hy := mem_singleton_iff.mp hy ▸ hf
  good := hv
  bracket hy := mem_singleton_iff.mp hy ▸ hb
  zero hy := mem_singleton_iff.mp hy ▸ hz
  wall hy := mem_singleton_iff.mp hy ▸ hw
  windows U hu h := by
    rw [image_singleton] at *
    obtain ⟨V, ho, hV, hU⟩ := normal_exists_closure_subset isClosed_singleton hu h
    have hi : {sky z} ⊆ interior (closure V) :=
      hV.trans (interior_maximal subset_closure ho)
    exact ⟨_, isClosed_closure, hU, hi, fun _ _ n hn hO _ _ hmid =>
      (hmid 1 Nat.zero_lt_one hn (hi (hO 1 (by omega)).1)).elim⟩

end

/-! ## Cosphere over a spatial set -/

def inflate (K : Set (V 3)) : Set Sky :=
  sky '' (K ×ˢ {ξ | rad ξ = 1})

variable {K K' : Set (V 3)} {z : Z}

lemma inflate_mono (h : K ⊆ K') : inflate K ⊆ inflate K' :=
  image_mono (prod_mono h (Subset.refl _))

lemma compact_inflate (h : IsCompact K) : IsCompact (inflate K) := by
  apply (h.prod (isCompact_rad_eq 1)).image_of_continuousOn
  rintro z ⟨-, hz : rad z.2 = _⟩
  exact (continuousAt_sky (rad_pos_iff.mp (hz.symm ▸ zero_lt_one))).continuousWithinAt

lemma inflate_subset_live : inflate K ⊆ Live := by
  rintro _ ⟨z, ⟨-, hz : rad z.2 = _⟩, rfl⟩
  exact live (rad_pos_iff.mp (hz.symm ▸ zero_lt_one))

lemma sky_mem_inflate (hz : z.2 ≠ 0) (hx : z.1 ∈ K) : sky z ∈ inflate K :=
  ⟨(z.1, dir z.2), ⟨hx, rad_dir hz⟩, sky_dil z (inv_pos.mpr (rad_pos_iff.mpr hz))⟩

lemma sky_mem_inflate_iff :
    sky z ∈ inflate K ↔ z.2 ≠ 0 ∧ ∃ k, z.1 + grid k ∈ K := by
  refine ⟨fun hz => ⟨sky_mem_live.mp (inflate_subset_live hz), ?_⟩, ?_⟩
  · obtain ⟨y, ⟨hy, -⟩, he⟩ := hz
    obtain ⟨k, hk⟩ := (of_sky_eq he).2
    exact ⟨k, hk ▸ hy⟩
  · rintro ⟨hn, k, hx⟩
    rw [← sky_deck z k]
    exact sky_mem_inflate hn hx

open Real in
/-- Smooth spatial lift over the centered open cube, returning unit frequency. -/
def focus (a : Sky) : Z :=
  (fun i => arctan (a.2.1 i / (1 + a.1 i)) / π, a.2.2)

open Real in
private lemma focus_aux (h : ‖z.1‖ < 1/2) (i : Fin 3) :
    1 + (sky z).1 i ≠ 0 ∧ (focus (sky z)).1 i = z.1 i := by
  change _ ∧ arctan ((sky z).2.1 i / _) / π = _
  simp only [sky_fst, sky_snd_fst, mul_assoc]
  have hi : |π * z.1 i| < π / 2 := by
    rw [abs_mul, abs_of_pos pi_pos, ← mul_one_div]
    exact mul_lt_mul_of_pos_left ((norm_le_pi_norm z.1 i).trans_lt h) pi_pos
  have ha := abs_lt.mp hi
  have hc := (cos_pos_of_mem_Ioo ha).ne'
  rw [cos_two_mul, add_sub_cancel, sin_two_mul]
  have hne : 2 * cos (π * z.1 i) ^ 2 ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero _ hc)
  refine ⟨hne, ?_⟩
  have he : 2 * sin (π * z.1 i) * cos (π * z.1 i) / (2 * cos (π * z.1 i) ^ 2)
      = tan (π * z.1 i) := by
    rw [tan_eq_sin_div_cos, div_eq_div_iff hne hc]
    ring
  rw [he, arctan_tan ha.1 ha.2, mul_div_cancel_left₀ _ pi_pos.ne']

lemma focus_sky (z : Z) (h : ‖z.1‖ < 1/2) : focus (sky z) = (z.1, dir z.2) :=
  Prod.ext (funext fun i => (focus_aux h i).2) (sky_dir z)

lemma contDiffAt_focus {k : ℕ∞ω} (h : ‖z.1‖ < 1/2) :
    ContDiffAt ℝ k focus (sky z) := by
  unfold focus
  refine (contDiffAt_pi.mpr fun i => ?_).prodMk contDiffAt_snd.snd
  have hx : ContDiffAt ℝ k (fun a : Sky => 1 + a.1 i) (sky z) :=
    contDiffAt_const.add (contDiffAt_pi.mp contDiffAt_fst i)
  have hy : ContDiffAt ℝ k (fun a : Sky => a.2.1 i) (sky z) :=
    contDiffAt_pi.mp contDiffAt_snd.fst i
  exact (Real.contDiff_arctan.contDiffAt.comp _ (hy.div hx (focus_aux h i).1)).div_const _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He

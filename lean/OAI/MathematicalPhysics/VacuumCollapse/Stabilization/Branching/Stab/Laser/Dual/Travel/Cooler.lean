module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabHeGlyph
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignMask
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual.CoreOps
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.PhysicalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.WC
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Travel

open scoped Names

open_stabilization_methods

/-!
# Cooling the masked return (Hm3)

A masked, twisted return admits an inverse on high regularity data with a small loss,
after high passing. Use powers decay from renewal, summing a geometric series to get
an exact solve at the working regularity. Restoring the low pass costs only additions
of inputs bounded (after rescaling) in all standard norms, negligible for dual pairing.

Also: the mask window algebra for this argument. Temporal windows give masks
separating any two sky points; these have both precisely placed wavefront effects
(assuming compatibility `Watches`) and principal symbol estimates (actual medium,
using smooth convergence). Boolean operations yield the same to separate any two
disjoint compact sets.

## The periodic waveguide (Hm3)

Classical solutions with controlled costs through any standard orders in a
smoothly converging medium; the spacetime interpretation of temporal masks.

* `Car`: a spacetime field on the torus; `seat`: its Fourier data pair.
* We first glue global solutions; `drive` is the solution with given Cauchy
  data (in Fourier space) and forcing. This avoids slab endpoints.
* `Rate` at an order = controlled jet cost on standard compacta.
  We trade between it and isotropic costs on slabs. Thanks to the smooth
  coefficient bounds and torus PDE estimates, we can propagate it with
  some order loss. Thus e.g. `dyn` (the free wave) has this control when
  the initial data cost is controlled.
* `window_glow`: data y gotten from a temporal mask have an alternative
  spacetime description. Evolve from the unmasked data, apply the spatial
  mask and then a commutator with a time cutoff, and use the result as
  forcing for a backward solution. This gives exactly y as data at the seam.
  The `Glow` predicate packages this (including regularity controls).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix SmoothBranching.FilterAll
section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open Set Filter Topology Branching.Micro SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.He
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {ι : Type}

section Inversion

variable {u w : Wt ι} {x : Arr ι} {T : Op ι ι}

lemma solve_series (hT : Maps w w T)
    {f : ℕ → ℝ} {C : ℝ} (hf : HasSum f C)
    (hb : ∀ n, Ball w ((T ^ n) x) (f n)) :
    ∃ y, Ball w y C ∧ y = x + T y := by
  let S (n : ℕ) := ∑ i ∈ Finset.range n, (T ^ i) x
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hb' : ∀ᶠ n in (l : Filter ℕ), Ball w (S n) C := by
    refine .of_forall fun n => (Ball.sum fun i _ => hb i).mono ?_
    rw [← hf.tsum_eq]
    exact hf.summable.sum_le_tsum _ fun i _ => (hb i).nonneg
  obtain ⟨y, hy, hl⟩ := (isCompact_ball w C).ultrafilter_le_nhds' (l.map S) hb'
  change Tendsto S (l : Filter ℕ) (𝓝 y) at hl
  refine ⟨y, hy, (sub_eq_zero.mp (Ball.eq_zero (w := w) ?_)).symm⟩
  refine Ball.of_tendsto₂ ((tendsto_const_nhds.add (hT.tendsto hl hb')).sub hl)
    (hf.summable.tendsto_atTop_zero.mono_left (Ultrafilter.of_le _)) ?_
  refine .of_forall fun n => ?_
  have h : S (n+1) = T (S n) + x := by
    unfold S
    rw [Finset.sum_range_succ', map_sum]
    simp only [pow_succ', pow_zero]
    rfl
  rw [add_comm x, ← h]
  unfold S
  rw [Finset.sum_range_succ, add_sub_cancel_left]
  exact hb _

lemma solve_twisted (hT : Maps w w T)
    {P C r : ℝ} (hP : 1 ≤ P) (hg : Grows P (-1) u w T C) (hx : Ball u x r)
    {a : ℂ} (ha : ‖a‖ ≤ Real.exp (P / 2)) :
    ∃ y, Ball w y (C * (1 - Real.exp (-(P / 2)))⁻¹ * r) ∧ y = x + a • T y := by
  refine solve_series (T := a • T) ?_ (((hasSum_geometric_of_lt_one
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left C).mul_right r) ?_
  · obtain ⟨_, h⟩ := hT
    exact (h.smul a).maps
  intro n
  rw [smul_pow]
  refine (((hg n).ap hx).smul _).mono ?_
  rw [norm_pow]
  calc
    _ ≤ Real.exp (P / 2) ^ n * _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) ha n) ((hg n).ap hx).nonneg
    _ = _ := by
      rw [← mul_assoc, mul_left_comm _ C, ← Real.exp_nat_mul,
        ← Real.exp_add, ← Real.exp_nat_mul]
      congr 3
      ring

end Inversion

/-! ## Fourier state bookkeeping -/

abbrev Vehicle (ι : Type) := Arr (WaveIdx 3 ι)
abbrev Drive (ι : Type) := Op (WaveIdx 3 ι) (WaveIdx 3 ι)

/-- Controlled state at a working index. -/
abbrev Fit (b : Budget) (r : ℝ) (x : Hy (Vehicle ι)) :=
  OBall b (waveWt r) x 1

/-- Operator controlled at all indices. -/
def Smooth (A : Hy (Drive ι)) : Prop :=
  ∀ r, OBd .base (waveWt r) (waveWt r) A 1

variable {b : Budget} {r j : ℝ} {x y : Hy (Vehicle ι)} {A B : Hy (Drive ι)}

lemma Fit.down (hx : Fit b j x) (h : r ≤ j) : Fit b r x := by
  obtain ⟨_, (hx : Ev (Ball (waveWt j) x _)), hx'⟩ := hx
  exact ⟨_, hx.mono (fun g => g.wmono (waveWt_mono h)), hx'⟩

lemma Fit.smul_one (hx : Fit b r x) {c : Hy ℂ} (hc : ‖c‖ ≲[b] 1) :
    Fit b r (c • x) := (hx.smul hc).trans (.const _)

lemma Smooth.ap (h : Smooth A) (hx : Fit b r x) : Fit b r (A x) :=
  ((h r).mono (Budget.base_le _)).ap₁ hx

lemma Smooth.id : Smooth (ι := ι) LinearMap.id :=
  fun _ => RBd.of_ball (.of_forall Bd.id)

lemma Smooth.comp (h : Smooth A) (k : Smooth B) : Smooth (A ∘ₗ B) :=
  fun r => ((h r).comp (k r)).trans (.const _)

lemma Smooth.sub (h : Smooth A) (k : Smooth B) : Smooth (A - B) :=
  fun r => (h r).sub (k r)

lemma Smooth.fhp (k : ℝ) : Smooth (ι := ι) (FHP k) := by
  intro r
  apply RBd.of_ball
  apply Ev.of_forall
  refine Bd.of_unit_ball fun z hz => hz.of_le fun i => ?_
  change ‖(Damp.hp k (freq i.1) : ℂ) * z i‖ ≤ _
  have h := hp_bounds k (freq i.1)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1]
  exact mul_le_of_le_one_left (norm_nonneg _) h.2

lemma low_pass {k : ℝ} (hk : 0 < k) (hx : Fit b r x) :
    ∃ (d : Hy ℂ) (z : Hy (Vehicle ι)), ‖d‖ ≲[b] 1 ∧
      (∀ t, Fit .base t z) ∧ Ev (x - FHP k x = d • z) := by
  have hy : Fit b r (x - FHP k x) := hx.sub ((Smooth.fhp k).ap hx)
  obtain ⟨c, (hy : Ev (Ball (waveWt r) _ c)), hc⟩ := hy
  let z : Hy (Vehicle ι) := c⁻¹ • (x - FHP k x)
  refine ⟨c, z, ?_, ?_, hy.mono (fun h => ?_)⟩
  · simp only [Complex.norm_real, Real.norm_eq_abs]
    exact hc.abs
  · intro t
    refine ⟨(2*k)^(max (r-1) t - (r-1)) * 1, ?_, .const _⟩
    filter_upwards [hy] with i g
    have hs : Supported (belt 0 (2*k)) z := by
      intro m hm
      have hl : 2*k ≤ brk (freq m.1) :=
        le_of_not_ge fun h => hm ⟨(brk_pos _).le, h⟩

      change c⁻¹ • (x m - (Damp.hp k (freq m.1) : ℂ) * x m) = 0
      rw [hp_high _ hk hl, Complex.ofReal_one, one_mul, sub_self, smul_zero]
    exact ((belt_up (by positivity) (le_max_left _ _) hs
      (g.normalize.wmono (vsob_le_waveWt r))).vmono
      (le_max_right ..)).wmono (waveWt_le_vsob _)
  · rw [Complex.coe_smul]
    exact h.denormalize.symm

/-! ## Periodic torus model -/

abbrev Wind (ι : Type) := ℝ → WC 3 ι

structure Model (ι : Type) [Fintype ι] where
  P : ℝ
  w₀ : Wind ι
  w : Hy (Wind ι)
  one : 1 ≤ P
  per₀ : Function.Periodic w₀ P
  per : Ev (Function.Periodic w P)
  region₀ (n : ℕ) : WC.Region univ n w₀
  region (n : ℕ) : Ev (WC.Region univ n w)
  tends (n : ℕ) (x : V 4) : TendsCAt n uf
    (fun i => Ground.uncurry (@w i)) (Ground.uncurry w₀) x
  limited (n : ℕ) : WC.Limited .base univ n w
  close : He.Close P w₀ w

namespace Model

variable [Fintype ι] (M : Model ι)

lemma pos : 0 < M.P := zero_lt_one.trans_le M.one

lemma regular₀ : He.Regular M.P M.w₀ :=
  ⟨_, subset_univ _, M.region₀ _⟩

lemma prep : Prepared .base M.P M.w₀ M.w 0 0 .actual := by
  have hc : Clean .base M.P M.w := fun n =>
    ⟨(M.limited n).restrict (.of_forall (fun _ => mem_univ _)),
      (M.region n).mono fun h => ⟨_, subset_univ _, h⟩⟩
  exact ⟨⟨(hc _).2, (hc _).1, .inl M.close⟩, .actual hc, .inl rfl⟩

lemma seam : Ev (Match M.P M.w M.w) := M.per.mono fun h => by
  unfold Match
  rw [← h 0, zero_add]

def mon (j : ℝ) : Hy (Drive ι) :=
  period M.P j (He.wave .actual 0 0 M.w)

structure Free (U : Hy (Drive ι)) : Prop where
  smooth : Smooth U
  mon (j : ℝ) : Ev (∀ z, Micro.Fits (waveWt j) z → M.mon j z = U z)
  exit (j : ℝ) : Ev (∀ y, MaskFree M.w M.P j y → U (y 0) = y M.P)

variable [DecidableEq ι]

lemma exists_mask [MaskAPI] {ζ : ℝ → V 3 → ℝ}
    (hζ : ContDiff ℝ ∞ (Ground.uncurry ζ)) (hpζ : ∀ t, TPer (ζ t)) :
    ∃ X Y : Hy (ℝ → Drive ι), WaveMask M.w M.w₀ ζ M.P X Y := by
  refine exists_waveMask M.pos.le (subset_univ _) hζ hpζ M.region₀
    ((M.region 0).mono fun h t ht => ?_) fun k t _ x => M.tends _ _
  obtain ⟨_, H⟩ := h.hyp ht
  exact ⟨h.per ht, fun x => ⟨H.symm x, H.time x⟩⟩

lemma exists_free_frame [MaskAPI] [RenewalAPI] (r : ℝ) :
    (∃ U : Hy (Drive ι), M.Free U) ∧
    ∃ F : Hy (SignFrame 3 ι), GoodFrame .base r (M.w 0) F := by
  obtain ⟨X, Y, h⟩ := M.exists_mask (ζ := fun _ _ => 0) contDiff_const fun _ _ _ => rfl
  have hP : M.P ∈ Icc 0 M.P := ⟨M.pos.le, le_rfl⟩
  refine ⟨⟨X M.P, fun s => h.bdX s (.of_forall hP), ?_, fun j =>
    (h.pair j).choose_spec.mono fun hp y hy => hp.free_unique y hy _ hP⟩, h.exists_frame _⟩
  intro j
  obtain ⟨_, _, hw⟩ := RenewalAPI.credit (j := j) M.one M.regular₀ (.no_damp _) M.prep (.inl rfl)
  filter_upwards [hw, (h.pair j).choose_spec] with i hw hp z hz
  have hf := hp.free z hz
  refine (hw _ _ M.pos.le Subset.rfl).flow_eq (y := fun t => X t z) ⟨?_, hp.init z hz, ?_⟩
  · obtain ⟨_, hh⟩ := hf.fits
    exact ⟨_, (hh _ hP).nonneg, hf.deriv.continuousOn, hh⟩
  · rw [add_zero, wave_off]
    exact hf.deriv

def Cool (j : ℝ) (c : Sky) : Prop :=
  Cold M.P M.w₀ j {c} (-1) ∨ Renew M.P M.w₀ j {c} (-1) 0 0 M.w

/-- Powers for all eligible masks on a window. -/
def Frost (r j : ℝ) (S : Set Sky) : Prop :=
  r ≤ j ∧ ∀ C H : Hy (Drive ι), MicMask .base j (M.w 0) S C → Pass .base 1 H →
    Growth .base M.P (-1) (waveWt j) (waveWt r) (C ∘ₗ M.mon j ∘ₗ H)

private lemma growth_down {I : Type} {T : Hy (Op I I)} {u v w : Wt I} {P : ℝ}
    (h : Growth b P (-1) u v T) (hl : w ≤ v) : Growth b P (-1) u w T := by
  obtain ⟨_, h, hg⟩ := h
  exact ⟨_, h, hg.mono fun g n => (g n).wmono le_rfl hl⟩

lemma frost [ExtraAPI] {c : Sky} (hc : M.Cool (r+1) c) :
    ∃ S, IsOpen S ∧ c ∈ S ∧ M.Frost r (r+1) S := by
  unfold Cool at hc
  rw [← sub_zero (-1:ℝ)] at hc
  have hl : r ≤ r+1 := by linarith
  rcases hc with h|h
  · obtain ⟨S, ho, hs, hg⟩ := ExtraAPI.cold M.one M.regular₀ h

    refine ⟨S, ho, hs rfl, hl, fun C H hC hH => growth_down
      (hg (.inl rfl) (.no_damp _) M.prep M.seam hC ?_) (waveWt_mono hl)⟩
    simpa only [zero_mul, Real.exp_zero] using hH
  · obtain ⟨S, ho, hs, hg⟩ := ExtraAPI.renew M.one M.regular₀ (by norm_num)
      ⟨le_rfl, by norm_num⟩ (.no_damp _) h
    refine ⟨S, ho, hs rfl, hl, fun C H hC hH => growth_down
      (hg (.inl rfl) M.prep M.seam hC ?_) (waveWt_mono (by linarith))⟩
    simpa only [zero_mul, Real.exp_zero] using hH

private lemma grows_transfer {I : Type} {S T : Op I I} {u w : Wt I} {P K : ℝ}
    (hg : Grows P (-1) u w S K) (h : ∀ z, Micro.Fits u z → S z = T z) (ht : Maps u u T) :
    Grows P (-1) u w T K := by
  intro n
  refine (hg n).congr fun z hz => ?_
  induction n generalizing z with
  | zero => rw [pow_zero, pow_zero]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change (S ^ n) (S z) = (T ^ n) (T z)
    rw [h z hz]
    exact ih _ (ht.ap hz)

variable {M} {U C : Hy (Drive ι)} {S : Set Sky}

private lemma Frost.fixed (hf : M.Frost r j S) (hu : M.Free U)
    (hc : Smooth C) (hg : MicMask .base j (M.w 0) S C) :
    ∃ k : ℝ, 0 < k ∧
      Ev (Grows M.P (-1) (waveWt j) (waveWt r) (C ∘ₗ U ∘ₗ FHP k) k) := by
  obtain ⟨n, hn⟩ := growth_dyad_std (fun n => C ∘ₗ M.mon j ∘ₗ FHP (dyad n)) fun _ h =>
    hf.2 _ _ hg (.fhp le_rfl h (.of_forall (dyad_pos _)))
  refine ⟨_, dyad_pos n, ?_⟩
  filter_upwards [hn, hu.mon j, (hu.smooth j).maps, (hc j).maps,
    (Smooth.fhp (ι := ι) (dyad n) j).maps] with i hn hmu hu hc hh
  exact grows_transfer (hn _ le_rfl)
    (fun z hz => congrArg C (hmu _ (hh.ap hz))) (hc.comp (hu.comp hh))

variable {a : Hy ℂ}

omit [Fintype ι] [DecidableEq ι] in
private lemma solve_hy {k P : ℝ} (hP : 1 ≤ P) (ht : Smooth A)
    (ha : Ev (‖a‖ ≤ Real.exp (P / 2)))
    (hg : Ev (Grows P (-1) (waveWt j) (waveWt r) A k)) (hx : Fit b j x) :
    ∃ y : Hy (Vehicle ι), Fit b r y ∧ Ev (y = x + a • A y) := by
  obtain ⟨c, (hx : Ev (Ball (waveWt j) x c)), hc⟩ := hx
  obtain ⟨y, hy⟩ := ev_exists.mp (filter_all _ =>
    solve_twisted ¡((ht r).maps) hP ¡hg ¡hx ¡ha)
  exact ⟨y, ⟨_, hy.mono And.left, (Budget.Bound.mul (.const _) hc).trans (.const _)⟩,
    hy.mono And.right⟩

/-- Resolver identity for use with pairing against masked states.
Moving once around the loop takes the pairing on `C z` to that on
`a • C (U (C z))`; thus pairing on `C x` is negligible. -/
lemma Frost.solve (hf : M.Frost r j S) (hu : M.Free U)
    (hc : Smooth C) (hg : MicMask .base j (M.w 0) S C)
    (ha : Ev (‖a‖ ≤ Real.exp (M.P / 2))) (hx : Fit b j x) :
    ∃ (z : Hy (Vehicle ι)) (d : Hy ℂ) (D : Hy (Vehicle ι)),
      Fit b r z ∧ ‖d‖ ≲[b] 1 ∧ (∀ t, Fit .base t D) ∧
      Ev (C x + a • C (U (C z)) = C z + d • D) := by
  obtain ⟨k, hk, hw⟩ := hf.fixed hu hc hg
  obtain ⟨y, hy, he⟩ := solve_hy M.one
    (hc.comp (hu.smooth.comp (.fhp k))) ha hw (hc.ap hx)
  have hb (b : Budget) : ‖a‖ ≲[b] 1 :=
    (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ha).trans (.const _)
  obtain ⟨d, L, hd, hL, hl⟩ := low_pass hk hy
  refine ⟨x + a • U (FHP k y), d, a • C (U L), (hx.down hf.1).add
    ((hu.smooth.ap ((Smooth.fhp k).ap hy)).smul_one (hb _)), hd,
    fun t => (hc.ap (hu.smooth.ap (hL t))).smul_one (hb _), ?_⟩
  filter_upwards [he, hl] with i he hl
  change y = C x + a • C (U (FHP k y)) at he
  rw [map_add C, map_smul C, ← he, smul_comm d, ← map_smul _ d, ← map_smul _ d, ← hl,
    map_sub, map_sub, smul_sub, ← add_sub_assoc]
  exact eq_sub_of_add_eq (by rw [add_right_comm, ← he])

end Model

/-! ## Window algebra

To use the resolver identity we'll need masks passing and stopping prescribed
compact sets. Besides symbol conditions we need control of the *whole*
wavefront; this is what temporal windows are for.
-/

local notation "Z" => PS 3

structure Viewer (ι : Type) (b : Budget) (r : ℝ) where
  seen : Hy (Vehicle ι) → Set Sky
  live {x : Hy (Vehicle ι)} (hx : Fit b r x) : seen x ⊆ Live
  zero : seen 0 = ∅
  sum {x y z : Hy (Vehicle ι)} (hx : Fit b r x) (hy : Fit b r y)
    (he : Ev (z = x + y)) : seen z ⊆ seen x ∪ seen y

namespace Viewer

variable [Fintype ι] [DecidableEq ι] (v : Viewer ι b r) (F : Hy (SignFrame 3 ι))

def Stencil (K L : Set Sky) (C : Hy (Drive ι)) : Prop :=
  ∃ a : Hy (Bool → Z → ℝ),
    Ink .base id 0 (94/100) (fun i z => a i z) (F.D ∘ₗ C ∘ₗ F.E) ∧
    Ev (∀ i (z : Z), z.2 ≠ 0 → a i z ∈ Icc (0:ℝ) 1 ∧
      (sky z ∈ K → a i z = 1) ∧ (sky z ∈ L → a i z = 0))

structure Screen (K L : Set Sky) (C : Hy (Drive ι)) : Prop where
  smooth : Smooth C
  stencil : Stencil F K L C
  output {x : Hy (Vehicle ι)} (hx : Fit b r x) : v.seen (C x) ⊆ v.seen x \ L
  error {x : Hy (Vehicle ι)} (hx : Fit b r x) : v.seen (x - C x) ⊆ v.seen x \ K

def Screens (K L : Set Sky) : Prop :=
  ∃ C : Hy (Drive ι), v.Screen F K L C

variable {v F} {K L K' L' : Set Sky}

lemma Screen.mask {w : Hy (WC 3 ι)} {S : Set Sky}
    (h : v.Screen F K L A) (hf : GoodFrame .base j w F)
    (hl : Live \ S ⊆ L) : MicMask .base j w S A := by
  obtain ⟨a, h, ha⟩ := h.stencil
  refine ⟨F, hf, h.glyph fun i z hz => ?_⟩
  filter_upwards [ha, nz_high hz] with _ ha hz
  obtain ⟨hr, _, h0⟩ := ha i z hz
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1, Ne, Complex.ofReal_eq_zero]
  exact ⟨hr.2, fun hne => by_contra fun h => hne (h0 (hl ⟨He.live hz, h⟩))⟩

lemma Screens.mono (h : v.Screens F K L) (hk : K' ⊆ K) (hl : L' ⊆ L) :
    v.Screens F K' L' := by
  obtain ⟨A, h⟩ := h
  obtain ⟨a, ha, hg⟩ := h.stencil
  refine ⟨A, h.smooth, ⟨a, ha, hg.mono ?_⟩,
    fun hx => (h.output hx).trans (sdiff_subset_sdiff_right hl),
    fun hx => (h.error hx).trans (sdiff_subset_sdiff_right hk)⟩
  intro _ g i z hz
  obtain ⟨r, h1, h0⟩ := g i z hz
  exact ⟨r, fun p => h1 (hk p), fun p => h0 (hl p)⟩

variable [QuantAPI]

lemma Screens.empty_right : v.Screens F K ∅ := by
  refine ⟨LinearMap.id, .id, ⟨fun _ _ => 1, ?_, ?_⟩, fun hx p hp => ⟨hp, notMem_empty _⟩, ?_⟩
  · simp only [Complex.ofReal_one, LinearMap.id_comp, SignFrame.DE]
    exact Ink.id (by norm_num)
  · exact .of_forall fun _ _ _ => ⟨⟨zero_le_one, le_rfl⟩, fun _ => rfl, False.elim⟩
  · intro x hx
    simp only [LinearMap.id_apply, sub_self, v.zero]
    exact empty_subset _

lemma Screens.swap (h : v.Screens F K L) : v.Screens F L K := by
  obtain ⟨A, h⟩ := h
  obtain ⟨a, ha, hg⟩ := h.stencil
  refine ⟨_, Smooth.id.sub h.smooth, ⟨fun i z => 1 - a i z, ?_, hg.mono ?_⟩,
    fun hx => h.error hx, fun hx => ?_⟩
  · simp only [Complex.ofReal_sub, Complex.ofReal_one, LinearMap.sub_comp,
      LinearMap.id_comp, LinearMap.comp_sub, SignFrame.DE]
    exact (Ink.id (by norm_num)).sub ha
  · intro _ g i z hz
    obtain ⟨r, h1, h0⟩ := g i z hz
    exact ⟨⟨sub_nonneg.mpr r.2, sub_le_self _ r.1⟩,
      fun p => by simp only [h0 p, sub_zero], fun p => by simp only [h1 p, sub_self]⟩
  · simp only [LinearMap.sub_apply, LinearMap.id_apply, sub_sub_cancel]
    exact h.output hx

lemma Stencil.comp (h : Stencil F K L A) (k : Stencil F K' L' B) :
    Stencil F (K ∩ K') (L ∪ L') (A ∘ₗ B) := by
  obtain ⟨a, h, ha⟩ := h
  obtain ⟨c, k, hc⟩ := k
  refine ⟨fun i z => a i z * c i z, ?_, ?_⟩
  · have t := h.comp k
    simp only [zero_add] at t
    simp only [Complex.ofReal_mul]
    refine t.congrOp (.of_forall ?_)
    intro
    apply LinearMap.ext
    intro
    simp only [LinearMap.comp_apply, SignFrame.E_D]
  · filter_upwards [ha, hc] with _ ha hc i z hz
    obtain ⟨r, h1, h0⟩ := ha i z hz
    obtain ⟨s, k1, k0⟩ := hc i z hz
    exact ⟨⟨mul_nonneg r.1 s.1, (mul_le_of_le_one_left s.1 r.2).trans s.2⟩,
      fun p => by rw [h1 p.1, k1 p.2, one_mul],
      fun p => mul_eq_zero.mpr (p.imp h0 k0)⟩

lemma Screens.comp (h : v.Screens F K L) (k : v.Screens F K' L') :
    v.Screens F (K ∩ K') (L ∪ L') := by
  obtain ⟨A, h⟩ := h
  obtain ⟨B, k⟩ := k
  refine ⟨_, h.smooth.comp k.smooth, h.stencil.comp k.stencil, ?_, ?_⟩
  · intro x hx p hp
    obtain ⟨hp, hl⟩ := h.output (k.smooth.ap hx) hp
    obtain ⟨hp, hl'⟩ := k.output hx hp
    exact ⟨hp, fun q => q.elim hl hl'⟩
  · intro x hx
    have hb := k.smooth.ap hx
    refine (v.sum (hx.sub hb) (hb.sub (h.smooth.ap hb))
      (.of_forall (sub_add_sub_cancel _ _ _).symm)).trans (union_subset ?_ ?_)
    · exact (k.error hx).trans (sdiff_subset_sdiff_right inter_subset_right)
    · intro p hp
      obtain ⟨hp, hl⟩ := h.error hb hp
      exact ⟨(k.output hx hp).1, fun q => hl q.1⟩

lemma screens_compact (hk : IsCompact K) (hl : IsCompact L)
    (h : ∀ x ∈ K, ∀ y ∈ L, ∃ U ∈ 𝓝 x, ∃ W ∈ 𝓝 y, v.Screens F U W) :
    v.Screens F K L := by
  refine hk.induction_on Screens.empty_right.swap (fun _ _ hs h => h.mono hs Subset.rfl)
    (fun _ _ h k => (h.swap.comp k.swap).swap.mono Subset.rfl
      (subset_inter Subset.rfl Subset.rfl)) ?_
  intro x hx
  refine hl.induction_on (p := fun L => ∃ U ∈ 𝓝[K] x, v.Screens F U L)
    ⟨_, univ_mem, .empty_right⟩ ?_ ?_ ?_
  · rintro _ _ hs ⟨_, hn, h⟩
    exact ⟨_, hn, h.mono Subset.rfl hs⟩
  · rintro _ _ ⟨_, hu, h⟩ ⟨_, hw, k⟩
    exact ⟨_, inter_mem hu hw, h.comp k⟩
  · intro y hy
    obtain ⟨_, hu, _, hw, h⟩ := h x hx y hy
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hw, _, mem_nhdsWithin_of_mem_nhds hu, h⟩

end Viewer

/-! ## Temporal windows separate sky points -/

variable [Fintype ι]

def place (w : Wind ι) (z : Z) (t : ℝ) := (ray (ham w) 0 z t).1

namespace Model

variable (M : Model ι)

lemma ham₀ : Hamilton univ 1 (ham M.w₀) :=
  (M.region₀ _).hamilton le_rfl _

lemma hamilton : Ev (Hamilton univ 1 (ham M.w)) :=
  (M.region _).mono fun h => h.hamilton le_rfl _

variable {z y : Z}

private def codeX (x : V 3) : Sky := sky (x, 1)

private lemma codeX_deck : TPer codeX := fun _ _ => sky_deck (_, _) _

private lemma codeX_cd : ContDiff ℝ ∞ codeX :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (contDiffAt_sky (z := (x, 1)) one_ne_zero).comp x
      (contDiffAt_id.prodMk contDiffAt_const)

private lemma deriv_zero (hz : z.2 ≠ 0) :
    HasDerivAt (place M.w₀ z) (Bichar.vel (WC.spMetric M.w₀ (tx 0 z.1)) z.2) 0 := by
  have h := M.ham₀.ray_deriv (mem_univ 0) hz (mem_univ 0)
  rw [ray_self] at h
  unfold ham at h
  rw [(M.region₀ 2).hamVF_eq le_rfl (mem_univ _) hz] at h
  exact (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt _ h

private lemma place_limit (hz : z.2 ≠ 0) :
    Tendsto (place M.w₀ z) (𝓝[>] 0) (𝓝 z.1) := by
  simpa [place] using (M.deriv_zero hz).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))

private lemma code_agrees (hz : z.2 ≠ 0) (hy : y.2 ≠ 0) (he : z.1 = y.1)
    (h : ∀ᶠ t in 𝓝[>] 0, codeX (place M.w₀ z t) = codeX (place M.w₀ y t)) :
    sky z = sky y := by
  have hr : dist z.1 y.1 < 1 := by rw [he]; simp
  have hg : place M.w₀ z =ᶠ[𝓝[>] 0] place M.w₀ y :=
    (h.and (((M.place_limit hz).dist (M.place_limit hy)).eventually
      (gt_mem_nhds hr))).mono fun _ p => fst_eq_of_sky_eq (y := (_, 1)) (z := (_, 1)) p.1 p.2
  have hi : place M.w₀ z 0 = place M.w₀ y 0 := by simpa [place]
  have hv := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ioi 0)
    (M.deriv_zero hz).hasDerivWithinAt
    ((M.deriv_zero hy).hasDerivWithinAt.congr_of_eventuallyEq hg hi)
  rw [he] at hv
  have hd := (Bichar.vel_eq_iff ((M.region₀ 2).sliced_tx (mem_univ _) _) hz hy).mp hv
  unfold sky
  rw [he]
  exact Prod.ext rfl (Prod.ext rfl hd)

private lemma distinct (hz : z.2 ≠ 0) (hy : y.2 ≠ 0) (hne : sky z ≠ sky y) :
    ∃ t ∈ Ioo 0 M.P, codeX (place M.w₀ z t) ≠ codeX (place M.w₀ y t) := by
  by_contra! hg
  have h := (eventually_mem_set.mpr (Ioo_mem_nhdsGT M.pos)).mono hg

  have he : codeX z.1 = codeX y.1 := tendsto_nhds_unique
    (codeX_cd.continuous.continuousAt.tendsto.comp (M.place_limit hz))
    ((codeX_cd.continuous.continuousAt.tendsto.comp (M.place_limit hy)).congr'
      (h.mono fun _ e => e.symm))
  obtain ⟨k, hk⟩ := (of_sky_eq he).2
  refine hne ((M.code_agrees hz (y := deckPhase k y) hy hk (h.mono fun t e => ?_)).trans
    (sky_deck _ _))
  rw [e]
  unfold place
  rw [M.ham₀.ray_deck (mem_univ _) hy (mem_univ _)]
  exact (codeX_deck _ _).symm

omit [Fintype ι] in
private lemma code_eq {w : Wind ι} (hw : Hamilton univ 1 (ham w)) (hz : z.2 ≠ 0)
    (h : sky y = sky z) (t : ℝ) :
    codeX (place w y t) = codeX (place w z t) := by
  obtain ⟨r, hr, k, rfl⟩ := (sky_eq_iff hz).mp h
  unfold place
  rw [hw.ray_deck (mem_univ _) (dilPhase_nonzero hr.ne' hz) (mem_univ _),
    hw.ray_dil (mem_univ _) hz (mem_univ _) hr]
  exact codeX_deck _ _

private def Occupy (w : Wind ι) (U : Set Sky) (T : Set ℝ) (O : Set Sky) : Prop :=
  ∀ y : Z, y.2 ≠ 0 → sky y ∈ U → ∀ t ∈ T, codeX (place w y t) ∈ O

private lemma occupy (hz : z.2 ≠ 0) {t : ℝ} {O : Set Sky}
    (ho : O ∈ 𝓝 (codeX (place M.w₀ z t))) :
    ∃ U ∈ 𝓝 (sky z), ∃ T ∈ 𝓝 t, Occupy M.w₀ U T O ∧ Ev (Occupy M.w U T O) := by
  have h := M.ham₀.tendsCAt_ray (P := fun i => ham (@M.w i))
    (mem_univ 0) hz (mem_univ t)
    fun u _ => WC.tendsCAt_p ((WC.tends_uncurry (M.tends _ _)).fst)
      ((M.region₀ 2).H_pos (mem_univ _) (M.ham₀.ray_ne (mem_univ _) hz (mem_univ _))) _
  obtain ⟨E, he, G, hg, H⟩ := mem_prod_iff.mp <|
    mem_map.mp ((codeX_cd.continuous.continuousAt.tendsto.comp h.fst.tendsto) ho)
  obtain ⟨_, hn, _, hd, hs⟩ := mem_nhds_prod_iff.mp <| inter_mem hg
    (mem_map.mp ((codeX_cd.continuous.continuousAt.tendsto.comp h.fst.contDiffAt.continuousAt) ho))
  obtain ⟨W, hw, T, ht, hwt⟩ := mem_nhds_prod_iff.mp hd
  have hw' : sky '' W ∈ 𝓝[Live] (sky z) := by
    rw [← map_sky_nhds hz]
    exact mem_map.mpr (mem_of_superset hw (subset_preimage_image _ _))
  obtain ⟨U, hu, hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hw'
  refine ⟨U, hu, T, ht, ?_, ?_⟩
  · intro y hy hym s hst
    obtain ⟨v, hv, hvy⟩ := hU ⟨hym, live hy⟩
    rw [← code_eq M.ham₀ hy hvy]
    exact (hs (a := (0,v,s)) ⟨mem_of_mem_nhds hn, hwt ⟨hv, hst⟩⟩).2
  · filter_upwards [he, M.hamilton] with i hi ham y hy hym s hst
    obtain ⟨v, hv, hvy⟩ := hU ⟨hym, live hy⟩
    rw [← code_eq ham hy hvy]
    exact H (a := (i,0,v,s))
      ⟨hi, (hs (a := (0,v,s)) ⟨mem_of_mem_nhds hn, hwt ⟨hv, hst⟩⟩).1⟩

end Model

def rise (a b t : ℝ) := Real.smoothTransition ((t-a)/(b-a))

lemma rise_cd (a b : ℝ) : ContDiff ℝ ∞ (rise a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma rise_mono {a b : ℝ} (h : a < b) : Monotone (rise a b) :=
  fun _ _ h' => Real.smoothTransition.monotone <|
    div_le_div_of_nonneg_right (sub_le_sub h' le_rfl) (sub_pos.mpr h).le

lemma rise_left {a b t : ℝ} (h : a < b) (ht : t < a) :
    rise a b =ᶠ[𝓝 t] 0 :=
  (gt_mem_nhds ht).mono fun _ hs => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le) (sub_pos.mpr h).le)

lemma rise_right {a b t : ℝ} (h : a < b) (ht : b < t) :
    rise a b =ᶠ[𝓝 t] fun _ => 1 :=
  (lt_mem_nhds ht).mono fun _ hs => Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr h)).mpr (by linarith))

structure Pane (P : ℝ) where
  a : ℝ
  b : ℝ
  χ : V 3 → ℝ
  ab : a < b
  left : 0 < a
  right : b < P
  cd : ContDiff ℝ ∞ χ
  per : TPer χ
  bound (x : V 3) : χ x ∈ Icc (0:ℝ) 1

namespace Pane

variable {P : ℝ} (p : Pane P)

def β (t : ℝ) := 1 - rise p.a p.b t

lemma cd_beta : ContDiff ℝ ∞ p.β := contDiff_const.sub (rise_cd ..)

lemma beta_left {t : ℝ} (ht : t < p.a) :
    p.β =ᶠ[𝓝 t] fun _ => 1 :=
  (rise_left p.ab ht).mono fun t (h : _ = (0:ℝ)) => by rw [β, h, sub_zero]

lemma beta_right {t : ℝ} (ht : p.b < t) :
    p.β =ᶠ[𝓝 t] fun _ => 0 :=
  (rise_right p.ab ht).mono fun t h => by rw [β, h, sub_self]

def α (t : ℝ) := -deriv p.β t

lemma cd_alpha : ContDiff ℝ ∞ p.α :=
  (ContDiff.deriv' (by simpa using p.cd_beta)).neg

lemma alpha_nn (t) : 0 ≤ p.α t :=
  neg_nonneg.mpr (Antitone.deriv_nonpos fun _ _ h => sub_le_sub le_rfl (rise_mono p.ab h))

lemma alpha_off {t} (h : t ∉ Icc p.a p.b) : p.α t = 0 := by
  unfold α
  rcases lt_or_ge t p.a with ht|ht
  · rw [(p.beta_left ht).deriv_eq, deriv_const, neg_zero]
  · rw [(p.beta_right (lt_of_not_ge fun g => h ⟨ht,g⟩)).deriv_eq, deriv_const, neg_zero]

lemma alpha_one : ∫ t in (0:ℝ)..P, p.α t = 1 := by
  unfold α
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -p.β t) (fun t _ =>
    (p.cd_beta.differentiable (by simp) t).hasDerivAt.neg)
    (p.cd_alpha.continuous.intervalIntegrable ..),
    (p.beta_right p.right).eq_of_nhds, (p.beta_left p.left).eq_of_nhds]
  ring

def ζ (t : ℝ) (x : V 3) := p.α t * p.χ x

lemma cd_zeta : ContDiff ℝ ∞ (Ground.uncurry p.ζ) :=
  (p.cd_alpha.comp (contDiff_apply ..)).mul (p.cd.comp contDiff_sp)

lemma per_zeta (t) : TPer (p.ζ t) :=
  fun x k => congrArg (p.α t * ·) (p.per x k)

/-- Uniformly passing (`c=1`) or stopping (`c=0`) rays through given seam-sky region. -/
def Hit (w : Wind ι) (U : Set Sky) (c : ℝ) : Prop :=
  ∀ z : Z, z.2 ≠ 0 → sky z ∈ U → ∀ t ∈ Icc p.a p.b,
    p.χ =ᶠ[𝓝 (place w z t)] fun _ => c

variable {w : Wind ι} {z : Z}

def value (w : Wind ι) (σ : Bool) (z : Z) :=
  maskSymbol w p.ζ P σ (turn σ z)

omit [Fintype ι] in
lemma value_eq (hw : Hamilton univ 1 (ham w)) (σ : Bool) (hz : z.2 ≠ 0) :
    p.value w σ z = ∫ t in (0:ℝ)..P, p.α t * p.χ (place w z t) :=
  intervalIntegral.integral_congr fun t _ => by
    have h : (fun s => (w s).p σ) = fun s y => pol σ * ham w s (dilPhase (pol σ) y) :=
      funext fun _ => funext fun _ => WC.p_pol ..
    rw [h, hw.ray_pol σ (mem_univ _) (turn_nz hz _) (mem_univ _)]
    rw [turn, dilPhase_pol_pol]
    rfl

omit [Fintype ι] in
lemma value_bound (hP : 0 ≤ P) (hw : Hamilton univ 1 (ham w))
    (σ : Bool) (hz : z.2 ≠ 0) : p.value w σ z ∈ Icc (0:ℝ) 1 := by
  rw [p.value_eq hw σ hz]
  constructor
  · exact intervalIntegral.integral_nonneg hP fun t _ =>
      mul_nonneg (p.alpha_nn _) (p.bound _).1
  · have hc : Continuous (place w z) := continuous_iff_continuousAt.mpr fun t =>
      (hw.ray_deriv (mem_univ _) hz (mem_univ _)).continuousAt.fst
    rw [← p.alpha_one]
    exact intervalIntegral.integral_mono_on hP
      ((p.cd_alpha.continuous.mul (p.cd.continuous.comp hc)).intervalIntegrable ..)
      (p.cd_alpha.continuous.intervalIntegrable ..)
      fun _ _ => mul_le_of_le_one_right (p.alpha_nn _) (p.bound _).2

omit [Fintype ι] in
lemma value_hit (hw : Hamilton univ 1 (ham w)) (σ : Bool) (hz : z.2 ≠ 0)
    {U : Set Sky} {c : ℝ} (h : p.Hit w U c) (hu : sky z ∈ U) :
    p.value w σ z = c := by
  rw [p.value_eq hw σ hz]
  calc
    _ = ∫ t in (0:ℝ)..P, p.α t * c := intervalIntegral.integral_congr fun t _ => by
      by_cases ht : t ∈ Icc p.a p.b
      · rw [(h z hz hu t ht).eq_of_nhds]
      · rw [p.alpha_off ht, zero_mul, zero_mul]
    _ = c := by rw [intervalIntegral.integral_mul_const, p.alpha_one, one_mul]

end Pane

namespace Model

variable (M : Model ι)

def Reads (p : Pane M.P) (U : Set Sky) (c : ℝ) : Prop :=
  p.Hit M.w₀ U c ∧ Ev (p.Hit M.w U c)

private lemma reads {p : Pane M.P} {U O : Set Sky} {T : Set ℝ}
    (h : Occupy M.w₀ U T O) (he : Ev (Occupy M.w U T O)) (ht : Icc p.a p.b ⊆ T)
    {c : ℝ} (hc : ∀ x, codeX x ∈ O → p.χ =ᶠ[𝓝 x] fun _ => c) :
    M.Reads p U c :=
  ⟨fun z hz hu t hs => hc _ (h z hz hu t (ht hs)),
    he.mono fun h z hz hu t hs => hc _ (h z hz hu t (ht hs))⟩

lemma panes {x y : Sky} (hx : x ∈ Live) (hy : y ∈ Live) (hne : x ≠ y) :
    ∃ U ∈ 𝓝 x, ∃ W ∈ 𝓝 y, ∃ p : Pane M.P, M.Reads p U 1 ∧ M.Reads p W 0 := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  obtain ⟨t, ht, hne⟩ := M.distinct hz hv hne
  obtain ⟨f, hf, hb, h1, h0⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    isClosed_singleton isClosed_singleton (disjoint_singleton.mpr hne)
  rw [nhdsSet_singleton] at h0 h1
  obtain ⟨U, hu, _, hT, hu₀, hue⟩ := M.occupy hz h1.eventually_nhds
  obtain ⟨W, hw, _, hS, hw₀, hwe⟩ := M.occupy hv h0.eventually_nhds
  obtain ⟨a,b,_,hn,hs⟩ := exists_Icc_mem_subset_of_mem_nhds
    (inter_mem (isOpen_Ioo.mem_nhds ht) (inter_mem hT hS))
  rw [← mem_interior_iff_mem_nhds, interior_Icc] at hn
  have hab := hn.1.trans hn.2
  let p : Pane M.P :=
    { a := a, b := b, χ := f ∘ codeX, ab := hab
      left := (hs (left_mem_Icc.mpr hab.le)).1.1
      right := (hs (right_mem_Icc.mpr hab.le)).1.2
      cd := hf.comp codeX_cd
      per := fun x k => congrArg f (codeX_deck x k)
      bound := fun _ => hb _ }
  exact ⟨U, hu, W, hw, p,
    M.reads hu₀ hue (fun _ h => (hs h).2.1)
      (fun _ h => codeX_cd.continuous.continuousAt.eventually h),
    M.reads hw₀ hwe (fun _ h => (hs h).2.2)
      (fun _ h => codeX_cd.continuous.continuousAt.eventually h)⟩

variable [DecidableEq ι]

def Watches (v : Viewer ι b r) : Prop :=
  ∀ (p : Pane M.P) {X Y : Hy (ℝ → Drive ι)},
    WaveMask M.w M.w₀ p.ζ M.P X Y →
    ∀ {U W : Set Sky}, p.Hit M.w₀ U 1 → p.Hit M.w₀ W 0 →
    ∀ x : Hy (Vehicle ι), Fit b r x →
      v.seen (Y 0 x) ⊆ v.seen x \ W ∧
      v.seen (x - Y 0 x) ⊆ v.seen x \ U

variable {M} {F : Hy (SignFrame 3 ι)} {v : Viewer ι b r} [QuantAPI] [MaskAPI]

lemma window (hv : M.Watches v) (hf : GoodFrame .base j (M.w 0) F)
    {U W : Set Sky} {p : Pane M.P} (hu : M.Reads p U 1) (hw : M.Reads p W 0) :
    v.Screens F U W := by
  obtain ⟨X, Y, h⟩ := M.exists_mask p.cd_zeta p.per_zeta
  refine ⟨Y 0, fun s => h.bdY s (.of_forall ⟨le_rfl, M.pos.le⟩),
    ⟨p.value M.w, ?_, ?_⟩, fun hx => (hv p h hu.1 hw.1 _ hx).1,
    fun hx => (hv p h hu.1 hw.1 _ hx).2⟩
  · have hk : Ink .base id 0 (98/100) (fun i z => p.value M.w i z) (F.D ∘ₗ Y 0 ∘ₗ F.E) := by
      simp only [Ink, oriented, id_eq, Pane.value, turn_turn, Complex.coe_smul]
      exact h.quant hf
    exact hk.gain _
  · filter_upwards [hu.2, hw.2, M.hamilton] with _ hu hw hh i z hz
    exact ⟨p.value_bound M.pos.le hh i hz, p.value_hit hh i hz hu, p.value_hit hh i hz hw⟩

lemma screens (hv : M.Watches v) (hf : GoodFrame .base j (M.w 0) F)
    {K U : Set Sky} (hk : IsCompact K) (hk' : K ⊆ Live) (hu : IsOpen U) (hs : K ⊆ U) :
    v.Screens F K (Live \ U) := by
  apply Viewer.screens_compact hk (compact_live.diff hu)
  intro x hx y hy
  obtain ⟨_, h1, _, h2, p, ha, hb⟩ :=
    M.panes (hk' hx) hy.1 (fun e => hy.2 (e ▸ hs hx))
  exact ⟨_, h1, _, h2, window hv hf ha hb⟩

end Model

/-! ## Model constructor

Joint smooth convergence on standard compacts, periodicity, reference regularity
and normalization suffice for `Model`. Reduce to a compact fundamental cell.
-/

structure Seed (P : ℝ) (w₀ : Wind ι) (w : Hy (Wind ι)) : Prop where
  one : 1 ≤ P
  per₀ : Function.Periodic w₀ P
  per : Ev (Function.Periodic w P)
  region₀ (n : ℕ) : WC.Region univ n w₀
  spatial : Ev (∀ t, TPer (w t))
  normalized : Ev (∀ t x, ((w t).a x).IsSymm ∧ (w t).a x 0 0 = -1)
  tends (n : ℕ) (x : V 4) : TendsCAt n uf
    (fun i => Ground.uncurry (@w i)) (Ground.uncurry w₀) x

namespace Seed

lemma jet_of_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : Hy (V 4 → E)} {g : V 4 → E} {x : Hy (V 4)} {u : V 4}
    (h : TendsCAt n uf @f g u) (hx : Near (𝓝 u) x) :
    JetAt .base n 1 f x := by
  refine .of_iter (h.ev_contDiffAt hx (by simp)) fun i hi => ?_
  obtain ⟨k, hk, hn⟩ := (finite_Iic n).isCompact.exists_near hi
  obtain ⟨C, _, hc⟩ := (h.near_jet hx (k := k) (by exact_mod_cast (show k ≤ n from hk))).bounded
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans (.const C)
  have he : Ev (i = k) := hn.ev (p := (· = k)) (by simp)
  filter_upwards [he, hc] with _ he hc
  rw [he]
  exact hc.le

private lemma tiny_of_near {E : Type} [NormedAddCommGroup E]
    {x y : Hy E} {u : E} (hx : Near (𝓝 u) x) (hy : Near (𝓝 u) y) :
    ‖x - y‖ ≺ 1 := by
  have h := (hx.sub hy).norm
  rw [sub_self, norm_zero] at h
  refine little_one_iff.mp (fun C hC => ?_)
  simpa only [abs_one, mul_one] using h.ev
    (show ∀ᶠ z in 𝓝 (0:ℝ), |z| ≤ C from
      continuous_abs.continuousAt.eventually (ge_mem_nhds (by simpa)))

variable {P : ℝ} {w₀ : Wind ι} {w : Hy (Wind ι)}

private lemma time_deck (h : 1 ≤ P) (t : ℝ) : ∃ n : ℤ, n • P + t ∈ Icc 0 P := by
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico (zero_lt_one.trans_le h) t 0).exists
  rw [zero_add] at hn
  exact ⟨n, add_comm t (n • P) ▸ Ico_subset_Icc_self hn⟩

private lemma deck (h : 1 ≤ P) (z : V 4) :
    ∃ (n : ℤ) (k : Λ 3), tx (n • P) (grid k) + z ∈ Icc 0 (fun _ => P) := by
  obtain ⟨n, hn⟩ := time_deck h (z 0)
  choose k hk using fun i : Fin 3 => time_deck (P := 1) le_rfl (z i.succ)
  simp only [zsmul_eq_mul, mul_one] at hk
  refine ⟨n, k, Fin.cases hn.1 (fun i => (hk i).1), Fin.cases hn.2
    (fun i => (hk i).2.trans h)⟩

omit [Fintype ι] in
private lemma shift (v : Wind ι) (hp : Function.Periodic v P) (hs : ∀ t, TPer (v t))
    (n : ℤ) (k : Λ 3) (z : V 4) :
    Ground.uncurry v (tx (n • P) (grid k) + z) = Ground.uncurry v z := by
  rw [add_comm]
  unfold Ground.uncurry
  rw [Pi.add_apply, tx_zero, sp_add, sp_tx, hp.zsmul]
  exact hs _ _ _

variable (h : Seed P w₀ w)
include h

local notation "G" => Ground.uncurry

private lemma reduce (z : Hy (V 4)) :
    ∃ (d : Hy (V 4)) (x : V 4), Near (𝓝 x) (d + z) ∧
      Ev (∀ y, G w₀ (d + y) = G w₀ y) ∧ Ev (∀ y, G w (d + y) = G w y) := by
  obtain ⟨n, hn⟩ := ev_exists.mp (.of_forall (deck h.one z))
  obtain ⟨k, hk⟩ := ev_exists.mp hn
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_near hk
  exact ⟨_, _, hx, .of_forall (shift _ h.per₀ (fun _ => (h.region₀ 0).per (mem_univ _)) _ _),
    filter_all _ => shift _ ¡(h.per) ¡(h.spatial) _ _⟩

private lemma jet (n : ℕ) (z : Hy (V 4)) :
    JetAt .base n 1 (G w) z := by
  obtain ⟨d, _, hx, _, hw⟩ := h.reduce z
  exact ((jet_of_near (h.tends _ _) hx).comp_add_left d).congr <|
    hw.mono fun g => Eventually.of_forall fun y => (g y).symm

private def grad (v : Wind ι) (z : V 4) :=
  fderiv ℝ (G fun t => (v t).a) z

omit h [Fintype ι] in
private lemma grad_shift {d : V 4} {v : Wind ι}
    (hs : ∀ y, G v (d + y) = G v y) (z) : grad v (d + z) = grad v z := by
  rw [grad, ← fderiv_comp_add_left]
  have hf : (fun y => G (fun t => (v t).a) (d+y)) = G fun t => (v t).a :=
    funext fun y => congrArg Prod.fst (hs y)
  rw [hf]
  rfl

lemma tiny (t : Hy ℝ) (x : Hy (V 3)) :
    ‖(w t).a x - (w₀ t).a x‖ ≺ 1 ∧ delta w₀ w t x ≺ 1 := by
  obtain ⟨d, z, hx, e₀, e⟩ := h.reduce (tx t x)
  have H := h.tends 1 z
  have u : Near (𝓝 (G w₀ z)) (w t x) :=
    (H.near hx).congr (e.mono fun g => (g _).trans (Ground.uncurry_tx ..))
  have v : Near (𝓝 (G w₀ z)) (w₀ t x) :=
    (hx.map H.contDiffAt.continuousAt).congr
      (e₀.mono fun g => (g _).trans (Ground.uncurry_tx ..))
  have hg := H.fst.fderiv_right (m := 0) (by simp)
  have du : Near (𝓝 (grad w₀ z)) (grad w (tx t x)) :=
    (hg.near hx).congr (e.mono fun g => grad_shift g _)
  have dv : Near (𝓝 (grad w₀ z)) (grad w₀ (tx t x)) :=
    (hx.map hg.contDiffAt.continuousAt).congr (e₀.mono fun g => grad_shift g _)
  have ha := tiny_of_near u.fst v.fst
  exact ⟨ha, (ha.add (tiny_of_near du dv)).add (tiny_of_near u.snd.fst v.snd.fst)⟩

variable [SignRegionAPI]

private lemma hyp (t : Hy ℝ) :
    ∃ m : Hy ℝ, m ≲[.base] 1 ∧ Ev ((w t).Hyp m) := by
  have hl := (h.region₀ 0).limited
    (isCompact_Icc (a := 0) (b := P)) (subset_univ _) .base
  obtain ⟨n, hn⟩ := ev_exists.mp (.of_forall (time_deck h.one t))
  obtain ⟨m, hm, hg⟩ := hl.hyp_near hn
    (h.normalized.mono fun g x => (g _ x).1) (h.normalized.mono fun g x => (g _ x).2)
    (w := w (n • P + t)) (fun x => Budget.strict_base.mpr (h.tiny _ _).1)
  exact ⟨_, hm, (hg.and h.per).mono fun ⟨g, p⟩ => by
    rwa [add_comm, p.zsmul] at g⟩

lemma limited (n : ℕ) : WC.Limited .base univ n w :=
  ⟨fun _ _ => h.jet _ _, fun _ => h.hyp _⟩

lemma region (n : ℕ) : Ev (WC.Region univ n w) := by
  have hc := ev_forall.mpr fun z => (h.jet n z).cd
  have hh : Ev (∀ t, ∃ m, (w t).Hyp m) :=
    ev_forall.mpr fun t => (h.hyp t).choose_spec.2.mono fun g => ⟨_, g⟩
  filter_upwards [hc, hh, h.spatial] with _ hc hh hs
  exact ⟨isOpen_univ, isPreconnected_univ, fun _ _ => hc _, fun _ => hs _, fun _ => hh _⟩

def model (h : Seed P w₀ w) : Model ι where
  P := P
  w₀ := w₀
  w := w
  one := h.one
  per₀ := h.per₀
  per := h.per
  region₀ := h.region₀
  region := h.region
  tends := h.tends
  limited := h.limited
  close := fun _ _ _ => (h.tiny _ _).2

end Seed

end

/-! ## The periodic waveguide (Hm3) -/

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open Set Topology Branching.Micro SmoothBranching.Micro SmoothBranching.Ultra Branching.Ground SmoothBranching.Ground Branching.WJ SmoothBranching.WJ
open Filter hiding curry
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
variable {ι : Type} [Fintype ι]

lemma wave_smul (e : Eqn ι) (u : Signal ι) (c : ℂ) :
    wave e (c • u) = c • wave e u := by
  have h (u : Signal ι) (i) : pd i (c • u) = c • pd i u := by
    funext x
    rw [pd, fderiv_const_smul_field]
    rfl
  funext x
  unfold wave
  rw [Pi.smul_apply, ← LC.resid_smul]
  unfold WJ.j2 WJ.j1 grad hess
  simp only [h]
  rfl

lemma wave_add (e : Eqn ι) {u v : Signal ι}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    wave e (u + v) = wave e u + wave e v := by
  have hu' : (Ground.curry u).Class 2 univ := by
    intro t _ x; rw [uncurry_curry]; exact hu.contDiffAt
  have hv' : (Ground.curry v).Class 2 univ := by
    intro t _ x; rw [uncurry_curry]; exact hv.contDiffAt
  have h : (Ground.curry (u + v)).j2 = (Ground.curry u).j2 + (Ground.curry v).j2 :=
    funext fun _ => hu'.j2_add hv' (mem_univ _)
  funext x
  unfold wave
  rw [Pi.add_apply, ← LC.resid_add]
  congr 1
  have hh : (Ground.curry (u+v)).j2.uncurry x =
      (Ground.curry u).j2.uncurry x + (Ground.curry v).j2.uncurry x := by rw [h]; rfl
  simpa using hh

lemma wave_shift (e : Eqn ι) (u : Signal ι) (d : X) :
    wave (fun x => e (x + d)) (fun x => u (x + d)) =
      fun x => wave e u (x + d) := by
  have h (u : Signal ι) (i) :
      pd i (fun x => u (x + d)) = fun x => pd i u (x + d) :=
    funext fun x => by rw [pd, fderiv_comp_add_right]; rfl
  funext x
  unfold wave WJ.j2 WJ.j1 grad hess
  simp only [h]

variable {E : Type}

def Deck (u : X → E) := ∀ k : Λ 3, Function.Periodic u (tx 0 (grid k))

lemma Deck.per {u : X → E} (h : Deck u) {T : Set ℝ} : Per (Ground.curry u) T :=
  fun t _ x k => by
    simpa [Ground.curry, ← tx_add] using h k (tx t x)

lemma deck_uncurry {u : Ground E} (h : Per u univ) : Deck u.uncurry :=
  fun k x => by simpa [uncurry, sp_add] using h _ (mem_univ (x 0)) (sp x) k

lemma Deck.wave {u : Signal ι} {e : Eqn ι} (hu : Deck u) (he : Deck e) :
    Deck (Dual.wave e u) := by
  intro k x
  have h := wave_shift e u (tx 0 (grid k))
  rw [funext (he k), funext (hu k)] at h
  exact congrFun h.symm x

structure Car (u : Signal ι) : Prop where
  cd : ContDiff ℝ 2 u
  deck : Deck u

def seat (u : Signal ι) : ℝ → Vehicle ι := phasePath (Ground.curry u)

namespace Car

variable {u v : Signal ι}

lemma smooth (h : Car u) {T : Set ℝ} : (Ground.curry u).Class 2 T := by
  intro _ _ _
  rw [uncurry_curry]
  exact h.cd.contDiffAt

lemma solution (h : Car u) (w : Wind ι) (T : Set ℝ) :
    TorSol T w (Ground.curry (wave (uncurry w) u)) (Ground.curry u) := by
  refine ⟨h.smooth, h.deck.per, fun t _ x => ?_⟩
  rw [curry_apply, wave, uncurry_tx, ← uncurry_tx ((Ground.curry u).j2),
    uncurry_j2, uncurry_curry]

lemma zero : Car (0 : Signal ι) :=
  ⟨contDiff_const, fun _ _ => rfl⟩

lemma add (h : Car u) (k : Car v) : Car (u+v) :=
  ⟨h.cd.add k.cd, fun i => (h.deck i).add (k.deck i)⟩

lemma smul (h : Car u) (c : ℂ) : Car (c • u) :=
  ⟨contDiff_const.smul h.cd, fun i x => congrArg (c • ·) (h.deck i x)⟩

lemma shift (h : Car u) (d : X) : Car (fun x => u (x+d)) :=
  ⟨h.cd.comp (contDiff_id.add contDiff_const),
    fun k x => by rw [add_right_comm, h.deck k]⟩

lemma seat_add (h : Car u) (k : Car v) (t : ℝ) :
    seat (u+v) t = seat u t + seat v t :=
  (congrArg analyzePhase
    ((h.smooth.of_le (by decide)).pair_add (k.smooth.of_le (by decide)) (mem_univ t))).trans
    (analyzePhase.map_add ..)

end Car

lemma seat_zero (t : ℝ) : seat (0 : Signal ι) t = 0 :=
  (congrArg analyzePhase (pair_zero t)).trans analyzePhase.map_zero

lemma seat_smul (u : Signal ι) (c : ℂ) (t : ℝ) : seat (c • u) t = c • seat u t :=
  (congrArg analyzePhaseC
    (show (Ground.curry (c • u)).pair t = c • (Ground.curry u).pair t from Prod.ext rfl
      (funext fun x => deriv_const_smul_field c (fun s => Ground.curry u s x)))).trans
    (analyzePhaseC.map_smul ..)

lemma seat_shift (u : Signal ι) (s t : ℝ) :
    seat (fun x => u (x + tx s 0)) t = seat u (t+s) := by
  unfold seat phasePath Ground.curry
  simp only [← tx_add, add_zero]
  exact congrArg analyzePhase (Prod.ext rfl
    (funext fun x => deriv_comp_add_const (fun r => u (tx r x)) s t))

lemma seat_germ {u v : Signal ι} {t : ℝ} (h : Ground.curry u =ᶠ[𝓝 t] Ground.curry v) :
    seat u t = seat v t :=
  congrArg analyzePhase (Prod.ext h.eq_of_nhds
    (funext fun x => EventuallyEq.deriv_eq (h.mono fun _ e => congrFun e x)))

abbrev SmoothWind (w : Wind ι) := NiceLC 51000 univ w

section Uniqueness
variable [TorAPI] [BasicTorAPI]

lemma SmoothWind.facts {w : Wind ι} (hw : SmoothWind w)
    {u : Signal ι} (hu : Car u) {a b : ℝ} (hab : a < b) :
    TorFacts a b w (Ground.curry (wave (uncurry w) u)) (Ground.curry u) := by
  obtain ⟨_, hr⟩ := (hw.mono (subset_univ _)).reg hab le_rfl
  exact (hu.solution w _).facts hab hr

lemma SmoothWind.cp {w : Wind ι} (hw : SmoothWind w)
    {u : Signal ι} (hu : Car u) (t : ℝ) :
    PhaseCP ((Ground.curry u).pair t) :=
  (hw.facts hu (show t < t+1 by linarith)).pair t ⟨le_rfl, by linarith⟩

def zone (T : Set ℝ) := {x : X | x 0 ∈ T}

omit [TorAPI] [BasicTorAPI] in
lemma zone_tx {T : Set ℝ} {t : ℝ} (ht : t ∈ T) (x) : tx t x ∈ zone T := ht

variable [PhaseAPI]

lemma SmoothWind.agree {w : Wind ι} (hw : SmoothWind w)
    {u v : Signal ι} (hu : Car u) (hv : Car v) {a b t : ℝ} (hab : a < b)
    (ht : t ∈ Icc a b) (he : EqOn (wave (uncurry w) u) (wave (uncurry w) v) (zone (Icc a b)))
    (hx : seat u t = seat v t) :
    EqOn u v (zone (Icc a b)) := by
  have h := (hw.mono (subset_univ _)).unique hab le_rfl ht
    ((hu.solution w _).congr_rhs (fun _ hs => funext fun _ => he (zone_tx hs _)))
    (hv.solution w _) (PhaseAPI.inject (hw.cp hu t) (hw.cp hv t) hx)
  intro x hx
  simpa only [curry_apply, tx_sp] using congrFun (h hx) (sp x)

lemma SmoothWind.eq {w : Wind ι} (hw : SmoothWind w)
    {u v : Signal ι} (hu : Car u) (hv : Car v) (he : wave (uncurry w) u = wave (uncurry w) v)
    {t : ℝ} (hx : seat u t = seat v t) : u = v := by
  funext z
  obtain ⟨a, ha⟩ := exists_lt (min t (z 0))
  obtain ⟨b, hb⟩ := exists_gt (max t (z 0))
  rw [lt_min_iff] at ha
  rw [max_lt_iff] at hb
  exact hw.agree hu hv (ha.1.trans hb.1) ⟨ha.1.le, hb.1.le⟩ (fun _ _ => congrFun he _) hx
    ⟨ha.2.le, hb.2.le⟩

end Uniqueness

/-! ## Global torus solver -/

private lemma solve_global [TorAPI] {w : Wind ι} {k : ℕ} (hk : 51000 ≤ k)
    (hw : NiceLC k univ w) (t : ℝ) {x : Phase (ι → ℂ)} (hx : (Phase.gauge (k:ℝ)).mem x)
    {f : Signal ι} (hf : Deck f) (hc : ContDiff ℝ k f) :
    ∃ u : Signal ι, Car u ∧ wave (uncurry w) u = f ∧ (Ground.curry u).pair t = x ∧
      ContDiff ℝ (↑(k-200 : ℕ)) u := by
  let r (s : ℝ) := |t| + |s| + 1
  let T (s : ℝ) := Icc (-r s) (r s)
  have hr (s) : -r s < r s := neg_lt_self (by unfold r; positivity)
  have ht (s) : t ∈ T s :=
    abs_le.mp (by unfold r; linarith [abs_nonneg s])
  have hn (s) : T s ∈ 𝓝 s := by
    obtain ⟨h1,h2⟩ := abs_lt.mp (show |s| < r s by unfold r; linarith [abs_nonneg t])
    exact Icc_mem_nhds h1 h2
  have hc' : (Ground.curry f).Class k univ := by
    intro _ _ _; rw [uncurry_curry]; exact hc.contDiffAt
  choose v hsol hdata _ hd using fun s =>
    (hw.mono (subset_univ _)).solve (hr s) hk (ht s) hx (hc'.mono (subset_univ _)) hf.per
  have compat (a b) (h : r a ≤ r b) : EqOn (v a) (v b) (T a) :=
    (hw.mono (subset_univ _)).unique (hr a) hk (ht a) (hsol _)
      ((hsol _).mono (Icc_subset_Icc (neg_le_neg h) h)) ((hdata _).trans (hdata _).symm)
  let u : Ground (ι → ℂ) := fun s => v s s
  have agree (a) : u =ᶠ[𝓝 a] v a := by
    filter_upwards [hn a] with s hs
    rcases le_total (r a) (r s) with h|h
    · exact (compat a s h hs).symm
    · exact compat s a h (mem_of_mem_nhds (hn s))
  have near (z : X) : uncurry u =ᶠ[𝓝 z] uncurry (v (z 0)) :=
    (((continuous_apply 0).continuousAt (x := z)).eventually (agree (z 0))).mono
      fun y e => congrFun e (sp y)
  have hi (z : X) : z 0 ∈ T (z 0) := mem_of_mem_nhds (hn _)
  have hcd : ContDiff ℝ (↑(k-200 : ℕ)) (uncurry u) :=
    contDiff_iff_contDiffAt.mpr fun z => ((hd _).at (hi z)).congr_of_eventuallyEq (near z)
  refine ⟨_, ⟨hcd.of_le (Nat.cast_le.mpr (show 2 ≤ _ by omega)),
    deck_uncurry (fun s _ => (hsol s).per _ (mem_of_mem_nhds (hn _)))⟩, ?_, ?_, hcd⟩
  · funext z
    rw [wave_germ (near z), wave, ← uncurry_j2]
    simpa only [uncurry, Ground.curry, tx_sp] using (hsol _).eqn _ (hi z) (sp z)
  · rw [curry_uncurry, ← hdata t]
    exact Prod.ext rfl (funext fun x =>
      EventuallyEq.deriv_eq ((agree t).mono fun _ e => congrFun e x))

def Record (w : Wind ι) (t : ℝ) (x : Vehicle ι) (f u : Signal ι) : Prop :=
  Car u ∧ wave (uncurry w) u = f ∧ seat u t = x

def drive (w : Wind ι) (t : ℝ) (x : Vehicle ι) (f : Signal ι) : Signal ι :=
  Classical.epsilon (Record w t x f)

lemma drive_sol [TorAPI] [BasicTorAPI] [PhaseAPI]
    {w : Wind ι} {k : ℕ} (hk : 51000 ≤ k) (hw : NiceLC k univ w)
    (t : ℝ) {x : Vehicle ι} (hx : Micro.Fits (waveWt k) x)
    {f : Signal ι} (hf : Deck f) (hc : ContDiff ℝ k f) :
    Record w t x f (drive w t x f) ∧
      ContDiff ℝ (↑(k-200 : ℕ)) (drive w t x f) := by
  have hx' := hx.wmono (waveWt_mono (show 20 ≤ (k:ℝ) from
    Nat.cast_le.mpr (show 20 ≤ _ by omega)))
  obtain ⟨u, hu, he, hs, hd⟩ := solve_global hk hw t (mem_synthPhase hx hx') hf hc
  have ht : seat u t = x := (congrArg analyzePhase hs).trans (PhaseAPI.analyze_synth hx')
  have h : Record w t x f (drive w t x f) :=
    Classical.epsilon_spec (p := Record w t x f) ⟨u, hu, he, ht⟩
  exact ⟨h, (SmoothWind.eq (hw.of_le hk) hu h.1 (he.trans h.2.1.symm)
    (ht.trans h.2.2.symm)) ▸ hd⟩

/-! ## Control of jets -/

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Rate (B : Budget) (k : ℕ) (f : Hy (X → E)) : Prop where
  cd : Ev (ContDiff ℝ k f)
  deck : Ev (Deck f)
  jet (y : Hy X) (hy : Here univ y) : JetAt B k 1 f y

variable {B : Budget} {k n : ℕ}

namespace Rate

variable {f g : Hy (X → E)}

lemma std {f : X → E} (hc : ContDiff ℝ ∞ f) (hd : Deck f) : Rate B k f :=
  ⟨.of_forall (hc.of_le (WithTop.coe_le_coe.mpr le_top)), .of_forall hd,
    fun _ ⟨_, _, h⟩ => AllJetAt.of_near hc.contDiffAt h k⟩

lemma zero : Rate (E := E) B k 0 := std contDiff_const fun _ _ => rfl

lemma lower (h : Rate B k f) (hn : n ≤ k) : Rate B n f :=
  ⟨h.cd.mono fun g => g.of_le (Nat.cast_le.mpr hn), h.deck,
    fun _ hy => (h.jet _ hy).of_le (.of_forall hn)⟩

lemma add (h : Rate B k f) (l : Rate B k g) : Rate B k (f+g) :=
  ⟨filter_all _ => (¡(h.cd)).add ¡(l.cd),
    filter_all _ => fun i => ((¡(h.deck)) i).add ((¡(l.deck)) i),
    fun _ hy => (h.jet _ hy).add (l.jet _ hy)⟩

lemma smul {a : Hy (X → ℝ)} (h : Rate B k a) (l : Rate B k f) :
    Rate B k (fun z => a z • f z) :=
  ⟨filter_all _ => (¡(h.cd)).smul ¡(l.cd),
    filter_all _ => fun i x => congrArg₂ (· • ·) ((¡(h.deck)) i x) ((¡(l.deck)) i x),
    fun _ hy => ((h.jet _ hy).smul (l.jet _ hy) (.const _)).mono (.const _)⟩

lemma wave {u : Hy (Signal ι)} {e : Hy (Eqn ι)}
    (h : Rate B (k+2) u) (l : Rate B k e) : Rate B k (Dual.wave e u) := by
  constructor
  · filter_upwards [l.cd,h.cd] with _ hc hd
    have hj : ContDiff ℝ k (WJ.j2 u) :=
      contDiff_iff_contDiffAt.mpr fun _ => j2_cd hd.contDiffAt (by simp)
    have hw := (LC.resid_cd (I := ι) (K := ℂ)).comp (hc.prodMk hj)
    exact hw
  · exact filter_all _ => (¡(h.deck)).wave ¡(l.deck)
  · intro y hy
    exact (jet_wave (h.jet _ hy) (l.jet _ hy)).mono (.const _)

lemma reg {σ : Scale} (h : Rate σ.poly k f) (S : Set X) : Dual.Reg σ k f S :=
  fun _ hy => h.jet _ (hy.mono (subset_univ _))

lemma slow (h : ∀ j, Rate .base j f) (σ : Scale) (S : Set X) : Slow σ f S :=
  fun _ hy k =>
    let j := (h k).jet _ (hy.mono (subset_univ _))
    ⟨j.cd, j.bound.mono (Budget.base_le _)⟩

lemma regularity (h : Rate B k f) (T : Set ℝ) : Ev ((Ground.curry f).Class k T) :=
  h.cd.mono fun c _ _ _ => by rw [uncurry_curry]; exact c.contDiffAt

private lemma grid_cell (x : V 3) : ∃ k : Λ 3, grid k + x ∈ Icc 0 1 := by
  choose k hk using fun i =>
    (existsUnique_add_zsmul_mem_Ico zero_lt_one (x i) 0).exists
  simp only [zsmul_eq_mul, mul_one, zero_add] at hk
  refine ⟨k, ?_⟩
  rw [add_comm]
  exact ⟨fun i => (hk i).1, fun i => (hk i).2.le⟩

private lemma jet_zone (h : Rate B k f) {T : Set ℝ} (ht : IsCompact T)
    (y : Hy X) (hy : Ev (y 0 ∈ T)) : JetAt B k 1 f y := by
  obtain ⟨i, hi⟩ := ev_exists.mp (.of_forall (grid_cell (sp y)))
  obtain ⟨z, _, hz⟩ := (ht.prod isCompact_Icc).exists_near
    (x := (y 0, grid i + sp y)) (hy.and hi)
  let d : Hy X := tx 0 (grid i)
  have hd : Near (𝓝 (txCLE 3 z)) (d + y) := by
    refine (hz.map (txCLE 3).continuous.continuousAt).congr (.of_forall ?_)
    intro
    change tx (y 0) (grid i + sp y) = _
    simpa only [zero_add, tx_sp] using
      (tx_add (t := 0) (s := y 0) (x := grid i) (y := sp y))
  refine ((h.jet _ ⟨_, mem_univ _, hd⟩).comp_add_left d).congr
    (h.deck.mono fun g => Eventually.of_forall fun x => ?_)
  change f x = f (d+x)
  rw [add_comm]
  exact (g i x).symm

lemma iso (h : Rate B k f) {a b : ℝ} (hab : a < b) :
    ∃ C : Hy ℝ, Ev (Iso k (Icc a b) (Ground.curry f) C) ∧ C ≲[B] 1 := by
  obtain ⟨C, hC, hpos, hu⟩ := B.uniform (fun x => x 0 ∈ Icc a b)
    (jnorm k f) (fun _ => 1) (fun y hy => (h.jet_zone isCompact_Icc y hy).bound)
  refine ⟨C, ?_, (B.bound_one).mpr hC⟩
  filter_upwards [hpos, hu, h.regularity (Icc a b)] with _ hp hu hr
  rw [Iso_jnorm_iff (.Icc hab) hr, uncurry_curry]
  exact ⟨hp.le, fun _ hy => (le_abs_self _).trans (by simpa using hu _ hy)⟩

end Rate

namespace Model

variable (M : Model ι)

lemma nice (k) : Ev (NiceLC k univ M.w) := by
  refine (M.region k).mono fun h => ⟨?_, fun _ ht => h.per ht, ?_⟩
  · exact fun _ => h.cd
  · intro t ht x
    obtain ⟨_, hw⟩ := h.hyp ht
    exact hw.goodA x

lemma smooth : Ev (SmoothWind M.w) := M.nice _

def e : Hy (Eqn ι) := uncurry M.w

lemma rate : Rate B k M.e := by
  refine ⟨(M.nice k).mono (fun h => contDiff_iff_contDiffAt.mpr fun x =>
      h.smooth.at (mem_univ (x 0))), (M.nice 0).mono fun h => deck_uncurry h.per, ?_⟩
  intro y _
  have hj := (M.limited k).jet (.of_forall (mem_univ (y 0))) (sp y)
  simp only [tx_sp] at hj
  exact ⟨hj.cd, hj.bound.mono (Budget.base_le _)⟩

lemma slow (σ : Scale) (S : Set X) : Slow σ M.e S :=
  Rate.slow (fun _ => M.rate) σ S

private lemma base_upper {x : Hy ℝ} (hx : x ≲[.base] 1) :
    ∃ n : ℕ, Ev (x ≤ n) :=
  let ⟨C, h⟩ := bound_one_iff.mp (Budget.bound_base.mp hx)
  ⟨_, h.mono fun g => (le_abs_self _).trans (g.trans (Nat.le_ceil C))⟩

private lemma uniform_hyp : ∃ n : ℕ, Ev (∀ t, (M.w t).Hyp n) := by
  refine uniformize (fun n t => (M.w t).Hyp n)
    (.of_forall fun _ _ _ h g => g.mono (Nat.cast_le.mpr h)) fun t => ?_
  obtain ⟨_, hc, hh⟩ := (M.limited 0).hyp (.of_forall (mem_univ t))
  obtain ⟨_, hn⟩ := base_upper hc
  exact ⟨_, filter_all _ => (¡hh).mono ¡hn⟩

variable {a b : ℝ}

private lemma uniform_w (hab : a < b) (k : ℕ) :
    ∃ L, b-a ≤ L ∧ Ev (Iso k (Icc a b) M.w L ∧ ∀ t, (M.w t).Hyp L) := by
  obtain ⟨n, hh⟩ := M.uniform_hyp
  obtain ⟨_, hc, h⟩ := (M.rate (B := .base) (k := k)).iso hab
  obtain ⟨m, hm⟩ := base_upper h
  simp only [e, curry_uncurry] at hc
  refine ⟨max (b-a) (max n m), le_max_left .., ?_⟩
  filter_upwards [hh, hc, hm] with _ hh hc hm
  exact ⟨Iso_valid.mono hc (le_max_of_le_right (le_max_of_le_right hm)),
    fun t => (hh t).mono (le_max_of_le_right (le_max_left ..))⟩

def dyn (x : Hy (Vehicle ι)) : Hy (Signal ι) :=
  drive M.w 0 x 0

variable {x : Hy (Vehicle ι)} {f u : Hy (Signal ι)}

structure Trip (B : Budget) (k : ℕ) (t : ℝ) (x : Hy (Vehicle ι)) (f u : Hy (Signal ι)) :
    Prop where
  car : Ev (Car u)
  equation : Ev (wave M.e u = f)
  data : Ev (seat u t = x)
  rate : Rate B k u

section
variable [TorAPI] [BasicTorAPI] [PhaseAPI]

private lemma iso_solution (hk : 51000 ≤ k)
    (hab : a < b) {t : ℝ} (ht : t ∈ Icc a b)
    (hu : Ev (Car u)) (hf : Rate B k f) (he : Ev (wave M.e u = f))
    (hx : Fit B k (seat u t)) :
    ∃ C : Hy ℝ, Ev (Iso (k-200) (Icc a b) (Ground.curry u) C) ∧ C ≲[B] 1 := by
  obtain ⟨L, hl, hw⟩ := M.uniform_w hab k
  obtain ⟨C, _, H⟩ := TorAPI.iso_bound ι ℂ hk L
  obtain ⟨D, hf, hd⟩ := hf.iso hab
  have hp : Ev (PhaseCP ((Ground.curry u).pair t)) :=
    filter_all _ => (¡(M.smooth)).cp ¡hu t
  obtain ⟨A, hx, ha⟩ := RBall.of_analyzePhase hx hp
  refine ⟨C * max A D, ?_, ((Budget.Bound.const C).mul (ha.max hd)).trans (.const _)⟩
  filter_upwards [M.nice 2, hw, hu, hf, he, hx] with _ hn hw hu hf he hx
  have hn' := hn.mono (subset_univ (Icc a b))
  rw [← he] at hf
  exact H hab hl hn'.smooth hn'.per hw.1 (fun t _ => hw.2 t)
    (hu.solution _ _) ht (Phase.gauge_valid.mono hx (le_max_left ..))
    (Iso_valid.mono hf (le_max_right ..))

lemma trip (hk : 51000 ≤ k) (t : ℝ) (hx : Fit B k x) (hf : Rate B k f) :
    M.Trip B (k-200) t x f (drive M.w t x f) := by
  let u : Hy (Signal ι) := drive M.w t x f
  have hs : Ev (Record M.w t x f u ∧ ContDiff ℝ (↑(k-200 : ℕ)) u) :=
    filter_all _ => drive_sol hk ¡(M.nice k) t ¡(hx.fits) ¡(hf.deck) ¡(hf.cd)
  have hu := hs.mono (fun h => h.1.1)
  have he := hs.mono (fun h => h.1.2.1)
  have ht := hs.mono (fun h => h.1.2.2)
  have hd := hs.mono And.right
  refine ⟨hu, he, ht, hd, hu.mono Car.deck, ?_⟩
  rintro y ⟨z, _, hn⟩
  obtain ⟨a, ha⟩ := exists_lt (min t (z 0))
  obtain ⟨b, hb⟩ := exists_gt (max t (z 0))
  rw [lt_min_iff] at ha
  rw [max_lt_iff] at hb
  have hy : Ev (y 0 ∈ Icc a b) := hn.ev
    ((continuous_apply 0).continuousAt.eventually (Icc_mem_nhds ha.2 hb.2))
  obtain ⟨_, hi, hc⟩ := M.iso_solution hk (ha.1.trans hb.1) ⟨ha.1.le, hb.1.le⟩
    hu hf he (hx.congr (ht.mono Eq.symm))
  refine ⟨hd.mono fun h => h.contDiffAt,
    (Budget.Bound.of_le (.of_forall (jnorm_nonneg ..)) ?_).trans hc⟩
  filter_upwards [hi, hy, hd] with _ hi hy hd
  have hcl : (Ground.curry u).Class (k-200) (Icc a b) := by
    intro _ _ _; rw [uncurry_curry]; exact hd.contDiffAt
  rw [Iso_jnorm_iff (.Icc (ha.1.trans hb.1)) hcl, uncurry_curry] at hi
  exact hi.2 y hy

lemma rolls (hk : 51000 ≤ k) (hx : Fit B k x) :
    M.Trip B (k-200) 0 x 0 (M.dyn x) :=
  M.trip hk 0 hx .zero

lemma slow_dyn {σ : Scale} (hx : ∀ r, Fit .base r x) (S : Set X) :
    Slow σ (M.dyn x) S :=
  Rate.slow (fun j =>
    (M.rolls (le_max_left 51000 (j+200)) (hx _)).rate.lower (by omega)) σ S

lemma dyn_eq (hk : 51000 ≤ k) (hx : Fit B k x)
    (hu : Ev (Car u)) (he : Ev (wave M.e u = 0)) (ht : Ev (seat u 0 = x)) :
    Ev (M.dyn x = u) := by
  have h := M.rolls hk hx
  filter_upwards [M.smooth, h.car, h.equation, h.data, hu, he, ht]
    with _ hw hd hed htd hu he ht
  exact hw.eq hd hu (hed.trans he.symm) (htd.trans ht.symm)

lemma dyn_zero : Ev (M.dyn 0 = 0) :=
  M.dyn_eq le_rfl (B := .base) .zero (.of_forall .zero)
    (.of_forall (wave_zero _)) (.of_forall (seat_zero _))

lemma dyn_add (hk : 51000 ≤ k) {y : Hy (Vehicle ι)}
    (hx : Fit B k x) (hy : Fit B k y) :
    Ev (M.dyn (x+y) = M.dyn x + M.dyn y) := by
  have h := M.rolls hk hx
  have g := M.rolls hk hy
  refine M.dyn_eq hk (hx.add hy) (filter_all _ => (¡(h.car)).add ¡(g.car)) ?_ ?_
  · filter_upwards [h.car, g.car, h.equation, g.equation] with _ hu hv he he'
    rw [wave_add _ hu.cd hv.cd, he, he', zero_add]
  · filter_upwards [h.car, g.car, h.data, g.data] with _ hu hv he he'
    rw [hu.seat_add hv, he, he']

lemma dyn_smul (hk : 51000 ≤ k) (hx : Fit B k x) {c : Hy ℂ} (hc : ‖c‖ ≲[B] 1) :
    Ev (M.dyn (c • x) = c • M.dyn x) :=
  let h := M.rolls hk hx
  M.dyn_eq hk (hx.smul_one hc) (h.car.mono fun h => h.smul _)
    (h.equation.mono fun he => by rw [wave_smul, he, smul_zero])
    (h.data.mono fun he => by rw [seat_smul, he])

lemma agrees (hk : 51000 ≤ k) (hx : Fit B k x)
    (hu : Ev (Car u)) (ht : Ev (seat u 0 = x))
    (hab : a < b) (hz : 0 ∈ Icc a b)
    (he : Ev (EqOn (wave M.e u) 0 (zone (Icc a b)))) :
    Ev (EqOn u (M.dyn x) (zone (Icc a b))) := by
  have h := M.rolls hk hx
  filter_upwards [M.smooth, h.car, h.equation, h.data, hu, he, ht]
    with _ hw hd hed htd hu he ht
  exact hw.agree hu hd hab hz (he.trans (fun _ _ => congrFun hed.symm _)) (ht.trans htd.symm)

end

lemma dyn_congr {y : Hy (Vehicle ι)} (h : Ev (x = y)) : Ev (M.dyn x = M.dyn y) :=
  h.mono fun he => by rw [dyn, dyn, he]

lemma wave_past (u : Hy (Signal ι)) :
    Ev (wave M.e (fun z => u (z + tx M.P 0)) = fun z => wave M.e u (z + tx M.P 0)) := by
  filter_upwards [M.per] with _ hp
  have he : (fun z => M.e (z + tx M.P 0)) = M.e := by
    funext z
    simp only [e, uncurry, sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero, hp _]
  have h := wave_shift M.e u (tx M.P 0)
  rwa [he] at h

end Model

/-! Extraction of data at a slice. -/

lemma Rate.seat_fit [PhaseAPI] [RegAPI] {u : Hy (Signal ι)}
    (h : Rate B (k+2) u) (t : ℝ) :
    Fit B (k+1) (seat u t) := by
  have hab : t < t+1 := by linarith
  obtain ⟨D, hi, hd⟩ := h.iso hab
  obtain ⟨C, _, H⟩ := Iso_tri (E := ι → ℂ) (k+1)
  refine r_analyzePhase (x := (Ground.curry u).pair t)
    ⟨C*D, ?_, ((Budget.Bound.const C).mul hd).trans (.const _)⟩
  filter_upwards [hi, h.deck, h.regularity (Icc t (t+1))] with _ hi hp hc
  have hu := H hi hp.per
  rw [Nat.cast_add, Nat.cast_one] at hu
  have ht : t ∈ Icc t (t+1) := ⟨le_rfl, hab.le⟩
  exact ⟨Tri_apply hu ht, Tri_apply (Tri_dt hu (hc.of_le (by omega)) (.Icc hab)) ht⟩

/-! ## The spacetime window -/

def shutter (a : X → ℝ) (u : Signal ι) : Signal ι :=
  fun z => a z • u z

def click (e : Eqn ι) (a : X → ℝ) (u : Signal ι) :=
  wave e (shutter a u) - shutter a (wave e u)

namespace Pane

variable {P : ℝ} (p : Pane P)

def dial (z : X) := p.β (z 0)
def iris (z : X) := p.χ (sp z)

lemma dial_cd : ContDiff ℝ ∞ p.dial :=
  p.cd_beta.comp (contDiff_apply ..)

lemma iris_cd : ContDiff ℝ ∞ p.iris := p.cd.comp contDiff_sp

lemma dial_rate : Rate B k p.dial :=
  .std p.dial_cd fun _ _ => by simp only [dial, Pi.add_apply, tx_zero, add_zero]

lemma iris_rate : Rate B k p.iris :=
  .std p.iris_cd fun i z => by simp only [iris, sp_add, sp_tx, p.per (sp z) i]

end Pane

/-- A solution forced by a commutator in the window; the seam data give
the temporal mask applied to incoming homogeneous data. -/
def Glow (M : Model ι) (p : Pane M.P) (B : Budget)
    (χ : X → ℝ) (u : Hy (Signal ι)) (y : Hy (Vehicle ι)) : Prop :=
  ∃ v : Hy (Signal ι), Rate B 2 v ∧ Ev (seat v 0 = y) ∧ Ev (seat v M.P = 0) ∧
    Ev (wave M.e v = click M.e p.dial (shutter χ u))

lemma shutter_cd {a : X → ℝ} (ha : ContDiff ℝ ∞ a)
    {u : Signal ι} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 2 (shutter a u) :=
  (ha.of_le (WithTop.coe_le_coe.mpr le_top)).smul hu

omit [Fintype ι] in
lemma shutter_add (a : X → ℝ) (u v : Signal ι) :
    shutter a (u+v) = shutter a u + shutter a v :=
  funext fun _ => smul_add ..

omit [Fintype ι] in
lemma shutter_smul (a : X → ℝ) (u : Signal ι) (c : ℂ) :
    shutter a (c • u) = c • shutter a u :=
  funext fun z => smul_comm (a z) c (u z)

lemma click_add (e : Eqn ι) {a : X → ℝ} (ha : ContDiff ℝ ∞ a)
    {u v : Signal ι} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    click e a (u+v) = click e a u + click e a v := by
  rw [click, shutter_add, wave_add _ (shutter_cd ha hu) (shutter_cd ha hv),
    wave_add _ hu hv, shutter_add, add_sub_add_comm]
  rfl

lemma click_smul (e : Eqn ι) (a : X → ℝ) (u : Signal ι) (c : ℂ) :
    click e a (c • u) = c • click e a u := by
  rw [click, shutter_smul, wave_smul, wave_smul, shutter_smul, ← smul_sub]
  rfl

lemma click_one {a : X → ℝ} {z : X} (h : a =ᶠ[𝓝 z] fun _ => 1)
    (e : Eqn ι) (u : Signal ι) : click e a u z = 0 := by
  have hu : shutter a u =ᶠ[𝓝 z] u := h.mono fun _ g => by rw [shutter, g, one_smul]
  rw [click, Pi.sub_apply, wave_germ hu, shutter, h.eq_of_nhds, one_smul, sub_self]

lemma click_zero {a : X → ℝ} {z : X} (h : a =ᶠ[𝓝 z] fun _ => 0)
    (e : Eqn ι) (u : Signal ι) : click e a u z = 0 := by
  have hu : shutter a u =ᶠ[𝓝 z] 0 :=
    h.mono fun _ g => by rw [shutter, g, zero_smul, Pi.zero_apply]
  rw [click, Pi.sub_apply, wave_germ hu, wave_zero, shutter, h.eq_of_nhds,
    zero_smul, Pi.zero_apply, sub_self]

lemma Pane.dial_initial {P : ℝ} (p : Pane P) (u : Signal ι) :
    seat (shutter p.dial u) 0 = seat u 0 :=
  seat_germ <| (p.beta_left p.left).mono fun _ h => funext fun _ => by
    rw [curry_apply, curry_apply, shutter, dial, tx_zero, h, one_smul]

lemma Pane.dial_terminal {P : ℝ} (p : Pane P) (u : Signal ι) :
    seat (shutter p.dial u) P = 0 :=
  (seat_germ <| (p.beta_right p.right).mono fun _ h => funext fun _ => by
    rw [curry_apply, curry_apply, shutter, dial, tx_zero, h,
      zero_smul, Pi.zero_apply]).trans (seat_zero _)

lemma Rate.car {u : Hy (Signal ι)} (h : Rate B 2 u) : Ev (Car u) :=
  filter_all _ => ⟨¡(h.cd), ¡(h.deck)⟩

lemma Rate.neg {f : Hy (X → E)} (h : Rate B k f) : Rate B k (-f) :=
  ⟨h.cd.mono fun g => g.neg, h.deck.mono fun g i => (g i).comp (-·),
    fun _ hy => (h.jet _ hy).neg⟩

lemma Rate.sub {f g : Hy (X → E)} (h : Rate B k f) (l : Rate B k g) :
    Rate B k (f-g) := by simpa only [sub_eq_add_neg] using h.add l.neg

lemma Glow.complement {M : Model ι} {p : Pane M.P} {u : Hy (Signal ι)}
    {x y : Hy (Vehicle ι)} (h : Glow M p B p.iris u y)
    (hu : Rate B 2 u) (he : Ev (wave M.e u = 0)) (hx : Ev (seat u 0 = x)) :
    Glow M p B (fun z => 1 - p.iris z) u (x-y) := by
  obtain ⟨v, hv, h₀, h₁, hv'⟩ := h
  let w : Hy (Signal ι) := shutter p.dial u - v
  have hw : Rate B 2 w := (p.dial_rate.smul hu).sub hv
  have hsum : Ev (w + v = shutter p.dial u) := .of_forall (sub_add_cancel ..)
  refine ⟨w, hw, ?_, ?_, ?_⟩
  · filter_upwards [hw.car, hv.car, hx, h₀, hsum] with _ hw hv hx h₀ hs
    apply eq_sub_of_add_eq
    rw [← h₀, ← hw.seat_add hv, hs, p.dial_initial, hx]
  · filter_upwards [hw.car, hv.car, h₁, hsum] with _ hw hv h₁ hs
    have h := hw.seat_add hv M.P
    rw [hs, p.dial_terminal, h₁, add_zero] at h
    exact h.symm
  · filter_upwards [hu.car, hv.car, hw.car, he, hv', hsum] with _ hu hv hw he hv' hs
    apply add_right_cancel (b := wave M.e v)
    rw [← wave_add _ hw.cd hv.cd, hs, hv',
      ← click_add _ p.dial_cd (shutter_cd (contDiff_const.sub p.iris_cd) hu.cd)
        (shutter_cd p.iris_cd hu.cd)]
    have h : shutter (fun z => 1 - p.iris z) u + shutter p.iris u = u :=
      funext fun _ => by rw [Pi.add_apply, shutter, shutter, ← add_smul, sub_add_cancel,
        one_smul]
    rw [h, click, he, show shutter p.dial (0 : Signal ι) = 0 from
      funext fun _ => smul_zero _, sub_zero]

section Response
variable [TorAPI] [BasicTorAPI] {P : ℝ} {w : Wind ι} {u : Signal ι}

lemma SmoothWind.seat_fits (hw : SmoothWind w) (hu : Car u) (hP : 0 < P) :
    FitsOn (Icc 0 P) (waveWt 1) (seat u) :=
  let ⟨_, h⟩ := (hw.facts hu hP).traj.mem
  ⟨_, PathBall.ballOn h⟩

lemma SmoothWind.seat_deriv (hw : SmoothWind w) (hu : Car u) (hP : 0 < P) :
    PathDerivOn (Icc 0 P) (seat u)
      (fun t => (w t).trueGen (seat u t) + forcePath (Ground.curry (wave (uncurry w) u)) t) :=
  (hw.facts hu hP).traj.deriv

lemma SmoothWind.seat_free (hw : SmoothWind w) (hu : Car u) (hP : 0 < P)
    (he : wave (uncurry w) u = 0) : MaskFree w P 1 (seat u) :=
  ⟨hw.seat_fits hu hP, by
    have hd := hw.seat_deriv hu hP
    rw [he, show Ground.curry (0 : Signal ι) = 0 from rfl, forcePath_zero] at hd
    simpa only [Pi.zero_apply, add_zero] using hd⟩

lemma Model.Free.seat {M : Model ι} {U : Hy (Drive ι)} (h : M.Free U)
    {u : Hy (Signal ι)} (hu : Ev (Car u)) (he : Ev (wave M.e u = 0)) :
    Ev (U (seat u 0) = seat u M.P) := by
  filter_upwards [h.exit 1, M.smooth, hu, he] with _ heX hw hu he
  exact heX _ (hw.seat_free hu M.pos he)

end Response

namespace Pane

variable {P : ℝ} (p : Pane P) [DecidableEq ι]

omit [DecidableEq ι] in
private lemma vel_iris (u : Signal ι) (t : ℝ) (x : V 3) :
    (Ground.curry (shutter p.iris u)).dt t x = p.χ x • (Ground.curry u).dt t x := by
  simp only [dt, Ground.curry, shutter, iris, sp_tx]
  exact deriv_const_smul_field (p.χ x) (fun t => u (tx t x))

private lemma mul_iris (t : ℝ) {f : V 3 → ι → ℂ} (hf : Continuous f) :
    vmulOp (fun x => p.ζ t x • 1) (vanalyze f) =
      p.α t • vanalyze (fun x => p.χ x • f x) := by
  have hc : Continuous (p.ζ t) := continuous_const.mul p.cd.continuous
  have hc' : Continuous (fun x => p.ζ t x • (1 : Matrix ι ι ℂ)) := hc.smul continuous_const
  rw [vmulOp_vanalyze (matLp hc' _) (memLp_tvol hf _),
    ← LinearMap.map_smul_of_tower]
  simp only [ζ, Matrix.smul_mulVec, Matrix.one_mulVec, mul_smul]
  rfl

lemma mask_iris {u : Signal ι} {t : ℝ} (ht : PhaseCP ((Ground.curry u).pair t)) :
    maskMul (p.ζ t) (seat u t) = p.α t • seat (shutter p.iris u) t := by
  simp only [seat, phasePath, analyzePhase_apply, analyzeField_C, joinWave, maskMul]
  rw [map_add, bdiag_binj, bdiag_binj, p.mul_iris _ ht.1.1, p.mul_iris _ ht.2.1,
    LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, ← smul_add]
  rw [fst_pair, snd_pair, fst_pair, snd_pair,
    funext (p.vel_iris u t)]
  unfold Ground.curry shutter iris
  simp only [sp_tx]

omit [DecidableEq ι] [Fintype ι] in
private lemma beta_fits {y : ℝ → Vehicle ι} (hy : FitsOn (Icc 0 P) (waveWt 1) y) :
    FitsOn (Icc 0 P) (waveWt 1) (fun t => p.β t • y t) := by
  obtain ⟨r, hy⟩ := hy
  obtain ⟨C, hc⟩ := isCompact_Icc (a := 0) (b := P) |>.exists_bound_of_continuousOn
    p.cd_beta.continuous.continuousOn
  refine ⟨C*r, fun t ht => ?_⟩
  change Ball _ (p.β t • y t) _
  rw [← Complex.coe_smul]
  exact ((hy t ht).smul _).mono (mul_le_mul_of_nonneg_right
    (by simpa only [Complex.norm_real] using hc t ht) (hy t ht).nonneg)

omit [DecidableEq ι] [Fintype ι] in
private lemma cancel (f : Signal ι) (t : ℝ) :
    forcePath (Ground.curry (-shutter p.dial f)) t = -(p.β t • forcePath (Ground.curry f) t) := by
  have he : Ground.curry (-shutter p.dial f) t = -(p.β t • Ground.curry f t) := rfl
  rw [forcePath, he, map_neg, map_smul]
  rfl

variable [TorAPI] [BasicTorAPI] {w : Wind ι} {u q : Signal ι}

private lemma response (hw : SmoothWind w) (hP : 0 < P)
    (hu : Car u) (hv : Car (shutter p.iris u)) (hq : Car q)
    (he : wave (uncurry w) q = -shutter p.dial (wave (uncurry w) (shutter p.iris u)))
    (ht : seat q P = 0) :
    MaskResp w p.ζ P 1 (seat u)
      (fun t => seat q t + p.β t • seat (shutter p.iris u) t) := by
  refine ⟨(hw.seat_fits hq hP).add (p.beta_fits (hw.seat_fits hv hP)), ?_, ?_⟩
  · rw [ht, (p.beta_right p.right).eq_of_nhds, zero_smul, zero_add]
  · have hd := PathDerivOn.smul (p := p.β)
      (fun t _ => (p.cd_beta.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)
      (hw.seat_deriv hv hP)
    refine ((hw.seat_deriv hq hP).add hd).congr (fun _ _ => rfl) ?_
    intro t _
    simp only [Pi.add_apply]
    rw [he, p.cancel, p.mask_iris (hw.cp hu t),
      smul_add, α, neg_smul, sub_neg_eq_add, map_add, LinearMap.map_smul_of_tower]
    abel

end Pane

lemma Model.window_glow [DecidableEq ι] [TorAPI] [BasicTorAPI] [PhaseAPI]
    {M : Model ι} {p : Pane M.P} {Z Y : Hy (ℝ → Drive ι)}
    (hm : WaveMask M.w M.w₀ p.ζ M.P Z Y)
    {x : Hy (Vehicle ι)} (hk : 51500 ≤ k) (hx : Fit B k x) :
    Glow M p B p.iris (M.dyn x) (Y 0 x) := by
  have hu := M.rolls (by omega) hx
  let v : Hy (Signal ι) := shutter p.iris (M.dyn x)
  have hv : Rate B (51000+2) v := p.iris_rate.smul (hu.rate.lower (by omega))
  let f : Hy (Signal ι) := - shutter p.dial (wave M.e v)
  have hf : Rate B 51000 f := (p.dial_rate.smul (hv.wave M.rate)).neg
  let q : Hy (Signal ι) := drive M.w M.P 0 f
  have hq := M.trip le_rfl M.P .zero hf
  have hv' := hv.lower (show 2 ≤ _ by omega)
  have hd : Rate B 2 (shutter p.dial v) := p.dial_rate.smul hv'
  refine ⟨q + shutter p.dial v, (hq.rate.lower (by omega)).add hd, ?_, ?_, ?_⟩
  · filter_upwards [M.smooth, (hm.pair 1).choose_spec, hu.car, hu.equation, hu.data,
      hq.car, hq.equation, hq.data, hv'.car, hd.car] with _ hw hp hu he ht hq hf hr hv hd
    have h := hp.resp_unique _ _ (hw.seat_free hu M.pos he)
      (p.response hw M.pos hu hv hq hf hr) 0 ⟨le_rfl, M.pos.le⟩
    rw [ht, (p.beta_left p.left).eq_of_nhds, one_smul] at h
    rw [hq.seat_add hd, p.dial_initial, h]
  · filter_upwards [hq.car, hq.data, hd.car] with _ hq ht hd
    rw [hq.seat_add hd, ht, zero_add, p.dial_terminal]
  · filter_upwards [hq.car, hq.equation, hd.car] with _ hq hf hd
    rw [wave_add _ hq.cd hd.cd, hf, add_comm, click, sub_eq_add_neg]

/-! ## Launching a packet on the torus -/

open SmoothBranching.PDE

/-- Local formula for periodization, for functions constant outside
the spatial 1/4 box. The shift and neighborhood are universal there. -/
lemma periodizer (x : X) :
    ∃ (i : Λ 3), ∀ᶠ y in 𝓝 x, reduce4 y = y + latt4 i ∨
      (1/4 < ‖sp (reduce4 y)‖ ∧ 1/4 < ‖sp (y + latt4 i)‖) := by
  obtain ⟨i, hi⟩ := exists_reduce4 x
  refine ⟨i, ?_⟩
  by_cases h : ‖sp (x + latt4 i)‖ < 1/2
  · exact (reduce4_eventuallyEq h).mono fun _ => Or.inl
  · have hx : 1/4 < ‖reduce (sp x)‖ := by
      rw [← sp_reduce4, hi]
      linarith
    refine ((continuous_norm_reduce.comp continuous_sp).continuousAt.eventually
      (lt_mem_nhds hx)).mono fun y hy => Or.inr ?_
    rw [sp_reduce4, sp_add_latt4]
    exact ⟨hy, lt_of_lt_of_le (by rwa [reduce_add_latt]) (norm_reduce_le_norm _)⟩

variable {σ : Scale} {x p : X} {f : Hy (Signal ι)}

private lemma packet_local (h : Beamlet σ x p f) (hx : ‖sp x‖ < 1/4) :
    Ev (∀ y, 1/4 < ‖sp y‖ → f y = 0) :=
  (h.fits.pt (continuous_sp.norm.continuousAt (gt_mem_nhds hx))).mono fun g _ hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy.not_gt (g h)

private lemma packet_copy (h : Beamlet σ x p f) (hx : ‖sp x‖ < 1/4) (z : X) :
    ∃ i : Λ 3, ∀ y : Hy X, Near (𝓝 z) y →
      Ev (periodize4 f y = f (y + latt4 i)) := by
  obtain ⟨i, hi⟩ := periodizer z
  refine ⟨i, fun y hy => ?_⟩
  filter_upwards [packet_local h hx, hy.ev hi] with _ h hy
  rcases hy with he|⟨h₁, h₂⟩
  · rw [periodize4, he]
  · rw [periodize4, h _ h₁, h _ h₂]

lemma packet_rate (h : Beamlet σ x p f) (hx : ‖sp x‖ < 1/4) (k : ℕ) :
    Rate σ.poly k (periodize4 f) := by
  constructor
  · filter_upwards [(h.reg k _).cd h.fits, packet_local h hx] with _ hc hs
    exact contDiff_periodize4 hc (by norm_num) hs
  · exact .of_forall fun i y =>
      (perOn_periodize4 (I := univ) f).add_latt4 (mem_univ (y 0)) i
  · rintro y ⟨z, _, hy⟩
    obtain ⟨i, hi⟩ := packet_copy h hx z
    exact ((h.shift (latt4 i)).reg k {z} y (here_pt hy)).congr
      (germ (fun _ hh => hi _ hh.near) (here_pt hy))

lemma packet_front [FrontAPI] (h : Beamlet σ x p f) (hx : ‖sp x‖ < 1/4) (hp : p ≠ 0)
    {y q : X} (hg : FrontOf σ (periodize4 f) y q) :
    (∃ i : Λ 3, y = x - latt4 i) ∧ ∃ c : ℝ, 0 < c ∧ q = c • p := by
  obtain ⟨i, hi⟩ := packet_copy h hx y
  obtain ⟨hy, hq⟩ := (hg.congr (g := fun z => f (z + latt4 i)) hi).at_beamlet (h.shift _) hp
  exact ⟨⟨_, hy⟩, hq⟩

lemma packet_off (h : Beamlet σ x p f) {T : Set ℝ} (ht : Tᶜ ∈ 𝓝 (x 0)) :
    Ev (EqOn (periodize4 f) 0 (zone T)) :=
  (h.fits.pt ((continuous_apply 0).continuousAt ht)).mono fun g z hz =>
    show f (reduce4 z) = 0 from image_eq_zero_of_notMem_tsupport fun hn => g hn hz

lemma Model.retarded [PhaseAPI] [TorAPI] [BasicTorAPI]
    (M : Model ι) (h : Beamlet σ x p f) (hx : ‖sp x‖ < 1/4)
    {a b : ℝ} (hab : a < b) (hb : b < x 0) :
    ∃ u : Hy (Signal ι), (∀ k, Rate σ.poly k u) ∧
      Ev (wave M.e u = periodize4 f) ∧ Ev (EqOn u 0 (zone (Icc a b))) := by
  have ht := M.trip le_rfl a .zero (packet_rate h hx _)
  refine ⟨_, fun k => (M.trip (le_max_left 51000 (k+200)) a .zero
    (packet_rate h hx _)).rate.lower (by omega), ht.equation, ?_⟩
  have he := packet_off (T := Icc a b) h
    (isClosed_Icc.isOpen_compl.mem_nhds fun h => hb.not_ge h.2)
  filter_upwards [M.smooth, ht.car, ht.equation, ht.data, he] with _ hw hu he hs hz
  exact hw.agree hu .zero hab (left_mem_Icc.mpr hab.le)
    (by rw [wave_zero]; exact (fun _ hi => (congrFun he _).trans (hz hi)))
    (hs.trans (seat_zero _).symm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Travel

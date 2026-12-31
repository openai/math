module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Result
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane.PAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Blocks
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.StatsATree
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.StatsAAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Profile
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Applying the statistical laws across coordinate changes

See `assemble` at the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat

set_option autoImplicit false
noncomputable section

section
namespace Machine

open Law Filter Set MeasureTheory Topology

def Matches (M : Machine) (B : Plane → ℕ → ℝ) (x : Plane) : Prop :=
  ∃ (a : M.state) (U : Set Plane) (ξ : Plane → ℝ × ℝ),
    x ∈ U ∧ Patch U ξ ∧ ContDiffAt ℝ 1 (fun z => (ξ z).2) x ∧
      (∀ y ∈ U, (ξ y).1 ∈ Ioo 0 1) ∧
      ∀ y ∈ U, ∃ K, ∀ n, |B y n - M.read a n (ξ y).1| ≤ K

variable {M : Machine} {D : Set Plane} {B : Plane → ℕ → ℝ}

/-- Absolute continuity of samples on a coordinate patch: over a null set,
the vertical strip is null, hence so is its preimage since the inverse
change of coordinates is Lipschitz and area agrees with Hausdorff measure. -/
lemma ac {U : Set Plane} {ξ : Plane → ℝ × ℝ} (p : Patch U ξ)
    {μ : Measure Plane} (hμ : μ ≪ volume) :
    (μ.restrict U).map (fun x => (ξ x).1) ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs null
  obtain ⟨_, lip⟩ := p.lip
  have m := p.op.measurableSet
  rw [Measure.map_apply_of_aemeasurable (lip.continuousOn.fst.aemeasurable m) hs,
    Measure.restrict_apply' m]
  apply hμ
  let E := (fun x => (ξ x).1) ⁻¹' s ∩ U
  have enull : μH[2] (ξ '' E) = 0 := by
    rw [hausdorffMeasure_prod_real, Measure.volume_eq_prod]
    refine measure_mono_null (t := s ×ˢ univ) ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hx.1, trivial⟩
    rw [Measure.prod_prod, null, zero_mul]
  obtain ⟨K, anti⟩ := p.anti
  let g := Function.invFunOn ξ U
  have inv : LeftInvOn g ξ U := p.inj.leftInvOn_invFunOn
  have back : LipschitzOnWith K g (ξ '' E) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [inv hx.2, inv hy.2]
    exact anti _ hx.2 _ hy.2
  have vol : (μH[2] : Measure Plane) = volume := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using (hausdorffMeasure_pi_real (ι := Fin 2))
  have sub : E ⊆ g '' (ξ '' E) := fun x hx =>
    ⟨ξ x, ⟨x, hx, rfl⟩, inv hx.2⟩
  have h := back.hausdorffMeasure_image_le zero_le_two
  rw [enull, mul_zero, vol] at h
  exact measure_mono_null sub (nonpos_iff_eq_zero.mp h)

lemma same_cluster {f g : ℕ → ℝ} (h : ∃ K, ∀ n, |f n - g n| ≤ K) :
    acc (fun n => f n / n) = acc (fun n => g n / n) := by
  obtain ⟨K, bd⟩ := h
  have e : Tendsto (fun n : ℕ => (f n - g n) / n) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (tendsto_const_div_atTop_nhds_zero_nat K)
    intro n
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact div_le_div_of_nonneg_right (bd n) (Nat.cast_nonneg _)
  ext r
  constructor
  · intro hr
    obtain ⟨ψ, t, idx⟩ := MapClusterPt.exists_seq_tendsto hr
    apply MapClusterPt.of_comp idx
    simpa only [Function.comp_def, sub_div, sub_sub_cancel, sub_zero] using
      (t.sub (e.comp idx)).mapClusterPt
  · intro hr
    obtain ⟨ψ, t, idx⟩ := MapClusterPt.exists_seq_tendsto hr
    apply MapClusterPt.of_comp idx
    simpa only [Function.comp_def, sub_div, sub_add_cancel, zero_add] using
      ((e.comp idx).add t).mapClusterPt

lemma law [WienerAPI] [TreeAPI] (formula : BlockFormula)
    {P : Profile} {c τ m g} (good : P.Good c) (blocks : M.Blocks P)
    (tree : TreeData M.step M.read m g c τ)
    (op : IsOpen D) (patches : ∀ x ∈ D, M.Matches B x) :
    CostLaw c τ P D B := by
  refine ⟨good, formula M P c good blocks D _ op ?_, ?_⟩
  · intro x hx
    obtain ⟨a, U, ξ, hu, p, cd, strip, tr⟩ := patches x hx
    exact ⟨a, U, ξ, hu, p, cd, fun y hy => ⟨strip y hy, same_cluster (tr y hy)⟩⟩
  intro μ prob hμD hμ
  have coupling : Coupling μ (fun x => ApproxPath c τ (B x)) := by
    apply TreeAPI.couple (total := fun n x => B x n) tree
    filter_upwards [hμD] with x hx
    obtain ⟨a, U, ξ, hu, p, cd, strip, tr⟩ := patches x hx
    obtain ⟨_, lip⟩ := p.lip
    exact ⟨U, p.op.mem_nhds hu, _, a, p.op.measurableSet, lip.continuousOn.fst,
      ac p hμ, fun _ hy => Ioo_subset_Icc_self (strip _ hy), tr⟩
  apply coupling.weaken
  refine Eventually.of_forall fun x w _ approx => ?_
  apply (Asymptotics.IsLittleO.tendsto_div_nhds_zero approx).congr
  intro n
  rw [sub_sub, WPath.val, Real.toNNReal_natCast]

end Machine
end

/-!
Passing from per-turn costs to bills along strides, with a unit conversion.
-/

section

open Law Filter Topology MeasureTheory

/-- Divide out the scale factor and hold each value for `stride` turns. -/
def expand (stride : ℕ) (scale : ℝ) (B : Plane → ℕ → ℝ)
    (x : Plane) (n : ℕ) : ℝ :=
  B x (n / stride) / scale

variable {stride : ℕ} {scale : ℝ}

variable {D : Set Plane} {B : Plane → ℕ → ℝ}

lemma acc_expand (x : Plane) (hs : 0 < stride) (hu : 0 < scale) :
    acc (fun n : ℕ => B x n / n) =
      (scale * stride * ·) '' acc (fun n : ℕ => expand stride scale B x n / n) := by
  have pos : 0 < (stride : ℝ) := Nat.cast_pos.mpr hs
  apply Set.Subset.antisymm
  · intro r hr
    have idx : Tendsto (fun n : ℕ => n * stride) atTop atTop := tendsto_id.atTop_mul_const' hs
    refine ⟨r / (scale * stride), MapClusterPt.of_comp idx ?_, mul_div_cancel₀ _ (mul_pos hu pos).ne'⟩
    have h := MapClusterPt.continuousAt_comp
      (continuousAt_id.div_const (scale * stride)) hr
    apply h.congrFun
    apply Eventually.of_forall
    intro n
    dsimp only [Function.comp_apply, expand, id_eq]
    rw [Nat.mul_div_cancel _ hs, Nat.cast_mul, div_div, div_div, mul_left_comm]
  have idx : Tendsto (fun n : ℕ => n / stride) atTop atTop :=
    tendsto_atTop.mpr fun m => (eventually_ge_atTop (m * stride)).mono fun _ =>
      (Nat.le_div_iff_mul_le hs).mpr
  have ratio : Tendsto (fun n : ℕ => ((n / stride : ℕ) : ℝ) / n) atTop
      (𝓝 ((stride : ℝ)⁻¹)) := by
    have pos : 0 ≤ (stride : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    simpa only [Function.comp_def, inv_mul_eq_div, Nat.floor_div_eq_div] using
      ((tendsto_nat_floor_mul_div_atTop pos).comp tendsto_natCast_atTop_atTop)

  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨ψ, t, ψt⟩ := MapClusterPt.exists_seq_tendsto hr
  have lim := ((ratio.comp ψt).inv₀ (inv_ne_zero pos.ne') |>.const_mul scale).mul t
  rw [inv_inv] at lim
  refine MapClusterPt.of_comp (idx.comp ψt) (lim.congr' ?_).mapClusterPt
  filter_upwards [ψt.eventually (eventually_gt_atTop 0)] with n hn
  dsimp only [Function.comp_apply, expand]
  have nz : (ψ n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [mul_assoc, ← mul_div_assoc, inv_div, div_mul_eq_mul_div,
    div_right_comm, mul_div_cancel_left₀ _ nz, ← mul_div_assoc, mul_div_cancel₀ _ hu.ne']

lemma compress [WienerAPI] {c τ : ℝ} {P : Profile} (hs : 0 < stride) (hs' : 0 < scale)
    (h : CostLaw c τ P D (expand stride scale B)) :
    CostLaw (scale * stride * c) (scale * (τ * √stride)) (P.scale (scale * stride)) D B where
  good := h.good.scale (mul_pos hs' (Nat.cast_pos.mpr hs))
  spectrum := h.spectrum.scale (mul_pos hs' (Nat.cast_pos.mpr hs)) (fun x _ => acc_expand x hs hs')
  asip μ hprob hD hμ := by
    have pos : 0 < (stride : ℝ) := Nat.cast_pos.mpr hs
    have nz : √stride ≠ 0 := (Real.sqrt_pos.mpr pos).ne'
    rw [mul_assoc _ _ c, mul_comm _ c]
    apply (h.asip μ hprob hD hμ).rescale _ nz
    apply Eventually.of_forall
    intro x w _ ht
    have idx : Tendsto (fun n : ℕ => n * stride) atTop atTop :=
      tendsto_id.atTop_mul_const' hs
    have tend := ((ht.comp idx).mul_const √stride).const_mul scale
    rw [zero_mul, mul_zero] at tend
    apply tend.congr
    intro n
    dsimp only [Function.comp_apply, expand]
    rw [Nat.mul_div_cancel _ hs, WPath.scale_val, Real.sq_sqrt pos.le, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), ← div_div, div_mul_cancel₀ _ nz,
      mul_comm (n : ℝ) (stride : ℝ), mul_assoc scale _ (n : ℝ),
      mul_assoc c, mul_assoc scale (τ * _), mul_assoc τ,
      mul_div_cancel₀ _ nz, ← mul_div_assoc, mul_sub, mul_div_cancel₀ _ hs'.ne', mul_add]

end

/-!
Composing the patch descriptions:
from disk labels to the target, to the lifted dynamics,
to the machine sample strip.
-/

open SmoothBranching
open scoped StableAttractors.Price

open Set Filter Topology Law MeasureTheory

variable {M : Machine}

lemma track {stride : ℕ} {scale : ℝ}
    (hs : 0 < stride) (hu : 0 < scale)
    {b d v : ℕ → ℝ} {a : M.state} {x : ℝ} (hx : x ∈ Ioo 0 1)
    (bd : ∃ K, ∀ n, |b n - scale * d (n * stride)| ≤ K)
    (dv : ∀ n, d n = v n)
    (vr : ∃ K, ∀ n, |v n - M.read a n x| ≤ K) :
    ∃ K, ∀ n, |b (n / stride) / scale - M.read a n x| ≤ K := by
  obtain ⟨A, bd⟩ := bd
  obtain ⟨C, vr⟩ := vr

  refine ⟨A / scale + (C + M.C * stride), fun n => ?_⟩
  let j := n / stride
  have e : |b j / scale - d (j * stride)| ≤ A / scale := by
    rw [div_sub' hu.ne', abs_div, abs_of_pos hu]
    exact div_le_div_of_nonneg_right (bd j) hu.le
  have jump := M.read_steps a (j * stride) (n % stride) (Ioo_subset_Icc_self hx)
  rw [abs_sub_comm, show j * stride + n % stride = n by rw [Nat.mul_comm]; exact Nat.div_add_mod ..] at jump
  refine (abs_sub_le ..).trans (add_le_add e ?_)
  rw [dv]
  refine (abs_sub_le ..).trans (add_le_add (vr _) (jump.trans ?_))
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mod_lt n hs).le) M.C_pos.le

/-- Use the universal spectrum result on the identity launch chart to
bound the band whenever single-turn costs of one drive are bounded. -/
lemma band_bounds {T : Target} {Ω} {p d : Drive (V 2)} {s : ℕ} {u : ℝ}
    {c τ P} (geom : T.Geometry Ω) (hu : 0 < u)
    (laws : ∀ D B, IsOpen D → T.Fits Ω p s u D B → CostLaw c τ P D B)
    (hd : T.Follows d p)
    (a b : ℝ) (bound : ∀ n x, x ∈ disk → (d n).cost x ∈ Icc a b) :
    P.band ⊆ Icc (u * s * a) (u * s * b) := by
  let B := fun x n => u * d.total (n * s) x
  have fit : T.Fits Ω p s u Ω B := by
    intro y hy
    refine ⟨d, id, 1, Ω, geom.opened.mem_nhds hy, hd, zero_lt_one,
      fun x _ z _ => ⟨?_, ?_⟩, contDiffAt_id, Filter.map_id, mapsTo_id _,
      fun x _ => ⟨0, fun n => ?_⟩⟩
    all_goals simp [B]
  intro r hr
  obtain ⟨x, hx, eq⟩ := (laws Ω B geom.opened fit).spectrum.realize
    geom.opened geom.nonempty (Profile.allowed_singleton hr)
  have acc : MapClusterPt r atTop (fun n : ℕ => B x n / n) :=
    (Set.ext_iff.mp eq r).mpr (mem_singleton _)
  apply isClosed_Icc.mem_of_mapClusterPt acc
  have orbit (n) : d.orbit n x ∈ Ω := by
    induction n with
    | zero => exact hx
    | succ n ih => exact geom.maps d hd.toSuitable n ih
  have sums (n : ℕ) : d.total n x ∈ Icc ((n : ℝ) * a) (n * b) := by
    induction n with
    | zero => simp [Drive.total_zero]
    | succ n ih =>
      have fee : d.tick n x ∈ Icc a b := bound n _ (geom.subset (orbit n))
      rw [Drive.total_succ]
      price only [ih, fee]
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold B
  obtain ⟨l,h⟩ := sums (n*s)
  price only [hn, mul_le_mul_of_nonneg_left l hu.le, mul_le_mul_of_nonneg_left h hu.le]

lemma follows_self {T : Target} {p : Drive (V 2)} (hp : T.Pattern p) : T.Follows p p where
  regular n := ⟨fun x hx => ((hp.regular n).smooth x hx).of_le (by decide),
    fun x hx => ((hp.regular n).cost x hx).of_le (by decide)⟩
  near n := by
    obtain ⟨a, h⟩ := hp.near n
    have b := (half_lt_self T.tol_pos).le
    exact ⟨a, fun x hx => (h.map x hx).trans b, fun x hx => (h.deriv x hx).trans b,
      fun x hx => (h.cost x hx).trans b⟩
  error := by
    refine ⟨0, _, summable_zero, fun n => ?_⟩
    rw [zero_add]
    exact ⟨by simp, by simp, by simp⟩

/-- From realization, dynamics, block and pressure results, and Brownian
APIs to the external contract for statistics. -/
public lemma assemble [TreeAPI] [WienerAPI] (shadow : Plane.Shadow)
    (dyn : Plane.Dynamics) (realize : Plane.Realization) (formula : BlockFormula)
    (pressure : ∀ M : Machine, ∃ (P : Profile) (c τ : ℝ) (m g : M.state → ℝ),
      P.Good c ∧ M.Blocks P ∧ 1/2 ≤ P.hi - P.lo ∧ TreeData M.step M.read m g c τ) :
    StochasticTarget := by
  obtain ⟨T, Ω, geom, lift⟩ := realize shadow
  refine ⟨T, Ω, ?_, geom⟩
  intro p hp stride hs scale hu
  obtain ⟨trap, model, ok, per, lift⟩ := lift p hp
  obtain ⟨M, patches⟩ := dyn trap model ok per
  obtain ⟨P, c, τ, m, g, good, blocks, width, tree⟩ := pressure M
  have pos : 0 < (stride : ℝ) := Nat.cast_pos.mpr hs
  suffices laws : ∀ D B, IsOpen D → T.Fits Ω p stride scale D B →
      CostLaw (scale * stride * c) (scale * (τ * √stride)) (P.scale (scale * stride)) D B by
    refine ⟨_, _, _, mul_pos hu (mul_pos tree.sigma_pos (Real.sqrt_pos.mpr pos)), ?_,
      band_bounds geom hu laws (follows_self hp), laws⟩
    exact (mul_le_mul_of_nonneg_left width (mul_pos hu pos).le).trans_eq (mul_sub ..)
  intro D B op fit
  refine compress hs hu (Machine.law formula good blocks tree op ?_)
  -- Compose three patches.
  intro x hx
  obtain ⟨d, f, _, _, hU, follows, pos, bi, cf, here, into, tr⟩ := fit x hx
  obtain ⟨_, su, hu', pf⟩ := Patch.shrink hU pos bi here
  obtain ⟨v, j, close, b, _, _, hV, pos, bi, cb, here, inside, tv⟩ :=
    lift d follows _ (into (su hu'))
  obtain ⟨_, sv, fx, pb⟩ := Patch.shrink hV pos bi here
  obtain ⟨a, k, _, _, hW, pos, bi, ck, here, strip, tw⟩ :=
    patches v j close _ inside
  obtain ⟨_, sw, bfx, pk⟩ := Patch.shrink hW pos bi here
  refine ⟨a, _, _, ?_, (pk.comp pb).comp pf, (ck.comp _ cb).comp _ cf, ?_, ?_⟩
  · exact ⟨hu', fx, bfx⟩
  · exact fun _ hz => strip _ (sw hz.2.2)
  intro z hz
  exact track (b := B z) (d := fun n => d.total n (f z))
    (v := fun n => v.total n (b (f z))) hs hu (strip _ (sw hz.2.2))
    (tr _ (su hz.1)) (tv _ (sv hz.2.1)) (tw _ (sw hz.2.2))

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Hahn
public import Mathlib.Analysis.Complex.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Phi.Focus
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Convex.PartitionOfUnity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Schauder
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Auxiliary tools for Play rendering

Four functional analysis lemmas (then a chamber codec):

* A set-valued fixed point with local sections (partition of unity and Schauder).
* A pinned rank/Fredholm argument.
* A parametric zero lemma with external secant hypotheses.
* An approximation lemma for a two-level seam problem.
-/

set_option autoImplicit false

noncomputable section

section
namespace Play
open SmoothBranching SmoothBranching.Stab

open Set Filter Topology Function SmoothBranching.Ultra

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A set-valued fixed point lemma. There is no graph condition: we assume
local sections instead. -/
public theorem local_section_fixed {K : Set X} {t : X → Set X}
    (hne : K.Nonempty) (hc : Convex ℝ K) (hk : IsCompact K)
    (ht : ∀ x ∈ K, Convex ℝ (t x))
    (hs : ∀ x ∈ K, ∃ f : X → X, ContinuousOn f K ∧ ∀ᶠ y in 𝓝[K] x, f y ∈ K ∩ t y) :
    ∃ x ∈ K, x ∈ t x := by
  classical
  have := isCompact_iff_compactSpace.mp hk
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local
    (fun x : K => hc.inter (ht x x.2)) (by
      intro x
      obtain ⟨f, hf, hm⟩ := hs x x.2
      have h : Tendsto (Subtype.val : K → X) (𝓝 x) (𝓝[K] x) := by
        rw [← map_nhds_subtype_val]
        exact tendsto_map
      exact ⟨_, h.eventually hm,
        _, hf.domRestrict.continuousOn, fun _ h => h⟩)
  let f x := if h : x ∈ K then g ⟨x, h⟩ else 0
  have hf : ContinuousOn f K := continuousOn_iff_continuous_domRestrict.mpr
    (g.continuous.congr fun x => by simp [f])
  have mem x (hx : x ∈ K) : f x ∈ K ∩ t x := by simpa [f, hx] using hg ⟨x, hx⟩
  obtain ⟨x, hx, he⟩ := schauder hne hc hk hf (fun _ hx => (mem _ hx).1)
  exact ⟨x, hx, by simpa only [he] using (mem _ hx).2⟩

/-! ## Pinned rank -/

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

section Pins

variable {C : Type} [AddCommGroup C] [Module ℝ C] {Z : X × C →ₗ[ℝ] X × B}

/-- We can choose finitely many controls (domain `F × B`) and corresponding
pins (target `F`) so the system is injective. -/
@[expose] public def Pinned (Z : X × C →ₗ[ℝ] X × B) : Prop :=
  ∃ (F : Type) (_ : AddCommGroup F) (_ : Module ℝ F) (_ : FiniteDimensional ℝ F)
    (γ : F × B →ₗ[ℝ] C) (P : X × (F × B) →ₗ[ℝ] F),
    ∀ x e, Z (x, γ e) = 0 → P (x, e) = 0 → x = 0 ∧ e = 0

lemma lift_right {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hd : DenseRange Z)
    (R : X × B →L[ℝ] F) (hs : Surjective R) :
    ∃ W : F →ₗ[ℝ] X × C, ∀ e, R (Z (W e)) = e := by
  let L := R.toLinearMap ∘ₗ Z
  have h : DenseRange L := hs.denseRange.comp hd R.continuous
  have surj : Surjective L := fun x => L.range.closed_of_finiteDimensional.closure_subset (h x)
  obtain ⟨W, hw⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  exact ⟨W, DFunLike.congr_fun hw⟩

variable [FiniteDimensional ℝ B]

/-- Start with the finite-codimension situation: `Z(x,0) = (Tx,0)` for
`x∈ker M`, with `T` invertible. Projecting the system along these columns gives
a finite-dimensional, surjective problem. Lift a right inverse there. -/
lemma pinned_of_fgc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hd : DenseRange Z)
    (T : X ≃L[ℝ] X) (M : X →L[ℝ] F) (hs : Surjective M)
    (h : ∀ x, M x = 0 → Z (x, 0) = (T x, 0)) :
    Pinned Z := by
  let R : X × B →L[ℝ] F × B :=
    (M.comp T.symm.toContinuousLinearMap).prodMap (ContinuousLinearMap.id ℝ B)
  obtain ⟨W, hw⟩ := lift_right hd R ((hs.comp T.symm.surjective).prodMap surjective_id)
  refine ⟨F, inferInstance, inferInstance, inferInstance, LinearMap.snd .. ∘ₗ W,
    M.toLinearMap ∘ₗ (LinearMap.fst .. - LinearMap.fst .. ∘ₗ W ∘ₗ LinearMap.snd ..),
    fun x e hz hp => ?_⟩
  let y := x - (W e).1
  change Z (x, (W e).2) = 0 at hz
  change M y = 0 at hp
  have hy : (y, (0 : C)) = (x, (W e).2) - W e := Prod.ext rfl (sub_self _).symm
  have hz' := h y hp
  rw [hy, map_sub, hz, zero_sub] at hz'
  have eq := congrArg R hz'
  rw [map_neg, hw] at eq
  change -e = (M (T.symm (T y)), 0) at eq
  rw [T.symm_apply_apply, hp, ← Prod.zero_eq_mk, neg_eq_zero] at eq
  have ty : T x = 0 := by
    simpa only [y, eq, map_zero, Prod.fst_zero, sub_zero, neg_zero] using congrArg Prod.fst hz'.symm
  exact ⟨(map_eq_zero_iff _ T.injective).mp ty, eq⟩

open ContinuousLinearMap in
lemma pinned_of_approx [CompleteSpace X] (hd : DenseRange Z)
    (hc : Continuous fun x => Z (x, 0))
    (P : X →L[ℝ] X) (hp : FiniteDimensional ℝ P.range)
    (ha : ∀ x, ‖x‖ ≤ 1 → ‖x - (Z (x, 0)).1 - P (x - (Z (x, 0)).1)‖ ≤ 1 / 2) :
    Pinned Z := by
  let L : X →L[ℝ] X × B := ⟨Z ∘ₗ LinearMap.inl .., hc⟩
  let K := ContinuousLinearMap.id ℝ X - (fst ..).comp L
  let D := K - P.comp K
  have dn : ‖D‖ < 1 :=
    lt_of_le_of_lt (D.opNorm_le_of_unit_norm (by norm_num)
      (fun x hx => ha x hx.le)) (show 1 / 2 < (1 : ℝ) by norm_num)
  let T := ContinuousLinearEquiv.unitsEquiv ℝ X (Units.oneSub D dn)
  let M := (P.rangeRestrict.comp K).prod ((snd ..).comp L)
  apply pinned_of_fgc hd T M.rangeRestrict (LinearMap.range_eq_top.mp M.toLinearMap.range_rangeRestrict)
  intro x hx
  have hx' : M x = 0 := congrArg Subtype.val hx
  have pp : P (K x) = 0 := congrArg Subtype.val (congrArg Prod.fst hx')
  have eq := congrArg Prod.snd hx'
  refine Prod.ext ?_ eq
  change (Z (x, 0)).1 = x - (K x - P (K x))
  rw [pp, sub_zero]
  exact (sub_sub_cancel x (Z (x, 0)).1).symm

omit [FiniteDimensional ℝ B] in
lemma dense_half (h : ∀ y, ‖y‖ ≤ 1 → ∃ z, ‖y - Z z‖ < 1 / 2) : DenseRange Z := by
  intro y
  by_contra hn
  obtain ⟨x, -, hx, hdist⟩ := riesz_lemma_of_lt_one Z.range.isClosed_topologicalClosure
    ⟨y, hn⟩ (show (1 : ℝ) / 2 < 1 by norm_num)
  obtain ⟨z, hz⟩ := h x hx.le
  exact hz.not_ge (hdist _ (subset_closure (mem_range_self z)))

end Pins

public lemma ev_continuous_of_precompact {L : Hy (X →ₗ[ℝ] B)}
    (h : ∀ x : Hy X, Ev (‖x‖ ≤ 1) → ∃ y, Near (𝓝 y) (L x)) :
    Ev (Continuous L) := by
  obtain ⟨M, _, hM⟩ := uniformizeBound (fun x => ‖x‖ ≤ 1) (fun x => ‖L x‖) (fun _ => 1) (by
    intro x hx
    obtain ⟨y, hy⟩ := h x hx
    refine ⟨‖y‖ + 1, by positivity, ?_⟩
    simpa using hy.norm.mem (ge_mem_nhds (lt_add_one ‖y‖)))
  filter_upwards [hM] with _ hi
  refine AddMonoidHomClass.continuous_of_bound _ M (fun x => ?_)
  obtain rfl | ne := eq_or_ne x 0
  · simp
  have p := norm_pos_iff.mpr ne
  have hi := hi (‖x‖⁻¹ • x) (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.le),
    inv_mul_cancel₀ p.ne'])
  rw [abs_norm, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.le),
    ← div_eq_inv_mul, abs_one, mul_one, div_le_iff₀ p] at hi
  exact hi

lemma near_tail {P : ℕ → X →L[ℝ] X}
    (hle : ∀ n x, ‖P n x‖ ≤ ‖x‖) (ht : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    {n : Hy ℕ} (hn : Near atTop n) {y : Hy X} {x : X} (hy : Near (𝓝 x) y) :
    Near (𝓝 (0 : X)) (y - P n y) := by
  have he : Near (𝓝 (0 : X)) (P n (y - x)) := by
    apply squeeze_zero_norm (fun i => hle (@n i) (@y i - x))
    simpa using (hy.tendsto.sub_const x).norm
  simpa only [Near, map_sub, add_sub_cancel, add_zero, sub_self] using
    hy.tendsto.sub ((hn.map (ht x)).tendsto.add he.tendsto)

/-- If the range nearly covers, the field column is identity plus compact,
and the row evaluator on fields is bounded, there is a pinned system. -/
public theorem pinned [CompleteSpace X] [FiniteDimensional ℝ B]
    {C : Type} [AddCommGroup C] [Module ℝ C] {Z : X × C →ₗ[ℝ] X × B}
    {P : ℕ → X →L[ℝ] X}
    (hf : ∀ n, FiniteDimensional ℝ (P n).range)
    (hle : ∀ n x, ‖P n x‖ ≤ ‖x‖)
    (ht : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    (ha : ∀ y, ‖y‖ ≤ 1 → ∃ z, ‖y - Z z‖ < 1 / 2)
    (hc : Continuous fun x => (Z (x, 0)).2)
    {K : Set X} (hk : IsCompact K) (hm : ∀ x, ‖x‖ ≤ 1 → x - (Z (x, 0)).1 ∈ K) :
    Pinned Z := by
  let L := LinearMap.id - LinearMap.fst .. ∘ₗ Z ∘ₗ LinearMap.inl ..
  have cc (x : Hy X) (hx : Ev (‖x‖ ≤ 1)) : ∃ z, Near (𝓝 z) (L x) := by
    obtain ⟨z, -, hz⟩ := near_of_isCompact hk (hx.mono fun h => hm _ h)
    exact ⟨z, hz⟩
  have cl : Continuous L := ev_const.mp (ev_continuous_of_precompact (L := L) cc)
  obtain ⟨n, hn⟩ := exists_near (atTop : Filter ℕ)
  have he : Ev (∀ x, ‖x‖ ≤ 1 → ‖L x - P n (L x)‖ ≤ 1 / 2) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨z, hz⟩ := cc x hx
    exact (near_tail hle ht hn hz).norm.mem (ge_mem_nhds (by norm_num))
  obtain ⟨_, he⟩ := he.exists_point
  refine pinned_of_approx (dense_half ha) ?_ _ (hf _) he
  exact ((continuous_id.sub cl).prodMk hc).congr fun x =>
    Prod.ext (sub_sub_cancel x (Z (x, 0)).1) rfl

/-! ## Parametric zero -/

variable [FiniteDimensional ℝ B] {K : Set X}

-- Half-contraction along a vertical cone. First fix x, and then the
-- same inequality guarantees continuous dependence.

def ConeHalf (K : Set X) (Y : X → B → B) (R d : ℝ) : Prop :=
  ∀ x x' e e', x ∈ K → x' ∈ K → ‖e‖ ≤ R → ‖e'‖ ≤ R →
    ‖x - x'‖ ≤ d * ‖e - e'‖ →
    ‖e - e' - (Y x e - Y x' e')‖ ≤ 1 / 2 * ‖e - e'‖

omit [NormedSpace ℝ X] in
lemma cone_zero {R d : ℝ} {Y : X → B → B} (hR : 0 ≤ R)
    (hd : 0 < d) (hz : ∀ x ∈ K, ‖Y x 0‖ ≤ R / 2)
    (hc : ConeHalf K Y R d) :
    ∃ e, ContinuousOn e K ∧ ∀ x ∈ K, ‖e x‖ ≤ R ∧ Y x (e x) = 0 := by
  have one (x) (hx : x ∈ K) : ∃ e, ‖e‖ ≤ R ∧ Y x e = 0 := by
    let f e := e - Y x e
    have lip : LipschitzOnWith ⟨1 / 2, by norm_num⟩ f (Metric.closedBall 0 R) := by
      simp only [Metric.closedBall, dist_zero_right]
      refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
      rw [dist_eq_norm_sub, dist_eq_norm_sub, show f u - f v = _ from sub_sub_sub_comm ..]
      exact hc _ _ _ _ hx hx hu hv (by rw [sub_self, norm_zero]; positivity)
    have mem := Metric.mem_closedBall_self (x := (0 : B)) hR
    obtain ⟨e, he, eq⟩ := schauder ⟨_, mem⟩ (convex_closedBall ..)
      (isCompact_closedBall ..) lip.continuousOn (by
        intro u hu
        calc
          dist (f u) 0 ≤ dist (f u) (f 0) + dist (f 0) 0 := dist_triangle ..
          _ ≤ 1 / 2 * R + R / 2 := by
            apply add_le_add
            · exact (lip.dist_le_mul u hu 0 mem).trans
                (mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 1 / 2 by norm_num))
            · simpa [f] using hz x hx
          _ = R := by ring)
    exact ⟨e, mem_closedBall_zero_iff.mp he, sub_eq_self.mp eq⟩
  choose! e he eq using one
  refine ⟨e, ?_, fun x hx => ⟨he x hx, eq x hx⟩⟩
  apply LipschitzOnWith.continuousOn (K := ⟨d⁻¹, by positivity⟩)
  refine LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_
  rw [dist_eq_norm_sub, dist_eq_norm_sub]
  apply (le_inv_mul_iff₀ hd).mpr
  by_contra! h
  have hh := hc x x' _ _ hx hx' (he x hx) (he x' hx') h.le
  rw [eq x hx, eq x' hx', sub_self, sub_zero] at hh
  have p := pos_of_mul_pos_right ((norm_nonneg _).trans_lt h) hd.le
  linarith only [p, hh]

/-- Parametric zero using secant information only in vertical directions.
`Y` itself need not be known continuous in `x`. -/
public theorem secant_zero {Y : Hy (X → B → B)}
    (hz : ∀ x : Hy X, Ev (x ∈ K) → ‖Y x 0‖ ≲ 1)
    (h : ∀ (x x' : Hy X) (e e' : Hy B) (v : B) (δ : Hy ℝ),
      Ev (x ∈ K) → Ev (x' ∈ K) → ‖e‖ ≲ 1 → ‖e'‖ ≲ 1 →
      Ev (0 < δ) → δ ≲ 1 →
      Near (𝓝 0) (δ⁻¹ • (x - x')) → Near (𝓝 v) (δ⁻¹ • (e - e')) →
      Near (𝓝 v) (δ⁻¹ • (Y x e - Y x' e'))) :
    ∃ (e : Hy (X → B)) (R : ℝ),
      Ev (ContinuousOn e K ∧ ∀ x ∈ K, ‖e x‖ ≤ R ∧ Y x (e x) = 0) := by
  obtain ⟨M, hM, hm⟩ := uniformizeBound _ (fun x => ‖Y x 0‖) (fun _ => 1) hz
  simp only [abs_norm, abs_one, mul_one] at hm
  obtain ⟨d, hd⟩ := exists_near (𝓝[>] (0 : ℝ))
  let R := M * 2
  suffices hc : Ev (ConeHalf K Y R d) by
    suffices hj : Ev (∃ e, ContinuousOn e K ∧ ∀ x ∈ K, ‖e x‖ ≤ R ∧ Y x (e x) = 0) by
      obtain ⟨e, he⟩ := ev_exists.mp hj
      exact ⟨e, R, he⟩
    filter_upwards [hm, hc, hd.mem self_mem_nhdsWithin] with _ h₁ h₂ h₃
    exact cone_zero (by unfold R; positivity) h₃ (by simpa [R] using h₁) h₂
  simp only [ConeHalf, ev_forall, ev_imp]
  intro x x' e e' hx hx' he he' hcone
  let δ : Hy ℝ := ‖e - e'‖
  by_cases eq : Ev (e = e')
  · filter_upwards [eq, hcone] with _ eq' hh
    simp only [eq', sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hh
    simp [eq', hh]
  have pos : Ev (0 < δ) := (ev_not.mpr eq).mono fun ne =>
    norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have lim (z : Hy B) (hz : Ev (‖z‖ ≤ R)) : ‖z‖ ≲ 1 :=
    bound_one_iff.mpr ⟨R, by simpa using hz⟩
  have ds : δ ≲ 1 := by
    refine bound_one_iff.mpr ⟨R + R, ?_⟩
    filter_upwards [he, he'] with _ a b
    unfold δ
    rw [abs_norm]
    exact (norm_sub_le ..).trans (add_le_add a b)
  obtain ⟨v, -, hv⟩ := near_of_isCompact (x := δ⁻¹ • (e - e'))
    (isCompact_closedBall (0 : B) 1) (by
      filter_upwards [pos] with _ p
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr p).le]
      exact (inv_mul_cancel₀ p.ne').le)
  have hy := h x x' e e' v δ hx hx' (lim _ he) (lim _ he') pos ds (by
    refine squeeze_zero_norm' ?_ (hd.mono nhdsWithin_le_nhds).tendsto
    filter_upwards [pos, hcone] with _ p hh
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr p).le, ← div_eq_inv_mul]
    exact (div_le_iff₀ p).mpr hh) hv
  have bound := (hv.sub hy).norm.mem (ge_mem_nhds (show ‖v-v‖ < 1 / 2 by norm_num))
  filter_upwards [bound, pos] with _ hb p
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr p).le,
    ← div_eq_inv_mul] at hb
  exact (div_le_iff₀ p).mp hb

end Play
end

/-! ## Two-level approximation

The seam mechanism for the mixed estimate in Hg. We try to approximate a
state `y` by columns (`K`: tapes to states), paying for its residual
`z • y - T y` in low regularity. We arrange to use:

* exponential decay with loss (high to low) for `T`;
* a gain (high-dual to low-dual) for certain probes `V`. They must have
  low-dual defect even when using the unsmoothed step `S`. And they
  must vanish against elementary fluxes at infinity; this will be checked
  via `Coupled` (and ultimately a tail argument relating fluxes to columns).

We extract the probe as a witness from failure of approximation. -/

section
namespace Play.Catch
open SmoothBranching SmoothBranching.Stab

open Filter Topology

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Module ℂ X]
  {lo hi : Gauge X} {z : ℂ} {T : Module.End ℂ X} {q D : ℝ}

/-- Given high-to-low decay, control a high state in low by its residual
in high. A simple telescope. -/
lemma telescope (hl : lo.Valid)
    (hz : ∀ x r, lo (z • x) r → lo x r)
    (hq : 0 ≤ q) (hqlt : q < 1)
    (hd : ∀ n : ℕ, hi.op lo (T ^ n : Module.End ℂ X) (D * q ^ n))
    {x r} (hx : hi.mem x) (hr : hi (z • x - T x) r) :
    lo x (D * (1 - q)⁻¹ * r) := by
  obtain ⟨R, hx⟩ := hx
  let cost n := (∑ i ∈ Finset.range n, D * q ^ i * r)
  have aux (n : ℕ) (a : ℝ) (hy : lo ((T ^ n) x) a) : lo x (cost n + a) := by
    induction n generalizing a with
    | zero => simpa [cost] using hy
    | succ n ih =>
      have h := hl.add ((hd n).2 hr) hy
      rw [pow_succ, Module.End.mul_apply, map_sub, map_smul, sub_add_cancel] at h
      rw [show cost (n + 1) = cost n + _ from Finset.sum_range_succ _ _, add_assoc]
      exact ih _ (hz _ _ h)
  have h₁ : Tendsto cost atTop (𝓝 (D * (1 - q)⁻¹ * r)) :=
    (((hasSum_geometric_of_lt_one hq hqlt).mul_left D).mul_right r).tendsto_sum_nat
  have h₂ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hqlt).const_mul D).mul_const R
  rw [mul_zero, zero_mul] at h₂
  apply hl.closed
  intro s hs
  obtain ⟨n, hn⟩ := ((h₁.add h₂).eventually (ge_mem_nhds (by simpa using hs))).exists
  exact hl.mono (aux n _ ((hd n).2 hx)) hn

variable {A : Type} [AddCommGroup A] [Module ℝ A]

/-- A flux sequence is coupled to the columns if we can approximately
realize its injection by states of high regularity that approach the
columns in low regularity. -/
@[expose] public def Coupled (lo hi : Gauge X) (z : ℂ) (T : Module.End ℂ X)
    (K : A →ₗ[ℝ] X) (p : ℕ → X) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∃ x a, hi.mem x ∧ lo (x - K a) ε ∧
    hi (p n - (z • x - T x)) ε

/-- Bounds on high states tested with an arbitrary gauge `g`. -/
@[expose] public def Test (hi g : Gauge X) (V : X → ℝ) (C : ℝ) : Prop :=
  ∀ x, hi.mem x → ∀ r, g x r → |V x| ≤ C * r

lemma flux {K : A →ₗ[ℝ] X} {f V : X →ₗ[ℝ] ℝ}
    (hf : lo.dual f 1) (hf0 : ∀ a, f (K a) = 0) (hV : hi.dual V D)
    (he : ∀ x, hi.mem x → V (z • x - T x) = f x)
    (p : ℕ → X) (hp : Coupled lo hi z T K p) :
    Tendsto (fun n => V (p n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have dn : 0 < 1 + D := add_pos_of_pos_of_nonneg one_pos hV.1
  obtain ⟨r, hr, hrs⟩ := exists_between (div_pos hε dn)
  filter_upwards [hp r hr] with n hn
  obtain ⟨x, a, hx, hxa, hd⟩ := hn
  have fy := Gauge.abs_dual_le hf hxa
  have vy := Gauge.abs_dual_le hV hd
  rw [map_sub, hf0, sub_zero] at fy
  rw [map_sub, he x hx] at vy
  apply lt_of_le_of_lt _ ((lt_div_iff₀' dn).mp hrs)
  rw [add_mul, Real.dist_eq, sub_zero]
  calc
    |V (p n)| = |f x + (V (p n) - f x)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le ..).trans (add_le_add fy vy)

/-- Extend the lower bound test from high states to low states by density. -/
lemma pay {L : Module.End ℂ X}
    (hl : lo.Valid)
    (dense : ∀ x, lo.mem x → ∀ ε > 0, ∃ y, hi.mem y ∧ lo (x - y) ε)
    (hh : ∀ x, hi.mem x → hi.mem (L x))
    (hL : (lo.op lo).mem L)
    {V f : X →ₗ[ℝ] ℝ} (hf : lo.dual f 1)
    (he : ∀ x, hi.mem x → V (L x) = f x)
    {B : ℝ} (hb : Test hi lo V B)
    {x r} (hx : lo.mem x) (hr : lo (L x) r) : f x ≤ B * r := by
  obtain ⟨M, hM⟩ := hL
  have h : Tendsto (fun ε => 1 * ε + B * (r + M * ε)) (𝓝[>] (0 : ℝ)) (𝓝 (B * r)) := by
    have hc : ContinuousAt (fun ε => 1 * ε + B * (r + M * ε)) 0 :=
      (continuousAt_const.mul continuousAt_id).add
        (continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id)))
    simpa only [ContinuousWithinAt, mul_zero, add_zero, zero_add] using hc.continuousWithinAt (s := Set.Ioi 0)
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨y, hy, hxy⟩ := dense x hx ε hε
  have hl' := hl.sub hr (hM.2 hxy)
  rw [map_sub, sub_sub_cancel] at hl'
  have e := (le_abs_self _).trans (hb _ (hh y hy) _ hl')
  rw [he y hy] at e
  simpa only [map_sub, sub_add_cancel] using add_le_add (Gauge.dual_le hf hxy) e

/-- Either we approximate `y` by columns, or we find a high-dual probe V
with low-dual defect, vanishing on coupled fluxes. In the latter case
any low-dual bound `B` for the probe has to pay for the approximation
threshold, when multiplied by the residual size.

Here `T` is the reset step and `S` is the step without reset. -/
public theorem obstruction [IsScalarTower ℝ ℂ X]
    (hl : lo.Valid) (hh : hi.Valid)
    (dense : ∀ x, lo.mem x → ∀ ε > 0, ∃ y, hi.mem y ∧ lo (x - y) ε)
    (hz : ∀ x r, lo (z • x) r → lo x r)
    (hq : 0 ≤ q) (hqlt : q < 1) (hD : 0 ≤ D)
    (hd : ∀ n : ℕ, hi.op lo (T ^ n : Module.End ℂ X) (D * q ^ n))
    (hL : (lo.op lo).mem (fun x => z • x - T x))
    (hH : ∀ x, hi.mem x → hi.mem (z • x - T x))
    {S : Module.End ℂ X} {C : ℝ} (hs : lo.op hi (fun x => S x - T x) C)
    (K : A →ₗ[ℝ] X)
    {y : X} {r : ℝ} (hy : lo.mem y) (hr : lo (z • y - T y) r)
    {ε : ℝ} (he : 0 ≤ ε) (hn : ¬ ∃ a, lo (y - K a) ε) :
    ∃ V : X →ₗ[ℝ] ℝ, Test hi hi V (D * (1 - q)⁻¹) ∧
      Test hi lo (fun x => V (z • x - S x)) (1 + D * (1 - q)⁻¹ * C) ∧
      (∀ p, Coupled lo hi z T K p → Tendsto (fun n => V (p n)) atTop (𝓝 0)) ∧
      ∀ B, Test hi lo V B → ε ≤ B * r := by
  obtain ⟨f, hf, hfε, hf0⟩ := hl.separator (x := y) K he fun a _ ha =>
    le_of_not_gt fun lt => hn ⟨a, hl.mono ha lt.le⟩
  let L : Module.End ℂ X := z • LinearMap.id - T
  let ι := hh.dom.subtype
  obtain ⟨V, Ve, Vb⟩ := hh.lift_dual (L.restrictScalars ℝ ∘ₗ ι) (f ∘ₗ ι)
    (mul_nonneg hD (inv_nonneg.mpr (sub_nonneg.mpr hqlt.le))) (fun x _ hx => by
      change f x ≤ _
      simpa only [one_mul] using Gauge.dual_le hf (telescope hl hz hq hqlt hd x.2 hx))
  have eq x (hx : hi.mem x) : V (z • x - T x) = f x := DFunLike.congr_fun Ve ⟨x, hx⟩
  refine ⟨V, fun _ _ _ => Gauge.abs_dual_le Vb, ?_, flux hf hf0 Vb eq, fun B hb =>
    hfε ▸ pay (L := L) hl dense hH hL hf eq hb hy hr⟩
  intro x hx a ha
  have e : z • x - S x = z • x - T x - (S x - T x) :=
    (sub_sub_sub_cancel_right ..).symm
  dsimp only
  rw [e, map_sub, eq x hx, add_mul, mul_assoc _ C a]
  exact (abs_sub _ _).trans
    (add_le_add (Gauge.abs_dual_le hf ha) (Gauge.abs_dual_le Vb (hs.2 ha)))

end Play.Catch
end

/-!
# Lens on a chamber

Verifies the focused codec specification and provides variants for playback:

* `sing`/`hum` are the read/write operations for twisted periodicity.
* `pitch`/`lower` transport between twists; to compare *nearby* twists z, y,
  use pitch z→y, not lower 1←z followed by pitch 1→y (phase discontinuity).
* A key compactness feature for working with rows in playback: a read from
  a bounded input is always near a standard read in **full** input regularity
  Low. Use weak compactness plus the codec tail.
-/

public section

section
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open SmoothBranching.Stab.Codec Branching.EAlg SmoothBranching.EAlg Set Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground
open scoped SmoothBranching.FastInstances

local notation "F" => Ground (Ten ℝ)
local notation "cut" => Ha.shopI.cut

-- Fast canonical instance paths for Playback, in particular additive diamonds
-- when working with complexifications of fields.

namespace Play.Quick

attribute [scoped instance 1100] AddCommGroup.toAddCommMonoid
@[reducible] scoped instance (priority := 1100) : AddCommGroup F := inferInstance
@[reducible] scoped instance (priority := 1100) : Module ℝ F := inferInstance
@[reducible] scoped instance (priority := 1100) : AddCommGroup (Ten ℝ) := inferInstance
@[reducible] scoped instance (priority := 1100) : Module ℝ (Ten ℝ) := inferInstance
end Play.Quick

open scoped Play.Quick

namespace Phi

section
variable [RegAPI]

/-- A mild fixed regularity suffices to check canonicality just slice-wise. -/
lemma canon_of_cut (h : Ha.shopI.st.Inward Ha.shopI.out)
    {u : F} {r} (hu : WS 5 2 univ u r)
    (hc : ∀ t, cut (u t) = u t) :
    Canon u := by
  obtain ⟨_, _, rg⟩ := WS_rg (E := Ten ℝ) 2
  have cl := Iso_class (k := 1) (Rg_iso
    (rg (WS_of_le hu (by norm_num) le_rfl))) isOpen_univ
  have hd := WS_dt (j := 1) hu cl Span.univ
  refine ⟨WS_per hu, fun t ht => ⟨⟨hc _, fun x hx => hx.elim⟩,
    ?_, fun x hx => hx.elim⟩⟩
  exact dt_extendPhys h Span.univ cl (fun _ hs => ⟨_, WS_apply hu hs⟩)
    (fun t _ => hc t) ht ⟨_, WS_apply hd ht⟩ (fun _ _ => rfl)

namespace Focus

variable {θ : Turf} {a : Focus θ}

omit [RegAPI] in
lemma Good.min (ha : a.Good) : 5 ≤ (a.k : ℝ) := by
  rcases ha.level with e|e <;> simp only [e, Turf.xlo, Turf.xhi] <;> upar at ha.valid.tower

variable [Radio] [RadioOK]

omit [RegAPI] in
private lemma periodic (a : Focus θ) (x) : Function.Periodic (a.read x) a.P :=
  fun t => congrArg cut (a.lens.read_periodic x t)

omit [Radio] [RadioOK] in
private lemma rich_lens (a : Focus θ) :
    ∃ W, ∀ {u : F} {r}, Function.Periodic u a.P → a.rich u r → a.lens.Good u (W*r) := by
  obtain ⟨W, _, bit⟩ := WS_rg (E := Ten ℝ) (a.k + 10 + 2)
  refine ⟨W, fun hp hu => ⟨WS_per hu, hp, ?_⟩⟩
  exact bit (WS_of_le hu (by push_cast; linarith) le_rfl)

variable (ha : a.Good)
include ha

private lemma write_back {u : F} (hp : Function.Periodic u a.P) (hu : a.rich.mem u)
    (hc : Canon u) : a.read (a.write u) = u := by
  obtain ⟨_, hu⟩ := hu
  obtain ⟨_, rich⟩ := rich_lens a
  funext t
  change cut (a.lens.read (a.lens.write u) t) = _
  rw [a.lens.read_write ha.pos.ne' (rich hp hu)]
  exact (hc.2 _ (mem_univ t)).1.1

omit [RadioOK] in
private lemma continuous_read {C} (hb : a.Bounds C) : Continuous a.read := by
  obtain ⟨D, hD, rg⟩ := WS_rg (E := Ten ℝ) 0
  refine continuous_pi fun t => continuous_pi fun p =>
    (LipschitzWith.of_dist_le_mul (K := ⟨D*C, mul_nonneg hD.le hb.pos.le⟩) ?_).continuous
  intro x y
  rw [dist_eq_norm_sub, dist_eq_norm_sub]
  change _ ≤ D*C*_
  rw [mul_assoc]
  have h := hb.read (x-y)
  rw [map_sub] at h
  exact RgOn_eval (rg (WS_of_le h ((by norm_num : (↑(0:ℕ):ℝ)+2 ≤ 5).trans ha.min)
    le_rfl)) (mem_univ t) (mem_univ p)

private lemma compact {C} (hb : a.Bounds C) (r : ℝ) :
    IsCompact {x | a.window x r} := by
  obtain ⟨W, rich⟩ := rich_lens a
  have hp : a.lens.P ≠ 0 := ha.pos.ne'
  let K := a.lens.write '' {u | a.lens.Good u (W*r)}
  let S := {x | a.rich (a.read x) r}
  have e : {x | a.window x r} = K ∩ (S ∩ {x | a.lens.read x = a.read x}) := by
    ext x
    constructor
    · rintro ⟨hu, he⟩
      have hg := rich (periodic a x) hu
      exact ⟨⟨_, hg, he⟩, hu, (congrArg _ he.symm).trans (a.lens.read_write hp hg)⟩
    · rintro ⟨⟨u, hg, rfl⟩, hu, he : a.lens.read _ = a.read _⟩
      refine ⟨hu, ?_⟩
      rw [← he, a.lens.read_write hp hg]
      rfl
  have hr := continuous_read ha hb
  have hc : IsClosed S :=
    (WS_closed ((by norm_num : (2:ℝ) ≤ 50).trans
      (le_add_of_nonneg_left (by positivity))) _ _ _).preimage hr
  rw [e]
  exact (a.lens.write_compact hp _).inter_right (hc.inter (isClosed_eq a.lens.continuous_read hr))

omit ha [RadioOK] [RegAPI] in
private lemma valid : a.window.Valid where
  nonneg _ _ h := h.1.1
  mono _ _ _ h hrs := ⟨WS_valid.mono h.1 hrs, h.2⟩
  closed _ r h :=
    ⟨WS_valid.closed (fun s hrs => (h s hrs).1), (h _ (lt_add_one r)).2⟩
  zero := by rw [window_iff, map_zero, map_zero]; exact ⟨WS_valid.zero, rfl⟩
  add _ _ _ _ hx hy := by
    rw [window_iff, map_add, map_add]
    exact ⟨WS_valid.add hx.1 hy.1, congrArg₂ _ hx.2 hy.2⟩
  smul c _ _ h := by
    rw [window_iff, map_smul, map_smul]
    exact ⟨WS_valid.smul _ h.1, congrArg _ h.2⟩

variable [ParaPhysAPI] (ho : Ha.shopI.st.Inward Ha.shopI.out)
include ho

omit ha in
private lemma project (m : ℕ) :
    ∃ C > 0, ∃ j : ℕ, ∀ n (x : X),
      Iso m univ (a.read (Codec.proj n x)) (C * ‖x‖ * (n + 1 : ℝ) ^ j) := by
  obtain ⟨D, hD, stretch⟩ := Iso_extendPhys (E := Ten ℝ) Ha.shopI.st m
  let p := m + 6
  let A := D * 2 ^ p * a.lens.readFee p p
  refine ⟨max A 1, lt_of_lt_of_le one_pos (le_max_right ..), p+p, fun n x =>
    Iso_valid.mono (stretch ho.torOpen.isOpen (Rg_iso (a.lens.read_proj x n p p))
      (a.lens.read_per _)) ?_⟩
  simp only [← mul_assoc]
  gcongr
  exact le_max_left A 1

theorem facts : a.Facts := by
  obtain ⟨L, _, ws⟩ := Rg_ws (E := Ten ℝ) a.k
  obtain ⟨D, _, stretch⟩ := WS_extendPhys (E := Ten ℝ) Ha.shopI.st ha.min
  obtain ⟨W, rich⟩ := rich_lens a
  have raw {x r} (h : a.lens.low (a.lens.read x) r) : a.low (a.lens.read x) (L * r) :=
    ws (Rg_of_le h (Nat.add_le_add_left (by decide : 1 ≤ 10) _) le_rfl)
      (a.lens.read_per x)
  have focus {x r} (h : a.lens.low (a.lens.read x) r) : a.low (a.read x) (D * (L * r)) :=
    stretch ho.torOpen.isOpen (raw h)
  let A := D * L * a.lens.readCost
  let B := a.lens.writeCost * W
  let C := max (max A B) 1
  have hA : A ≤ C := le_max_of_le_left (le_max_left ..)
  have hB : B ≤ C := le_max_of_le_left (le_max_right ..)
  have hb : a.Bounds C := {
    pos := one_pos.trans_le (le_max_right ..)
    read x := WS_valid.mono (focus (a.lens.read_low x)) (by
      simp only [← mul_assoc]; exact mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    read_tail x n := WS_valid.mono (focus (a.lens.read_tail x n)) (by
      simp only [← mul_div_assoc, ← mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
        (Lens.saving_pos _).le)
    write hp hu := (a.lens.write_le (rich hp hu)).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hB hu.1)
    write_tail hp hu n := (a.lens.write_tail (rich hp hu) n).trans (by
      rw [← mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB hu.1)
        (Lens.saving_pos _).le)
  }
  refine ⟨periodic a, fun x => ?_, ⟨_, hb⟩, project ho, write_back ha, valid, compact ha hb⟩
  have ht : 2 ≤ θ.xt := by rw [Turf.xt]; upar at ha.valid.tower
  exact canon_of_cut ho (WS_of_le (hb.read x) ha.min ht) (fun t =>
    ho.extendPhys_extendPhys ((by norm_num : (↑(3 : ℕ) : ℝ) + 2 ≤ 5).trans ha.min)
      ⟨_, WS_apply (raw (a.lens.read_low x)) (mem_univ t)⟩)

end Focus

end

/-! ## Shadow of a focused read -/

namespace Focus

open SmoothBranching.Ultra Filter Topology
open InnerProductSpace

private lemma weak {x : Hy X} {M : ℝ} (h : Ev (‖x‖ ≤ M)) :
    ∃ y, ∀ L : X →L[ℝ] ℝ, Near (𝓝 (L y)) (L x) := by
  let d := toDual ℝ X
  obtain ⟨_, ⟨v, -, rfl⟩, hv⟩ := near_of_isCompact (x := ⇑(d x))
    (ContinuousLinearMap.isCompact_image_coe_closedBall 0 M) (by
      filter_upwards [h] with _ hx
      exact ⟨d x, mem_closedBall_zero_iff.mpr ((d.norm_map x).le.trans hx), rfl⟩)
  obtain ⟨y, rfl⟩ := d.surjective v
  refine ⟨y, fun L => ?_⟩
  obtain ⟨z, rfl⟩ := d.surjective L
  have hr := tendsto_pi_nhds.mp hv.tendsto z
  have c (w : X) : d z w = d w z := real_inner_comm ..
  simp only [c]
  exact hr

private lemma shadow_proj {x : Hy X} {M : ℝ} (h : Ev (‖x‖ ≤ M)) :
    ∃ y, ∀ n, Near (𝓝 (Codec.proj n y)) (Codec.proj n x) := by
  obtain ⟨y, hy⟩ := weak h
  refine ⟨y, fun n => ?_⟩
  let P := Codec.proj n
  have := finite_proj n
  obtain ⟨w, -, hw⟩ := near_of_isCompact (x := P x)
    ((isCompact_closedBall (0 : P.range) M).image continuous_subtype_val)
    (h.mono fun hx => ⟨⟨P x, x, rfl⟩, mem_closedBall_zero_iff.mpr ((proj_le n x).trans hx), rfl⟩)
  have e : P y = w := by
    apply ext_inner_left ℝ
    intro z
    let L := toDual ℝ X z
    exact tendsto_nhds_unique (hy (L.comp P)).tendsto ((L.continuous.tendsto w).comp hw.tendsto)
  exact e.symm ▸ hw

variable {θ : Turf} [Radio] {a : Focus θ}

theorem Facts.shadow (ha : a.Facts) {x : Hy X} {M : ℝ} (h : Ev (‖x‖ ≤ M)) :
    ∃ y, a.read x - a.read y ≺₀g[a.low] 1 := by
  obtain ⟨C, bd⟩ := ha.bounds
  obtain ⟨y, hy⟩ := shadow_proj h
  refine ⟨y, WS_valid.evValid.little_one.mpr fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := ((tendsto_const_nhds.div_atTop Lens.saving_tendsto
    (a := C * (M + ‖y‖))).eventually (ge_mem_nhds (half_pos hε))).exists
  let P := Codec.proj n
  have head : Near (𝓝 0) (C * ‖P (x-y)‖) := by
    have t := (((hy n).tendsto.sub_const (P y)).norm.const_mul C)
    simpa only [Near, P, sub_self, norm_zero, mul_zero, map_sub] using t
  filter_upwards [h, head.tendsto.eventually (ge_mem_nhds (half_pos hε))] with _ hx hh
  have ht := bd.read_tail (x-y) n
  have cost : C * ‖x-y‖ / Lens.saving n ≤ ε / 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((norm_sub_le x y).trans (add_le_add_left hx _)) bd.pos.le) (Lens.saving_pos _).le).trans hn
  have res := WS_valid.add (WS_valid.mono ht cost) (WS_valid.mono (bd.read _) hh)
  rwa [← map_add, sub_add_cancel, map_sub, add_halves] at res

end Focus

end Phi

/-! ## Playback variants -/

namespace Play

open Phi SmoothBranching.Ultra Filter Topology
open scoped SmoothBranching.Cx

local notation "WC" => Cx F

@[expose] section

def Filed (v : F) := ∀ t, cut (v t) = v t

structure Key (P : ℝ) (z : ℂ) (v : WC) : Prop where
  twist : Cx.Twist P z v
  filed (w) : Filed (v w)

def pitch (P : ℝ) (z y : ℂ) : WC →ₗ[ℂ] WC :=
  Cx.modulate (Cx.phase P (y/z))

/-- Inverse of pitch (not another pitch, because arg). -/
def lower (P : ℝ) (z y : ℂ) : WC →ₗ[ℂ] WC :=
  Cx.modulate (Cx.phase P (y/z))⁻¹

variable {θ : Turf} [Radio]

def sing (a : Focus θ) (z : ℂ) : Cx X →ₗ[ℂ] WC :=
  pitch a.P 1 z ∘ₗ Cx.map a.read

def hum (a : Focus θ) (z : ℂ) : WC →ₗ[ℂ] Cx X :=
  Cx.map a.write ∘ₗ lower a.P 1 z

end

variable {P : ℝ} {z y : ℂ} {v : WC}

lemma filed {u : F} (h : Canon u) : Filed u := fun t => (h.2 _ (mem_univ t)).1.1

lemma Filed.add {u v} (h : Filed u) (g : Filed v) : Filed (u+v) :=
  fun t => by rw [Pi.add_apply, map_add, h, g]

lemma Filed.sub {u v} (h : Filed u) (g : Filed v) : Filed (u-v) :=
  fun t => by rw [Pi.sub_apply, map_sub, h, g]

lemma Filed.smul {u} (c : ℝ) (h : Filed u) : Filed (c • u) :=
  fun t => by rw [Pi.smul_apply, map_smul, h]

lemma Key.add {u} (h : Key P z u) (g : Key P z v) : Key P z (u+v) :=
  ⟨h.twist.add g.twist, fun w => (h.filed w).add (g.filed w)⟩

lemma Key.sub {u} (h : Key P z u) (g : Key P z v) : Key P z (u-v) :=
  ⟨h.twist.sub g.twist, fun w => (h.filed w).sub (g.filed w)⟩

lemma unit_ne (hz : ‖z‖ = 1) : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)

lemma Key.pitch (h : Key P z v) (hp : 0 < P) (hz : ‖z‖ = 1) (hy : ‖y‖ = 1) :
    Key P y (pitch P z y v) := by
  have g := h.twist.phase hp.ne' (show ‖y/z‖ = 1 by rw [norm_div, hy, hz, div_one])
  rw [mul_div_cancel₀ _ (unit_ne hz)] at g
  refine ⟨g, fun w t => ?_⟩
  rw [Play.pitch, Cx.modulate_apply]
  exact h.filed _ t

lemma pitch_self (P : ℝ) (hz : ‖z‖ = 1) (v) : pitch P z z v = v := by
  rw [pitch, div_self (unit_ne hz), Cx.phase_one, Cx.modulate_one]

lemma Key.lower (h : Key P y v) (hp : 0 < P) (hz : ‖z‖ = 1) (hy : ‖y‖ = 1) :
    Key P z (lower P z y v) := by
  have g := h.twist.inv_phase hp.ne' (show ‖y/z‖ = 1 by rw [norm_div, hy, hz, div_one])
  rw [show y * (y/z)⁻¹ = z by rw [inv_div, mul_div_cancel₀ _ (unit_ne hy)]] at g
  refine ⟨g, fun w t => ?_⟩
  rw [Play.lower, Cx.modulate_apply]
  exact h.filed _ t

lemma pitch_lower (P : ℝ) (z y : ℂ) (v) :
    pitch P z y (lower P z y v) = v :=
  Cx.phase_cancel ..

variable {s : ℝ} {j : ℕ} {T : Set ℝ} {r : ℝ}

lemma pitch_ws (P : ℝ) (z y : ℂ) (h : (WS s j T).cx v r) :
    (WS s j T).cx (pitch P z y v) (toll P j * r) :=
  mod_phase (torGauge_valid _) _ _ h

lemma lower_ws (P : ℝ) (z y : ℂ) (h : (WS s j T).cx v r) :
    (WS s j T).cx (lower P z y v) (toll P j * r) :=
  mod_phase_inv (torGauge_valid _) _ _ h

/-! ## Local convergence of twists -/

/-- For genuinely varying twists there is no convergence globally.
Treat a constant twist separately so we can still get global convergence. -/
structure Approaches (s : ℝ) (j : ℕ) (equal : Prop)
    (u : Hy WC) (v : WC) : Prop where
  target : (WS s j univ).cx.mem v
  size : u ≲g[(WS s j univ).cx] 1
  slab (T : Set ℝ) : equal ∨ Bornology.IsBounded T →
    u - v ≺₀g[(WS s j T).cx] 1

lemma ws_mono_cx {T' : Set ℝ} (h : (WS s j T).cx v r) (ht : T' ⊆ T) :
    (WS s j T').cx v r :=
  WS_valid.cx_unit_iff.mpr fun w hw => WS_mono (WS_valid.cx_unit_iff.mp h w hw) ht

namespace Approaches

variable {u : Hy WC} {e : Prop}

lemma global (hv : (WS s j univ).cx.mem v) (h : u - v ≺₀g[(WS s j univ).cx] 1) :
    Approaches s j e u v where
  target := hv
  size := (WS_valid.cx.evValid.add h.bound (WS_valid.cx.bound_const hv)).congr
    (.of_forall (sub_add_cancel ..))
  slab _ _ := h.map (.of_forall (fun _ g => ws_mono_cx g (subset_univ _)))

lemma const (hv : (WS s j univ).cx.mem v) : Approaches s j e v v :=
  global hv (WS_valid.cx.evValid.zero.congr (.of_forall (sub_self v).symm))

lemma add {u' : Hy WC} {v'} (h : Approaches s j e u v) (h' : Approaches s j e u' v') :
    Approaches s j e (u+u') (v+v') where
  target := WS_valid.cx.add_mem h.target h'.target
  size := WS_valid.cx.evValid.add h.size h'.size
  slab T ht := (WS_valid.cx.evValid.add (h.slab T ht) (h'.slab T ht)).congr
    (.of_forall (add_sub_add_comm ..).symm)

lemma pitch_near {y : Hy ℂ} (P : ℝ) (hz : ‖z‖ = 1) (hy : Near (𝓝 z) y)
    (h : Approaches s j (Ev (y = z)) u v) :
    Approaches s j (Ev (y = z)) (pitch P z y u) v := by
  obtain ⟨C, hC, hu⟩ := WS_valid.cx.evValid.bound_one.mp h.size
  refine ⟨h.target, WS_valid.cx.evValid.bound_one.mpr
    ⟨_, mul_pos (toll_pos ..) hC, hu.mono fun g => pitch_ws _ _ _ g⟩, fun T ht => ?_⟩
  suffices d : pitch P z y u - u ≺₀g[(WS s j T).cx] 1 from
    (WS_valid.cx.evValid.add d (h.slab T ht)).congr (.of_forall (sub_add_sub_cancel ..))
  rcases ht with eq|ht
  · exact WS_valid.cx.evValid.zero.congr (eq.mono fun g =>
      show 0 = pitch P z y u - u by rw [g, pitch_self P hz, sub_self])
  obtain ⟨D, hD⟩ := ht.exists_norm_le
  have ratio := hy.tendsto.div_const z
  rw [div_self (unit_ne hz)] at ratio
  have small := ((tollNear_tendsto P j D).comp ratio).mul_const C
  rw [zero_mul] at small
  refine WS_valid.cx.evValid.little_one.mpr fun ε hε => ?_
  filter_upwards [hu, small.eventually (ge_mem_nhds hε)] with _ g hs
  exact WS_valid.cx.mono (mod_phase_sub (torGauge_valid _) P (y/z)
    (ws_mono_cx g (subset_univ _)) hD) hs

end Approaches

/-! ## Twisted codec -/

lemma mem_probe {q : Gauge F} (h : q.cx.mem v) (w) : q.mem (v w) :=
  let ⟨_, h⟩ := h; ⟨_, Gauge.cx_apply h w⟩

lemma mem_cx {q : Gauge F} (hq : q.Valid) (h : ∀ w, q.mem (v w)) : q.cx.mem v :=
  hq.cx_mem.mpr ⟨h _, h _⟩

variable [Radio] {θ : Turf} {a : Focus θ}

lemma sing_key (ha : a.Facts) (hp : 0 < a.P) (hz : ‖z‖ = 1) (x : Cx X) :
    Key a.P z (sing a z x) :=
  Key.pitch (v := Cx.map a.read x)
    ⟨Cx.twist_one_iff.mpr fun w => ha.periodic (x w), fun w => filed (ha.canon (x w))⟩ hp norm_one hz

lemma sing_bound (ha : a.Facts) (z : ℂ) :
    ∃ L, Gauge.ofNorm.op a.low.cx (sing a z) L := by
  obtain ⟨C, hb⟩ := ha.bounds
  refine ⟨_, mul_nonneg (toll_pos a.P θ.xt).le hb.pos.le, ?_⟩
  intro x r h
  rw [mul_assoc]
  refine pitch_ws _ _ _ (WS_valid.cx_unit_iff.mpr fun w hw =>
    WS_valid.mono (hb.read (x w)) (mul_le_mul_of_nonneg_left ?_ hb.pos.le))
  exact Gauge.ofNorm_valid.cx_unit_iff.mp (Cx.ball_iff.mpr h) w hw

lemma sing_mem (ha : a.Facts) (z : ℂ) (x) : a.low.cx.mem (sing a z x) :=
  let ⟨_, hb⟩ := sing_bound ha z; ⟨_, hb.2 (le_refl ‖x‖)⟩

/-- Smooth inputs, in arbitrarily high isotropic regularity. -/
lemma sing_proj (ha : a.Facts) (z : ℂ) (x) (n m : ℕ) :
    (Iso m univ).cx.mem (sing a z (projC n x)) := by
  obtain ⟨_, _, _, hp⟩ := ha.project (m+m)
  have hx : (Rg m m univ).cx.mem (Cx.map a.read (projC n x)) :=
    mem_cx Rg_valid (fun w => ⟨_, Iso_rg (hp n (x w)) le_rfl⟩)
  obtain ⟨_, hx⟩ := hx
  exact mem_cx Iso_valid (fun w =>
    ⟨_, Rg_iso (Gauge.cx_apply (mod_phase (Gauge.ofNorm_valid.cube ..) a.P (z/1) hx) w)⟩)

lemma sing_shadow (ha : a.Facts) (z : ℂ) {x : Hy (Cx X)} (hx : Ev (‖x‖ ≤ 1)) :
    ∃ y, sing a z x - sing a z y ≺₀g[a.low.cx] 1 := by
  obtain ⟨y, hy⟩ := ha.shadow (x := x.re) (hx.mono fun g => (Cx.norm_re_le _).trans g)
  obtain ⟨w, hw⟩ := ha.shadow (x := x.im) (hx.mono fun g => (Cx.norm_im_le _).trans g)
  have hh : Cx.map a.read x - Cx.map a.read (Cx.pair y w) ≺₀g[a.low.cx] 1 := by
    rw [← WS_valid.cx.tendsto_uf_iff, WS_valid.cx_tendsto]
    change a.low.Tendsto _ _ (a.read (Cx.pair y w).re) ∧ a.low.Tendsto _ _ (a.read (Cx.pair y w).im)
    rw [Cx.pair_re, Cx.pair_im]
    exact ⟨WS_valid.tendsto_uf_iff.mpr hy, WS_valid.tendsto_uf_iff.mpr hw⟩
  refine ⟨Cx.pair y w, WS_valid.cx.evValid.little_one.mpr fun ε hε => ?_⟩
  filter_upwards [WS_valid.cx.evValid.little_one.mp hh _ (div_pos hε (toll_pos a.P θ.xt))]
    with _ g
  have t := pitch_ws a.P 1 z g
  rw [map_sub, mul_div_cancel₀ _ (toll_pos ..).ne'] at t
  exact t

lemma hum_bound (ha : a.Facts) (hp : 0 < a.P) :
    ∃ C > 0, ∀ {z : ℂ} {v : WC} {r}, ‖z‖ = 1 → Key a.P z v →
      a.rich.cx v r → ‖hum a z v‖ ≤ C * r := by
  obtain ⟨B, hb⟩ := ha.bounds
  refine ⟨_, mul_pos hb.pos (toll_pos a.P (θ.xt + 1)), fun hz h hv => ?_⟩
  rw [mul_assoc]
  exact Cx.norm_le fun w hw => hb.write
    (Cx.twist_one_iff.mp (h.lower hp norm_one hz).twist w)
    (WS_valid.cx_unit_iff.mp (lower_ws _ _ _ hv) w hw)

variable [RegAPI] (ha : a.Facts) (ag : a.Good) (ho : Ha.shopI.st.Inward Ha.shopI.out)
include ag ho

omit [Radio] in
lemma Filed.canon_low {u} (h : Filed u) (hu : a.low.mem u) : Canon u := by
  have ht : 2 ≤ θ.xt := by rw [Turf.xt]; upar at ag.valid.tower
  obtain ⟨_, g⟩ := hu
  exact canon_of_cut ho (WS_of_le g ag.min ht) h

omit [Radio] [RegAPI] ag ho in
private lemma rich_low {u} (hu : a.rich.mem u) : a.low.mem u :=
  let ⟨_, g⟩ := hu
  ⟨_, WS_of_le g (le_add_of_nonneg_right (by norm_num)) (Nat.le_succ _)⟩

include ha

private lemma hum_aux (hz : ‖z‖ = 1) (h : Key a.P z v) (hv : a.rich.cx v r)
    (w : ℂ) (hw : ‖w‖ ≤ 1) :
    a.window (hum a z v w) (toll a.P (θ.xt + 1) * r) ∧
    Cx.map a.read (hum a z v) w = lower a.P 1 z v w := by
  have g := h.lower ag.pos norm_one hz
  have t := WS_valid.cx_unit_iff.mp (lower_ws a.P 1 z hv) w hw
  have p := Cx.twist_one_iff.mp g.twist w
  have c := (g.filed w).canon_low ag ho (rich_low ⟨_, t⟩)
  exact ⟨ha.window_write p t c, ha.read_write p ⟨_, t⟩ c⟩

lemma sing_hum (hz : ‖z‖ = 1) (h : Key a.P z v) (hv : a.rich.cx.mem v) :
    sing a z (hum a z v) = v := by
  obtain ⟨_, hv⟩ := hv
  have g := hum_aux ha ag ho hz h hv
  have e := Cx.ext_pair (g 1 norm_one.le).2 (g _ (by simp)).2
  rw [sing, LinearMap.comp_apply, e, pitch_lower]

lemma hum_compact (r : ℝ) :
    ∃ K : Set (Cx X), IsCompact K ∧ ∀ {z : ℂ} {v : WC}, ‖z‖ = 1 →
      Key a.P z v → a.rich.cx v r → hum a z v ∈ K := by
  have k := ha.compact (toll a.P (θ.xt + 1) * r)
  refine ⟨_, (k.prod k).image pair_continuous, ?_⟩
  intro z v hz h hv
  have g := hum_aux ha ag ho hz h hv
  exact ⟨((hum a z v).re, (hum a z v).im), ⟨(g _ norm_one.le).1, (g _ (by simp)).1⟩,
    Cx.pair_self _⟩

end Play

theorem makeFocusAPI [RegAPI] [ParaPhysAPI] [Ha.PanelAPI] [Radio] [RadioOK] : Phi.FocusAPI :=
  ⟨fun ha => Phi.Focus.facts ha Ha.PanelAPI.goodI.out⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.makeFocusAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

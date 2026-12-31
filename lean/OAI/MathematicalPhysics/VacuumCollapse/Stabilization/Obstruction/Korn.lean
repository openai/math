module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManKillingTransport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Closed range and regularity for infinitesimal diffeomorphisms

Two Korn-type facts. The generator of a pure gauge gains a derivative on
the pure gauge; the range is closed under limits (in a low classical norm).
No quotient by background Killing fields is needed: the generators vanish
on an open set. We appeal to general finite type transport and follow its infinitesimal
homothety example.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open _root_.Set _root_.Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => V 4

open SmoothBranching.FiniteType _root_.Matrix

variable {D : Set (V 3)} {P : ℝ} {r : ℕ} {z : X}
    {u h : Ground G} {w : Ground X}

def g (u : Ground G) (z : X) := mat (gland .e u z)

theorem metric (hu : Background P D r u) (z) : Coord.IsMetricAt r (g u) z :=
  ⟨mat.contDiff.comp_contDiffAt z (gland_cd .e (hu.regular.at trivial)),
    .of_forall (fun _ => isSymm_mat _), gland_det _ (hu.good z)⟩

def lowerVec (u : Ground G) (w : Ground X) (z : X) := g u z *ᵥ w.uncurry z

def data (u : Ground G) (w : Ground X) : Fields 4 := fun z => (1, lowerVec u w z)

def coeff (u h : Ground G) : Coeff 4 := fun i j q =>
  match q with
  | .a | .b _ => 0
  | .c => fun z => (mat (dGland .e u h z) i j, fun k => 2 * Coord.christ (g u) z k i j)

theorem vec_iff (hd : DifferentiableAt ℝ (lowerVec u w) z) :
    (∀ i j, -pd j (field (data u w) (some i)) z + -pd i (field (data u w) (some j)) z +
      FiniteType.pair (data u w) (coeff u h i j .c) z = 0) ↔
      mat (dGland .e u h z) = Coord.symgrad (g u) (lowerVec u w) z := by
  have eq (i j : Fin 4) : pd j (field (data u w) (some i)) z = pd j (lowerVec u w) z i :=
    pd_apply hd i
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  simp only [Coord.symgrad, of_apply, eq]
  simp only [FiniteType.pair, field, data, coeff, mul_comm (lowerVec u w z _),
    one_mul, mul_assoc, ← Finset.mul_sum]
  constructor <;> intro he <;> linear_combination he

theorem solution_iff (hu : Background P D 2 u) (hw : w.Class 2 univ) :
    Solution (coeff u h) (data u w) z ↔ h.uncurry z = drape .e u w z := by
  have hv : ContDiffAt ℝ 2 (lowerVec u w) z :=
    (metric hu z).contDiffAt.matrix_mulVec (hw.at trivial)
  have hg : DifferentiableAt ℝ (gland .e u) z :=
    (gland_cd _ (hu.regular.at trivial)).differentiableAt (by decide)
  have he := (lie_j1 hg w.uncurry).trans
    (Coord.Killing.lieDeriv_eq_symgrad (metric (hu.of_le (k := 1) (by decide)) z)
      ((hw.at trivial).differentiableAt (by decide)))
  change _ = Coord.symgrad (g u) (lowerVec u w) z at he
  rw [eq_drape_iff _ (hu.good _), ← mat_injective.eq_iff, he,
    ← vec_iff (hv.differentiableAt (by decide))]
  refine ⟨Solution.vec, fun hh => ⟨contDiffAt_const.prodMk hv, fun i j => ?_, hh⟩⟩
  have hp : FiniteType.pair (data u w) 0 = 0 := by
    funext z
    simp [FiniteType.pair, field]
  have hd k : pd k (field (data u w) none) = 0 :=
    funext fun _ => pd_const 1
  simp [hd, lower, coeff, hp, pd_zero]

theorem solutions_iff (hu : Background P D 2 u) (hw : w.Class 2 univ) :
    (∀ z, Solution (coeff u h) (data u w) z) ↔ h = pureGauge u w := by
  simp only [solution_iff hu hw, ← funext_iff, ← uncurry_pureGauge]
  exact ⟨ext_field, congrArg _⟩

variable {I : Type} {H U : I → Ground G}

public abbrev Limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (l : Filter I) (H : I → Ground E) (h : Ground E) :=
  TendsCOn r l (fun i => (H i).uncurry) h.uncurry univ

theorem tends_g {l : Filter I}
    (ht : TendsCAt r l (fun t => (U t).uncurry) u.uncurry z) :
    TendsCAt r l (fun t => g (U t)) (g u) z := by
  apply TendsCAt.clm _ mat
  apply ((seam_cd .e).tendsCAt.prodMk ht).post (g := fun p => Reduced.phys p.1 p.2)
  exact Reduced.phys_cd contDiffAt_fst contDiffAt_snd

theorem tends_coeff {l : Filter I} (hu : Background P D (r+1) u)
    (ht : TendsCAt (↑(r+1:ℕ)) l (fun t => (U t).uncurry) u.uncurry z)
    (hh : TendsCAt r l (fun i => (H i).uncurry) h.uncurry z) (i j q) :
    TendsCAt r l (fun t => coeff (U t) (H t) i j q) (coeff u h i j q) z := by
  cases q with
  | a | b _ => exact contDiffAt_const.tendsCAt
  | c =>
    have hd : TendsCAt r l (fun t z => dGland .e (U t) (H t) z) (fun z => dGland .e u h z) z := by
      simp only [Mantle.dGland_eq]
      exact (seam_cd _).exp.tendsCAt.smul (Mantle.tendsCAt_dRescaled
        (ht.of_le (by rw [Nat.cast_add_one]; exact le_self_add)) hh)
    have hc := (tends_g ht).christ (l := l) (k := r)
      (by rw [Nat.cast_add_one]) (metric hu z).det_ne
    exact ((hd.clm mat).matrix_elem i j).prodMk (.pi fun k =>
      contDiffAt_const.tendsCAt.mul (((hc.apply k).apply i).apply j))

def vector (u : Ground G) (y : Fields 4) : Ground X :=
  SmoothBranching.Ground.curry (fun z => (g u z)⁻¹ *ᵥ (y z).2)

theorem vector_eq (u y z) : (vector u y).uncurry z = (g u z)⁻¹ *ᵥ (y z).2 := by
  rw [vector, uncurry_curry]

theorem vector_data (hu : Background P D r u) (w) :
    vector u (data u w) = w := by
  apply ext_field
  funext z
  rw [vector_eq, data, lowerVec, mulVec_mulVec, inv_mul_mat (metric hu z).det_ne, one_mulVec]

theorem class_vector (hu : Background P D r u) {y : Fields 4}
    (hy : ∀ z, ContDiffAt ℝ r y z) :
    (vector u y).Class r univ := by
  intro t _ x
  rw [vector, uncurry_curry]
  exact ((metric hu _).contDiffAt.matrix_inv
    (metric hu _).det_ne).matrix_mulVec (hy _).snd

public theorem Background.boot_gauge (hu : Background P D (r+1) u)
    (hw : w.Class 2 univ) (hh : h.Class r univ) (he : h = pureGauge u w) :
    w.Class (r+1) univ := by
  rcases r with _ | r
  · exact hw.of_le (by decide)
  rw [← vector_data hu w]
  apply class_vector hu
  intro z
  rw [Nat.cast_add_one]
  apply boot (.of_forall ((solutions_iff (hu.of_le (by omega)) hw).mpr he))
  intro i j q
  exact (tends_coeff hu (l := pure ()) (H := fun _ => h) (U := fun _ => u)
    (hu.regular.at trivial).tendsCAt
    (hh.at trivial).tendsCAt i j q).contDiffAt

theorem state_norm (hD : IsOpen D) (hz : sp z ∈ D) (hw : Supported D 2 w) (u) :
    ‖state (data u w) z‖ = 1 := by
  have hv i : field (data u w) (some i) =ᶠ[𝓝 z] 0 := by
    filter_upwards [(hD.preimage continuous_sp).mem_nhds hz] with z hz
    change lowerVec u w z i = 0
    rw [lowerVec, hw.eqZero hz, Pi.zero_apply, mulVec_zero, Pi.zero_apply]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    rintro ⟨_ | i, _ | j⟩
    · exact (norm_one (α := ℝ)).le
    · change ‖pd _ (fun _ => (1 : ℝ)) z‖ ≤ _
      rw [pd_const, norm_zero]; exact zero_le_one
    · rw [state, (hv i).self_of_nhds, Pi.zero_apply, norm_zero]; exact zero_le_one
    · rw [state, pd, (hv i).fderiv_eq, ← pd, pd_zero, norm_zero]
      exact zero_le_one
  · exact (norm_one (α := ℝ)).ge.trans (norm_le_pi_norm (state (data u w) z) (none, none))

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : I → Ground E} {g : Ground E} {l : Filter I}

public theorem fixed (hg : g.Class r univ) : Limit r l (fun _ => g) g :=
  fun _ _ => (hg.at trivial).tendsCAt

public theorem Limit.congr_left (ht : Limit r l f g) (h : f =ᶠ[l] f') : Limit r l f' g :=
  TendsCOn.congr ht
    (fun _ _ => (tendsto_fst.eventually h).mono fun _ he => by rw [he]) (fun _ _ => .rfl)

public theorem Limit.eval (ht : Limit r l f g) (t x) :
    Tendsto (fun i => f i t x) l (𝓝 (g t x)) := by
  simpa only [uncurry_tx] using
    (ht (tx t x) trivial).tendsto_apply tendsto_const_nhds

end

theorem tends_vector {l : Filter I} {Y : I → Fields 4} {y : Fields 4}
    (hu : Background P D r u) (ht : Limit r l U u)
    (hy : TendsCOn r l Y y univ) :
    Limit r l (fun i => vector (U i) (Y i)) (vector u y) := by
  intro z hz
  simp only [vector, uncurry_curry]
  have hi := (tends_g (ht z hz)).post (contDiffAt_id.matrix_inv (metric hu z).det_ne)
  exact (hi.prodMk (hy z hz).snd).post (contDiffAt_fst.matrix_mulVec contDiffAt_snd)

theorem Background.closed_gauge (hu : Background P D 2 u) (hD : D.Nonempty)
    {l : Ultrafilter I} {W : I → Ground X}
    (hg : Limit 2 l U u) (ht : Limit 1 l H h)
    (hb : ∀ᶠ i in (l : Filter I), Background P D 2 (U i))
    (hw : ∀ᶠ i in (l : Filter I), Supported D 2 (W i) ∧ H i = pureGauge (U i) (W i)) :
    ∃ w, Supported D 2 w ∧ h = pureGauge u w ∧ Limit 2 l W w := by
  obtain ⟨x, hx⟩ := hD
  have hz : sp (tx 0 x) ∈ D := by rwa [sp_tx]
  obtain ⟨y, hy, _, hs⟩ := compact (u := l) (Y := fun i => data (U i) (W i))
    (B := fun i => coeff (U i) (H i)) (A := coeff u h)
    isOpen_univ isPreconnected_univ (mem_univ (tx 0 x))
    (fun _ _ => (tendsto_fst.eventually (hb.and hw)).mono fun _ ⟨bi, hi⟩ =>
      (solutions_iff bi hi.1.regular).mpr hi.2 _)
    (fun z hz => tends_coeff (r := 1) hu (hg z hz) (ht z hz))
    (hw.mono fun _ hi => state_norm hu.isOpen hz hi.1 _)
  have hd : data u (vector u y) = y := by
    funext z
    apply Prod.ext
    · change (1:ℝ) = _
      have a := (hy z trivial).fst.tendsto_apply tendsto_const_nhds
      change Tendsto (fun _ => (1:ℝ)) _ _ at a
      exact tendsto_nhds_unique tendsto_const_nhds a
    · change lowerVec _ _ _ = _
      rw [lowerVec, vector_eq, mulVec_mulVec, mul_inv_mat (metric hu z).det_ne, one_mulVec]
  have hc := class_vector hu (fun z => (hy z trivial).contDiffAt)
  have hv : Limit 2 l W (vector u y) := by
    exact (tends_vector hu hg hy).congr_left (hb.mono fun i hi => vector_data hi _)
  refine ⟨_, ⟨hc, ?_, ?_⟩, (solutions_iff hu hc).mp (by rw [hd]; exact fun z => hs z trivial), hv⟩
  · exact fun t ht x k => tendsto_nhds_unique_of_eventuallyEq (hv.eval _ _) (hv.eval _ _)
      (hw.mono fun i hi => hi.1.per t ht x k)
  · exact fun t x hx => tendsto_nhds_unique_of_eventuallyEq (hv.eval _ _) tendsto_const_nhds
      (hw.mono fun i hi => hi.1.vanish t hx)

theorem Background.rigid (hu : Background P D 2 u) (hD : D.Nonempty)
    (hw : Supported D 2 w) (he : pureGauge u w = 0) : w = 0 := by
  let l := Ultrafilter.of (atTop : Filter ℝ)
  obtain ⟨v, _, _, hv⟩ := hu.closed_gauge (l := l) (W := fun i => i • w)
    hD (fixed hu.regular) (fixed .zero) (.of_forall fun _ => hu)
    (.of_forall fun i => ⟨hw.smul i, by rw [pureGauge_smul, he, smul_zero]⟩)
  have hl : Tendsto id (l : Filter ℝ) atTop := tendsto_id.mono_left (Ultrafilter.of_le _)
  funext t x
  have h : Tendsto (fun i => i⁻¹ • i • w t x) (l : Filter ℝ) (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hl).smul (hv.eval t x)
    rw [zero_smul] at h; exact h
  exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds h
    ((hl.eventually (eventually_gt_atTop _)).mono fun _ hi => (inv_smul_smul₀ hi.ne' _).symm)

public theorem Background.gauge_periodic (hu : Background P D 2 u) (hD : D.Nonempty)
    (hw : Supported D 2 w) (hp : Function.Periodic (pureGauge u w) P) :
    Cycle P D 2 w := by
  refine ⟨hw, periodic_iff.mpr ?_⟩
  have hv : Supported D 2 (advance P w) :=
    ⟨hw.regular.advance (fun _ _ => trivial), fun _ _ => hw.per _ trivial, fun _ => hw.vanish _⟩
  apply sub_eq_zero.mp
  apply hu.rigid hD (hv.sub hw)
  rw [pureGauge_sub _ (hv.regular.of_le (by decide)) (hw.regular.of_le (by decide)),
    ← advance_pureGauge hu.periodic, periodic_iff.mp hp, sub_self]

/-! ## Adding a finite-dimensional complement -/

variable {d : ℕ} {L : V d →ₗ[ℝ] Ground G}

variable {M : I → V d →ₗ[ℝ] Ground G}

public theorem tends_modes {l : Filter I}
    (hL : ∀ x, Limit 1 l (M · x) (L x))
    {f : I → V d} {x} (ht : Tendsto f l (𝓝 x)) :
    Limit 1 l (fun i => M i (f i)) (L x) := by
  intro z hz
  let b := Pi.basisFun ℝ (Fin d)
  have eq (L : V d →ₗ[ℝ] Ground G) (y : V d) :
      (L y).uncurry = fun p => ∑ j, y j • (L (b j)).uncurry p := by
    conv_lhs => rw [← b.sum_equivFun y]
    funext p
    simp only [b, Pi.basisFun_equivFun, map_sum, map_smul, uncurry_apply,
      Finset.sum_apply, Pi.smul_apply]
    rfl
  rw [eq L x, funext (fun i => eq (M i) (f i))]
  exact .sum (fun j _ => (tendsCAt_const (tendsto_pi_nhds.mp ht j)).smul
    (hL (b j) z hz))

theorem normalize (l : Ultrafilter I) (f : I → V d) :
    ∃ (a : ℝ) (x : V d) (r : I → ℝ), Tendsto r l (𝓝 a) ∧
      Tendsto (fun i => r i • -f i) l (𝓝 x) ∧ (a,x) ≠ 0 := by
  let v i := ((1 : ℝ), -f i)
  let r i := ‖v i‖⁻¹
  let w i := r i • v i
  have hw i : w i ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) (show v i ≠ 0 from
      fun h => one_ne_zero (congrArg Prod.fst h))
  obtain ⟨y, hy, ht⟩ := (isCompact_sphere 0 1).ultrafilter_le_nhds (l.map w)
    (le_principal_iff.mpr (show ∀ᶠ i in (l : Filter I), _ from .of_forall hw))
  change Tendsto w l (𝓝 y) at ht
  refine ⟨y.1, y.2, r, ht.fst_nhds.congr (fun i => mul_one _), ht.snd_nhds, ?_⟩
  change y ≠ 0
  rintro rfl
  simp at hy

public theorem Background.closed_repr (hu : Background P D 2 u) (hD : D.Nonempty)
    {l : Ultrafilter I} (hb : ∀ᶠ i in (l : Filter I), Background P D 2 (U i))
    (hg : Limit 2 l U u)
    (hL : ∀ x, Limit 1 l (M · x) (L x))
    (disjoint : ∀ x w, Supported D 2 w → L x = pureGauge u w → x = 0)
    {f : I → V d} {W : I → Ground X} (ht : Limit 1 l H h)
    (hr : ∀ᶠ i in (l : Filter I), Supported D 2 (W i) ∧ H i = M i (f i) + pureGauge (U i) (W i)) :
    ∃ x w, Supported D 2 w ∧ h = L x + pureGauge u w ∧
      Tendsto f (l : Filter I) (𝓝 x) ∧ Limit 2 l W w := by
  obtain ⟨a, x, r, hl, hx, hneq⟩ := normalize l f
  -- Normalized pure gauge converges to a·h + L x.
  let Y i := r i • H i + M i (r i • -f i)
  have hY : TendsCOn 1 l (fun i => (Y i).uncurry)
      (uncurry (a • h + L x)) univ := fun z hz =>
    ((tendsCAt_const hl).smul (ht z hz)).add (tends_modes hL hx z hz)
  obtain ⟨w, hw, he, _⟩ := hu.closed_gauge (W := fun i => r i • W i) hD hg hY hb (by
    filter_upwards [hr] with i hi
    refine ⟨hi.1.smul _, ?_⟩
    unfold Y
    rw [hi.2, pureGauge_smul, map_smul, map_neg, smul_add, smul_neg,
      add_right_comm, add_neg_cancel, zero_add])
  have ha : a ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at he
    exact hneq (Prod.ext h0 (disjoint _ _ hw he))
  let v := -(a⁻¹ • x)
  have hv : Tendsto f (l : Filter I) (𝓝 v) :=
    ((hl.inv₀ ha).smul hx).neg.congr' ((hl.eventually (eventually_ne_nhds ha)).mono fun i hi => by
      rw [inv_smul_smul₀ hi, neg_neg])
  have ht' : Limit 1 l (fun i => H i - M i (f i)) (h - L v) :=
    fun z hz => (ht z hz).sub (tends_modes hL hv z hz)
  obtain ⟨w',hw',he',hw''⟩ := hu.closed_gauge hD hg ht' hb
    (hr.mono fun _ hi => ⟨hi.1, by rw [hi.2, add_sub_cancel_left]⟩)
  exact ⟨v, w', hw', by rw [← he', add_sub_cancel], hv, hw''⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction

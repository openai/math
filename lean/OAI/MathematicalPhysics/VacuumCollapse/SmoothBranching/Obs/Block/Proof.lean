module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Block.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Block.Station
public import Mathlib.Tactic.ScopedNS
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.ENat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.StationRate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEShift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODESphereSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCOn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Barrier estimates for angular observation

Proofs for Obs.Block.API (period comparison) and Station (model inputs).
Roadmap:
* Compact families and cone expansion; uniform quadratic cost.
* Angular barrier: incorporate squared angular displacement directly to
  get a test function for causal curves.
* Compactify the family of blocks in one launch using convergence after
  shifting to the block. Translate paths and null horizon. Apply barrier.
* At the limiting station: match growth coefficient with derivative of
  support. Both are infinitesimal growth rates by null-cone geometry.
  Invoke j=2 bunching for the resulting multiplier.

See Ao (transverse growth and angular observation); compare the quadratic
velocity cost in Al2.4.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Block

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open _root_.Set _root_.Filter World
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

sb_fix_matrix

open Graph (chamber)
open Slab

/-!
## Compact families of period slabs

We set up the estimates uniformly by working with a compact family — in our
application, the shifted geometries on later and later blocks, along with the
limit station. Here we establish regularity and some base identities for
the cone expansion; then we will use these to derive the needed
uniform estimates near the horizon.
-/

/-- Regularity and horizon properties for a family. -/
structure Family {ι : Type*} [TopologicalSpace ι]
    (s : ι → Slab) (T : ℝ) (γ : ι → V 3 → ℝ → V 3) : Prop where
  graph (i) : (s i).Graph T
  flow (i) : (s i).Flow T (γ i)
  met (i) : TendsCOn 1 (𝓝 i) (fun j => (s j).g) (s i).g (chamber (Icc 0 T))
  radius (i) : TendsCOn 2 (𝓝 i) (fun j => (s j).h.r) (s i).h.r (window T)
  vel (i) : TendsCOn 1 (𝓝 i) (fun j => (s j).v) (s i).v (window T)

/-- Linear error relative to the height derivative. -/
def Slab.lin (s : Slab) (q : ℝ × V 3) (v : V 4) (y : ℝ) : ℝ :=
  bil (s.g (s.P q y)) (s.k q y) v / s.c q - fderiv ℝ s.Y (s.P q y) v

/-- Quadratic cost. -/
def Slab.quad (s : Slab) (q : ℝ × V 3) (v : V 4) (y : ℝ) : ℝ :=
  bil (s.g (s.P q y)) v v / (2 * s.c q)

@[elab_without_expected_type]
lemma tendsBil {α : Type*} {l : Filter α}
    {g : α → ℝ → Mat 4 4} {v w : α → ℝ → V 4}
    {g₀ : ℝ → Mat 4 4} {v₀ w₀ : ℝ → V 4}
    (hg : TendsCAt 1 l g g₀ 0) (hv : TendsCAt 1 l v v₀ 0) (hw : TendsCAt 1 l w w₀ 0) :
    TendsCAt 1 l (fun a y => bil (g a y) (v a y) (w a y))
      (fun y => bil (g₀ y) (v₀ y) (w₀ y)) 0 :=
  (hv.clm dotProductB).clm_apply ((hg.clm mulVecB).clm_apply hw)

lemma null_form {g : Mat 4 4} (hg : (Cone.ofSlice g).Good)
    {D : V 4 →L[ℝ] ℝ} {v u : V 4} (hv : (Cone.ofSlice g).causal v)
    (hv0 : v 0 = 1)
    (hneg : ∀ w, (Cone.ofSlice g).causal w → D w ≤ 0)
    (hz : D v = 0) (hp : D u = 1) :
    0 < bil g v u ∧ ∀ w, bil g v w / bil g v u = D w := by
  let p : V 4 := fun i => D (Pi.single i 1)
  have h (w : V 4) : p ⬝ᵥ w = D w := by
    rw [dotProduct_comm]
    exact (clm_apply_eq_sum D w).symm
  have hv' : v ≠ 0 := by
    rintro rfl
    exact zero_ne_one hv0
  have hp' : p ≠ 0 := fun he => by
    rw [← h u, he, zero_dotProduct] at hp
    exact zero_ne_one hp
  have hn : (Cone.ofSlice g).mono (-p) := by
    intro w hw
    rw [neg_dotProduct, neg_nonneg, h]
    exact hneg w hw
  obtain ⟨r, hr, he⟩ := hg.eq_smul_lower hv hv' hn hp' ((h v).trans hz)
  have he' (w : V 4) : r * bil g v w = D w := by
    rw [← h, he, smul_dotProduct, ← bil_eq_dot hg.isSymm]
    rfl
  have heu := (he' u).trans hp
  have hc : 0 < bil g v u := pos_of_mul_pos_right (heu.symm ▸ zero_lt_one) hr.le
  refine ⟨hc, fun w => (div_eq_iff hc.ne').mpr ?_⟩
  rw [← he', mul_comm r, mul_assoc, heu, mul_one]

namespace Family

variable {ι : Type*} [TopologicalSpace ι]
  {s : ι → Slab} {T : ℝ} {γ : ι → V 3 → ℝ → V 3}
  (H : Family s T γ)
  {q : ℝ × V 3} {p : V 4}

include H

lemma reg (i) : (s i).h.Reg 2 (Icc 0 T) where
  pos {t x} ht hx := rim_pos.trans ((H.graph i).radius (t, x) ⟨ht, hx⟩).1
  cd {t x} ht hx := (H.radius i (t, x) ⟨ht, hx⟩).contDiffAt

lemma mem (i) (hq : q ∈ window T) : (s i).P q 0 ∈ chamber (Icc 0 T) :=
  ⟨hq.1, (H.graph i).base_mem hq⟩

lemma sliced (i) (hq : q ∈ window T) : Sliced ((s i).g ((s i).P q 0)) :=
  (H.graph i).sliced _ hq.1 (H.mem i hq).2

lemma dk (i) (hq : q ∈ window T) :
    fderiv ℝ (s i).Y ((s i).P q 0) ((s i).k q 0) = 0 :=
  ((H.flow i).dk (H.reg i) hq ((H.graph i).base_pos hq)).1

lemma null (i) (hq : q ∈ window T) :
    0 < (s i).c q ∧
    ∀ w, bil ((s i).g ((s i).P q 0)) ((s i).k q 0) w / (s i).c q =
      fderiv ℝ (s i).Y ((s i).P q 0) w := by
  have hg := H.graph i
  have hp := hg.base_pos hq
  refine null_form (H.sliced i hq).good (hg.causal q hq) rfl ?_
    (H.dk i hq) (dY_n (H.reg i) hq hp)
  intro w hw
  rw [fderiv_Y, neg_apply, neg_nonpos]
  exact hg.outflow hq.1 (neg_eq_zero.mp (Y_P hq.2 hp)) hw

lemma b_zero (i) (hq : q ∈ window T) : (s i).b q 0 = 0 := by
  rw [b, mul_comm 2, ← div_div, (H.null i hq).2, H.dk i hq, zero_div]

lemma lin_zero (i) (hq : q ∈ window T) (v) : (s i).lin q v 0 = 0 :=
  sub_eq_zero.mpr ((H.null i hq).2 v)

lemma tendsY (i) (ht : p 0 ∈ Icc 0 T) (hp : sp p ≠ 0) :
    TendsCAt 2 (𝓝 i) (fun j => (s j).Y) (s i).Y p := by
  have hsp : ContDiffAt ℝ 2 sp p :=
    ((txCLE 3).symm.contDiff.snd).contDiffAt
  have hr := H.radius i (RadGraph.base p) ⟨ht, rad_angle _⟩
  exact ((((contDiffAt_rad hp).comp p hsp).tendsCAt).sub
    ((RadGraph.cd_base hp).tendsCAt.andThen hr)).neg

section

variable {α : Type*} {l : Filter α} {i : ι} {j : α → ι} {Q : α → ℝ × V 3}
  (hq : q ∈ window T) (hj : Tendsto j l (𝓝 i)) (hQ : Tendsto Q l (𝓝 q))

include hq hj hQ

lemma tendsP :
    TendsCAt 1 l (fun a => (s (j a)).P (Q a)) ((s i).P q) 0 := by
  have hx := tendsCAt_const (n := 1) (x := (0 : ℝ)) hQ
  have hr := hx.andThen (((H.radius _ _ hq).reindex hj).of_le (by decide))
  exact (hx.fst.prodMk ((hr.sub tendsCAt_id).smul hx.snd)).post (txCLE 3).contDiff.contDiffAt

lemma tendsG :
    TendsCAt 1 l (fun a y => (s (j a)).g ((s (j a)).P (Q a) y))
      (fun y => (s i).g ((s i).P q y)) 0 :=
  (H.tendsP hq hj hQ).andThen ((H.met _ _ (H.mem _ hq)).reindex hj)

lemma tendsK :
    TendsCAt 1 l (fun a => (s (j a)).k (Q a)) ((s i).k q) 0 := by
  have hx := tendsCAt_const (n := 1) (x := (0 : ℝ)) hQ
  have hh := (H.radius _ _ hq).reindex hj
  have hv := hx.andThen ((H.vel _ _ hq).reindex hj)
  have h1 := tendsCAt_fixed (l := l) (n := 1) (x := (0 : ℝ)) (c := (1 : ℝ))
  have hd := (hx.andThen (hh.fderiv_right (by decide))).clm_apply (h1.prodMk hv)
  have hr := (hx.andThen (hh.of_le (by decide))).sub tendsCAt_id
  exact (h1.prodMk ((hd.smul hx.snd).add (hr.smul hv))).post (txCLE 3).contDiff.contDiffAt

lemma tendsC :
    Tendsto (fun a => (s (j a)).c (Q a)) l (𝓝 ((s i).c q)) := by
  have hg := (H.tendsG hq hj hQ).tendsto_apply tendsto_const_nhds
  have hk := (H.tendsK hq hj hQ).tendsto_apply tendsto_const_nhds
  have hn : Continuous n :=
    ((txCLE 3).continuous.comp ((continuous_const (y := 0)).prodMk continuous_snd)).neg
  exact hg.bil hk ((hn.tendsto q).comp hQ)

lemma tendsB :
    TendsCAt 1 l (fun a => (s (j a)).b (Q a)) ((s i).b q) 0 := by
  have hk := H.tendsK hq hj hQ
  exact (tendsBil (H.tendsG hq hj hQ) hk hk).div
    (tendsCAt_const ((H.tendsC hq hj hQ).const_mul 2))
    (mul_pos zero_lt_two (H.null i hq).1).ne'

lemma tendsLin {v : α → V 4} {w : V 4} (hv : Tendsto v l (𝓝 w)) :
    TendsCAt 1 l (fun a => (s (j a)).lin (Q a) (v a)) ((s i).lin q w) 0 := by
  have hy := H.tendsY i hq.1 (sp_ne hq.2 ((H.graph i).base_pos hq))
  have hd := (H.tendsP hq hj hQ).andThen ((hy.reindex hj).fderiv_right (by decide))
  have hw := tendsCAt_const (n := 1) (x := (0 : ℝ)) hv
  have hb := tendsBil (H.tendsG hq hj hQ) (H.tendsK hq hj hQ) hw
  exact (hb.div (tendsCAt_const (H.tendsC hq hj hQ)) (H.null i hq).1.ne').sub (hd.clm_apply hw)

lemma tendsQuad {v : α → V 4} {w : V 4} (hv : Tendsto v l (𝓝 w)) :
    TendsCAt 1 l (fun a => (s (j a)).quad (Q a) (v a)) ((s i).quad q w) 0 := by
  have hw := tendsCAt_const (n := 1) (x := (0 : ℝ)) hv
  exact (tendsBil (H.tendsG hq hj hQ) hw hw).div
    (tendsCAt_const ((H.tendsC hq hj hQ).const_mul 2))
    (mul_pos zero_lt_two (H.null i hq).1).ne'

lemma tendsCoeff :
    Tendsto (fun a => (s (j a)).coeff (Q a)) l (𝓝 ((s i).coeff q)) :=
  (((H.tendsB hq hj hQ).deriv_right (m := 0) (by decide)).tendsto_apply tendsto_const_nhds).neg

end

variable [CompactSpace ι]

lemma coeff_bound : ∃ C > 0, ∀ i q, q ∈ window T → |(s i).coeff q| ≤ C := by
  have hc : ContinuousOn (fun z => (s z.1).coeff z.2) (univ ×ˢ window T) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    exact H.tendsCoeff hz.2 (continuous_fst.tendsto z) (continuous_snd.tendsto z)
  obtain ⟨C, hC⟩ :=
    (isCompact_univ.prod (compact_window T)).exists_bound_of_continuousOn hc
  exact ⟨max 1 C, zero_lt_one.trans_le (le_max_left ..),
    fun i _ h => (hC (i, _) ⟨trivial, h⟩).trans (le_max_right ..)⟩

lemma rim_lt : ∀ᶠ y in 𝓝[≥] 0, ∀ i q, q ∈ window T → rim < (s i).h.r q - y := by
  suffices ∀ᶠ y in 𝓝 (0 : ℝ), ∀ z ∈ univ ×ˢ window T, rim < (s z.1).h.r z.2 - y from
    (this.mono fun _ h i q hq => h (i, q) ⟨trivial, hq⟩).filter_mono nhdsWithin_le_nhds
  apply (isCompact_univ.prod (compact_window T)).eventually_all
  rintro ⟨i, q⟩ ⟨-, hq⟩
  have hr := (H.radius i q hq).tendsto
  rw [← nhds_prod_eq] at hr
  exact ((hr.comp tendsto_snd).sub tendsto_fst).eventually
    (eventually_gt_nhds (by rw [sub_zero]; exact ((H.graph i).radius q hq).1))

lemma lip : ∃ C > 0, ∀ i q, q ∈ window T → ∀ r, r ∈ window T →
    dist ((s i).v q) ((s i).v r) ≤ C * dist q r := by
  suffices ∀ᶠ C in atTop, ∀ i ∈ univ, ∀ q ∈ window T, ∀ r ∈ window T,
      dist ((s i).v q) ((s i).v r) ≤ C * dist q r by
    obtain ⟨C, hC, h⟩ := ((eventually_gt_atTop 0).and this).exists
    exact ⟨C, hC, fun i => h i trivial⟩
  apply isCompact_univ.eventually_all
  intro i _
  have hl : LocallyLipschitzOn (window T) (s i).v := by
    intro q hq
    obtain ⟨K, t, ht, hv⟩ := (H.vel i _ hq).contDiffAt.exists_lipschitzOnWith
    exact ⟨K, t, nhdsWithin_le_nhds ht, hv⟩
  obtain ⟨K, hK⟩ := hl.exists_lipschitzOnWith_of_compact (compact_window T)
  have he := (H.vel i).eventually_dist_le (compact_window T) le_rfl zero_lt_one
  refine eventually_prod_iff.mpr
    ⟨_, eventually_ge_atTop ((K : ℝ) + 1), _, he, fun {_} hc {_} hj q hq r hr => ?_⟩
  refine (hj q hq r hr).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc dist_nonneg))
  rw [add_mul]
  exact add_le_add (hK.dist_le_mul q hq r hr) le_rfl

end Family

/-!
## Cone cost of angular deviations

We work with a compact family of slabs. The main estimate `Family.upperCone`
bounds height growth of a causal velocity by the coefficient from the
linearization at the horizon (with arbitrarily small slack), minus a
quadratic cost of deviating from the generator velocity. The accompanying
`Family.lowerCone` shows this growth can be achieved with arbitrarily small
loss by just keeping the angular velocity prescribed on the horizon.

Proof: write the cone quadratic form (divided by the positive scale 2c)
at velocity k + v, v spatial, as
`b + dY(k+v) + lin(v) + quad(v)`. Control each term uniformly by Taylor
or continuity in y, using compactness (including in v via homogeneity).
We get
* `b = -coeff * y + o(y)`,
* `lin(v) = O(y * ‖v‖)`,
* `quad` bounded above and below by positive multiples of `‖v‖²`.

The claims follow by elementary inequalities.
-/

/-! ### Uniform estimates from C¹ continuity -/

section

variable {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
  {f : X → ℝ → ℝ} (hf : ∀ x ∈ K, TendsCAt 1 (𝓝 x) f (f x) 0)

include hf

lemma contD (x) (hx : x ∈ K) : ContinuousAt (fun p => deriv (f p) 0) x :=
  ((hf x hx).deriv_right (m := 0) (by decide)).tendsto_apply tendsto_const_nhds

include hK

lemma approx {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[≥] 0, ∀ x ∈ K, |f x y - f x 0 - deriv (f x) 0 * y| ≤ ε * y := by
  rw [← (show insert (0 : ℝ) (Ioi 0) = Ici 0 from
    Set.ext fun _ => (or_congr eq_comm Iff.rfl).trans le_iff_eq_or_lt.symm),
    nhdsWithin_insert, eventually_sup, eventually_pure]
  constructor
  · intro x _
    rw [sub_self, mul_zero, sub_self, abs_zero, mul_zero]
  refine hK.eventually_all fun x hx => ?_
  let l := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x
  have ht : Tendsto Prod.fst l (𝓝[≠] 0) := tendsto_fst.mono_right (nhdsGT_le_nhdsNE 0)
  have hs : Tendsto (fun z => (f z.2 z.1 - f z.2 0) / z.1) l (𝓝 (deriv (f x) 0)) := by
    have := ((hf x hx).reindex tendsto_snd).tendsto_slope tendsto_const_nhds
      (tendsto_const_nhds (x := (1 : ℝ))) ht
    simpa only [smul_eq_mul, mul_one, zero_add, deriv, ← div_eq_inv_mul] using this
  have hd := hs.sub ((contD hf x hx).tendsto.comp tendsto_snd)
  rw [sub_self] at hd
  have he := hd.abs.eventually (eventually_le_nhds (by rw [abs_zero]; exact hε))
  have hy : ∀ᶠ z in l, 0 < z.1 := tendsto_fst.eventually self_mem_nhdsWithin
  filter_upwards [he, hy] with z hz hy
  rw [← div_le_iff₀ hy, ← abs_of_pos hy, ← abs_div, abs_of_pos hy, sub_div,
    mul_div_cancel_right₀ _ hy.ne']
  exact hz

lemma small (h0 : ∀ x ∈ K, f x 0 = 0) :
    ∃ C > 0, ∀ᶠ y in 𝓝[≥] 0, ∀ x ∈ K, |f x y| ≤ C * y := by
  have hc : ContinuousOn (fun p => deriv (f p) 0) K :=
    fun _ hx => (contD hf _ hx).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨1 + max C 0, add_pos_of_pos_of_nonneg zero_lt_one (le_max_right ..), ?_⟩
  filter_upwards [approx hK hf zero_lt_one, self_mem_nhdsWithin] with y h hy x hx
  have hz := h x hx
  rw [h0 x hx, sub_zero] at hz
  change 0 ≤ y at hy
  rw [add_mul, ← sub_add_cancel (f x y) (deriv (f x) 0 * y)]
  refine (abs_add_le _ _).trans (add_le_add hz ?_)
  rw [abs_mul, abs_of_nonneg hy]
  exact mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left ..)) hy

lemma bounds (hp : ∀ x ∈ K, 0 < f x 0) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ y in 𝓝[≥] 0, ∀ x ∈ K, f x y ∈ Icc c C := by
  have hc : ContinuousOn (fun x => f x 0) K := fun x hx =>
    ContinuousAt.continuousWithinAt ((hf x hx).tendsto_apply tendsto_const_nhds)
  obtain ⟨c, hc0, hc'⟩ := hK.exists_forall_le' hc hp
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨C', hC'⟩ := exists_gt (max C 0)
  refine ⟨c / 2, half_pos hc0, C', (le_max_right ..).trans_lt hC', ?_⟩
  refine (show ∀ᶠ y in 𝓝 0, ∀ x ∈ K, f x y ∈ Icc (c / 2) C' from ?_).filter_mono
    nhdsWithin_le_nhds
  refine hK.eventually_all fun x hx => ?_
  have hi : Icc (c / 2) C' ∈ 𝓝 (f x 0) :=
    Icc_mem_nhds ((half_lt_self hc0).trans_le (hc' x hx))
      ((le_abs_self _).trans_lt ((hC x hx).trans_lt ((le_max_left ..).trans_lt hC')))
  exact ((hf x hx).tendsto.comp (tendsto_snd.prodMk tendsto_fst)).eventually hi

end

/-! ### Coefficient bounds -/

def spatial : Set (V 4) := Metric.sphere 0 1 ∩ {v | v 0 = 0}

lemma compact_spatial : IsCompact spatial :=
  (isCompact_sphere _ _).inter_right (isClosed_eq (continuous_apply _) continuous_const)

lemma normalize (v : V 4) (hv : v 0 = 0) :
    ∃ w ∈ spatial, ‖v‖ • w = v := by
  rcases eq_or_ne v 0 with rfl | h
  · refine ⟨Pi.single 1 1, ⟨?_, ?_⟩, by rw [norm_zero, zero_smul]⟩
    · rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single, norm_one]
    · exact Pi.single_eq_of_ne (by decide) _
  · have hn := norm_ne_zero_iff.mpr h
    refine ⟨‖v‖⁻¹ • v, ⟨?_, ?_⟩, smul_inv_smul₀ hn _⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · change ‖v‖⁻¹ • v 0 = _
      rw [hv, smul_zero]

lemma lin_smul (s : Slab) (r) (q v y) :
    s.lin q (r • v) y = r * s.lin q v y := by
  rw [lin, lin, bil_smul_right, mul_div_assoc, map_smul, smul_eq_mul, ← mul_sub]

lemma quad_smul (s : Slab) (r : ℝ) (q v y) :
    s.quad q (r • v) y = s.quad q v y * r ^ 2 := by
  rw [quad, quad, bil_smul_smul, mul_div_assoc, mul_comm]

namespace Family

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
  {s : ι → Slab} {T : ℝ} {γ : ι → V 3 → ℝ → V 3}
  (H : Family s T γ)
  {q : ℝ × V 3} {p : V 4}

include H

lemma small_b {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[≥] 0, ∀ (i) (q), q ∈ window T →
      |(s i).b q y + (s i).coeff q * y| ≤ ε * y := by
  have hc := (isCompact_univ (X := ι)).prod (compact_window T)
  have ha := approx hc (f := fun z => (s z.1).b z.2)
    (fun z hz => H.tendsB hz.2 (continuous_fst.tendsto z) (continuous_snd.tendsto z)) hε
  filter_upwards [ha] with y h i q hq
  have h' : |(s i).b q y - (s i).b q 0 - deriv ((s i).b q) 0 * y| ≤ ε * y :=
    h (i, q) ⟨trivial, hq⟩
  rw [H.b_zero i hq, sub_zero] at h'
  rw [coeff, neg_mul]
  exact h'

lemma small_lin :
    ∃ B > 0, ∀ᶠ y in 𝓝[≥] 0, ∀ i q, q ∈ window T → ∀ v : V 4, v 0 = 0 →
      |(s i).lin q v y| ≤ B * y * ‖v‖ := by
  have hc := (isCompact_univ (X := ι)).prod ((compact_window T).prod compact_spatial)
  obtain ⟨B, hB, ha⟩ := small hc (f := fun z => (s z.1).lin z.2.1 z.2.2)
    (fun z hz => H.tendsLin hz.2.1 (continuous_fst.tendsto z)
      (continuous_snd.fst.tendsto z) (continuous_snd.snd.tendsto z))
    (fun z hz => H.lin_zero z.1 hz.2.1 z.2.2)
  refine ⟨B, hB, ?_⟩
  filter_upwards [ha] with y h i q hq v hv
  obtain ⟨w, hw, he⟩ := normalize v hv
  conv_lhs => rw [← he, lin_smul, abs_mul, abs_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right (h (i, q, w) ⟨trivial, hq, hw⟩) (norm_nonneg _)

lemma quad_bounds :
    ∃ c > 0, ∃ C > 0, ∀ᶠ y in 𝓝[≥] 0, ∀ i q, q ∈ window T → ∀ v : V 4, v 0 = 0 →
      (s i).quad q v y ∈ Icc (c * ‖v‖ ^ 2) (C * ‖v‖ ^ 2) := by
  have hs := (isCompact_univ (X := ι)).prod ((compact_window T).prod compact_spatial)
  have hp (i) (q) (hq : q ∈ window T) (v) (hv : v ∈ spatial) :
      0 < (s i).quad q v 0 := by
    have hv' := hv.1
    rw [Metric.mem_sphere, dist_zero_right] at hv'
    have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hv'.symm)
    exact div_pos ((H.sliced i hq).bil_pos hv.2 hn)
      (mul_pos zero_lt_two (H.null i hq).1)
  obtain ⟨c, hc, C, hC, ha⟩ := bounds hs (f := fun z => (s z.1).quad z.2.1 z.2.2)
    (fun z hz => H.tendsQuad hz.2.1 (continuous_fst.tendsto z)
      (continuous_snd.fst.tendsto z) (continuous_snd.snd.tendsto z))
    (fun z hz => hp z.1 z.2.1 hz.2.1 z.2.2 hz.2.2)
  refine ⟨c, hc, C, hC, ?_⟩
  filter_upwards [ha] with y h i q hq v hv
  obtain ⟨w, hw, he⟩ := normalize v hv
  have e : (s i).quad q v y = (s i).quad q w y * ‖v‖ ^ 2 :=
    (congrArg (fun e => (s i).quad q e y) he.symm).trans (quad_smul ..)
  have h' := h (i, q, w) ⟨trivial, hq, hw⟩
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right h'.1 (sq_nonneg _),
    mul_le_mul_of_nonneg_right h'.2 (sq_nonneg _)⟩

end Family

/-! ### Cone inequalities -/

/-- Absorb mixed term with a quadratic cost. -/
lemma absorb (B : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y r : ℝ, B * y * r ≤ K * y ^ 2 + c * r ^ 2 := by
  let t := B / (2 * c)
  have he : t * (2 * c) = B := div_mul_cancel₀ _ (mul_pos zero_lt_two hc).ne'
  refine ⟨c * t ^ 2, mul_nonneg hc.le (sq_nonneg _), fun y r => ?_⟩
  rw [← he]
  have h := mul_nonneg hc.le (sq_nonneg (t * y - r))
  linear_combination h

lemma small_sq (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[≥] 0, K * y ^ 2 ≤ ε * y := by
  have h : Tendsto (fun y => K * y) (𝓝[≥] 0) (𝓝 (K * 0)) :=
    (tendsto_id.const_mul K).mono_left nhdsWithin_le_nhds
  rw [mul_zero] at h
  filter_upwards [h.eventually (eventually_le_nhds hε), self_mem_nhdsWithin] with y hy hy'
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hy hy'

lemma finish_upper {b d l q ε c r α y : ℝ}
    (hb : -(ε / 2 * y) ≤ b + α * y)
    (hl : - (ε / 2 * y + c / 2 * r ^ 2) ≤ l)
    (hq : c * r ^ 2 ≤ q)
    (h : b + d + l + q ≤ 0) :
    d + c / 2 * r ^ 2 ≤ (α + ε) * y := by
  linear_combination h + hb + hl + hq

lemma finish_lower {b l q ε C B α y A r : ℝ}
    (hb : b + α * y ≤ ε / 2 * y)
    (hl : l ≤ B * y * r)
    (hq : q ≤ C * r ^ 2)
    (hr : r ≤ A * y)
    (hr' : 0 ≤ r)
    (hc : 0 < C)
    (hp : 0 ≤ B * y)
    (hs : (B * A + C * A ^ 2) * y ^ 2 ≤ ε / 2 * y) :
    b + (α - ε) * y + l + q ≤ 0 := by
  have hl' := hl.trans (mul_le_mul_of_nonneg_left hr hp)
  have hq' := hq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr' hr _) hc.le)
  linear_combination hb + hl' + hq' + hs

lemma expansion (a b d c h : ℝ) :
    ((a + b) + (b + d)) / (2 * c) =
      a / (2 * c) + h + (b / c - h) + d / (2 * c) := by
  rw [← div_div, ← div_div, ← div_div]
  ring

namespace Family

variable {ι : Type*} [TopologicalSpace ι]
  {s : ι → Slab} {T : ℝ} {γ : ι → V 3 → ℝ → V 3}
  (H : Family s T γ)
  {q : ℝ × V 3} {p : V 4}

include H

lemma causal_iff (i) (hq : q ∈ window T) {y : ℝ}
    (hy : 0 ≤ y) (hr : rim < (s i).h.r q - y) {v : V 4} (hv : v 0 = 0) :
    (Cone.ofSlice ((s i).g ((s i).P q y))).causal ((s i).k q y + v) ↔
    (s i).b q y + fderiv ℝ (s i).Y ((s i).P q y) ((s i).k q y + v) +
      (s i).lin q v y + (s i).quad q v y ≤ 0 := by
  have hg := H.graph i
  have hs := hg.sliced _ hq.1 (hg.mem hq hy hr)
  have hc := mul_pos zero_lt_two (H.null i hq).1
  have he (d) : d ≤ 0 ↔ d / (2 * (s i).c q) ≤ 0 := by rw [div_le_iff₀ hc, zero_mul]
  have hd := ((H.flow i).dk (H.reg i) hq (rim_pos.trans hr)).1
  rw [hs.causal_iff, Pi.add_apply, time_k, hv, add_zero, and_iff_left zero_le_one,
    he, bil_add_left, bil_add_right, bil_add_right,
    hs.isSymm.bil_comm v ((s i).k q y), map_add, hd, zero_add,
    expansion _ _ _ _ (fderiv ℝ (s i).Y ((s i).P q y) v)]
  rfl

variable [CompactSpace ι]

lemma upperCone {ε : ℝ} (hε : 0 < ε) :
    ∃ a > 0, ∀ᶠ y in 𝓝[≥] 0, ∀ i q, q ∈ window T →
      ∀ w : V 4, w 0 = 1 → (Cone.ofSlice ((s i).g ((s i).P q y))).causal w →
        fderiv ℝ (s i).Y ((s i).P q y) w + a * ‖w - (s i).k q y‖ ^ 2 ≤
          ((s i).coeff q + ε) * y := by
  obtain ⟨c, hc, C, -, hq⟩ := H.quad_bounds
  obtain ⟨B, -, hl⟩ := H.small_lin
  obtain ⟨K, -, hK⟩ := absorb B (half_pos hc)
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [self_mem_nhdsWithin, H.rim_lt, H.small_b (half_pos hε), hl, hq,
    small_sq K (half_pos hε)] with y hy hr hb hl' hq' hs i q h w hw hw'
  let v := w - (s i).k q y
  have hv : v 0 = 0 := sub_eq_zero.mpr hw
  have he : (s i).k q y + v = w := add_sub_cancel _ _
  rw [← he] at hw'
  have hm := (H.causal_iff i h hy (hr i q h) hv).mp hw'
  rw [he] at hm
  refine finish_upper (abs_le.mp (hb i q h)).1 ?_ (hq' i q h v hv).1 hm
  have hp := (hl' i q h v hv).trans ((hK y ‖v‖).trans (add_le_add hs le_rfl))
  exact (abs_le.mp hp).1

lemma lowerCone {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[≥] 0, ∀ i q, q ∈ window T →
      (Cone.ofSlice ((s i).g ((s i).P q y))).causal
        ((s i).k q y + (((s i).coeff q - ε) * y) • n q) := by
  obtain ⟨D, -, hD⟩ := H.coeff_bound
  obtain ⟨_, -, C, hC, hq⟩ := H.quad_bounds
  obtain ⟨B, hB, hl⟩ := H.small_lin
  let A := D + ε
  filter_upwards [self_mem_nhdsWithin, H.rim_lt, H.small_b (half_pos hε), hl, hq,
    small_sq (B * A + C * A ^ 2) (half_pos hε)] with y hy hr hb hl' hq' hs i q h
  change 0 ≤ y at hy
  let v := (((s i).coeff q - ε) * y) • n q
  have hv : v 0 = 0 := by unfold v; rw [Pi.smul_apply, time_n, smul_zero]
  have hp := rim_pos.trans (hr i q h)
  refine (H.causal_iff i h hy (hr i q h) hv).mpr ?_
  have hvd : fderiv ℝ (s i).Y ((s i).P q y) v = ((s i).coeff q - ε) * y := by
    unfold v
    rw [map_smul, dY_n (H.reg i) h hp, smul_eq_mul, mul_one]
  rw [map_add, ((H.flow i).dk (H.reg i) h hp).1, zero_add, hvd]
  refine finish_lower (abs_le.mp (hb i q h)).2 (abs_le.mp (hl' i q h v hv)).2
    (hq' i q h v hv).2 ?_ (norm_nonneg _) hC (mul_nonneg hB.le hy) hs
  unfold v
  rw [norm_smul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_n_le h.2)).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy]
  exact mul_le_mul_of_nonneg_right
    ((abs_sub _ _).trans (add_le_add (hD i q h) (abs_of_pos hε).le)) hy

end Family

/-!
## Angular barrier

Consider a causal path starting over angle x, and track its error relative
to the horizon generator over x. For height y and squared angular error D,
compare by a barrier

  exp(-f(t)) * (y + exp(-L t) * D),

where f integrates the instantaneous generator growth plus desired slack.
This barrier is nonincreasing through the tube. Indeed differentiating:
* The velocity error contributes a negative square via height.
* D grows at worst exponentially, with forcing paid by said square.
* Large L thus suffices if the local growth coefficient is close to the one
  on the generator. This holds whenever D is small. For D far from zero we
  do not need such closeness as height itself is uniformly small.
-/

def weight (L t : ℝ) := Real.exp (-L * t)

def D (z : ℝ → V 3) (p : V 4) := rad (A p - z (p 0)) ^ 2

def barrier (s : Slab) (z : ℝ → V 3) (L : ℝ) (f : ℝ → ℝ) (p : V 4) :=
  Real.exp (-f (p 0)) * (s.Y p + weight L (p 0) * D z p)

lemma nz {v : V 3} (hv : v ∈ annulus) : v ≠ 0 :=
  rad_pos_iff.mp (rim_pos.trans_le hv.1)

lemma cd_time (p : V 4) :
    ContDiffAt ℝ 1 (fun q : V 4 => q 0) p :=
  (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).contDiff.contDiffAt

lemma dtime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {p : V 4} {b : E} (hf : HasDerivAt f b (p 0)) {w : V 4} (hw : w 0 = 1) :
    fderiv ℝ (fun q : V 4 => f (q 0)) p w = b := by
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  change fderiv ℝ (f ∘ L) p w = b
  rw [(hf.hasFDerivAt.comp p L.hasFDerivAt).fderiv]
  change w 0 • b = _
  rw [hw, one_smul]

section
variable {p w : V 4} {z : ℝ → V 3} {v : V 3}

lemma cdD (hp : sp p ≠ 0) (hz : ContDiffAt ℝ 1 z (p 0)) :
    ContDiffAt ℝ 1 (D z) p :=
  contDiff_sq_rad.contDiffAt.comp _ ((cd_A hp).sub (hz.comp p (cd_time p)))

lemma dD (hp : sp p ≠ 0) (hw : w 0 = 1) (hz : HasDerivAt z v (p 0)) :
    fderiv ℝ (D z) p w =
      2 * ((A p - z (p 0)) ⬝ᵥ (fderiv ℝ A p w - v)) := by
  have h1 := (cd_A hp).differentiableAt one_ne_zero
  have h2 : DifferentiableAt ℝ (fun q : V 4 => z (q 0)) p :=
    hz.differentiableAt.comp p ((cd_time p).differentiableAt one_ne_zero)
  unfold D
  rw [fderiv_fun_comp p
      (contDiff_sq_rad.contDiffAt.differentiableAt one_ne_zero) (h1.fun_sub h2),
    ContinuousLinearMap.comp_apply, fderiv_sq_rad, fderiv_fun_sub h1 h2,
    sub_apply, dtime hz hw]

lemma dbarrier {s : Slab} {f : ℝ → ℝ} {b L : ℝ}
    (hf : HasDerivAt f b (p 0)) (hw : w 0 = 1)
    (hy : DifferentiableAt ℝ s.Y p) (hd : DifferentiableAt ℝ (D z) p) :
    fderiv ℝ (barrier s z L f) p w =
      Real.exp (-f (p 0)) *
        (fderiv ℝ s.Y p w - b * s.Y p +
          weight L (p 0) * (fderiv ℝ (D z) p w - (L + b) * D z p)) := by
  have ht := (cd_time p).differentiableAt one_ne_zero
  have h := hf.fun_neg.exp
  have hl : HasDerivAt (weight L) (weight L (p 0) * -L) (p 0) := by
    unfold weight
    simpa only [mul_one] using ((hasDerivAt_id' (p 0)).const_mul (-L)).exp
  have hb : DifferentiableAt ℝ (fun q : V 4 => Real.exp (-f (q 0))) p :=
    (h.differentiableAt.comp p ht :)
  have hc : DifferentiableAt ℝ (fun q : V 4 => weight L (q 0)) p :=
    (hl.differentiableAt.comp p ht :)
  unfold barrier
  rw [fderiv_fun_mul hb (hy.fun_add (hc.fun_mul hd)), fderiv_fun_add hy (hc.fun_mul hd),
    fderiv_fun_mul hc hd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [dtime h hw, dtime hl hw]
  ring

end

lemma bound_A (T : ℝ) :
    ∃ B : ℝ, ∀ p ∈ chamber (Icc 0 T), ∀ w, ‖fderiv ℝ A p w‖ ≤ B * ‖w‖ := by
  have hk : IsCompact (chamber (Icc 0 T)) :=
    (txCLE 3).symm.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_annulus)
  have hc : ContinuousOn (fderiv ℝ A) (chamber (Icc 0 T)) := fun _ hp =>
    ((cd_A (nz hp.2)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn hc
  exact ⟨B, fun _ hp w =>
    (ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right (hB _ hp) (norm_nonneg _))⟩

/-- Angular error tradeoff, r representing the velocity error. -/
lemma tradeoff (B C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, ∀ (r : ℝ) (d u : V 3), ‖u‖ ≤ B * r + C * rad d →
      2 * (d ⬝ᵥ u) ≤ K * rad d ^ 2 + a * r ^ 2 := by
  let m := √((3 : ℕ) : ℝ)
  obtain ⟨K, -, hk⟩ := absorb (2 * m * B) ha
  refine ⟨K + 2 * m * C, fun r d u hu => ?_⟩
  have h : rad u ≤ m * (B * r + C * rad d) :=
    (rad_le u).trans (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _))
  have h' := (dotProduct_le d u).trans (mul_le_mul_of_nonneg_left h (rad_nonneg d))
  linear_combination 2 * h' + hk (rad d) r

lemma combine {K a L r y d dy dd α β η l : ℝ}
    (ha : 0 < a) (hd : 0 ≤ d) (hl : 0 < l) (hl' : l ≤ 1)
    (hy : dy + a * r ^ 2 ≤ (α + η / 2) * y)
    (hd' : dd ≤ K * d + a * r ^ 2)
    (hL : K + 1 ≤ L + (β + η))
    (h : (α - β - η / 2) * y ≤ l * d) :
    dy - (β + η) * y + l * (dd - (L + (β + η)) * d) ≤ 0 := by
  have hc := mul_le_mul_of_nonneg_right hl' (mul_nonneg ha.le (sq_nonneg r))
  have hb := mul_le_mul_of_nonneg_right hL hd
  linear_combination hy + l * hd' + l * hb + h + hc

namespace Family

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
  {s : ι → Slab} {T : ℝ} {γ : ι → V 3 → ℝ → V 3}
  (H : Family s T γ)

include H

lemma angular {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, ∀ (i) (x), rad x = 1 → ∀ p ∈ chamber (Icc 0 T), ∀ w : V 4, w 0 = 1 →
      fderiv ℝ (D (γ i x)) p w ≤
        K * D (γ i x) p + a * ‖w - (s i).k (p 0, A p) ((s i).Y p)‖ ^ 2 := by
  obtain ⟨B, hB⟩ := bound_A T
  obtain ⟨C, hC, hl⟩ := H.lip
  obtain ⟨K, hK⟩ := tradeoff B C ha
  refine ⟨K, fun i x hx p hp w hw => ?_⟩
  let q := (p 0, A p)
  let r := (p 0, γ i x (p 0))
  let y := (s i).Y p
  let e := w - (s i).k q y
  have hq : q ∈ window T := ⟨hp.1, rad_angle _⟩
  have hr : r ∈ window T := ⟨hp.1, (H.flow i).rad_eq hx hp.1⟩
  have hy : 0 < (s i).h.r q - y := by
    change 0 < _ - - (rad (sp p) - (s i).h.r q)
    rw [neg_sub, sub_sub_cancel]
    exact rad_pos_iff.mpr (nz hp.2)
  have hP : (s i).P q y = p := point_neg_gap ..
  have hd := ((H.flow i).dk (H.reg i) hq hy).2
  rw [hP] at hd
  rw [dD (nz hp.2) hw ((H.flow i).deriv _ hx _ hp.1)]
  refine hK ‖e‖ _ _ ?_
  have hd' : dist q r ≤ rad (q.2 - r.2) := by
    rw [Prod.dist_eq, show q.1 = r.1 from rfl, dist_self, max_eq_right dist_nonneg,
      dist_eq_norm_sub]
    exact norm_le_rad _
  rw [← dist_eq_norm_sub]
  refine (dist_triangle _ ((s i).v q) ((s i).v r)).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm_sub, ← hd, ← map_sub]
    exact hB _ hp e
  · exact (hl i q hq r hr).trans (mul_le_mul_of_nonneg_left hd' hC.le)

/-- Uniform smallness compared to D, using slack at coincidence. -/
lemma slack (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝[≥] 0, ∀ i q, q ∈ window T → ∀ z, rad z = 1 →
      ((s i).coeff q - (s i).coeff (q.1, z) - η) * y ≤
        weight L q.1 * rad (q.2 - z) ^ 2 := by
  let K : Set (ι × (ℝ × V 3) × V 3) := univ ×ˢ window T ×ˢ {x | rad x = 1}
  suffices ∀ᶠ y in 𝓝[≥] 0, ∀ p ∈ K,
      ((s p.1).coeff p.2.1 - (s p.1).coeff (p.2.1.1, p.2.2) - η) * y ≤
        weight L p.2.1.1 * rad (p.2.1.2 - p.2.2) ^ 2 from
    this.mono fun _ h i q hq z hz => h (i, q, z) ⟨trivial, hq, hz⟩
  have hk : IsCompact K :=
    isCompact_univ.prod ((compact_window T).prod (isCompact_rad_eq _))
  apply hk.eventually_all
  rintro ⟨i, q, z⟩ ⟨-, hq, hz⟩
  let l := 𝓝[≥] (0 : ℝ) ×ˢ 𝓝 (i, q, z)
  have hs : Tendsto Prod.snd l (𝓝 (i, q, z)) := tendsto_snd
  simp only [nhds_prod_eq] at hs
  have hr : (q.1, z) ∈ window T := ⟨hq.1, hz⟩
  have ht := hs.snd.fst.fst_nhds
  have hb := H.tendsCoeff hr hs.fst (ht.prodMk_nhds hs.snd.snd)
  have hc := ((H.tendsCoeff hq hs.fst hs.snd.fst).sub hb).sub_const η
  rcases eq_or_ne q.2 z with rfl | he
  · have := hc.eventually (eventually_le_nhds
      (show (s i).coeff q - (s i).coeff q - η < 0 by rw [sub_self]; exact sub_neg.mpr hη))
    have hy : ∀ᶠ a in l, 0 ≤ a.1 := tendsto_fst.eventually self_mem_nhdsWithin
    filter_upwards [this, hy] with a ha ha'
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg ha ha')
      (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  · have hy : Tendsto Prod.fst l (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
    have hd := (continuous_rad.tendsto _).comp (hs.snd.fst.snd_nhds.sub hs.snd.snd)
    have h := ((ht.const_mul (-L)).rexp.mul (hd.pow 2)).sub (hc.mul hy)
    refine (h.eventually (eventually_ge_nhds ?_)).mono fun _ ha => sub_nonneg.mp ha
    rw [mul_zero, sub_zero]
    exact mul_pos (Real.exp_pos _) (pow_pos (rad_pos_iff.mpr (sub_ne_zero.mpr he)) _)

end Family

lemma test {g : V 4 → Mat 4 4} {p : V 4} (hg : Sliced (g p))
    {w : V 4 → ℝ} (hc : ContDiffAt ℝ 1 w p)
    (hd : ∀ v : V 4, v 0 = 1 → (Cone.ofSlice (g p)).causal v →
      fderiv ℝ w p v ≤ 0) :
    (Lor.ofSlice g).WTimeAt (-w) p := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr hc.neg, ?_⟩
  intro v hv
  rw [jac_mulVec]
  change 0 ≤ fderiv ℝ (-w) p v
  rw [fderiv_neg, neg_apply, neg_nonneg]
  rcases eq_or_ne v 0 with rfl|he
  · exact (map_zero _).le
  · have hp := hg.causal_pos hv he
    have h := hd _ (inv_mul_cancel₀ hp.ne') (Cone.causal.smul hv (inv_pos.mpr hp).le)
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hp, mul_zero] at h
    exact h

def Slab.tube (s : Slab) (T δ : ℝ) : Set (V 4) :=
  {p ∈ chamber (Icc 0 T) | s.Y p ∈ Icc 0 δ}

namespace Family

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
  {s : ι → Slab} {T : ℝ} {γ : ι → V 3 → ℝ → V 3}
  (H : Family s T γ)

include H

lemma test_barrier {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, ∃ δ > 0, ∀ i x, rad x = 1 → ∀ f : ℝ → ℝ, ContDiff ℝ 1 f →
      (∀ t ∈ Icc 0 T, HasDerivAt f ((s i).coeff (t, γ i x t) + η) t) →
      ∀ p ∈ (s i).tube T δ,
      (Lor.ofSlice (s i).g).WTimeAt (-barrier (s i) (γ i x) L f) p := by
  obtain ⟨a, ha, hc⟩ := H.upperCone (half_pos hη)
  obtain ⟨K, hd⟩ := H.angular ha
  obtain ⟨B, -, hB⟩ := H.coeff_bound
  let L := max 0 (K + 1 + B)
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (hc.and (H.slack L (half_pos hη)))
  refine ⟨L, δ, hδ, fun i x hx f hf hf' p hp => ?_⟩
  have ht := hp.1.1
  have hn := nz hp.1.2
  have hy : ContDiffAt ℝ 1 (s i).Y p := (cd_Y (H.reg i) ht hn).of_le (by decide)
  have hD := cdD hn ((H.flow i).cd _ hx _ ht)
  refine test ((H.graph i).sliced p ht hp.1.2) ?_ ?_
  · exact (hf.contDiffAt.comp p (cd_time p)).neg.exp.mul
      (hy.add ((contDiffAt_const.mul (cd_time p)).exp.mul hD))
  intro w hw hw'
  rw [dbarrier (hf' _ ht) hw (hy.differentiableAt one_ne_zero)
    (hD.differentiableAt one_ne_zero)]
  have hq : (p 0, A p) ∈ window T := ⟨ht, rad_angle _⟩
  have hP : (s i).P (p 0, A p) ((s i).Y p) = p := point_neg_gap ..
  have h1 := (h hp.2).1 i _ hq w hw
  rw [hP] at h1
  have hz := (H.flow i).rad_eq hx ht
  have h2 := (h hp.2).2 i _ hq _ hz
  refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (combine ha (sq_nonneg _) (Real.exp_pos _) ?_ (h1 hw') (hd i x hx p hp.1 w hw) ?_ h2)
  · exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_left ..)) ht.1)
  · have hb := (abs_le.mp (hB i (p 0, _) ⟨ht, hz⟩)).1
    suffices K + 1 ≤ L + -B from this.trans
      (add_le_add le_rfl <| hb.trans (le_add_of_nonneg_right hη.le))
    exact le_sub_iff_add_le.mpr (le_max_right ..)

end Family

lemma primitive {T : ℝ} (hT : 0 < T)
    {a : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 T)) (ε : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ (∀ t ∈ Icc 0 T, HasDerivAt f (a t + ε / T) t) ∧
      f 0 = 0 ∧ f T = (∫ t in (0 : ℝ)..T, a t) + ε := by
  let b (t : ℝ) := a (max 0 (min t T))
  have hb : Continuous b := ha.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
    (fun _ => ⟨le_max_left .., max_le hT.le (min_le_right ..)⟩)
  have he : EqOn b a (Icc 0 T) := fun t ht => by
    unfold b; rw [min_eq_left ht.2, max_eq_right ht.1]
  let f (t : ℝ) := (∫ u in (0 : ℝ)..t, b u) + ε / T * t
  have hd (t) : HasDerivAt f (b t + ε / T) t := by
    have h := ((hasDerivAt_id' t).const_mul (ε / T))
    rw [mul_one] at h
    exact (hb.integral_hasStrictDerivAt 0 t).hasDerivAt.add h
  refine ⟨f, contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩, ?_, ?_, ?_⟩
  · rw [show deriv f = fun t => b t + ε / T from funext fun t => (hd t).deriv]
    exact hb.add continuous_const
  · intro t ht; rw [← he ht]; exact hd t
  · unfold f; rw [intervalIntegral.integral_same, mul_zero, add_zero]
  · have h : EqOn b a (uIcc 0 T) := by rw [uIcc_of_le hT.le]; exact he
    unfold f
    rw [intervalIntegral.integral_congr h, div_mul_cancel₀ _ hT.ne']

def Slab.logRate (s : Slab) (T : ℝ) (z : ℝ → V 3) : ℝ :=
  ∫ t in (0 : ℝ)..T, s.coeff (t, z t)

namespace Family

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
  {s : ι → Slab} {T : ℝ} {γ : ι → V 3 → ℝ → V 3}
  (H : Family s T γ)

include H

lemma logRate_bound (hT : 0 < T) :
    ∃ B, ∀ i x, rad x = 1 → (s i).logRate T (γ i x) ≤ B := by
  obtain ⟨C, -, hC⟩ := H.coeff_bound
  refine ⟨C * |T - 0|, fun i x hx => (le_abs_self _).trans ?_⟩
  rw [← Real.norm_eq_abs, logRate]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [uIoc_of_le hT.le] at ht
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  exact hC _ _ ⟨ht', (H.flow i).rad_eq hx ht'⟩

lemma upper (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ C > 0, ∀ i (p q : V 4), p 0 = 0 → q 0 = T →
      (Lor.ofSlice (s i).g).Causal ((s i).tube T δ) p q →
      (s i).Y q ≤ (s i).Y p * Real.exp ((s i).logRate T (γ i (A p)) + ε) ∧
      dist (γ i (A p) T) (A q) ^ 2 ≤ C * (s i).Y p := by
  obtain ⟨L, δ, hδ, ht⟩ := H.test_barrier (div_pos hε hT)
  obtain ⟨B, hB⟩ := H.logRate_bound hT
  have hw : 0 < weight L T := Real.exp_pos _
  refine ⟨δ, hδ, (weight L T)⁻¹ * Real.exp (B + ε),
    mul_pos (inv_pos.mpr hw) (Real.exp_pos _), ?_⟩
  intro i p q hp hq hpath
  have hx : rad (A p) = 1 := rad_angle _
  let z := γ i (A p)
  have hc : ContinuousOn (fun t => (s i).coeff (t, z t)) (Icc 0 T) := by
    intro t ht'
    apply ContinuousAt.continuousWithinAt
    have hz : ContinuousAt z t := ((H.flow i).cd _ hx _ ht').continuousAt
    exact H.tendsCoeff ⟨ht', (H.flow i).rad_eq hx ht'⟩ tendsto_const_nhds
      (tendsto_id.prodMk_nhds hz)
  obtain ⟨f, hf, hd, hf0, hfT⟩ := primitive hT hc ε
  have hle := neg_le_neg_iff.mp (hpath.test_le (ht _ _ hx f hf hd))
  have h0 : D z p = 0 := by
    rw [D, hp, show z 0 = A p from (H.flow i).initial _ hx, sub_self, rad_zero, sq, mul_zero]
  change barrier (s i) z L f q ≤ barrier (s i) z L f p at hle
  rw [barrier, barrier, h0, hp, hf0, neg_zero, Real.exp_zero, mul_zero, add_zero, one_mul,
    hq, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hle
  change f T = (s i).logRate T _ + ε at hfT
  rw [hfT] at hle
  constructor
  · rw [mul_comm]
    exact (le_add_of_nonneg_right (mul_nonneg hw.le (sq_nonneg _))).trans hle
  · rw [mul_assoc, le_inv_mul_iff₀ hw]
    have h : dist (z T) (A q) ^ 2 ≤ D z q := by
      rw [D, hq, dist_comm, dist_eq_norm_sub]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_rad _) _
    refine (mul_le_mul_of_nonneg_left h hw.le).trans ?_
    refine ((le_add_of_nonneg_left hpath.right_mem.2.1).trans hle).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (add_le_add (hB _ _ hx) le_rfl)) hpath.left_mem.2.1

end Family

/-!
## Period transfer for actual chamber

We apply the barrier estimates to a compact family of slabs:
* For each n, translate the actual (normalized) chamber to run between
  seams n+1 and n. Transport the null horizon and its generator flow.
* Compactify by including the limiting slab, with convergence through the
  needed orders. By spherical ODE theory the generator flows also converge,
  giving convergence of the growth integrals.
-/

open SmoothBranching.Graph Slab.Graph Graph.HJ SphereField Slab

/-! ### Compactification and continuous dependence -/

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma eventually_enat {X : Type*} {P : ℕ∞ × X → Prop} {l : Filter X}
    (h : ∀ᶠ z in (atTop : Filter ℕ) ×ˢ l, P (z.1, z.2))
    (ht : ∀ᶠ x in l, P (⊤, x)) :
    ∀ᶠ z in 𝓝 ⊤ ×ˢ l, P z := by
  obtain ⟨_, hn, _, hx, hp⟩ := eventually_prod_iff.mp h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hn
  refine eventually_prod_iff.mpr
    ⟨_, eventually_ge_nhds (WithTop.coe_lt_top N), _, hx.and ht, ?_⟩
  rintro (_|n) hn' x ⟨hx', ht'⟩
  · exact ht'
  · exact hp (hN _ (WithTop.coe_le_coe.mp hn')) hx'

lemma compactify {k : ℕ∞ω} {f : ℕ∞ → E → F} {x : E}
    (hc : ∀ n : ℕ, ContDiffAt ℝ k (f n) x)
    (h : TendsCAt k atTop (fun n : ℕ => f n) (f ⊤) x)
    (i : ℕ∞) : TendsCAt k (𝓝 i) f (f i) x := by
  cases i with
  | top =>
    refine ⟨h.contDiffAt, fun hk hk' => eventually_enat (h.eventually_contDiffAt hk hk')
      ((h.contDiffAt.of_le hk).eventually hk'), fun j hj s hs => ?_⟩
    exact eventually_enat ((h.tendsto_jet j hj) hs)
      ((h.contDiffAt.continuousAt_iteratedFDeriv hj) hs)
  | coe n =>
    rw [ENat.nhds_natCast]
    refine (hc n).tendsCAt.congr ?_ (Eventually.of_forall fun _ => rfl)
    have he : ∀ᶠ i in pure (n : ℕ∞), (n : ℕ∞) = i := eventually_pure.mpr rfl
    exact (tendsto_fst.eventually he).mono fun z hz => congrArg (fun i => f i z.2) hz

end

def tracks (s : Slab) (x : V 3) (t : ℝ) := φ s.v (t, x)

def Regular (s : Slab) (T : ℝ) : Prop :=
  ∃ I : Set ℝ, IsOpen I ∧ Icc 0 T ⊆ I ∧ SphereField.Good s.v 1 I

lemma Regular.flow {s : Slab} {T : ℝ} (hv : Regular s T) : s.Flow T (tracks s) := by
  obtain ⟨_, ho, hi, h⟩ := hv
  refine ⟨fun _ hx _ ht => (ho.eventually_mem (hi ht)).mono fun _ hu => h.rad_φ hu hx,
    fun x hx t ht => ?_, fun _ hx _ ht => h.hasDerivAt_φ (hi ht) hx, fun _ _ => φ_zero ..,
    fun _ hq => ⟨_, h.rad_label (hi hq.1) hq.2, h.φ_label (hi hq.1) hq.2⟩⟩
  exact ((h.cd_φ (hi ht) hx).comp t (f := fun u => (u, x))
    (contDiffAt_id.prodMk contDiffAt_const))

section
variable {s : ℕ∞ → Slab} {T : ℝ}
  (H : Family s T (fun i => tracks (s i))) (hv : ∀ i, Regular (s i) T)

include H hv

variable {α : Type*} {l : Filter α} {i : ℕ∞} {x : V 3}
  {j : α → ℕ∞} {X : α → V 3}

lemma tracks_limit (hx : rad x = 1)
    (hj : Tendsto j l (𝓝 i)) (hX : Tendsto X l (𝓝 x))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun a => tracks (s (j a)) (X a) t) l (𝓝 (tracks (s i) x t)) := by
  obtain ⟨_, -, hi, hg⟩ := hv i
  have hl := hg.lives hg.zero_mem (hi ht) hx
  have hc (u) (hu : u ∈ uIcc 0 t) :
      TendsCAt 1 l (fun a => (s (j a)).v) (s i).v (u, tracks (s i) x u) := by
    rw [uIcc_of_le ht.1] at hu
    have hu' : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
    exact (H.vel i (u, tracks (s i) x u) ⟨hu', (H.flow i).rad_eq hx hu'⟩).reindex hj
  have hb : ∀ᶠ a in l, (odeC (s (j a)).v).Good := Eventually.of_forall fun _ => odeC_good _
  unfold odeC at hb hl
  have ht' := (odeC_good (s i).v).tendsCAt_flowMap hl hb le_rfl (by decide)
    (fun u hu => (hc u hu).eventually_contDiffAt le_rfl (by decide)) hc
  have := ht'.1.tendsto_apply
    (tendsto_const_nhds.prodMk_nhds (hX.prodMk_nhds tendsto_const_nhds))
  exact this

lemma rate_limit (hT : 0 < T) (hx : rad x = 1) [l.IsCountablyGenerated]
    (hj : Tendsto j l (𝓝 i)) (hX : Tendsto X l (𝓝[{x | rad x = 1}] x)) :
    Tendsto (fun a => (s (j a)).logRate T (tracks (s (j a)) (X a))) l
      (𝓝 ((s i).logRate T (tracks (s i) x))) := by
  have he : ∀ᶠ a in l, rad (X a) = 1 := hX.eventually self_mem_nhdsWithin
  have hi : uIoc 0 T ⊆ Icc 0 T := by rw [uIoc_of_le hT.le]; exact Ioc_subset_Icc_self
  obtain ⟨C, -, hc⟩ := H.coeff_bound
  unfold logRate
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => C) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [he] with a ha
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have hz := ((H.flow (j a)).cd _ ha _ (hi ht)).continuousAt
    exact H.tendsCoeff ⟨hi ht, (H.flow _).rad_eq ha (hi ht)⟩ tendsto_const_nhds
      (tendsto_id.prodMk_nhds hz)
  · filter_upwards [he] with a ha
    exact Eventually.of_forall fun _ ht => hc _ _ ⟨hi ht, (H.flow _).rad_eq ha (hi ht)⟩
  · exact Eventually.of_forall fun _ ht =>
      H.tendsCoeff ⟨hi ht, (H.flow _).rad_eq hx (hi ht)⟩ hj
        (tendsto_const_nhds.prodMk_nhds <| tracks_limit H hv hx hj
          (hX.mono_right nhdsWithin_le_nhds) (hi ht))

end

/-! ### Translating one slab -/

def tr (a : ℝ) (p : V 4) := tx (a + p 0) (sp p)

lemma tr_time (a p) : tr a p 0 = a + p 0 := rfl
lemma tr_sp (a p) : sp (tr a p) = sp p := sp_tx ..

lemma tr_cancel (a p) : tr a (tr (-a) p) = p := by
  rw [tr, tr_sp, tr_time, ← add_assoc, add_neg_cancel, zero_add, tx_sp]

lemma tr_add (a : ℝ) : tr a = fun p => tx a 0 + p := by
  funext p
  conv_rhs => rw [← tx_sp p]
  change txCLE 3 (_, _) = txCLE 3 (a, 0) + txCLE 3 (_, _)
  rw [← map_add, Prod.mk_add_mk, zero_add]

lemma cd_tr (a) : ContDiff ℝ 1 (tr a) := by
  rw [tr_add]
  exact contDiff_const.add contDiff_id

def slide (a : ℝ) (s : Slab) : Slab where
  g p := s.g (tr a p)
  h := ⟨shift a s.h.r⟩
  v := shift a s.v

lemma slide_gap (a s p) : (slide a s).h.gap p = s.h.gap (tr a p) := by
  simp only [RadGraph.gap, RadGraph.base, tr_time, tr_sp]
  rfl

lemma slide_dgap (a s p) :
    fderiv ℝ (slide a s).h.gap p = fderiv ℝ s.h.gap (tr a p) := by
  rw [funext (slide_gap a s), tr_add, fderiv_comp_add_left]

lemma slide_P (a s q y) :
    tr a ((slide a s).P q y) = s.P (a + q.1, q.2) y := by
  rw [tr, time_P, sp_P]
  rfl

lemma slide_k (a s q y) :
    (slide a s).k q y = s.k (a + q.1, q.2) y := by
  simp only [Slab.k, slide, fderiv_shift]
  rfl

def start (T : ℝ) (n : ℕ) := seam T (n + 1)
def finite (s : Slab) (T : ℝ) (n : ℕ) := slide (start T n) s

lemma seam_end (T n) : start T n + T = seam T n := by
  simp only [start, seam, Nat.cast_add, Nat.cast_one]
  ring

lemma seam_nonpos {T} (hT : 0 < T) (n) : seam T n ≤ 0 :=
  neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hT.le)

lemma maps_start {T} (hT : 0 < T) (n) {t} (ht : t ∈ Icc 0 T) :
    start T n + t ∈ Iic 0 :=
  (add_le_add le_rfl ht.2).trans ((seam_end T n).trans_le (seam_nonpos hT n))

lemma tr_mem {T} (hT : 0 < T) (n) {p} (hp : p ∈ chamber (Icc 0 T)) :
    tr (start T n) p ∈ chamber (Iic 0) :=
  ⟨maps_start hT n hp.1, (tr_sp _ _).symm ▸ hp.2⟩

structure Actual (g : V 4 → Mat 4 4) (s : Slab) (T : ℝ) : Prop where
  pos : 0 < T
  sliced : ∀ p ∈ chamber (Iic 0), Sliced (g p)
  met : ∀ p ∈ chamber (Iic 0), ContDiffAt ℝ 1 s.g p ∧ ∃ c : ℝ, 0 < c ∧ s.g p = c • g p
  reg : s.h.Reg 2 (Iic 0)
  radius {t x} : t ∈ Iic 0 → rad x = 1 → s.h.r (t, x) ∈ Ioo rim stop
  outflow : s.h.Outflow g (Iic 0)
  causal {t x} : t ∈ Iic 0 → rad x = 1 →
    (Cone.ofSlice (g (s.P (t, x) 0))).causal (s.k (t, x) 0)
  vel : ∃ o > 0, SphereField.Good s.v 1 (Iio o)

namespace Actual

variable {g : V 4 → Mat 4 4} {s : Slab} {T : ℝ}
  (h : Actual g s T)

include h

lemma mem {p} (ht : p 0 ∈ Iic 0) (hz : s.h.gap p = 0) :
    p ∈ chamber (Iic 0) := by
  refine ⟨ht, ?_⟩
  rw [mem_annulus, sub_eq_zero.mp hz]
  exact Ioo_subset_Icc_self (h.radius ht (rad_angle _))

lemma iff {p} (hp : p ∈ chamber (Iic 0)) (w) :
    (Cone.ofSlice (s.g p)).causal w ↔ (Cone.ofSlice (g p)).causal w := by
  obtain ⟨_, hc, he⟩ := (h.met _ hp).2
  rw [he, Cone.ofSlice_smul hc, Cone.scale_causal _ hc]

lemma slide_graph (n) : (finite s T n).Graph T where
  sliced p ht hp := by
    have hm := tr_mem h.pos n ⟨ht, hp⟩
    obtain ⟨_, hc, he⟩ := (h.met _ hm).2
    change Sliced (s.g (tr _ p))
    rw [he]
    exact (h.sliced _ hm).smul hc
  radius q hq := h.radius (maps_start h.pos n hq.1) hq.2
  causal q hq := by
    unfold finite
    rw [slide_k]
    change (Cone.ofSlice (s.g (tr _ _))).causal _
    have ht := maps_start h.pos n hq.1
    rw [slide_P, h.iff]
    · exact h.causal ht hq.2
    · refine h.mem ht (neg_eq_zero.mp (Y_P hq.2 ?_))
      rw [sub_zero]
      exact h.reg.pos ht hq.2
  outflow := by
    unfold finite
    intro p ht hz _ hw
    rw [slide_gap] at hz
    rw [slide_dgap]
    have ht' := maps_start h.pos n ht
    exact h.outflow ht' hz ((h.iff (h.mem ht' hz) _).mp hw)

lemma regular (n) : Regular (finite s T n) T := by
  obtain ⟨o, ho, hv⟩ := h.vel
  have hi {t} (ht : t ∈ Iio (o - start T n)) : start T n + t < o :=
    lt_sub_iff_add_lt'.mp ht
  have hI : Icc 0 T ⊆ Iio (o - start T n) :=
    fun t ht => mem_Iio.mpr <|
      lt_sub_iff_add_lt'.mpr ((show start T n + t ≤ 0 from maps_start h.pos n ht).trans_lt ho)
  exact ⟨_, isOpen_Iio, hI, {
    cd := fun ht hx => shift_contDiffAt (hv.cd (hi ht) hx)
    tangent := fun ht hx => hv.tangent (hi ht) hx
    one_le := le_rfl
    le_infty := hv.le_infty
    interval := isPreconnected_Iio
    zero_mem := hI ⟨le_rfl, h.pos.le⟩
  }⟩

/-! #### Path transfer -/

lemma time_test {p} (hp : p ∈ chamber (Iic 0)) :
    (Lor.ofSlice g).WTimeAt (fun p => p 0) p := by
  let t : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  change (Lor.ofSlice g).WTimeAt t p
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr t.contDiff.contDiffAt, ?_⟩
  intro v hv
  rw [jac_mulVec]
  change 0 ≤ fderiv ℝ t p v
  rw [t.fderiv]
  exact (h.sliced _ hp).causal_nonneg hv

lemma restrict_time {U} (hU : U ⊆ chamber (Iic 0)) {p q : V 4}
    (hc : (Lor.ofSlice g).Causal U p q) :
    (Lor.ofSlice g).Causal {r ∈ U | r 0 ∈ Icc (p 0) (q 0)} p q := by
  obtain ⟨c, hc, hm, rfl, rfl⟩ := hc
  have hmono {a b} (hab : a ≤ b) (hi : Icc a b ⊆ Icc 0 1) : c a 0 ≤ c b 0 :=
    hc.test_le (fun p => p 0) hab hi fun _ ht => h.time_test (hU (hm (hi ht)))
  exact ⟨_, hc, fun _ ht => ⟨hm ht, hmono ht.1 (Icc_subset_Icc le_rfl ht.2),
    hmono ht.2 (Icc_subset_Icc ht.1 le_rfl)⟩, rfl, rfl⟩

omit h in
lemma tr_Y (n) (r) : (finite s T n).Y (tr (-start T n) r) = s.Y r := by
  rw [Y, finite, slide_gap, tr_cancel]
  rfl

lemma transfer [Lor.PathTheory] (n) {δ : ℝ} {p q : V 4}
    (hp : p 0 = start T n) (hq : q 0 = seam T n)
    (hc : (Lor.ofSlice g).Causal {r ∈ chamber (Iic 0) | s.Y r ∈ Icc 0 δ} p q) :
    (Lor.ofSlice (finite s T n).g).Causal ((finite s T n).tube T δ)
      (tr (-start T n) p) (tr (-start T n) q) := by
  refine (h.restrict_time (fun _ hr => hr.1) hc).map ?_
    (fun _ _ => (cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr (cd_tr _).contDiffAt) ?_
  · rintro r ⟨⟨hr, hy⟩, hl, hu⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hp] at hl
      rw [hq, ← seam_end] at hu
      exact ⟨by rw [tr_time, add_comm]; exact sub_nonneg.mpr hl, neg_add_le_iff_le_add.mpr hu⟩
    · rw [tr_sp]; exact hr.2
    · rw [tr_Y]; exact hy
  · intro r hr w hw
    rw [jac_mulVec]
    change (Cone.ofSlice (s.g (tr _ _))).causal (fderiv ℝ (tr _) r w)
    rw [tr_cancel, h.iff hr.1.1, tr_add, fderiv_const_add, fderiv_fun_id]
    exact hw

end Actual

/-! ### Assembling the compact family -/

def allSlabs (s : Slab) (T : ℝ) (G : Slab) : ℕ∞ → Slab :=
  fun i => WithTop.recTopCoe G (finite s T) i

structure Run (m : NSModel) (G g : V 4 → Mat 4 4) (s : Slab) (T : ℝ) : Prop
    extends Actual g s T where
  model : (Slab.mk G m.r m.B).Graph T
  field : Regular (Slab.mk G m.r m.B) T
  g_limit : TendsCOn 1 atTop (fun n => (finite s T n).g) G (chamber (Icc 0 T))
  r_limit : TendsCOn 2 atTop (fun n => (finite s T n).h.r) m.r.r (window T)
  v_limit : TendsCOn 1 atTop (fun n => (finite s T n).v) m.B (window T)

namespace Run

variable {m : NSModel} {G g : V 4 → Mat 4 4} {s : Slab} {T : ℝ}
  (h : Run m G g s T)

local notation "S" => allSlabs s T (Slab.mk G (NSModel.r m) (NSModel.B m))

include h

lemma regular_all (i) : Regular (S i) T := by
  cases i with
  | top => exact h.field
  | coe n => exact h.regular n

lemma family : Family S T (fun i => tracks (S i)) where
  graph i := by
    cases i with
    | top => exact h.model
    | coe n => exact h.slide_graph n
  flow i := (h.regular_all i).flow
  met i p hp := compactify
    (fun n => (h.met _ (tr_mem h.pos n hp)).1.comp p (cd_tr _).contDiffAt) (h.g_limit _ hp) i
  radius i _ hq := compactify
    (fun n => shift_contDiffAt (h.reg.cd (maps_start h.pos n hq.1) hq.2)) (h.r_limit _ hq) i
  vel i q hq := by
    refine compactify ?_ (h.v_limit _ hq) i
    intro n
    obtain ⟨_, -, hi, hv⟩ := h.regular n
    exact hv.cd (hi hq.1) hq.2

lemma output [Lor.PathTheory] :
    Output m G g T s.h
      (fun n x => (odeC s.v).flow (seam T (n + 1)) x (seam T n))
      (fun n x => (S n).logRate T (tracks (S n) x)) where
  continuous n x hx := by
    have hx' : Tendsto id (𝓝[{x | rad x = 1}] x) (𝓝[{x | rad x = 1}] x) := tendsto_id
    have := rate_limit h.family h.regular_all h.pos hx
      (tendsto_const_nhds (x := (n : ℕ∞))) hx'
    exact this
  limit x hx := by
    have := rate_limit h.family h.regular_all h.pos hx
      (ENat.tendsto_natCast_nhds_top.comp tendsto_fst) tendsto_snd
    have he : rate G m.r m.B T x = (S ⊤).logRate T (tracks (S ⊤) x) := rfl
    rw [he]
    exact this
  band := by
    obtain ⟨δ, hδ, hb⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp h.family.rim_lt
    refine ⟨δ, hδ, fun n x hx y hy => ?_⟩
    have hr := hb ⟨hy.1.le, hy.2⟩ n (T, x) ⟨⟨h.pos.le, le_rfl⟩, hx⟩
    change rim < s.h.r (start T n + T, x) - y at hr
    rw [seam_end] at hr
    have hp := rim_pos.trans hr
    have ht := seam_nonpos h.pos n
    refine ⟨hr, ⟨ht, ?_⟩, Y_P (q := (seam T n, x)) (s := s) hx hp⟩
    change sp (s.P (seam T n, x) y) ∈ annulus
    rw [mem_annulus, rad_P (q := (seam T n, x)) (s := s) hx hp]
    exact ⟨hr.le, (sub_le_self _ hy.1.le).trans (h.radius ht hx).2.le⟩
  upper ε hε := by
    obtain ⟨δ, hδ, C, hC, hu⟩ := h.family.upper h.pos hε
    refine ⟨δ, hδ, C, hC, fun n p q hp hq hc => ?_⟩
    have hp' : tr (-start T n) p 0 = 0 := by rw [tr_time, hp]; exact neg_add_cancel _
    have hq' : tr (-start T n) q 0 = T := by
      rw [tr_time, hq, ← seam_end, neg_add_cancel_left]
    have eY (r) : (S n).Y (tr (-start T n) r) = s.Y r := Actual.tr_Y ..
    have eA (r) : A (tr (-start T n) r) = A r := by rw [A, tr_sp]; rfl
    have et (x) : tracks (S n) x T = (odeC s.v).flow (start T n) x (seam T n) := by
      have he := odeC_flow_shift s.v (start T n) 0 x T
      rw [add_zero, seam_end] at he
      exact he
    have he := hu n _ _ hp' hq' (h.transfer n hp hq hc)
    rw [eY, eY, eA, eA, et] at he
    exact he

end Run

/-! ### Deriving inputs -/

lemma generator {h : Horizon} {g g₀ : V 4 → Mat 4 4} {v : ℝ × V 3 → V 3}
    {I : Set ℝ} (hb : h.Basic 2 I) (hn : h.Null g I)
    (hv : SphereField.Good v 1 I) (hf : h.flow = φ v)
    {t : ℝ} {x} (ht : t ∈ I) (hx : rad x = 1) :
    let s : Slab := ⟨g₀, h.toRadGraph, v⟩
    (Cone.ofSlice (g (s.P (t, x) 0))).causal (s.k (t, x) 0) := by
  intro s
  obtain ⟨z, hz, rfl⟩ : ∃ z, rad z = 1 ∧ h.flow (t, z) = x :=
    ⟨_, hb.rad_label ht hx, hb.flow_label ht hx⟩
  let X (u) := h.flow (u, z)
  have he (u) : s.P (u, X u) 0 = h.cyl (u, z) := by
    rw [P, point, sub_zero]
    rfl
  have hd : HasDerivAt X (s.v (t, X t)) t := by
    unfold X
    rw [hf]
    exact hv.hasDerivAt_φ ht hz
  have hr : DifferentiableAt ℝ s.h.r (t, X t) :=
    (hb.reg.cd ht hx).differentiableAt (by decide)
  have hd' := deriv_P hr hd (hasDerivAt_const t 0)
  rw [zero_smul, add_zero, funext he] at hd'
  rw [he, ← hd'.deriv]
  exact hn.causal ht hz

public theorem api [Lor.PathTheory] : API where
  solve {m G g T χ o k h v} hT ho hk hi hg hb hn hr hm hv ht hf := by
    obtain ⟨g₀, hg₀, hg_lim⟩ := hi.normalized
    let s : Slab := ⟨g₀, h.toRadGraph, v⟩
    have hk' : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hk
    have hI : Iic (0 : ℝ) ⊆ Iio o := Iic_subset_Iio.mpr ho
    have hs : Actual g s T := {
      pos := hT
      sliced := fun _ hp => (hg _ hp).1
      met := hg₀
      reg := ((hb.of_le hk').mono hI).reg
      radius := fun hu hx => ⟨hb.lower (hI hu) hx, hb.upper (hI hu) hx⟩
      outflow := (hn.mono hI).outflow
      causal := fun hu => generator (hb.of_le hk') hn hv hf (hI hu)
      vel := ⟨o, ho, hv⟩
    }
    have hl : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
    have hrun : Run m G g s T := {
      toActual := hs
      model := hi.graph
      field := ⟨_, isOpen_univ, subset_univ _, hm⟩
      g_limit := fun _ hp => (hg_lim _ hp).reindex hl
      r_limit := fun q hq => ((hr q.1 hq.2).of_le hk').reindex hl
      v_limit := fun q hq => (ht q.1 hq.2).reindex hl
    }
    exact ⟨_, hrun.output⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Obs.Block.api

/-! ## Station: support derivative identifies coefficient -/

def radialJet (s : Slab) (q : ℝ × V 3) (y : ℝ) : Jet :=
  (q, s.h.r q - y, fderiv ℝ s.h.r q)

def support (s : Slab) (q : ℝ × V 3) (y : ℝ) :=
  speed s.g (radialJet s q y)

lemma maximum [SpeedAPI] {s : Slab} {q : ℝ × V 3} {y : ℝ} (hx : rad q.2 = 1)
    (hr : 0 < s.h.r q - y) (hd : DifferentiableAt ℝ s.h.r q)
    (hg : Sliced (s.g (s.P q y))) :
    let S := (Cone.ofSlice (s.g (s.P q y))).causal
    (∀ w : V 4, w 0 = 1 → S w → fderiv ℝ s.Y (s.P q y) w ≤ support s q y) ∧
    ∃ w : V 4, w 0 = 1 ∧ S w ∧ fderiv ℝ s.Y (s.P q y) w = support s q y := by
  have e : place q (s.h.r q - y) = s.P q y := by rw [place, angle_eq hx]; rfl
  rw [← e] at hg ⊢
  have ho := optimal hr hg (fderiv ℝ s.h.r q)
  refine ⟨fun w hw hc => ?_, _, ho.time, ho.causal, ?_⟩
  · rw [fderiv_Y, neg_apply, ← normal_gap hx hr hd]
    have := ho.le hc
    rw [hw, mul_one] at this
    exact (neg_le_neg this).trans_eq (neg_neg _)
  · rw [fderiv_Y, neg_apply, ← normal_gap hx hr hd, ho.eq, neg_neg]
    rfl

lemma deriv_step {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ × F → ℝ} {x : E} {r : ℝ} {z : F}
    (h : ContDiffAt ℝ 1 f (x, r, z)) :
    HasDerivAt (fun y => f (x, r - y, z)) (-fderiv ℝ f (x, r, z) (0, 1, 0)) 0 := by
  let g y := (x, r - y, z)
  have hg : HasDerivAt g (-(0, 1, 0)) 0 := by
    have e : (-(0, 1, 0) : E × ℝ × F) = (0, -1, 0) := by simp
    rw [e]
    exact (hasDerivAt_const 0 x).prodMk
      (((hasDerivAt_id' _).const_sub _).prodMk (hasDerivAt_const _ _))
  have he : g 0 = (x, r, z) := by unfold g; rw [sub_zero]
  rw [← he] at h
  have := (h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ hg
  rw [he, map_neg] at this
  exact this

lemma support_deriv [SpeedAPI] {s : Slab} {q : ℝ × V 3}
    (hx : rad q.2 = 1) (hr : 0 < s.h.r q)
    (hg : ContDiffAt ℝ 1 s.g (s.P q 0)) (hs : Sliced (s.g (s.P q 0))) :
    HasDerivAt (support s q) (alpha s.g (s.h.jet q)) 0 := by
  have he : s.P q 0 = place q (s.h.r q) := by rw [place, P, point, angle_eq hx, sub_zero]
  rw [he] at hg hs
  have hn := rad_pos_iff.mp (hx.symm ▸ zero_lt_one)
  have := deriv_step (speed_cd (k := 1) (q := q) (by decide) hn hr hg hs (fderiv ℝ s.h.r q))
  exact this

lemma Family.coeff_eq [SpeedAPI] {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    {s : ι → Slab} {T} {γ} (h : Family s T γ) (i) {q} (hq : q ∈ window T)
    (hz : support (s i) q 0 = 0) :
    (s i).coeff q = alpha (s i).g ((s i).h.jet q) := by
  have hd := support_deriv hq.2 ((h.reg i).pos hq.1 hq.2)
    ((h.met _ _ (h.mem i hq)).contDiffAt) (h.sliced i hq)
  have hl := hd.tendsto_slope_zero_right
  simp only [zero_add, hz, sub_zero, smul_eq_mul, ← div_eq_inv_mul] at hl
  refine tendsto_nhds_unique ?_ hl
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun ε hε => ?_
  obtain ⟨a, ha, hu⟩ := h.upperCone hε
  have hc := (h.rim_lt.and (hu.and (h.lowerCone hε))).filter_mono
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  filter_upwards [self_mem_nhdsWithin, hc] with y hy hc
  change 0 < y at hy
  have hr := hc.1 i q hq
  have hr' := rim_pos.trans hr
  have hs := (h.graph i).sliced _ hq.1 ((h.graph i).mem hq hy.le hr)
  obtain ⟨hmax, w, hw, hw', he⟩ := maximum hq.2 hr'
    (((h.reg i).cd hq.1 hq.2).differentiableAt (by decide)) hs
  rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add', div_le_iff₀ hy, ← he]
    have hu' := hc.2.1 i q hq w hw hw'
    exact (le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))).trans hu'
  · rw [sub_le_comm, le_div_iff₀ hy]
    have hl' := hmax _ (by rw [Pi.add_apply, Pi.smul_apply, time_k, time_n, smul_zero, add_zero])
      (hc.2.2 i q hq)
    rw [map_add, ((h.flow i).dk (h.reg i) hq hr').1, zero_add, map_smul,
      dY_n (h.reg i) hq hr', smul_eq_mul, mul_one] at hl'
    exact hl'

namespace Station

variable {s : Scene} {k : ℕ} (h : s.Local k) [SpeedAPI]

def slab (s : Scene) : Slab := ⟨s.g, s.Γ, s.B⟩

include h

lemma graph (T) : (slab s).Graph T where
  sliced p _ _ := h.sliced p
  radius q hq := h.bounds q hq.2
  causal q hq := by
    have hr := h.pos q hq.2
    have hd : DifferentiableAt ℝ s.Γ.r q :=
      (h.reg.cd trivial hq.2).differentiableAt one_ne_zero
    have he : (slab s).k q 0 = fderiv ℝ s.Γ.pt q (1, s.B q) := by
      rw [Slab.k, sub_zero, pt_tangent hd, add_comm]
      rfl
    have hb : s.B q = angular s.g (s.Γ.jet q) := s.B_eq hq.2
    have hs := h.sliced (s.Γ.pt q)
    rw [he, hb, lift_angular hq.2 hr hd hs (h.null q hq.2), P, point, sub_zero]
    exact (optimal_jet hq.2 hr hs).causal
  outflow := h.outflow.mono (subset_univ _)

lemma family (T) : Family (fun _ : Unit => slab s) T (fun _ => tracks (slab s)) where
  graph _ := graph h T
  flow _ := Regular.flow ⟨_, isOpen_univ, subset_univ _, h.field.one⟩
  met _ _ _ := (h.g_cd.of_le (by exact_mod_cast Nat.succ_pos _)).contDiffAt.tendsCAt
  radius _ _ _ := (h.Γ_cd.of_le
    (by exact_mod_cast (show 2 ≤ k + 10 by omega))).contDiffAt.tendsCAt
  vel _ _ hq := (h.field.one.cd trivial hq.2).tendsCAt

lemma rate_eq {T} (hT : 0 ≤ T) {x} (hx : rad x = 1) :
    rate s.g s.Γ s.B T x = ∫ t in (0 : ℝ)..T, s.a (t, φ s.B (t, x)) := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT] at ht
  let q := (t, φ s.B (t, x))
  have hq : q ∈ window T := ⟨ht, h.field.rad_φ trivial hx⟩
  have hz : support (slab s) q 0 = 0 := by
    rw [support, radialJet, sub_zero]
    exact h.null q hq.2
  exact (family h T).coeff_eq () hq hz

lemma stride : ∀ᶠ n : ℕ in atTop, Prepared s (n * s.P) := by
  have hd := h.dynamics
  filter_upwards [hd.local_bunch h.rates (by omega)] with n hb
  have hn : 0 ≤ (n : ℝ) * s.P := mul_nonneg (Nat.cast_nonneg _) h.P_pos.le
  have pole (x) (hx : rad x = 1) (hf : φ s.B (s.P, x) = x) :
      Real.exp (rate s.g s.Γ s.B (n * s.P) x) = gain s.B s.a 0 (n * s.P) x := by
    have hf' : φ s.B (n * s.P, x) = x := hd.fixed (NS.Steps.forward _) n hx hf
    rw [rate_eq h hn hx, ← hd.gain_φ _ hx, hf']
  refine ⟨graph h _, Real.exp_injective ?_, Real.exp_injective ?_, hd.rad_sink, ?_⟩
  · rw [pole _ hd.rad_src hd.src_fixed, hd.gain_src h.rates, Real.exp_zero]
  · rw [pole _ hd.rad_sink hd.sink_fixed, hd.gain_sink h.rates, neg_mul]
  · obtain ⟨δ, hδ, hb'⟩ := hb
    refine ⟨δ, hδ, fun x hx y hy => ?_⟩
    rw [rate_eq h hn hx]
    exact hb' x y hx hy

end Station

public theorem station [SpeedAPI] : StationAPI := ⟨fun h => Station.stride h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Obs.Block.station

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Block

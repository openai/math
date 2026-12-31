module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Propagation.PropagateGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Stress
public import Mathlib.LinearAlgebra.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSymAPI
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Quad
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Propagation.PropagateDivergence

/-!
# Finite propagation

Proof of `FinitePropagation`, using dependence geometry and wave
energy currents. Also a stand-alone obstruction to nonzero causal
currents, `current_zero`, useful for other systems.

On an oriented piece of dependence, the wave energy current (see
`Gate.Stress`) points towards the future. We multiply by an exponential
time weight and a sign to make it point *towards the data*, with
**strictly positive** divergence wherever the current is nonzero.
The divergence obstruction (`Divergence`) takes the place of boundary flux.

Lastly, uniqueness for symmetric systems (`sym_unique_germ`) across
a spacelike slice, and on dependence domains (`Depends.sym_zero`,
`VarSymSystem.unique`). This also uses the divergence obstruction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section
open SmoothBranching.Extensions

section
namespace Propagation

open _root_.Set _root_.Filter Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed

/-! ## Causal currents -/

variable {g : V 4 → Mat 4 4} {K B : Set (V 4)} {x : V 4} {s : ℝ}

/-- The step cone forces nearby interior. Pick a generic direction:
for countably many step lengths its endpoints avoid the frontier. -/
private lemma Step.closure_interior (h : Step s g K x) (hs : s ≠ 0)
    (hk : IsClosed K) (hc : (Cone.ofSlice (g x)).Good) :
    x ∈ closure (interior K) := by
  obtain ⟨r, -, hr, hr0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let f (n : ℕ) (v : V 4) := x + r n • (s • v)
  have hd : Dense (interior K ∪ Kᶜ) := by
    intro y
    rw [closure_union, closure_compl]
    exact (em (y ∈ interior K)).imp_left (fun hy => subset_closure hy)
  have hd' : Dense (⋂ n, f n ⁻¹' (interior K ∪ Kᶜ)) :=
    dense_iInter_of_isOpen (fun n => (isOpen_interior.union hk.isOpen_compl).preimage
      (continuous_const.add ((continuous_id.const_smul s).const_smul (r n))))
      fun n => hd.preimage <| (isOpenMap_add_left x).comp
        ((isOpenMap_smul₀ (hr n).ne').comp (isOpenMap_smul₀ hs))
  obtain ⟨v, hv, hgood⟩ := hd'.inter_open_nonempty _ hc.isOpen_time hc.exists_time
  have hlim : Tendsto (fun n => f n v) atTop (𝓝 x) := by
    simpa only [f, zero_smul, add_zero] using (hr0.smul_const (s • v)).const_add x
  have hr' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr0, Eventually.of_forall hr⟩
  apply mem_closure_of_tendsto hlim
  filter_upwards [hr'.eventually (h v hv)] with n hn
  have hor : f n v ∈ interior K ∨ f n v ∈ Kᶜ := mem_iInter.mp hgood n
  exact hor.resolve_right fun he => he hn

private lemma Step.inward (h : Step s g K x)
    (hc : (Cone.ofSlice (g x)).Good) {v} (hv : (Cone.ofSlice (g x)).causal v) :
    Inward K x (s • v) := by
  have hm : MapsTo (s • ·) {w | (Cone.ofSlice (g x)).time w}
      {w | ∀ᶠ r in 𝓝[>] (0 : ℝ), x + r • w ∈ K} :=
    fun w hw => h w hw
  have hc' := hm.closure (continuous_id.const_smul s)
  rw [hc.closure_time] at hc'
  exact hc' hv

open Gate

public lemma trace_div {J : V 4 → V 4} (h : DifferentiableAt ℝ J x) :
    LinearMap.trace ℝ (V 4) (fderiv ℝ J x) = currentDiv J x := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 4))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  exact (pd_apply (i := i) h i).symm

private lemma Step.enters (h : Step s g K x) (hs : s ≠ 0) (hk : IsCompact K)
    (hg : Sliced (g x)) {v} (hv : (Cone.ofSlice (g x)).causal v) :
    x ∈ closure (interior K) ∧ Inward K x (s • v) :=
  ⟨h.closure_interior hs hk.isClosed hg.good, h.inward hg.good hv⟩

/-- Vanishing lemma for a future-causal current with controlled divergence.
The boundary condition need only hold at points without the step property. -/
public theorem current_zero {J : V 4 → V 4} {C : ℝ}
    (hk : IsCompact K) (hs : |s| = 1)
    (hg : ∀ x ∈ K, Sliced (g x))
    (hb : ∀ x ∈ K, Step s g K x ∨ J x = 0)
    (hr : ∀ x ∈ K, ContDiffAt ℝ 1 J x)
    (hc : ∀ x ∈ K, (Cone.ofSlice (g x)).causal (J x))
    (hd : ∀ x ∈ K, -(s * currentDiv J x) ≤ C * J x 0) :
    ∀ x ∈ K, J x = 0 := by
  have ne : s ≠ 0 := abs_ne_zero.mp (hs.symm ▸ one_ne_zero)
  refine Divergence.current_zero_of_clock ne hk (fun x _ => contDiffAt_apply ℝ ℝ 0 x)
    hr ?_ ?_ ?_
  · intro x hx h
    rw [(hasFDerivAt_apply (𝕜 := ℝ) 0 x).fderiv]
    exact (hg x hx).causal_pos (hc x hx) h
  · intro _ _
    refine ⟨C, .of_forall fun x hx => ?_⟩
    have hx := interior_subset hx
    rw [(hasFDerivAt_apply (𝕜 := ℝ) 0 x).fderiv, Divergence.divg,
      trace_div ((hr x hx).differentiableAt one_ne_zero)]
    exact hd x hx
  · exact fun x hx n => ((hb x hx).resolve_right n).enters ne hk (hg x hx) (hc x hx)

/-! ## Linear wave inequalities -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : V 4 → E}

section Linear

private lemma stress_zero (a : Mat 4 4) (b : Fiber E) : stress a b 0 = 0 := by
  simpa using stress_smul a b 0 0

variable [FiniteDimensional ℝ E] [StressAPI]

/-- Uniform quadratic estimate for bounded source-to-jet ratio. -/
private lemma bulk_estimate
    {X : Type} [TopologicalSpace X] [CompactSpace X]
    {a : X → Mat 4 4} {da : X → Fin 4 → Mat 4 4} {b : Fiber E}
    (ha : Continuous a) (hd : Continuous da)
    (hg : ∀ x, GoodWave (a x)) (hb : PosFiber b) (M : ℝ) :
    ∃ C : ℝ, ∀ (x : X) (h : Jet1 E) (z : E), ‖z‖ ≤ M * ‖h‖ →
      |rawbulk (a x) (da x) b 0 h z| ≤ C * stress (a x) b h 0 := by
  let S : Set (Jet1 E × E) := {p | ‖p.2‖ ≤ M * ‖p.1‖}
  have hS : ClosedConic S := by
    refine ⟨isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst.norm),
      fun c p hp => ?_⟩
    change ‖c • p.2‖ ≤ M * ‖c • p.1‖
    rw [norm_smul, norm_smul, mul_left_comm M]
    exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  have hJ : Quad (fun x (p : Jet1 E × E) => stress (a x) b p.1) :=
    ⟨continuous_stress (ha.comp continuous_fst) continuous_const continuous_snd.fst,
      fun x c p => stress_smul (a x) b c p.1⟩
  have hD : Quad (fun x (p : Jet1 E × E) => rawbulk (a x) (da x) b 0 p.1 p.2) :=
    ⟨continuous_rawbulk (ha.comp continuous_fst) (hd.comp continuous_fst)
      continuous_const continuous_const continuous_snd.fst continuous_snd.snd,
      fun x c p => rawbulk_smul (a x) (da x) b 0 c p.1 p.2⟩
  have hpos (x : X) (p : Jet1 E × E) (hp : p ∈ S) (hne : p ≠ 0) :
      0 < stress (a x) b p.1 0 := by
    refine StressAPI.positive (hg x) hb fun he => hne (Prod.ext he ?_)
    change ‖p.2‖ ≤ M * ‖p.1‖ at hp
    rwa [he, norm_zero, mul_zero, norm_le_zero_iff] at hp
  obtain ⟨C, hC⟩ := (hS.penalty_le hD.norm (hJ.coord 0) Quad.zero fun x p hp hn =>
    ⟨(hpos x p hp hn).le, fun he => ((hpos x p hp hn).ne' he).elim⟩).exists
  refine ⟨C, fun x h z hz => ?_⟩
  simpa only [mul_zero, add_zero, Real.norm_eq_abs] using hC x (h,z) hz

/-- Vanishing of the first jet on an oriented piece. -/
public theorem zero_piece
    (hk : IsCompact K) (hs : |s| = 1)
    (hb : ∀ x ∈ K, Step s g K x ∨ (u x = 0 ∧ grad u x = 0))
    (hg : ∀ x ∈ K, ContDiffAt ℝ 1 g x)
    (hsl : ∀ x ∈ K, Sliced (g x))
    (hu : ∀ x ∈ K, ContDiffAt ℝ 2 u x)
    {M : ℝ} (hr : ∀ x ∈ K, ‖wavePrincipal (g x)⁻¹ u x‖ ≤ M * ‖(u x, grad u x)‖) :
    ∀ x ∈ K, u x = 0 ∧ grad u x = 0 := by
  let a (x) := (g x)⁻¹
  have ha (x) (hx : x ∈ K) : ContDiffAt ℝ 1 a x :=
    (hg x hx).matrix_inv (hsl x hx).toLorentz.det_ne
  have hw (x) (hx : x ∈ K) : GoodWave (a x) :=
    ⟨(hsl x hx).toLorentz.inv, (hsl x hx).inv_neg⟩
  have hcone (x) (hx : x ∈ K) : waveCone (a x) = Cone.ofSlice (g x) :=
    congrArg Cone.ofSlice (hsl x hx).toLorentz.inv_inv
  obtain ⟨b, hpos⟩ := StressAPI.exists_posFiber E
  let J (x) := stress (a x) b (u x, grad u x)
  have hp (x) (hx : x ∈ K) (hne : (u x, grad u x) ≠ 0) : 0 < J x 0 :=
    StressAPI.positive (hw x hx) hpos hne
  have hz (x) (he : (u x, grad u x) = 0) : J x = 0 := by
    unfold J
    rw [he, stress_zero]
  have ca : ContinuousOn a K := fun x hx => (ha x hx).continuousAt.continuousWithinAt
  have cda : ContinuousOn (grad a) K := fun x hx =>
    ((ha x hx).grad (k := 0) (by simp)).continuousAt.continuousWithinAt
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  obtain ⟨C, hC⟩ := bulk_estimate ca.domRestrict cda.domRestrict (fun x => hw x x.prop) hpos M
  suffices ∀ x ∈ K, J x = 0 by
    intro x hx
    have he : (u x, grad u x) = 0 := by
      by_contra hne
      exact (hp x hx hne).ne' (congrFun (this x hx) 0)
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  refine current_zero (C := C) hk hs hsl ?_ ?_ ?_ ?_
  · exact fun x hx => (hb x hx).imp_right fun h => hz x (Prod.ext h.1 h.2)
  · exact fun x hx => contDiffAt_stress (ha x hx) contDiffAt_const
      (((hu x hx).of_le (by norm_num)).prodMk ((hu x hx).grad (by norm_num)))
  · intro x hx
    rw [← hcone x hx]
    exact StressAPI.causal (hw x hx) hpos _
  · intro x hx
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, hs, one_mul]
    unfold J
    rw [StressAPI.divergence (ha x hx) contDiffAt_const (hu x hx) (hw x hx) hpos, grad_const]
    exact hC ⟨x, hx⟩ _ _ (hr x hx)

/-- Linear finite propagation. -/
public theorem zero
    (h : Depends g K B)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 1 g x)
    (hs : ∀ x ∈ K, Sliced (g x))
    (hu : ∀ x ∈ K, ContDiffAt ℝ 2 u x)
    {c : V 4 → ℝ} (hc : ContinuousOn c K)
    (hr : ∀ x ∈ K, ‖wavePrincipal (g x)⁻¹ u x‖ ≤ c x * ‖(u x, grad u x)‖)
    (hb : ∀ x ∈ K ∩ B, u x = 0 ∧ grad u x = 0) :
    ∀ x ∈ K, u x = 0 ∧ grad u x = 0 := by
  intro x hx
  obtain ⟨k, hk, hx, hsub, s, hs', hstep⟩ := oriented_piece h hx
  obtain ⟨M, hM⟩ := (hk.image_of_continuousOn (hc.mono hsub)).bddAbove
  exact zero_piece hk hs'
    (fun y hy => (hstep y hy).imp_right fun h => hb y ⟨hsub hy, h⟩)
    (fun y hy => hg y (hsub hy)) (fun y hy => hs y (hsub hy))
    (fun y hy => hu y (hsub hy)) (fun y hy => (hr y (hsub hy)).trans <|
      mul_le_mul_of_nonneg_right (hM (mem_image_of_mem c hy)) (norm_nonneg _)) x hx

end Linear

/-! ## Uniqueness for quasilinear waves

The difference satisfies a linear wave inequality using just the
first metric as principal part.
-/

section Wave

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {W : Wave P E} {p : V 4 → P}

private structure Pair (W : Wave P E) (p : V 4 → P) (u v : V 4 → E)
    (x : V 4) : Prop where
  cp : ContDiffAt ℝ 1 p x
  cu : ContDiffAt ℝ 2 u x
  cv : ContDiffAt ℝ 2 v x
  mem_u : (p x, u x) ∈ W.dom
  mem_v : (p x, v x) ∈ W.dom
  eq : W.resid p u x = W.resid p v x

private lemma pair_nhds (hp : ContDiffAt ℝ 1 p x)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hdu : (p x, u x) ∈ W.dom) (hdv : (p x, v x) ∈ W.dom)
    (he : W.resid p u =ᶠ[𝓝 x] W.resid p v) :
    ∀ᶠ y in 𝓝 x, Pair W p u v y := by
  filter_upwards [hp.eventually (by simp), hu.eventually (by simp), hv.eventually (by simp),
    (hp.continuousAt.prodMk hu.continuousAt) (W.open_dom.mem_nhds hdu),
    (hp.continuousAt.prodMk hv.continuousAt) (W.open_dom.mem_nhds hdv), he]
  exact fun _ => Pair.mk

private lemma c1_g {z} (hz : z ∈ W.dom) : ContDiffAt ℝ 1 W.g z :=
  (W.smooth_g.contDiffAt (W.open_dom.mem_nhds hz)).of_le (by simp)

private def Match (u v : V 4 → E) (x : V 4) : Prop :=
  u x = v x ∧ grad u x = grad v x

section
variable (h : Pair W p u v x)
include h

private lemma Pair.cm : ContDiffAt ℝ 1 (W.metric p u) x :=
  (c1_g h.mem_u).comp x (h.cp.prodMk (h.cu.of_le (by norm_num)))

private lemma Pair.sl : Sliced (W.metric p u x) :=
  W.sliced _ h.mem_u

private lemma Pair.grad_sub :
    grad (u - v) x = grad u x - grad v x :=
  funext fun _ =>
    pd_fun_sub (h.cu.differentiableAt (by norm_num)) (h.cv.differentiableAt (by norm_num))

private lemma Pair.match_iff :
    Match u v x ↔ (u - v) x = 0 ∧ grad (u - v) x = 0 := by
  rw [h.grad_sub, Pi.sub_apply, sub_eq_zero, sub_eq_zero]; rfl

private lemma Pair.slice {t} (hx : x 0 = t)
    (h0 : slice u t =ᶠ[𝓝 (sp x)] slice v t)
    (h1 : slice (pd 0 u) t =ᶠ[𝓝 (sp x)] slice (pd 0 v) t) :
    Match u v x := by
  subst t
  exact eq_jet_of_slice (h.cu.differentiableAt (by norm_num))
    (h.cv.differentiableAt (by norm_num)) h0
    (by simpa only [slice_sp] using h1.eq_of_nhds)
end

private abbrev Input (P E : Type) :=
  (P × (Fin 4 → Fin 4 → E)) × (E × (Fin 4 → E))

/-- Right side after freezing second derivatives. -/
private def rhs (W : Wave P E) (q : Input P E) : E :=
  W.F ((q.1.1, q.2.1), q.2.2) -
    ∑ i, ∑ j, (W.g (q.1.1, q.2.1))⁻¹ i j • q.1.2 i j

private lemma c1_rhs {q : Input P E} (hq : (q.1.1, q.2.1) ∈ W.dom) :
    ContDiffAt ℝ 1 (rhs W) q := by
  have hz : ContDiffAt ℝ 1 (fun q : Input P E => (q.1.1, q.2.1)) q :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd.fst
  have ha := ((c1_g hq).comp q hz).matrix_inv (W.sliced _ hq).toLorentz.det_ne
  apply ContDiffAt.sub
  · refine ContDiffAt.comp q ?_ (hz.prodMk contDiffAt_snd.snd)
    exact (W.smooth_F.contDiffAt
      ((W.open_dom.prod isOpen_univ).mem_nhds ⟨hq, trivial⟩)).of_le (by simp)
  · have hh : ContDiffAt ℝ 1 (fun q : Input P E => q.1.2) q := contDiffAt_fst.snd
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (ha.matrix_elem i j).smul (contDiffAt_pi.mp (contDiffAt_pi.mp hh i) j)

private def input (p : V 4 → P) (v u : V 4 → E) (x : V 4) : Input P E :=
  ((p x, fun i j => pd i (pd j v) x), (u x, grad u x))

private lemma continuous_input (hp : ContDiffAt ℝ 1 p x)
    (hv : ContDiffAt ℝ 2 v x) (hu : ContDiffAt ℝ 2 u x) :
    ContinuousAt (input p v u) x :=
  (hp.continuousAt.prodMk (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    ((hv.pd (m := 1) j (by norm_num)).pd (m := 0) i (by simp)).continuousAt)).prodMk
    (hu.continuousAt.prodMk (hu.grad (k := 1) (by norm_num)).continuousAt)

private lemma Pair.dist_input (h : Pair W p u v x) :
    dist (input p v u x) (input p v v x) = ‖((u - v) x, grad (u - v) x)‖ := by
  rw [h.grad_sub, input, input, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm_sub]
  rfl

private lemma rearrange {A : Type} [AddCommGroup A] {a b c f g : A} (h : a - f = c - g) :
    a - b = (f - b) - (g - c) := by
  rw [sub_eq_iff_eq_add.mp h]
  abel

private lemma Pair.difference (h : Pair W p u v x) :
    wavePrincipal (W.metric p u x)⁻¹ (u - v) x =
      rhs W (input p v u x) - rhs W (input p v v x) :=
  (wavePrincipal_sub _ h.cu h.cv).trans
    (rearrange (show _ - _ = _ - _ from h.eq))

private lemma difference_estimate (hk : IsCompact K)
    (h : ∀ x ∈ K, Pair W p u v x) :
    ∃ C : ℝ, ∀ x ∈ K, ‖wavePrincipal (W.metric p u x)⁻¹ (u - v) x‖ ≤
      C * ‖((u - v) x, grad (u - v) x)‖ := by
  let S := input p v u '' K ∪ input p v v '' K
  have hS : IsCompact S :=
    (hk.image_of_continuousOn fun x hx =>
      (continuous_input (h x hx).cp (h x hx).cv (h x hx).cu).continuousWithinAt).union
      (hk.image_of_continuousOn fun x hx =>
        (continuous_input (h x hx).cp (h x hx).cv (h x hx).cv).continuousWithinAt)
  have hr : ∀ q ∈ S, ContDiffAt ℝ 1 (rhs W) q := by
    rintro q (⟨x, hx, rfl⟩|⟨x, hx, rfl⟩)
    · exact c1_rhs (h x hx).mem_u
    · exact c1_rhs (h x hx).mem_v
  obtain ⟨C, hC⟩ := lipschitz_of_c1 hS hr
  refine ⟨C, fun x hx => ?_⟩
  rw [(h x hx).difference, ← dist_eq_norm_sub, ← (h x hx).dist_input]
  exact hC.dist_le_mul _ (.inl ⟨x, hx, rfl⟩) _ (.inr ⟨x, hx, rfl⟩)

variable [FiniteDimensional ℝ E] [StressAPI]

private lemma match_of_depends
    (h : Depends (W.metric p u) K B)
    (hp : ∀ x ∈ K, Pair W p u v x)
    (hb : ∀ x ∈ K ∩ B, Match u v x) :
    ∀ x ∈ K, Match u v x := by
  intro x hx
  obtain ⟨k, hk, hx, hsub, s, hs, hstep⟩ := oriented_piece h hx
  have hpk := fun y hy => hp y (hsub hy)
  obtain ⟨C, hC⟩ := difference_estimate hk hpk
  exact (hpk x hx).match_iff.mpr (zero_piece hk hs
    (fun y hy => (hstep y hy).imp_right fun h => (hpk y hy).match_iff.mp (hb y ⟨hsub hy, h⟩))
    (fun y hy => (hpk y hy).cm) (fun y hy => (hpk y hy).sl)
    (fun y hy => (hpk y hy).cu.sub (hpk y hy).cv)
    hC x hx)

private lemma germ_of_depends
    (h : Depends (W.metric p u) K B) (hB : IsClosed B)
    (hp : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, Pair W p u v y)
    (hb : ∀ x ∈ K ∩ B, u =ᶠ[𝓝 x] v) :
    ∀ x ∈ K, u =ᶠ[𝓝 x] v := by
  have hn : ∀ x ∈ K ∩ B, {y | Match u v y} ∈ 𝓝 x := by
    intro x hx
    filter_upwards [(hb x hx).eventuallyEq_nhds] with y hy
    exact ⟨hy.eq_of_nhds, grad_congr hy⟩
  obtain ⟨L, hL, hsub, hd⟩ := depends_nhds h hB
    (fun x hx => (hp x hx).self_of_nhds.cm)
    (fun x hx => (hp x hx).self_of_nhds.sl) (U := {y | Pair W p u v y}) hp hn
  intro x hx
  filter_upwards [hL x hx] with y hy
  exact (match_of_depends hd (fun _ hz => hsub hz) (fun _ hz => hz.2) y hy).1

private lemma germ_of_slice
    (hp : ∀ᶠ y in 𝓝 x, Pair W p u v y)
    (h0 : slice u (x 0) =ᶠ[𝓝 (sp x)] slice v (x 0))
    (h1 : slice (pd 0 u) (x 0) =ᶠ[𝓝 (sp x)] slice (pd 0 v) (x 0)) :
    u =ᶠ[𝓝 x] v := by
  have hn : {y | Pair W p u v y ∧ (y 0 = x 0 → Match u v y)} ∈ 𝓝 x := by
    have hs : Tendsto sp (𝓝 x) (𝓝 (sp x)) := continuous_sp.continuousAt
    filter_upwards [hp, hs.eventually h0.eventuallyEq_nhds, hs.eventually h1.eventuallyEq_nhds]
      with y hy hd hd'
    exact ⟨hy, fun he => hy.slice he hd hd'⟩
  have hx := hp.self_of_nhds
  obtain ⟨K, hK, hsub, hd⟩ := germ hx.cm.continuousAt hx.sl hn
  filter_upwards [hK] with y hy
  exact (match_of_depends hd (fun _ hz => (hsub hz).1)
    (fun _ hz => (hsub hz.1).2 hz.2) y hy).1

private lemma match_slab
    {I : Set ℝ} (hI : I.OrdConnected) {a : ℝ} (ha : a ∈ I)
    (hp : ∀ x ∈ slab I, Pair W p u v x)
    (hpp : ∀ t ∈ I, IsPeriodic (slice p t))
    (hup : ∀ t ∈ I, IsPeriodic (slice u t))
    (h0 : slice u a = slice v a)
    (h1 : slice (pd 0 u) a = slice (pd 0 v) a) :
    ∀ x ∈ slab I, Match u v x := by
  have hmp : ∀ t ∈ I, IsPeriodic (slice (W.metric p u) t) :=
    fun t ht z n => congrArg W.g (Prod.ext (hpp t ht z n) (hup t ht z n))
  have hd := slab_depends hI ha
    (fun x hx => (hp x hx).cm.continuousAt.continuousWithinAt)
    (fun x hx => (hp x hx).sl) hmp
  exact match_of_depends hd hp fun x hx =>
    (hp x hx.1).slice hx.2 (EventuallyEq.of_eq h0) (EventuallyEq.of_eq h1)

end Wave

public theorem makeFinitePropagation [StressAPI] : FinitePropagation where
  zero := zero
  germ := germ
  localize hk _ hx := localize hk hx
  nhds := depends_nhds
  unique _ _ _ _ _ _ h hp hu hv hdu hdv hr hb :=
    match_of_depends h
      (fun x hx => ⟨hp x hx, hu x hx, hv x hx, hdu x hx, hdv x hx, hr hx⟩) hb
  nhds_unique _ _ _ _ _ _ h hB hp hu hv hdu hdv hr :=
    germ_of_depends h hB fun x hx =>
      pair_nhds (hp x hx) (hu x hx) (hv x hx) (hdu x hx) (hdv x hx) (hr x hx)
  local_unique _ _ _ _ _ hp hu hv hdu hdv hr :=
    germ_of_slice (pair_nhds hp hu hv hdu hdv hr)
  slab_unique W _ _ _ _ hI _ ha hp hu hv hdu hdv hpp hup hr h0 h1 :=
    match_slab (W := W) hI ha
      (fun x hx => ⟨hp x hx, hu x hx, hv x hx, hdu x hx, hdv x hx, hr hx⟩)
      hpp hup h0 h1
  slab hI _ ha := slab_depends hI ha

end Propagation
end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.PDE.Propagation.makeFinitePropagation
end

/-!
## Local uniqueness across a spacelike slice

For first-order symmetric systems, the energy method gives uniqueness
across a hypersurface on which the principal energy form is positive definite.
Here we prove the local result, requiring positivity at only a single
point and matching data near that point. This is the
uniqueness ingredient in propagation of physical meaning ([V] Q2.3).

* `sym_unique_germ`: the principal coefficients are symmetric bilinear forms.
* `sym_unique_germ_of_energy`: for systems with a symmetrizer.
-/

section

open _root_.Filter _root_.Set Propagation Gate Propagation.Divergence
open scoped Topology FastInstances FastInstances.Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : V 4} {τ : V 4 → ℝ}

local notation "Dual" => E →L[ℝ] ℝ
local notation "Form" => E →L[ℝ] Dual

section Energy

variable {u : V 4 → E}

/-- Constant coordinate fields. -/
private def axis (i : Fin 4) (_ : V 4) : V 4 := Pi.single i 1

private lemma test_bound {A : Fin 4 → V 4 → Form} {C : ℝ}
    (h : ‖∑ i, A i x (pd i u x)‖ ≤ C * ‖u x‖) :
    |test axis A u x| ≤ C * ‖u x‖ ^ 2 := by
  rw [test, ← sum_apply, sq, ← mul_assoc]
  exact (ContinuousLinearMap.le_opNorm ..).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

-- A cap between the given slice and an outflow graph.

private def sqDist (x y : V 4) : ℝ := ∑ i, (y i - x i) ^ 2

private lemma sq_nonneg' (x y) : 0 ≤ sqDist x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma sq_self' (x) : sqDist x x = 0 := by simp [sqDist]

private lemma sq_small {y : V 4} {r : ℝ} (hr : 0 < r) (h : sqDist x y < r^2) :
    dist y x < r := by
  rw [dist_eq_norm, pi_norm_lt_iff hr]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, ← abs_of_pos hr, ← sq_lt_sq]
  exact lt_of_le_of_lt (Finset.single_le_sum (f := fun j => (y j - x j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) h

open Metric in
-- Perturb the slice function to a clock ψ, unchanged to first
-- order. In arbitrarily small caps above the slice, off the slice,
-- decreasing ψ is an inward direction.
private lemma cap (hτ : ContDiffAt ℝ 1 τ x) :
    ∃ ψ, ContDiffAt ℝ 1 ψ x ∧ fderiv ℝ ψ x = fderiv ℝ τ x ∧
      ∀ U ∈ 𝓝 x, ∃ K : Set (V 4), IsCompact K ∧ (∀ᶠ y in 𝓝 x, τ x ≤ τ y → y ∈ K) ∧
        K ⊆ U ∧ ∀ y ∈ K, τ x ≤ τ y ∧
          (τ y ≠ τ x → ∀ v, fderiv ℝ ψ y v < 0 →
            y ∈ closure (interior K) ∧ Inward K y v) := by
  let ψ y := τ y - τ x + sqDist x y
  have hz : ψ x = 0 := by simp [ψ, sq_self']
  have hsq : ContDiffAt ℝ 1 (sqDist x) x :=
    ContDiffAt.sum fun i _ => ((contDiffAt_apply ℝ ℝ i x).sub contDiffAt_const).pow _
  have hr : ContDiffAt ℝ 1 ψ x := (hτ.sub contDiffAt_const).add hsq
  have hm : IsLocalMin (sqDist x) x :=
    Eventually.of_forall fun y => (sq_self' x).trans_le (sq_nonneg' x y)
  refine ⟨ψ, hr, ?_, fun U hU => ?_⟩
  · dsimp only [ψ]
    rw [fderiv_fun_add ((hτ.differentiableAt one_ne_zero).sub_const _)
      (hsq.differentiableAt one_ne_zero), fderiv_sub_const, hm.fderiv_eq_zero, add_zero]
  obtain ⟨r, hr0, H⟩ := nhds_basis_closedBall.eventually_iff.mp
    (((hτ.eventually (by simp)).and (hr.eventually (by simp))).and
      (eventually_mem_set.mpr hU))
  obtain ⟨a, ha, ha'⟩ := exists_between (sq_pos_of_pos hr0)
  let K := (fun y => (τ y, ψ y)) ⁻¹' (Ici (τ x) ×ˢ Iic a)
  have hk : K ⊆ closedBall x r := by
    intro y hy
    rw [mem_closedBall]
    apply le_of_lt
    exact sq_small hr0 (lt_of_le_of_lt
      ((le_add_of_nonneg_left (sub_nonneg.mpr hy.1)).trans hy.2) ha')
  have hcK : IsCompact K := by
    apply (isCompact_closedBall x r).of_isClosed_subset _ hk
    rw [← inter_eq_self_of_subset_right hk]
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ isClosed_closedBall
      (isClosed_Ici.prod isClosed_Iic)
    exact fun _ hy => (((H hy).1.1.prodMk (H hy).1.2).continuousAt).continuousWithinAt
  refine ⟨K, hcK, ?_, fun _ hy => (H (hk hy)).2,
    fun y hy => ⟨hy.1, fun ne v hv => ?_⟩⟩
  · filter_upwards [hr.continuousAt.eventually (ge_mem_nhds (hz.trans_lt ha))]
      with y hy ht using ⟨ht, hy⟩
  · obtain ⟨⟨c, d⟩, -⟩ := H (hk hy)
    let φ z := ψ z - a
    have hv' : fderiv ℝ φ y v < 0 := by rwa [fderiv_sub_const]
    refine barriers (w := v) (finite_singleton φ) ?_ ?_
    · filter_upwards [c.continuousAt.eventually (le_mem_nhds (lt_of_le_of_ne hy.1 ne.symm))]
        with z hz h using ⟨hz, sub_nonpos.mp (h φ rfl)⟩
    · rintro _ rfl
      exact ⟨(d.differentiableAt one_ne_zero).sub_const _,
        sub_nonpos.mpr hy.2, fun _ => ⟨hv', hv'.le⟩⟩

/-- One-sided germ uniqueness for a homogeneous linear system.
No PDE required behind the slice. -/
public lemma sym_zero_future [FiniteDimensional ℝ E]
    {A : Fin 4 → V 4 → Form} {C : ℝ}
    (hτ : ContDiffAt ℝ 1 τ x)
    (hu : ContDiffAt ℝ 1 u x)
    (hA : ∀ i, ContDiffAt ℝ 1 (A i) x)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i v w, A i y v w = A i y w v)
    (hp : ∀ v, v ≠ 0 → 0 < ∑ i, pd i τ x * A i x v v)
    (hd : ∀ᶠ y in 𝓝 x, τ x ≤ τ y → ‖∑ i, A i y (pd i u y)‖ ≤ C * ‖u y‖)
    (hb : ∀ᶠ y in 𝓝 x, τ y = τ x → u y = 0) :
    ∀ᶠ y in 𝓝 x, τ x ≤ τ y → u y = 0 := by
  obtain ⟨ψ, cψ, fd, small⟩ := cap hτ
  have kp : ∀ v, v ≠ 0 → 0 < kinetic axis A ψ x v v := by
    simp only [kinetic, fd, sum_apply, smul_apply, smul_eq_mul]
    exact hp
  have kp := eventually_positive
    (cont_kinetic (fun _ => contDiffAt_const) hA cψ).tendsto kp
  have ca := eventually_all.mpr fun i => (hA i).eventually (by simp)
  obtain ⟨K, hk, h, g, k⟩ := small _
    (((cψ.eventually (by simp)).and (ca.and (hu.eventually (by simp)))).and
      ((hs.and kp).and (hd.and hb)))
  suffices ∀ y ∈ K, u y = 0 from h.mono fun y hy t => this y (hy t)
  refine symmetric (s := -1) (by simp) hk
    (fun _ hy => (g hy).1.1) (fun _ _ _ => contDiffAt_const)
    (fun _ hy => (g hy).1.2.1) (fun _ hy => (g hy).1.2.2)
    (fun _ hy => (g hy).2.1.1) (fun _ hy => (g hy).2.1.2) ?_ ?_
  · intro _ _; refine ⟨C, .of_forall fun y hy => ?_⟩
    have hy := interior_subset hy
    exact test_bound ((g hy).2.2.1 (k y hy).1)
  · intro y hy nz
    refine (k y hy).2 (mt (g hy).2.2.2 nz) _ ?_
    rw [neg_one_smul, map_neg, fd_current, neg_lt_zero]
    exact (g hy).2.1.2 _ nz

public lemma sym_zero_germ [FiniteDimensional ℝ E]
    {A : Fin 4 → V 4 → Form} {C : ℝ}
    (hτ : ContDiffAt ℝ 1 τ x)
    (hu : ContDiffAt ℝ 1 u x)
    (hA : ∀ i, ContDiffAt ℝ 1 (A i) x)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i v w, A i y v w = A i y w v)
    (hp : ∀ v, v ≠ 0 → 0 < ∑ i, pd i τ x * A i x v v)
    (hd : ∀ᶠ y in 𝓝 x, ‖∑ i, A i y (pd i u y)‖ ≤ C * ‖u y‖)
    (hb : ∀ᶠ y in 𝓝 x, τ y = τ x → u y = 0) :
    ∀ᶠ y in 𝓝 x, u y = 0 := by
  have hf := sym_zero_future hτ hu hA hs hp (hd.mono fun _ h _ => h) hb
  have hg : ∀ᶠ y in 𝓝 x, -τ x ≤ -τ y → u y = 0 := by
    refine sym_zero_future (τ := -τ) (C := C) hτ.neg hu
      (fun i => (hA i).neg) ?_ ?_ ?_ (by simpa using hb)
    · simpa using hs
    · simpa [pd_neg] using hp
    · filter_upwards [hd] with y hy _
      simpa using hy
  filter_upwards [hf, hg] with y hf hg
  exact (le_total (τ x) (τ y)).elim hf (fun h => hg (neg_le_neg h))

end Energy

section Quasilinear

variable {u v : V 4 → E}

/-- Uniqueness near a point of a spacelike slice, for a first-order
quasilinear symmetric system. -/
public theorem sym_unique_germ [FiniteDimensional ℝ E]
    {A : Fin 4 → V 4 × E → Form} {F : V 4 × E → Dual}
    (hτ : ContDiffAt ℝ 1 τ x)
    (hu : ContDiffAt ℝ 1 u x)
    (hv : ContDiffAt ℝ 1 v x)
    (hA : ∀ i, ContDiffAt ℝ 1 (A i) (x, u x))
    (hF : ContDiffAt ℝ 1 F (x, u x))
    (hs : ∀ᶠ y in 𝓝 x, ∀ i a b, A i (y, u y) a b = A i (y, u y) b a)
    (hp : ∀ a, a ≠ 0 → 0 < ∑ i, pd i τ x * A i (x, u x) a a)
    (hdu : ∀ᶠ y in 𝓝 x, ∑ i, A i (y, u y) (pd i u y) = F (y, u y))
    (hdv : ∀ᶠ y in 𝓝 x, ∑ i, A i (y, v y) (pd i v y) = F (y, v y))
    (hb : ∀ᶠ y in 𝓝 x, τ y = τ x → u y = v y) :
    u =ᶠ[𝓝 x] v := by
  -- Regard the PDE residual as a function of state and jet.
  -- The difference equation freezes the jet of v.
  let p y i := pd i v y
  let z := ((x, u x), p x)
  let R (z : (V 4 × E) × (Fin 4 → E)) := F z.1 - ∑ i, A i z.1 (z.2 i)
  have hR : ContDiffAt ℝ 1 R z := (hF.comp z contDiffAt_fst).sub
    (.sum fun i _ => ((hA i).comp z contDiffAt_fst).clm_apply
      ((contDiffAt_apply ℝ _ i _).comp z contDiffAt_snd))
  have hp' : ContinuousAt p x := (show ContDiffAt ℝ 0 p x from
    contDiffAt_pi.mpr fun i => hv.pd i (by simp)).continuousAt
  obtain ⟨C, _, hz, hC⟩ := hR.exists_lipschitzOnWith
  have hz' : z = ((x, v x), p x) := by rw [← hb.self_of_nhds rfl]
  suffices h : ∀ᶠ y in 𝓝 x, (u - v) y = 0 from h.mono fun _ h => sub_eq_zero.mp h
  refine sym_zero_germ (C := C) hτ (hu.sub hv)
    (fun i => (hA i).comp x (contDiffAt_id.prodMk hu)) hs hp ?_
    (hb.mono fun _ h ht => sub_eq_zero.mpr (h ht))
  filter_upwards [hdu, hdv, ((continuousAt_id.prodMk hu.continuousAt).prodMk hp') hz,
    ((continuousAt_id.prodMk hv.continuousAt).prodMk hp') (hz' ▸ hz),
    hu.eventually (by simp), hv.eventually (by simp)] with y h1 h2 h3 h4 hu hv
  change ‖∑ i, A i (y, u y) (pd i (u - v) y)‖ ≤ _
  simp only [pd_sub (hu.differentiableAt one_ne_zero) (hv.differentiableAt one_ne_zero),
    map_sub, Finset.sum_sub_distrib, h1]
  have hz : R ((y, v y), p y) = 0 := sub_eq_zero.mpr h2.symm
  have h := hC.dist_le_mul ((y, u y), p y) h3 ((y, v y), p y) h4
  rw [hz, dist_zero_right, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self,
    max_eq_right dist_nonneg, max_eq_left dist_nonneg, dist_eq_norm] at h
  exact h

public theorem sym_unique_germ_of_energy [FiniteDimensional ℝ E]
    {A : Fin 4 → V 4 × E → E →L[ℝ] E} {F : V 4 × E → E} {B : V 4 × E → Form}
    (hτ : ContDiffAt ℝ 1 τ x)
    (hu : ContDiffAt ℝ 1 u x)
    (hv : ContDiffAt ℝ 1 v x)
    (hA : ∀ i, ContDiffAt ℝ 1 (A i) (x, u x))
    (hF : ContDiffAt ℝ 1 F (x, u x))
    (hB : ContDiffAt ℝ 1 B (x, u x))
    (hs : ∀ᶠ y in 𝓝 x, IsEnergy (B (y, u y)) ∧ ∀ i, IsSym (B (y, u y)) (A i (y, u y)))
    (hp : ∀ a, a ≠ 0 → 0 < ∑ i, pd i τ x * B (x, u x) (A i (x, u x) a) a)
    (hdu : ∀ᶠ y in 𝓝 x, ∑ i, A i (y, u y) (pd i u y) = F (y, u y))
    (hdv : ∀ᶠ y in 𝓝 x, ∑ i, A i (y, v y) (pd i v y) = F (y, v y))
    (hb : ∀ᶠ y in 𝓝 x, τ y = τ x → u y = v y) :
    u =ᶠ[𝓝 x] v := by
  refine sym_unique_germ hτ hu hv (fun i => hB.clm_comp (hA i))
    (hB.clm_apply hF) ?_ hp ?_ ?_ hb
  · filter_upwards [hs] with y hy i a b
    exact (hy.2 i a b).trans (hy.1.1 _ _)
  · filter_upwards [hdu] with y hy
    rw [← hy, map_sum]
    rfl
  · filter_upwards [hdv] with y hy
    rw [← hy, map_sum]
    rfl

end Quasilinear

/-! ## Finite propagation for symmetric systems -/

variable {g : V 4 → Mat 4 4} {K D : Set (V 4)}

private lemma kinetic_coord (A : Fin 4 → V 4 → E) :
    kinetic axis A (fun z => z 0) x = A 0 x := by
  rw [kinetic, (hasFDerivAt_apply (𝕜 := ℝ) 0 x).fderiv]
  simp [axis, Pi.single_apply]

/-- Symmetric form version. -/
public lemma Depends.sym_zero_flux [FiniteDimensional ℝ E]
    {A : Fin 4 → V 4 → Form} {u : V 4 → E}
    (h : Depends g K D)
    (hs : ∀ x ∈ K, Sliced (g x))
    (hu : ∀ x ∈ K, ContDiffAt ℝ 1 u x)
    (hA : ∀ i x, x ∈ K → ContDiffAt ℝ 1 (A i) x)
    (hpos : ∀ x ∈ K, ∀ w, w ≠ 0 → 0 < A 0 x w w)
    (hsym : ∀ x ∈ K, ∀ i v w, A i x v w = A i x w v)
    (hca : ∀ x ∈ K, (Cone.ofSlice (g x)).causal (fun i => A i x (u x) (u x)))
    {c : V 4 → ℝ} (hc : ContinuousOn c K)
    (hr : ∀ x ∈ K, ‖∑ i, A i x (pd i u x)‖ ≤ c x * ‖u x‖)
    (hb : ∀ x ∈ K ∩ D, u x = 0) :
    ∀ x ∈ K, u x = 0 := by
  intro x hx
  obtain ⟨L, hk, hxl, hsub, s, hs', hstep⟩ := oriented_piece h hx
  have ne : s ≠ 0 := abs_ne_zero.mp (hs'.symm ▸ one_ne_zero)
  obtain ⟨C, hC⟩ := (hk.image_of_continuousOn (hc.mono hsub)).bddAbove
  refine symmetric (L := axis) ne hk (fun x _ => contDiffAt_apply ℝ ℝ 0 x)
    (fun _ _ _ => contDiffAt_const)
    (fun y hy i => hA i y (hsub hy)) (fun y hy => hu y (hsub hy))
    (fun y hy => hsym y (hsub hy)) ?_ ?_ ?_ x hxl
  · intro y hy
    rw [kinetic_coord]
    exact hpos y (hsub hy)
  · intro _ _; refine ⟨C, .of_forall fun y hy => ?_⟩
    have hy := interior_subset hy
    exact test_bound ((hr y (hsub hy)).trans
      (mul_le_mul_of_nonneg_right (hC ⟨y, hy, rfl⟩) (norm_nonneg _)))
  · intro y hy nz
    have step := (hstep y hy).resolve_right fun d => nz (hb y ⟨hsub hy, d⟩)
    refine step.enters ne hk (hs y (hsub hy)) ?_
    convert hca y (hsub hy) using 1
    ext; simp [current, axis, Finset.sum_apply, Pi.single_apply]

/-- Causality of the energy flux in time+space form. -/
@[expose] public def CausalSymbol (g : Mat 4 4) (B : Form) (A : Fin 3 → E →L[ℝ] E) : Prop :=
  ∀ w, (Cone.ofSlice g).causal (tx (B w w) (fun i => -B (A i w) w))

/-- Finite propagation for a first-order system with positive symmetrizer and
causal fluxes. -/
public theorem Depends.sym_zero [FiniteDimensional ℝ E]
    {A : Fin 3 → V 4 → E →L[ℝ] E} {B : V 4 → Form} {u : V 4 → E}
    (h : Depends g K D)
    (hs : ∀ x ∈ K, Sliced (g x))
    (hu : ∀ x ∈ K, ContDiffAt ℝ 1 u x)
    (hA : ∀ i x, x ∈ K → ContDiffAt ℝ 1 (A i) x)
    (hB : ∀ x ∈ K, ContDiffAt ℝ 1 B x)
    (hen : ∀ x ∈ K, IsEnergy (B x))
    (hsym : ∀ i x, x ∈ K → IsSym (B x) (A i x))
    (hca : ∀ x ∈ K, CausalSymbol (g x) (B x) (fun i => A i x))
    {c : V 4 → ℝ} (hc : ContinuousOn c K)
    (hr : ∀ x ∈ K, ‖pd 0 u x - ∑ i, A i x (pd i.succ u x)‖ ≤ c x * ‖u x‖)
    (hb : ∀ x ∈ K ∩ D, u x = 0) :
    ∀ x ∈ K, u x = 0 := by
  let F : Fin 4 → V 4 → Form := Fin.cases B fun i x => -((B x).comp (A i x))
  refine Depends.sym_zero_flux (A := F) (c := fun x => ‖B x‖ * c x) h hs hu ?_
    (fun x hx => (hen x hx).2) ?_ ?_ ?_ ?_ hb
  · refine Fin.cases hB fun i => ?_
    simp only [F, Fin.cases_succ]
    exact fun x hx => ((hB x hx).clm_comp (hA i x hx)).neg
  · intro x hx
    refine Fin.cases (hen x hx).1 fun i v w => ?_
    simp only [F, Fin.cases_succ]
    exact congrArg Neg.neg ((hsym i x hx v w).trans ((hen x hx).1 _ _))
  · intro x hx
    have he : (fun i => F i x (u x) (u x)) =
        tx (B x (u x) (u x)) (fun i => -B x (A i x (u x)) (u x)) := by
      refine funext (Fin.cases rfl fun i => ?_)
      simp [F]
    rw [he]
    exact hca x hx (u x)
  · refine ContinuousOn.mul (fun x hx => ?_) hc
    have n : Continuous (fun v : Form => ‖v‖) := continuous_norm (E := Form)
    exact (n.continuousAt.comp (hB x hx).continuousAt).continuousWithinAt
  · intro x hx
    rw [Fin.sum_univ_succ]
    simp only [F, Fin.cases_zero, Fin.cases_succ, neg_apply,
      ContinuousLinearMap.comp_apply, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    rw [← map_sum, ← map_sub, mul_assoc]
    exact ((B x).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hr x hx) (norm_nonneg _))

end

namespace VarSymSystem

open _root_.Filter _root_.Set Propagation
open scoped _root_.ContDiff FastInstances FastInstances.Normed

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : V 4 → Mat 4 4} {K D : Set (V 4)} (S : VarSymSystem P E)
  {p : V 4 → P} {u v : V 4 → E}

private lemma c1 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P × E → F} (hf : ContDiffOn ℝ ∞ f S.dom) {q} (hq : q ∈ S.dom) :
    ContDiffAt ℝ 1 f q :=
  (hf.contDiffAt (S.open_dom.mem_nhds hq)).of_le (by simp)

/-- Uniqueness for a first-order quasilinear system on a dependence set;
causality is needed only at the first solution. Allows an arbitrary common
additive forcing. -/
public theorem unique [FiniteDimensional ℝ E]
    (h : Depends g K D)
    (hs : ∀ x ∈ K, Sliced (g x))
    (hp : ∀ x ∈ K, ContDiffAt ℝ 1 p x)
    (hu : ∀ x ∈ K, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ K, ContDiffAt ℝ 1 v x)
    (hdu : ∀ x ∈ K, (p x, u x) ∈ S.dom)
    (hdv : ∀ x ∈ K, (p x, v x) ∈ S.dom)
    (hca : ∀ x ∈ K, CausalSymbol (g x) (S.B (p x, u x)) (fun i => S.A i (p x, u x)))
    (hr : EqOn (S.resid p u) (S.resid p v) K)
    (hb : ∀ x ∈ K ∩ D, u x = v x) :
    ∀ x ∈ K, u x = v x := by
  let input (w : V 4 → E) (x : V 4) := ((p x, w x), grad v x)
  let R (q : (P × E) × (Fin 4 → E)) :=
    S.F q.1 - (q.2 0 - ∑ i, S.A i q.1 (q.2 i.succ))
  have hR (q : (P × E) × (Fin 4 → E)) (hq : q.1 ∈ S.dom) : ContDiffAt ℝ 1 R q := by
    have hq' (i) : ContDiffAt ℝ 1 (fun q : (P × E) × (Fin 4 → E) => q.2 i) q :=
      (contDiffAt_apply ℝ _ i _).comp q contDiffAt_snd
    exact ((c1 S S.smooth_F hq).comp q contDiffAt_fst).sub ((hq' 0).sub
      (.sum fun i _ => ((c1 S (S.smooth_A i) hq).comp q contDiffAt_fst).clm_apply (hq' _)))
  intro z hz
  obtain ⟨L, hk, hz, hsub, s, hs', hstep⟩ := oriented_piece h hz
  have him (w) (hw : ∀ x ∈ K, ContDiffAt ℝ 1 w x) : IsCompact (input w '' L) := by
    refine hk.image_of_continuousOn fun x hx => ?_
    have hx := hsub hx
    exact (((hp x hx).prodMk (hw x hx)).continuousAt.prodMk
      ((hv x hx).grad (k := 0) (by simp)).continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := lipschitz_of_c1 ((him u hu).union (him v hv)) (f := R) (by
    rintro _ (⟨x, hx, rfl⟩|⟨x, hx, rfl⟩)
    · exact hR _ (hdu x (hsub hx))
    · exact hR _ (hdv x (hsub hx)))
  apply sub_eq_zero.mp
  refine (depends_step hs' hk hstep).sym_zero (u := u - v)
    (A := fun i x => S.A i (p x, u x)) (B := fun x => S.B (p x, u x)) (c := fun _ => C)
    (fun x hx => hs x (hsub hx))
    (fun x hx => (hu x (hsub hx)).sub (hv x (hsub hx)))
    (fun i x hx => (c1 S (S.smooth_A i) (hdu x (hsub hx))).comp x
      ((hp x (hsub hx)).prodMk (hu x (hsub hx))))
    (fun x hx => (c1 S S.smooth_B (hdu x (hsub hx))).comp x
      ((hp x (hsub hx)).prodMk (hu x (hsub hx))))
    (fun x hx => S.energy _ (hdu x (hsub hx)))
    (fun i x hx => S.sym i _ (hdu x (hsub hx)))
    (fun x hx => hca x (hsub hx)) continuousOn_const ?_
    (fun x hx => sub_eq_zero.mpr (hb x ⟨hsub hx.1, hx.2⟩)) z hz
  intro x hx
  have hm := hsub hx
  simp only [pd_sub ((hu x hm).differentiableAt one_ne_zero)
    ((hv x hm).differentiableAt one_ne_zero), map_sub, Finset.sum_sub_distrib]
  have hd := hC.dist_le_mul (input u x) (Or.inl ⟨x, hx, rfl⟩) (input v x) (Or.inr ⟨x, hx, rfl⟩)
  unfold input at hd
  rw [dist_eq_norm_sub, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self,
      max_eq_right dist_nonneg, max_eq_left dist_nonneg, dist_eq_norm_sub] at hd
  rw [sub_sub_sub_comm, rearrange (show _ - _ = _ - _ from hr hm)]
  exact hd

open scoped Topology in
/-- Periodic uniqueness on a slab for the homogeneous problem. -/
public theorem periodic_unique [FiniteDimensional ℝ E]
    {I : Set ℝ} (o : IsOpen I) (c : IsPreconnected I)
    (hp : ∀ x ∈ slab I, ContDiffAt ℝ 1 p x)
    (hu : ∀ x ∈ slab I, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ slab I, ContDiffAt ℝ 1 v x)
    (pu : PerOn I u) (pv : PerOn I v)
    (dom : ∀ x ∈ slab I, (p x, u x) ∈ S.dom)
    (ru : ∀ x ∈ slab I, S.resid p u x = 0)
    (rv : ∀ x ∈ slab I, S.resid p v x = 0)
    {τ : ℝ} (hτ : τ ∈ I) (data : slice u τ = slice v τ) :
    EqOn u v (slab I) := by
  have germ (x : V 4) (hx : x ∈ slab I) (he : slice u (x 0) = slice v (x 0)) :
      u =ᶠ[𝓝 x] v := by
    let f (z : V 4 × E) := (p z.1, z.2)
    let A : Fin 4 → V 4 × E → E →L[ℝ] E :=
      Fin.cases (fun _ => .id ℝ E) fun i z => -S.A i (f z)
    have hf : ContDiffAt ℝ 1 f (x, u x) :=
      ((hp x hx).comp _ contDiffAt_fst).prodMk contDiffAt_snd
    have m : f (x, u x) ∈ S.dom := dom _ hx
    have n := (isOpen_slab o).eventually_mem hx
    have eqn {w : V 4 → E} (h : ∀ y ∈ slab I, S.resid p w y = 0) :
        ∀ᶠ y in 𝓝 x, ∑ i, A i (y, w y) (pd i w y) = S.F (f (y, w y)) := by
      filter_upwards [n] with y hy
      simp only [Fin.sum_univ_succ, A, Fin.cases_zero, Fin.cases_succ, ContinuousLinearMap.id_apply,
        neg_apply, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      exact sub_eq_zero.mp (h _ hy)
    refine sym_unique_germ_of_energy (A := A) (F := S.F ∘ f) (B := S.B ∘ f)
      (τ := fun y => y 0) (contDiff_apply ..).contDiffAt (hu x hx) (hv x hx)
      (Fin.cases contDiffAt_const fun i => ((c1 S (S.smooth_A i) m).comp _ hf).neg)
      ((c1 S S.smooth_F m).comp _ hf) ((c1 S S.smooth_B m).comp _ hf)
      ?_ ?_ (eqn ru) (eqn rv) ?_
    · filter_upwards [n] with y hy
      have hd := dom y hy
      refine ⟨S.energy _ hd, Fin.cases (fun _ _ => rfl) fun i a b => ?_⟩
      simp only [A, Fin.cases_succ, neg_apply, map_neg]
      exact congrArg Neg.neg (S.sym i _ hd a b)
    · intro a ha
      simpa [pd_proj, A] using (S.energy _ m).2 a ha
    · refine .of_forall fun y hy => ?_
      rw [← hy] at he
      simpa only [slice_apply, tx_sp] using congrFun he (sp y)
  let D := {t ∈ I | slice u t = slice v t}
  have op : IsOpen D := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro t ⟨ht, h⟩
    have near : ∀ᶠ z in 𝓝 t ×ˢ 𝓝ˢ (Metric.closedBall (0 : V 3) (1 / 2)),
        slice u z.1 z.2 = slice v z.1 z.2 := by
      apply (isCompact_closedBall ..).mem_prod_nhdsSet_of_forall
      intro x _
      rw [← nhds_prod_eq]
      exact ((continuousAt_fst (p := (t, x))).tx continuousAt_snd).eventually
        (germ (tx t x) ht h)
    filter_upwards [near.curry, o.mem_nhds ht] with s e hs
    refine ⟨hs, funext fun x => ?_⟩
    rw [← (pu s hs).reduce x, ← (pv s hs).reduce x]
    exact e.self_of_nhdsSet _ (mem_closedBall_zero_iff.mpr (norm_reduce_le _))
  suffices I ⊆ D from eqOn_slab_iff.mpr fun _ ht => (this ht).2
  refine c.subset_of_closure_inter_subset op ⟨_, hτ, hτ, data⟩ ?_
  rintro t ⟨h, ht⟩
  have ct {w : V 4 → E} (hw : ∀ x ∈ slab I, ContDiffAt ℝ 1 w x) :
      ContinuousAt (slice w) t :=
    continuousAt_pi.mpr fun x =>
      (hw (tx t x) ht).continuousAt.comp
        (f := fun s => tx s x) (continuousAt_id.tx continuousAt_const)
  exact ⟨ht, tendsto_nhds_unique_of_frequently_eq (ct hu) (ct hv)
    ((mem_closure_iff_frequently.mp h).mono fun _ e => e.2)⟩

end VarSymSystem

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

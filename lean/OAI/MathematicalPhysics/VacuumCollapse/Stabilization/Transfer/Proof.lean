module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction.Finish
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Transfer.API
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeRaise
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastBase
import OAI.MathematicalPhysics.VacuumCollapse.IVDualMeasure
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Transfer

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Transferring a matrix family

At the neutral center, identify spectral packets and their quadratic
obstruction between the two reductions. Then nearby, a change of
basis dependent on the disk parameter identifies both actions.
Control this basis Lipschitzly using closed range modulo gauge
and spectral estimates, to get Lipschitz reparametrization.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

/-!
## Strict derivative of conjugation by a moving basis

If basis change depends Lipschitzly on an endomorphism, conjugation
is strictly differentiable at identity (where the derivative in the
basis-change slot vanishes). We get a local Lipschitz inverse.
-/

section

open Set Filter Asymptotics
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def LipNear (f : E → F) (x : E) : Prop :=
  ∃ K, ∃ S ∈ 𝓝 x, LipschitzOnWith K f S

theorem strict_graph {f : E → F} {x} {g : E × F → E} {L : E →L[ℝ] E}
    (hf : LipNear f x) (hg : HasStrictFDerivAt g (L.comp (.fst ..)) (x, f x)) :
    HasStrictFDerivAt (fun v => g (v, f v)) L x := by
  obtain ⟨K,S,hS,hf⟩ := hf
  have h := LipschitzWith.id.lipschitzOnWith.prodMk hf
  have c := (h.continuousOn.continuousAt hS).tendsto
  have t : Tendsto (fun p : E × E => ((p.1, f p.1), (p.2, f p.2))) (𝓝 (x,x))
      (𝓝 ((x,f x),(x,f x))) :=
    (c.comp (show ContinuousAt Prod.fst (x,x) from continuousAt_fst)).prodMk_nhds
      (c.comp (show ContinuousAt Prod.snd (x,x) from continuousAt_snd))
  refine hasStrictFDerivAt_iff_isLittleO.mpr
    ((hg.isLittleO.comp_tendsto t).trans_isBigO (isBigO_iff.mpr ⟨↑(max 1 K), ?_⟩))
  filter_upwards [prod_mem_nhds hS hS] with p hp
  exact h.norm_sub_le hp.1 hp.2

local notation "A" => E →L[ℝ] E
local notation "B" => E ≃L[ℝ] E

def move (p : A × A) : A := Ring.inverse p.2 * (p.1 - 1) * p.2 + 1

theorem move_eq (e : B) (x v) :
    e (move (x,e) v) = x (e v) := by
  have h : Ring.inverse (e : A) = e.symm := Ring.inverse_unit e.toUnit
  unfold move
  rw [h]
  change e (e.symm (x (e v) - e v) + v) = _
  rw [map_add, ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]

variable [CompleteSpace E]

theorem strict (e : B) :
    HasStrictFDerivAt move
      ((e.symm.arrowCongr e.symm).toContinuousLinearMap.comp (.fst ..))
      (1,(e : A)) := by
  have hi := (hasStrictFDerivAt_ringInverse (𝕜 := ℝ) e.toUnit).comp (f := Prod.snd)
    ((1 : A),(e.toUnit : A)) hasStrictFDerivAt_snd
  apply ((((hi.mul' (hasStrictFDerivAt_fst.sub_const 1)).mul'
    hasStrictFDerivAt_snd).add_const 1)).congr_fderiv
  simp only [Pi.mul_apply, Ring.inverse_unit, sub_self, mul_zero, MulOpposite.op_zero]
  apply ContinuousLinearMap.ext
  intro p
  change (0 : A) * p.2 + ((e.symm : A) * p.1 + _ * (0 : A)) * (e : A) = _
  rw [zero_mul, mul_zero, zero_add, add_zero]
  rfl

theorem inverse {L : (A) → B}
    (h : LipNear (fun x => (L x : A)) 1) :
    ∃ m : (A) → A, m 1 = 1 ∧ LipNear m 1 ∧ Tendsto m (𝓝 1) (𝓝 1) ∧
      ∀ᶠ x in 𝓝 1, ∀ v, L (m x) (x v) = m x (L (m x) v) := by
  let f (x : A) := move (x, L x)
  have h1 : f 1 = 1 := by simp [f, move]
  let e := (L 1).symm.arrowCongr (L 1).symm
  have hf : HasStrictFDerivAt f e.toContinuousLinearMap 1 :=
    strict_graph h (strict (L 1))
  let m := hf.localInverse _ _ _
  have he : ∀ᶠ x in 𝓝 (f 1), f (m x) = x := hf.eventually_right_inverse
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · exact (congrArg m h1.symm).trans hf.localInverse_apply_image
  · rw [← h1]
    exact hf.to_localInverse.exists_lipschitzOnWith
  · simpa only [h1] using hf.localInverse_tendsto
  · rw [h1] at he
    exact he.mono fun x hx v =>
      (congrArg _ (DFunLike.congr_fun hx.symm v)).trans (move_eq _ _ _)

end

/-!
## Lipschitz tests and short edges

For maps out of a normed space into a gauge space, we use a local
Lipschitz property in ultrafilter form. This bridges box estimates
and ordinary local Lipschitz estimates.
-/

section

open Set Filter SmoothBranching.Ultra Stabilization.Branching.Ultra
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] {a : E}
variable {F : Type} [AddCommGroup F] [Module ℝ F] {p : Gauge F}

/-- Bounded in gauge and locally Lipschitz. -/
structure Controlled (p : Gauge F) (a : E) (f : E → F) : Prop where
  valid : p.Valid
  bound {x : Hy E} : Near (𝓝 a) x → f x ≲g[p] 1
  delta {x y : Hy E} : Near (𝓝 a) x → Near (𝓝 a) y → f x - f y ≲g[p] dist x y

variable {f g : E → F} {x y : Hy E}

theorem near_small {u : Hy ℝ} (h : Near (𝓝 0) u) : u ≺₀[Budget.base] 1 := by
  refine Budget.little_base.mpr fun ε he => ?_
  simpa using h.mem (Metric.closedBall_mem_nhds (0:ℝ) he)

theorem near_dist (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y) :
    dist x y ≺₀[Budget.base] 1 := near_small (by simpa using hx.dist hy)

namespace Controlled
open scoped SmoothBranching.FilterAll

theorem congr (h : Controlled p a f) (he : f =ᶠ[𝓝 a] g) : Controlled p a g :=
  ⟨h.valid, fun hx => (h.bound hx).congr (hx.mem he),
    fun hx hy => (h.delta hx hy).congr (by
      filter_upwards [hx.mem he, hy.mem he] with _ h1 h2 using congrArg₂ _ h1 h2)⟩

theorem small (h : Controlled p a f) (hx : Near (𝓝 a) x) :
    f x - f a ≺₀g[p] 1 :=
  (h.delta hx (.const a)).trans_rel (near_dist hx (.const a))

theorem scaled (h : Controlled p a f) (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y)
    {t : Hy ℝ} (ht : Near (𝓝 0) (t * dist x y)) :
    t • (f x - f y) ≺₀g[p] 1 :=
  (h.valid.evValid.smul (.refl _) (h.delta hx hy)).trans_rel (near_small ht)

theorem of_lip (hp : p.Valid) (ha : p.mem (f a)) {S : Set E} (hS : S ∈ 𝓝 a) (C : ℝ)
    (hl : ∀ b ∈ S, ∀ c ∈ S, p (f b - f c) (C * dist b c)) :
    Controlled p a f := by
  have d {x y : Hy E} (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y) :
      f x - f y ≲g[p] dist x y :=
    ⟨_, filter_all _ => hl x ¡(hx.mem hS) y ¡(hy.mem hS), Budget.base.of_bound (.const_mul C .rfl)⟩
  refine ⟨hp, fun {x} hx => ?_, d⟩
  have e := (d hx (.const a)).trans (GRel.bound (near_dist hx (.const a)))
  simpa using hp.evValid.add e (hp.bound_const ha)

end Controlled

variable {G : Type} [NormedAddCommGroup G]

theorem LipNear.controlled [NormedSpace ℝ G] {f : E → G} (hf : LipNear f a) :
    Controlled .ofNorm a f := by
  obtain ⟨K,S,hS,hl⟩ := hf
  exact Controlled.of_lip Gauge.ofNorm_valid ⟨_, le_rfl⟩ hS K
    (fun _ hb _ hc => (dist_eq_norm ..).symm.le.trans (hl.dist_le_mul _ hb _ hc))

namespace Controlled

private theorem real {t s : Hy ℝ} (h : t ≲g[Gauge.ofNorm] s) :
    t ≲[Budget.base] s :=
  (Budget.Bound.of_abs_le (y := ‖t‖) (.of_forall (by simp))).trans (gbound_ofNorm_iff.mp h)

theorem smul (h : Controlled p a f) {j : E → ℝ} (hj : LipNear j a) :
    Controlled p a (fun z => j z • f z) := by
  have hp := h.valid.evValid
  have c := hj.controlled
  refine ⟨h.valid, fun hx => ?_, fun {x y} hx hy => ?_⟩
  · simpa only [mul_one] using hp.smul (real (c.bound hx)) (h.bound hx)
  · have h₁ := hp.smul (real (c.bound hx)) (h.delta hx hy)
    have h₂ := hp.smul (real (c.delta hx hy)) (h.bound hy)
    simp only [one_mul, mul_one] at h₁ h₂
    simpa only [smul_sub, sub_smul, sub_add_sub_cancel] using hp.add h₁ h₂

theorem sum (hp : p.Valid) {I : Type} [Fintype I] {q : E → I → F}
    (hq : ∀ i, Controlled p a (q · i)) :
    Controlled p a (fun z => ∑ i, q z i) := by
  refine ⟨hp, fun hx => hp.evValid.sum (fun i _ => (hq i).bound hx), fun hx hy => ?_⟩
  simp only [← Finset.sum_sub_distrib]
  exact hp.evValid.sum (fun i _ => (hq i).delta hx hy)

end Controlled

theorem lipNear_of_scaled [NormedSpace ℝ G] {f : E → G}
    (h : ∀ {x y : Hy E}, Near (𝓝 a) x → Near (𝓝 a) y →
      ∀ {t : Hy ℝ}, Near (𝓝 0) (t * dist x y) → Near (𝓝 0) (t • (f x - f y))) :
    LipNear f a := by
  have s : ∀ᶠ z in 𝓝 ((a,a),(0:ℝ)), ∀ t : ℝ, z.2 = t * dist z.1.1 z.1.2 →
      t • (f z.1.1 - f z.1.2) ∈ Metric.closedBall 0 1 :=
    eventually_iff_near.mpr fun _ hz => ev_forall'.mpr fun _ => ev_imp.mpr fun ht =>
      (h hz.fst.fst hz.fst.snd (hz.snd.congr ht)).mem (Metric.closedBall_mem_nhds _ one_pos)
  obtain ⟨S,hS,T,hT,g⟩ := mem_nhds_prod_iff.mp s
  obtain ⟨B,hB,C,hC,u⟩ := mem_nhds_prod_iff.mp hS
  obtain ⟨δ,hδ,hTδ⟩ := (frequently_gt_nhds (0:ℝ)).and_eventually hT |>.exists
  refine ⟨⟨δ⁻¹, by positivity⟩, _, inter_mem hB hC, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  by_cases e : x = y
  · simp [e]
  have d := dist_pos.mpr e
  have w := g (a := ((x,y),δ)) ⟨u ⟨hx.1,hy.2⟩, hTδ⟩ (δ / dist x y)
    (div_mul_cancel₀ _ d.ne').symm
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hδ d), div_mul_eq_mul_div, div_le_one d] at w
  rw [dist_eq_norm]
  exact (le_inv_mul_iff₀ hδ).mpr w

theorem Controlled.lipNear [NormedSpace ℝ G] {f : E → G}
    (h : Controlled .ofNorm a f) : LipNear f a := by
  apply lipNear_of_scaled
  intro x y hx hy t ht
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Gauge.ofNorm_valid.evValid.little_one.mp (h.scaled hx hy ht) (ε/2) (half_pos he)]
    with i hi
  rw [dist_zero_right]
  exact lt_of_le_of_lt hi (half_lt_self he)

local notation "b₀" => Box.unit ∅

abbrev line (x y : E) : Cu E := (b₀).join y x

abbrev segment (x y : E) := (b₀).raise (dist x y)

theorem dim_segment (x y : E) : (segment x y).dim = 1 :=
  Box.dim_raise b₀ _

theorem near_line (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y) (s : Hy (Finset ℕ)) :
    Near (𝓝 a) (vertex s (line x y)) := by
  intro S hS
  change Ev (vertex s (line x y) ∈ S)
  filter_upwards [hx.mem hS, hy.mem hS] with i hi hj
  change (if (b₀).newAxis ∈ s then x else y) ∈ S
  split <;> assumption

theorem Controlled.edge (h : Controlled p a f)
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y) :
    f (line x y) ≲g[p.box (segment x y)] 1 := by
  have hp := h.valid.evValid
  have hd := (h.delta hx hy).const_box hp b₀
  have H := ((h.bound hy).const_box hp b₀).box_raise (y := f x) hp
    (by simpa only [one_mul] using hd) (GRel.bound (near_dist hx hy))
  exact H.congr (.of_forall (by intro _; funext; exact (Box.map_join _ _ _ f).symm))

theorem controlled_of_edge (hp : p.Valid)
    (h : ∀ {x y : Hy E}, Near (𝓝 a) x → Near (𝓝 a) y →
      f (line x y) ≲g[p.box (segment x y)] 1) :
    Controlled p a f := by
  refine ⟨hp, fun {x} hx => ?_, fun {x y} hx hy => ?_⟩
  · exact ((h hx hx).vertex (s := ∅) (.of_forall (by intro _; exact Finset.empty_subset _))).congr
      (.of_forall (by
        intro _
        change f (if (b₀).newAxis ∈ (∅ : Finset ℕ) then x else x) = _
        rw [ite_self]))
  · by_cases e : Ev (x = y)
    · exact hp.evValid.zero.congr (e.mono fun hxy => by rw [hxy, sub_self])
    · have hd := GBound.delta_of_box_raise_map f (x := y) (y := x) (h hx hy) hp.evValid
        ((ev_not.mpr e).mono fun h => dist_ne_zero.mpr h)
      simpa only [one_mul] using hd.of_const_box

theorem LipNear.post [NormedSpace ℝ G] {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E → G} (hf : LipNear f a) {g : G → H} {g'}
    (hg : HasStrictFDerivAt g (𝕜 := ℝ) g' (f a)) :
    LipNear (fun x => g (f x)) a := by
  obtain ⟨_,_,hs,hf⟩ := hf
  obtain ⟨_,_,ht,hg⟩ := hg.exists_lipschitzOnWith
  exact ⟨_, _, inter_mem hs (hf.continuousOn.continuousAt hs ht),
    hg.comp (hf.mono inter_subset_left) (fun _ h => h.2)⟩

end

open Set Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => V 4

open Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor Stabilization.East Stabilization.Obstruction

variable {d : ℕ} {P β : ℝ}

local notation "End" d:arg => V d →L[ℝ] V d
local notation "U" => Ground (Ten ℝ)

/-!
## Secants modulo gauge

Korn closed range with finite-dimensional added modes gives a stable
decomposition. If backgrounds, added modes and targets vary by a small
amount (scaled difference tends to zero on compacta), so do the
finite-dimensional coefficients in any representations of the target
by the added modes plus pure gauges. Only disjointness in the limit is
needed.
-/

section
open SmoothBranching.Extensions

variable {I : Type} {τ : I → ℝ} {l : Filter I}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Secant (r : ℕ) (l : Filter I) (τ : I → ℝ) (a b : I → Ground E)
    (c : Ground E) : Prop where
  left : Limit r l a c
  right : Limit r l b c
  delta : Limit r l (fun i => τ i • (a i - b i)) 0

open SmoothBranching.WJ Stabilization.Branching.WJ _root_.Matrix

structure Pair (r : ℕ) (l : Filter I) (τ : I → ℝ)
    (a b : I → X → E) (c : X → E) (z : X) : Prop where
  left : TendsCAt r l a c z
  right : TendsCAt r l b c z
  delta : TendsCAt r l (fun i y => τ i • (a i y - b i y)) (fun _ => 0) z

variable {z : X} {r : ℕ} {a b : I → X → E} {c : X → E}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem pair_same (h : TendsCAt r l a c z) : Pair r l τ a a c z :=
  ⟨h, h, by simpa using contDiffAt_const.tendsCAt⟩

theorem Pair.prod {f g : I → X → F} {w : X → F}
    (h : Pair r l τ a b c z) (j : Pair r l τ f g w z) :
    Pair r l τ (fun i y => (a i y, f i y)) (fun i y => (b i y, g i y))
      (fun y => (c y, w y)) z :=
  ⟨h.left.prodMk j.left, h.right.prodMk j.right, h.delta.prodMk j.delta⟩

theorem Pair.post [CompleteSpace F] (h : Pair r l τ a b c z)
    {f : E → F} (hf : ContDiffAt ℝ (r+1) f (c z)) :
    Pair r l τ (fun i y => f (a i y)) (fun i y => f (b i y)) (fun y => f (c y)) z := by
  have hf' := hf.of_le le_self_add
  refine ⟨h.left.post hf', h.right.post hf', ?_⟩
  simpa using h.right.smul_sub_post h.left h.delta hf.tendsCAt le_rfl (by simp)

theorem Pair.lower (h : Pair 2 l τ a b c z) : Pair 1 l τ a b c z :=
  ⟨h.left.of_le (by decide), h.right.of_le (by decide), h.delta.of_le (by decide)⟩

theorem tends_pd (h : TendsCAt 2 l a c z) (k) :
    TendsCAt 1 l (fun i => pd k (a i)) (pd k c) z :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const.tendsCAt

theorem Pair.jet (h : Pair 2 l τ a b c z) :
    Pair 1 l τ (fun i => WJ.j1 (a i)) (fun i => WJ.j1 (b i)) (WJ.j1 c) z := by
  apply h.lower.prod
  refine ⟨.pi (tends_pd h.left), .pi (tends_pd h.right), .pi fun k => ?_⟩
  refine (tends_pd h.delta k).congr ?_ (.of_forall fun _ => pd_const _)
  filter_upwards [h.left.eventually_differentiableAt (by decide),
    h.right.eventually_differentiableAt (by decide)] with ix ha hb
  change pd k (τ ix.1 • (a ix.1 - b ix.1)) ix.2 = _
  rw [pd_const_smul, pd_sub ha hb]
  rfl

variable {D : Set (V 3)} {L R : I → U} {u : U}

open Stabilization.Branching.EAlg.Reduced in
theorem pair_drape {W : I → Ground X} {w : Ground X} (hu : Background P D 2 u)
    (hs : Secant 2 l τ L R u) (hw : Limit 2 l W w) :
    Pair 1 l τ (fun i => drape .e (L i) (W i)) (fun i => drape .e (R i) (W i))
      (drape .e u w) z := by
  have h : Pair 2 l τ (fun i => (L i).uncurry) (fun i => (R i).uncurry) u.uncurry z :=
    ⟨hs.left z trivial, hs.right z trivial, hs.delta z trivial⟩
  have h₁ := (pair_same (seam_cd .e).tendsCAt).prod h
  have hg := h₁.post (phys_cd contDiffAt_fst contDiffAt_snd)
  have ht := h₁.lower.post
    ((theta_cd contDiffAt_fst contDiffAt_snd).exp.inv (Real.exp_ne_zero _))
  have hl := (hg.jet.prod (pair_same (hw z trivial)).jet).post
    (lie_cd contDiffAt_fst contDiffAt_snd)
  have hs' := (ht.prod hl).post (contDiffAt_fst.smul contDiffAt_snd)
  have hm := h.lower.post ((lift_cd contDiffAt_id).matrix_inv (lift_det (hu.good _)))
  unfold drape
  exact (hm.prod hs').post (contDiffAt_fst.matrix_mulVec contDiffAt_snd)

theorem pick_eventually {Y : Type} [Nonempty Y] {p : I → Y → Prop}
    (h : ∀ᶠ i in l, ∃ y, p i y) : ∃ y : I → Y, ∀ᶠ i in l, p i (y i) := by
  classical
  exact ⟨fun i => Classical.epsilon (p i), h.mono fun _ => Classical.epsilon_spec⟩

def Holds (P : ℝ) (D : Set (V 3)) (u : U) (M : V d →ₗ[ℝ] U)
    (x : V d) (h : U) : Prop :=
  Background P D 2 u ∧ ∃ w, Supported D 2 w ∧ h = M x + pureGauge u w

theorem secant_repr {l : Ultrafilter I} (hu : Background P D 2 u) (hD : D.Nonempty)
    (hs : Secant 2 l τ L R u) {M M' : I → V d →ₗ[ℝ] U} {M₀ : V d →ₗ[ℝ] U}
    (hm : ∀ x, Secant 1 l τ (M · x) (M' · x) (M₀ x))
    (disjoint : ∀ x w, Supported D 2 w → M₀ x = pureGauge u w → x = 0)
    {H H' : I → U} {h} (ht : Secant 1 l τ H H' h)
    {f f' : I → V d}
    (ha : ∀ᶠ i in (l : Filter I), Holds P D (L i) (M i) (f i) (H i))
    (hb : ∀ᶠ i in (l : Filter I), Holds P D (R i) (M' i) (f' i) (H' i)) :
    Tendsto (fun i => τ i • (f i - f' i)) l (𝓝 0) := by
  obtain ⟨W', hw'⟩ := pick_eventually (hb.mono fun _ hi => hi.2)
  obtain ⟨_, _, _, _, hf', ht'⟩ := hu.closed_repr hD
    (hb.mono fun _ hi => hi.1) hs.right (fun x => (hm x).right) disjoint ht.right hw'

  have tm := tends_modes (L := 0) (M := fun i => τ i • (M i - M' i))
    (fun x => (hm x).delta) hf'
  let J i := τ i • (H i - H' i) -
    τ i • (M i (f' i) - M' i (f' i)) -
    τ i • (pureGauge (L i) (W' i) - pureGauge (R i) (W' i))
  have tg : Limit 1 l (fun i => τ i •
      (pureGauge (L i) (W' i) - pureGauge (R i) (W' i))) 0 := by
    intro z hz
    have hp := (pair_drape (z := z) hu hs ht').delta
    simp only [← uncurry_pureGauge] at hp
    exact hp
  have th : Limit 1 l J (0 - 0 - 0) := fun z hz =>
    ((ht.delta z hz).sub (tm z hz)).sub (tg z hz)
  rw [sub_zero, sub_zero] at th

  obtain ⟨W, hw⟩ := pick_eventually (ha.mono fun _ hi => hi.2)
  obtain ⟨x,w,hx,e,hf,_⟩ := hu.closed_repr hD
    (ha.mono fun _ hi => hi.1) hs.left (fun x => (hm x).left) disjoint th
    (f := fun i => τ i • (f i - f' i)) (W := fun i => τ i • (W i - W' i)) (by
      filter_upwards [hw,hw'] with i a b
      refine ⟨(a.1.sub b.1).smul _, ?_⟩
      unfold J
      rw [a.2, b.2, map_smul, pureGauge_smul, ← smul_add, map_sub,
        pureGauge_sub _ (a.1.regular.of_le (by decide)) (b.1.regular.of_le (by decide)),
        ← smul_sub, ← smul_sub]
      congr 1
      abel)
  have : x = 0 := disjoint _ _ hx.neg (by rw [pureGauge_neg, eq_neg_iff_add_eq_zero, ← e])
  rwa [this] at hf

end

/-!
## Changing reduction at the base point

Assume two stably gauged reductions, with a neutral finite-dimensional
spectral space (above some slightly negative cut) in the first.
Then above a slightly adjusted cut in the second one also has a neutral
spectral space, of the same dimension and with the same obstruction
operator in suitable coordinates.
-/

section

variable {d' : ℕ} {β' : ℝ} (p : Station d P β) (q : Station d' P β')
variable [ClipAPI] [PanelAPI] [LabelAPI] [RunAPI] [Green.Dichotomy] [StateAPI]

private theorem grows_new (n : p.Neutral) (hb : β' < 0) :
    Return.Grows p.S (β' * P) := by
  have h : p.S = 1 := LinearEquiv.ext fun x => by rw [p.auto, n.action]; rfl
  rw [h]
  exact Return.grows_one.down (mul_neg_of_neg_of_pos hb p.pos).le

theorem grows_old (hb : β ≤ β') :
    Return.Grows q.S (β * P) :=
  q.grows.down (mul_le_mul_of_nonneg_right hb q.pos.le)

variable [Machine.ThermalAPI]
variable [RegAPI] [Micro.ParaPhysAPI] [Taylor.API] [WardAPI] [GeometryAPI]

private theorem dim_neutral (n : p.Neutral) (le : β ≤ β') (hb : β' < 0) (hu : p.u = q.u) :
    d = d' ∧ q.Neutral := by
  obtain ⟨_, _, i, _⟩ := p.change_reduction q (grows_new p n hb) hu
  obtain ⟨_, _, j, _, e, _⟩ := q.change_reduction p (grows_old q le) hu.symm
  have hd := le_antisymm (LinearMap.finrank_le_finrank_of_injective i)
    (LinearMap.finrank_le_finrank_of_injective j)
  refine ⟨by simpa [V] using hd, hb, ContinuousLinearMap.ext fun v => j ?_⟩
  rw [e, n.action]
  rfl

variable [CovarianceAPI] [Square.API]

private theorem armed (q : Station d P β') (n : p.Neutral) (n' : q.Neutral) (hu : p.u = q.u)
    {k} (h : Armed k p.Q) : Armed k q.Q := by
  obtain ⟨L,Y,i,tY,_,e⟩ := p.change_reduction q (grows_new p n n'.rate) hu
  have cY v : Obstruction.Cycle P outside 12 (Y v) :=
    ⟨(tY.support v).of_le (by decide),
      periodic_iff.mpr (by rw [tY.shift, p.auto, n.action]; rfl)⟩
  have key v : q.Q (L v) (L v) = L (p.Q v v) := by
    obtain ⟨k,hk,hs,hj⟩ := n.exists_shift v
    have := p.frame.low
    obtain ⟨l,hl,f⟩ := (p.background.of_le p.lo).gauge_path
      (by decide : 4 ≤ 11) (n.cycle p.lo v) (cY v).neg
    have hj' := f k (hk.regular.of_le (by omega)) hj
    rw [hu, e, pureGauge_neg, add_neg_cancel_right] at hj'
    refine n'.recover_square ((hk.of_le (by omega)).add hl.toSupported) hj' (cY (p.Q v v)) ?_
    change advance P k + advance P l = _
    rw [hs, e, periodic_iff.mp hl.periodic, add_right_comm]
  refine h.transfer L L i fun x y => ?_
  have s := key (x+y)
  simp only [map_add, add_apply] at s
  rw [key x, key y, q.packet.formulas.symm _ (L x), p.packet.formulas.symm y x] at s
  apply smul_right_injective _ (by decide : (2 : ℕ) ≠ 0)
  simp only [two_smul]
  simp only [← add_assoc, add_left_inj] at s
  simpa only [add_assoc, add_right_inj] using s

theorem center [BaseAPI] [Return.API] {θ : Turf} (rate : -0.1 ≤ β) (n : p.Neutral) {t : Setup}
    (ht : Stable θ p.γ P p.k t p.u) (hc : (t.expand 0).C p.u = 0)
    {k} (h : Armed k p.Q) :
    ∃ β' ∈ Ioo β 0, ∃ R' : Reader d,
      Frame θ p.γ P p.k t p.u β' R' ∧
      Armed k ((cell t p.u).square p.γ P β' R') := by
  obtain ⟨β', hb, hg⟩ := (ht.frozen_ret rate).gap_dense le_rfl n.rate
  have ge : -0.1 ≤ β' := rate.trans hb.1.le
  obtain ⟨d', R', hR⟩ := ((ht.frozen_ret ge).spectral.atGap hg).reads
  have f : Frame θ p.γ P p.k t p.u β' R' := ⟨ht, ge, hg, hR⟩
  let q := Station.ofFrame f p.vac hc
  obtain ⟨rfl,hq⟩ := dim_neutral p q n hb.1.le hb.2 rfl
  exact ⟨β', hb, R', f, armed p q n hq rfl h⟩

end

/-!
## Study of a family of spectral stations

A Lipschitz family through a frame has a persistent frame,
and on translated period slabs its action and canonical modes
are locally Lipschitz gauge functions.
-/

section

open SmoothBranching.Ultra Stabilization.Branching.Ultra
variable {θ : Turf} {γ : ℕ}

local notation "k" => (600000 : ℕ)

structure Study (θ : Turf) (γ : ℕ) (P β : ℝ) (u : (End d) → U) where
  s : (End d) → Setup
  R : Reader d
  lip : Lip s u
  frame : Frame θ γ P k (s 1) (u 1) β R
  valid : ∀ᶠ x in 𝓝 1, Stable θ γ P k (s x) (u x) ∧
    ((s x).expand 0).C (u x) = 0 ∧ ∀ z, sp z ∈ core → weft .e (u x) z = 0

private theorem LipNear.eval {f : (End d) → V d} {A : (End d) → End d}
    (h : LipNear A 1) (hf : LipNear f 1) :
    LipNear (fun x => A x (f x)) 1 := by
  have c : LipNear (fun x => (A x, f x)) 1 := by
    obtain ⟨_,_,hs,h⟩ := h
    obtain ⟨_,_,ht,h'⟩ := hf
    exact ⟨_, _, inter_mem hs ht, (h.mono inter_subset_left).prodMk (h'.mono inter_subset_right)⟩
  exact c.post (hasStrictFDerivAt_fst.clm_apply hasStrictFDerivAt_snd)

namespace Study

variable {u : (End d) → U} (p : Study θ γ P β u)

structure Good (x : End d) : Prop where
  frame : Frame θ γ P k (p.s x) (u x) β p.R
  constraint : ((p.s x).expand 0).C (u x) = 0
  vac : ∀ z, sp z ∈ core → weft .e (u x) z = 0

def station [BaseAPI] [Return.API] {x} (h : p.Good x) : Station d P β :=
  Station.ofFrame h.frame h.vac h.constraint

theorem center : p.Good 1 :=
  ⟨p.frame, p.valid.self_of_nhds.2.1, p.valid.self_of_nhds.2.2⟩

abbrev cell (x) := East.cell (p.s x) (u x)
abbrev ret (x) := East.ret γ P β (p.s x) (u x)

abbrev act (x) := (p.ret x).action p.R
abbrev H (x) := (p.ret x).mode p.R
abbrev sheet (x) := (p.cell x).scene.sheet

include p in
theorem field [BaseAPI] : Controlled (Iso k univ) 1 u := by
  obtain ⟨_,hS,C,_,h⟩ := p.lip
  exact Controlled.of_lip Iso_valid p.frame.hub.iso hS C (fun x hx y hy => (h x hx y hy).2.2)

variable [BaseAPI]

set_option synthInstance.maxSize 1024

theorem control_sheet : Controlled (Score k) 1 p.sheet := by
  obtain ⟨_,hS,C,hC,h⟩ := p.lip
  have hs := p.frame.hub
  refine Controlled.of_lip Score_valid (hs.shape.score hs.period.scene) hS C (fun x hx y hy => ?_)
  have hz : (p.sheet x - p.sheet y).2 = 0 := sub_self _
  refine ⟨(h x hx y hy).2.1, ?_⟩
  change ((Iso k univ).prod ((Gauge.pi fun _ => Gauge.ofNorm).prod slotsGauge))
    (p.sheet x - p.sheet y).2 _
  rw [hz]
  exact ((show (Score k).Valid from Score_valid).zero_of_nonneg
    (mul_nonneg hC.le (dist_nonneg (x := x) (y := y)))).2

theorem close {x : Hy (End d)} (hx : Near (𝓝 1) x) :
    Close P k (p.s 1) (u 1) (p.s x) (u x) := by
  obtain ⟨_,hS,_,_,h⟩ := p.lip
  have ha : Ev (Stable θ γ P k (p.s x) (u x)) :=
    (hx.mem p.valid).mono fun hx => hx.1
  exact ⟨(hx.mem hS).mono fun hx => (h 1 (mem_of_mem_nhds hS) _ hx).1,
    ha.mono fun hx => hx.hall.studio.setup,
    (p.control_sheet.small hx).map (.of_forall fun _ h => h.1),
    ha.mono fun hx => hx.hall.profile, ha.mono fun hx => hx.hall.periodic, p.field.small hx⟩

theorem edge {x y : Hy (End d)} (hx : Near (𝓝 1) x) (hy : Near (𝓝 1) y) :
    HubBox γ P (p.cell 1) k (segment x y) (p.cell (line x y)) :=
  ⟨⟨1,.of_forall (dim_segment x y).le⟩,
    fun i _ => p.frame.hubNear (p.close (near_line hx hy i)),
    p.field.edge hx hy, p.control_sheet.edge hx hy⟩

theorem mode [Square.API] (v) :
    Controlled (Iso 200 (Icc 0 P)) 1 (fun x => p.H x v) :=
  controlled_of_edge Iso_valid fun hx hy =>
    p.frame.packet.facts.mode (p.edge hx hy)
      (.of_forall (by intro; rw [dim_segment]; decide)) v

variable [Return.API]

theorem good : ∀ᶠ x in 𝓝 1, p.Good x :=
  eventually_iff_near.mpr fun x hx => by
    filter_upwards [p.frame.persist (p.close hx), hx.mem p.valid] with _ hf hv using
      ⟨hf, hv.2.1, hv.2.2⟩

omit [Return.API] in
theorem act_lip [Square.API] : LipNear p.act 1 := by
  apply Controlled.lipNear
  apply controlled_of_edge Gauge.ofNorm_valid
  intro x y hx hy
  exact p.frame.packet.facts.action_box (p.edge hx hy)
    (.of_forall (by intro; rw [dim_segment]; decide))

variable [ClipAPI] [PanelAPI] [LabelAPI] [RunAPI] [Green.Dichotomy] [StateAPI]

theorem unit {x} (hx : p.Good x) : IsUnit (p.act x) := by
  let s := p.station hx
  exact ⟨s.S.toContinuousLinearEquiv.toUnit, ContinuousLinearMap.ext s.auto⟩

theorem shift {x} (hx : p.Good x) (v) :
    advance P (p.H x v) = p.H x (p.act x v) :=
  funext ((p.station hx).facts.mode_twists v)

theorem mode_shift [Square.API] (n : ℤ) {v : (End d) → V d} (hv : LipNear v 1) :
    Controlled (Iso 200 (Icc 0 P)) 1
      (fun x => advance (n*P) (p.H x (v x))) := by
  induction n using Int.induction_on generalizing v with
  | zero =>
    let b := Pi.basisFun ℝ (Fin d)
    have h : Controlled (Iso 200 (Icc 0 P)) 1
        (fun x => ∑ i, v x i • p.H x (b i)) :=
      Controlled.sum Iso_valid fun i => (p.mode _).smul
        (hv.post (ContinuousLinearMap.proj i).hasStrictFDerivAt)
    apply h.congr
    refine .of_forall fun x => ?_
    have e : ∑ i, v x i • p.H x (b i) = p.H x (v x) := by
      simp only [← map_smul, ← map_sum]
      exact congrArg _ (b.sum_equivFun (v x))
    refine e.trans ?_
    funext t
    simp [advance]
  | succ n ih =>
    apply (ih (p.act_lip.eval hv)).congr
    filter_upwards [p.good] with x hx
    rw [← p.shift hx]
    funext t
    simp [advance, add_mul, add_assoc]
  | pred n ih =>
    have hu := hasStrictFDerivAt_ringInverse (𝕜 := ℝ) (p.unit p.center).unit
    apply (ih ((p.act_lip.post hu).eval hv)).congr
    filter_upwards [p.good] with x hx
    let z := Ring.inverse (p.act x) (v x)
    have ez : p.act x z = v x :=
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ (p.unit hx)) _
    have hs : advance P (p.H x z) = p.H x (v x) := by rw [p.shift hx, ez]
    rw [← hs]
    funext t
    simp [advance, sub_mul, add_assoc, z]

end Study

end

/-!
## Lipschitz estimates on compacta

Convert translated-slab estimates on modes into the whole-line secant topology.
-/

section

open SmoothBranching.Ultra Stabilization.Branching.Ultra
variable {r : ℕ} {x y : Hy (End d)} {t : Hy ℝ}

private theorem slab_limit {k : ℕ} (hr : r ≤ k) (hp : 0 < P)
    {v : Hy U} {w : U} (hv : Ev (v.Class r univ)) (hw : w.Class r univ)
    (ht : ∀ n : ℤ, advance (n*P) (v-w) ≺₀g[Iso k (Icc 0 P)] 1) :
    Limit r uf @v w := by
  intro z _
  refine TendsCAt.of_tendsto_jnorm_sub (hw.at trivial)
    ((tendsto_fst.eventually hv).mono fun _ h => h.at trivial)
    (Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun ε he => ?_)
  have one (n : ℤ) : Ev (∀ a : X, a 0 - n*P ∈ Icc 0 P →
      jnorm r (v.uncurry - w.uncurry) a ∈ Metric.closedBall 0 ε) := by
    filter_upwards [hv, Iso_valid.evValid.little_one.mp (ht n) ε he] with _ hi hiso a ha
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (jnorm_nonneg ..)]
    have h := ((Iso_jnorm_iff (.Icc hp) ((hi.sub hw).advance (fun _ _ => trivial))).mp
      (Iso_of_le hiso hr)).2 (a - tx (n*P) 0) (by rwa [Pi.sub_apply, tx_zero])
    rw [advance_uncurry, jnorm_comp_add_right, sub_add_cancel] at h
    exact h
  obtain ⟨n, hz, _⟩ := existsUnique_sub_zsmul_mem_Ico hp (z 0) 0
  rw [zero_add, zsmul_eq_mul] at hz
  have two : ∀ᶠ a : X in 𝓝 z, a 0 - n*P ∈ Ioo (-P) P :=
    ((continuous_apply _).sub continuous_const).continuousAt.tendsto.eventually
      (Ioo_mem_nhds ((neg_lt_zero.mpr hp).trans_le hz.1) hz.2)
  filter_upwards [tendsto_fst.eventually (one (n-1)), tendsto_fst.eventually (one n),
    tendsto_snd.eventually two] with ⟨i,a⟩ h₁ h₂ ha
  by_cases h : 0 ≤ a 0 - n*P
  · exact h₂ a ⟨h,ha.2.le⟩
  apply h₁
  push_cast
  exact ⟨by linarith only [ha.1], by linarith only [h]⟩

private theorem slab_secant (hx : Near (𝓝 1) x) (hy : Near (𝓝 1) y)
    (ht : Near (𝓝 0) (t * dist x y)) {k : ℕ} (hr : r ≤ k) (hp : 0 < P)
    {f : (End d) → U}
    (hf : ∀ᶠ z in 𝓝 1, (f z).Class r univ)
    (hc : ∀ n : ℤ, Controlled (Iso k (Icc 0 P)) 1 (fun z => advance (n*P) (f z))) :
    Secant r uf @t (fun i => f (@x i)) (fun i => f (@y i)) (f 1) := by
  refine ⟨slab_limit hr hp (hx.mem hf) hf.self_of_nhds (fun n => (hc n).small hx),
    slab_limit hr hp (hy.mem hf) hf.self_of_nhds (fun n => (hc n).small hy),
    slab_limit hr hp ?_ Class.zero ?_⟩
  · filter_upwards [hx.mem hf, hy.mem hf] with _ ha hb using (ha.sub hb).smul _
  · intro n
    simp only [sub_zero]
    exact (hc n).scaled hx hy ht

variable {θ : Turf} {γ : ℕ} {u : (End d) → U} (p : Study θ γ P β u) [BaseAPI]
variable (hx : Near (𝓝 1) x) (hy : Near (𝓝 1) y) (ht : Near (𝓝 0) (t * dist x y))
include p hx hy ht

theorem Study.field_secant :
    Secant 2 uf @t (fun i => u (@x i)) (fun i => u (@y i)) (u 1) := by
  apply slab_secant hx hy ht (by decide : 2 ≤ 600000) (zero_lt_one.trans_le p.frame.one)
  · exact p.valid.mono fun _ h => h.1.hall.profile.class.of_le (by decide)
  · intro n
    have c : Controlled (Iso 600000 (Icc 0 P)) 1 u :=
      ⟨Iso_valid,
        fun h => (p.field.bound h).map (.of_forall fun _ hw => Iso_mono hw (subset_univ _)),
        fun h g => (p.field.delta h g).map (.of_forall fun _ hw => Iso_mono hw (subset_univ _))⟩
    apply c.congr
    filter_upwards [p.valid] with z hz
    exact (periodic_iff.mp (hz.1.hall.periodic.int_mul n)).symm

variable [Return.API] [Machine.ThermalAPI] [Square.API]
variable [ClipAPI] [PanelAPI] [LabelAPI] [RunAPI] [Green.Dichotomy] [StateAPI]

theorem Study.mode_secant (v) :
    Secant 1 uf @t (fun i => p.H (@x i) v) (fun i => p.H (@y i) v) (p.H 1 v) :=
  slab_secant (f := fun x => p.H x v) hx hy ht (by decide : 1 ≤ 200) (zero_lt_one.trans_le p.frame.one)
    (p.good.mono fun _ h => ((p.station h).mode_support (p.station h).lo v).regular)
    (fun n => p.mode_shift n (hasStrictFDerivAt_const v (1 : End d) (𝕜 := ℝ)).exists_lipschitzOnWith)

end

/-!
## Transferring the matrix disk to the other reduction

Find frames. At every point transfer its modes to the old frame
modulo gauge, to see the return actions are related by conjugation.
This finite-dimensional change of basis is Lipschitz by secant
compactness. So the new return action still traces out an open set
of matrices at the identity; in fact it has a Lipschitz local inverse.
-/

section

open SmoothBranching.Ultra Stabilization.Branching.Ultra

theorem pointwise {I : Type} {l : Filter I} {A : I → End d}
    (h : ∀ v, Tendsto (fun i => A i v) l (𝓝 0)) : Tendsto A l (𝓝 0) := by
  let b := Pi.basisFun ℝ (Fin d)
  let f j := ContinuousLinearMap.smulRightL ℝ (V d) (V d) (.proj j)
  have eq i : ∑ j, f j (A i (b j)) = A i := by
    apply ContinuousLinearMap.ext
    intro v
    rw [sum_apply]
    change ∑ j, v j • A i (b j) = _
    simp only [← map_smul, ← map_sum]
    exact congrArg _ (b.sum_equivFun v)
  have t := tendsto_finsetSum Finset.univ fun j _ => ((f j).continuous.tendsto 0).comp (h (b j))
  simpa only [Function.comp_apply, map_zero, eq, Finset.sum_const_zero] using t

variable {β' : ℝ} {θ : Turf} {γ : ℕ} {u : (End d) → U}

local notation "Aut" d:arg => V d ≃L[ℝ] V d

variable (p : Study θ γ P β u) (q : Study θ γ P β' u)

structure Change (x : End d) (L : Aut d) : Prop where
  equiv (v) : L (q.act x v) = p.act x (L v)
  holds (v) : Holds P outside (u x) (p.H x) (L v) (q.H x v)

variable [BaseAPI] [Return.API] [Machine.ThermalAPI]
variable [ClipAPI] [PanelAPI] [LabelAPI] [RunAPI] [Green.Dichotomy] [StateAPI]
variable [RegAPI] [Micro.ParaPhysAPI] [Taylor.API] [WardAPI] [GeometryAPI]

theorem change (hle : β ≤ β') :
    ∃ L : (End d) → Aut d, ∀ᶠ x in 𝓝 1, Change p q x (L x) := by
  apply pick_eventually
  filter_upwards [p.good, q.good] with x hp hq
  let a := p.station hp
  let b := q.station hq
  -- Via the common metric explicitly to avoid an expensive direct
  -- definitional equality check between station fields.
  obtain ⟨l,Y,i,t,e,h⟩ := b.change_reduction a (grows_old b hle)
    (Eq.trans (b := u x) rfl rfl)
  exact ⟨(LinearEquiv.ofInjectiveEndo l i).toContinuousLinearEquiv,
    e, fun v => ⟨a.background.of_le a.lo, Y v, (t.support v).of_le (by decide), h v⟩⟩

variable [Square.API]

theorem lip (n : (p.station p.center).Neutral)
    {L : (End d) → Aut d} (h : ∀ᶠ x in 𝓝 1, Change p q x (L x)) :
    LipNear (fun x => (L x : End d)) 1 := by
  let a := p.station p.center
  apply lipNear_of_scaled
  intro x y hx hy t ht
  apply pointwise
  intro v
  exact secant_repr (l := ultra) (a.background.of_le a.lo) outside_nonempty
    (p.field_secant hx hy ht) (p.mode_secant hx hy ht) n.separate
    (q.mode_secant hx hy ht v) (f := fun i => L (@x i) v) (f' := fun i => L (@y i) v)
    ((hx.mem h).mono fun h => h.holds _) ((hy.mem h).mono fun h => h.holds _)

theorem prescribe (n : (p.station p.center).Neutral) (hle : β ≤ β')
    (hp : ∀ᶠ x in 𝓝 1, p.act x = x) :
    ∃ m : (End d) → End d, m 1 = 1 ∧ LipNear m 1 ∧
      ∀ᶠ x in 𝓝 1, Target θ γ P q.s u β' q.R (m x) x := by
  obtain ⟨L,h⟩ := change p q hle
  obtain ⟨m,e,l,t,hm⟩ := inverse (lip p q n h)
  refine ⟨m,e,l,?_⟩
  filter_upwards [t.eventually hp, t.eventually q.good, t.eventually h, hm] with x hp hq hx hm
  refine ⟨hq.frame, ContinuousLinearMap.ext fun v => (L (m x)).injective ?_⟩
  exact (hx.equiv v).trans (by rw [hp, hm])

public theorem make [CovarianceAPI] : API where
  change {d θ γ P β R s t u k} hs ht neg disk h := by
    obtain ⟨⟨frame, act⟩, st, _, hc, _⟩ := disk.self_of_nhds
    let p : Study θ γ P β u :=
      ⟨s, R, hs, frame,
        disk.mono fun _ ⟨f,_,c,_,v⟩ => ⟨f.1.toStable, c, v⟩⟩
    have n : (p.station p.center).Neutral := ⟨neg, act⟩
    obtain ⟨β', hb, R', frame', h'⟩ := center _ frame.rate n st hc h
    let q : Study θ γ P β' u :=
      ⟨t, R', ht, frame', disk.mono fun _ ⟨_,s,_,c,v⟩ => ⟨s,c,v⟩⟩
    obtain ⟨m,e,l,g⟩ := prescribe p q n hb.1.le (disk.mono fun _ f => f.1.2)
    exact ⟨β', hb.2, R', m, e, l, h', g⟩

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Transfer.make

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Transfer

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SP.Central
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import Mathlib.MeasureTheory.Group.Integral

/-!
# Stationary phase in smooth families

Bridge from cube bounds to parameter jets for conventional standard,
smooth, compact-local nondegenerate stationary families.

* `SP.Station.stationary`: leading term with all parameter derivatives.
* `SP.Station.bound`: weaker, only boundedness conclusion.

We translate to center each phase, so its critical value should be
normalized to zero beforehand (this corresponds to demodulation).
Amplitude may have an arbitrary scale. The conclusions hold along
parameter halos provided hypotheses hold there; e.g. on a neighborhood
of the given parameter. No class assumptions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section
open Ultra.Extensions
open scoped Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Cube tests as jet tests -/

section
namespace Ultra

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unit affine cube in the halo of x, with standard dimension. -/
structure HaloBox (x : X) (b : Hy Box) (q : HC X) : Prop where
  dim : ∃ d : ℕ, Ev (b.dim = d)
  affine : Ev (b.Aff 1 q)
  near : ∀ i : Hy (Finset ℕ), Ev (i ⊆ b.axes) → Near (𝓝 x) (vertex i q)

lemma near_zero_pick (p : Hy (ℝ → Prop)) (h : ∀ r : ℝ, 0 < r → Ev (p r)) :
    ∃ r : Hy ℝ, Near (𝓝 0) r ∧ Ev (0 < r) ∧ Ev (p r) := by
  obtain ⟨n,hn,hp⟩ := overspill (fun n => p (1/((n:ℝ)+1))) (fun n => h _ (by positivity))
  exact ⟨1/((n:ℝ)+1), tendsto_one_div_add_atTop_nhds_zero_nat.comp hn, .of_forall (by intro i; positivity), hp⟩

lemma near_of_ball {α : Type*} [PseudoMetricSpace α] {x : α} {r : Hy ℝ}
    (hr : Near (𝓝 0) r) {y : Hy α} (hy : Ev (y ∈ Metric.ball x r)) :
    Near (𝓝 x) y :=
  tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hy.mono Metric.mem_ball.mp |>.mono le_of_lt) hr

open Metric
variable {x : X} {A : Hy ℝ} {f : Hy (X → E)}

lemma HaloBox.bound {b : Hy Box} {q : HC X} (h : HaloBox x b q)
    (hf : ∀ y : Hy X, Near (𝓝 x) y → AllJetAt .base A f y) :
    b.N (f q) ≲[Budget.base] A := by
  obtain ⟨k,hk⟩ := h.dim
  obtain ⟨r,hr,-,hq⟩ := near_zero_pick (fun r => b.At (q ∈ ball x r))
    (fun r hr => ev_forall.mpr fun i => ev_imp.mpr fun hi =>
      (h.near (fun {_} => @CIdx.bits i) hi).mem (ball_mem_nhds _ hr))
  obtain ⟨C,hC,-,hj⟩ := jetAt_uniform _ (fun y => y ∈ ball x r) (fun _ => k) (fun _ => A) (fun _ => f) id
    (fun y hy => hf y (near_of_ball hr hy) k)
  refine .trans (.of_le (.of_forall (b.N_nonneg _)) ?_)
    (.mul_left (.const ((2:ℝ)^k)) (hC.mul_left (.abs .rfl)))
  filter_upwards [h.affine, hk,hq,hj] with _ ha hk hq hj
  rw [← hk]
  apply b.N_le
  intro s hs
  have n : (b.withAxes s).dim ≤ k := hk ▸ Finset.card_le_card hs
  have hc := (ha.withAxes hs).cdif_le (fun _ hi => hq (hi.trans hs))
    (convex_ball x r) isOpen_ball.uniqueDiffOn
    (fun z hz => ((hj z hz).1.of_le (by exact_mod_cast n)).contDiffWithinAt)
    (M := C * |A|) (fun z hz => by
      rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hz]
      exact jnorm_le_iff.mp (hj z hz).2 _ n)
  simpa only [one_pow,mul_one] using! hc

lemma allJetAt_of_haloBox [CompleteSpace E]
    (h : ∀ (b : Hy Box) (q : HC X), HaloBox x b q → b.N (f q) ≲[Budget.base] A)
    {y : Hy X} (hy : Near (𝓝 x) y) : AllJetAt .base A f y := by
  intro k
  obtain ⟨r,hr,-,hy⟩ := near_zero_pick (fun r => y ∈ ball x r)
    (fun _ h => hy.mem (ball_mem_nhds x h))
  obtain ⟨C,hC,-,hb⟩ := Budget.base.uniform (α := Box × Cu X)
    (fun p => p.1.dim ≤ k+1 ∧ p.1.Aff 1 p.2 ∧ p.1.At (p.2 ∈ ball x r))
    (fun p => p.1.N (f p.2)) (fun _ => A) (by
      intro p hp
      refine h p.1 p.2 ⟨?_, hp.mono fun h => h.2.1, fun i hi => near_of_ball hr ?_⟩
      · obtain ⟨n,-,hn⟩ := (finite_Iic (k+1)).isCompact.exists_near
          (x := p.1.dim) (hp.mono fun h => h.1)
        exact ⟨n, hn.ev (p := (· = n)) (by simp)⟩
      · filter_upwards [hp,hi] with _ hp hi
        let : CIdx := ⟨i⟩
        exact hp.2.2 hi)
  refine .of_bound (((Budget.base.bound_one).mpr hC).mul_left (.abs .rfl)) ?_
  filter_upwards [hy,hb] with _ hy hb
  have ax : AxBound (k+1) (ball x r) 1 1 (fun _ => C * |A|) f := by
    intro b hd _ q ha hq
    exact (b.cdif_le (by rfl) _).trans <| mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hb (b,q) ⟨hd,ha,hq⟩)) (b.step_pos _).le
  have dom : CubeDomain (ball x r) := .inl isOpen_ball
  have cd := ax.contDiffOn one_pos one_pos dom (Nat.lt_succ_self k)
  refine ⟨cd.contDiffAt (isOpen_ball.mem_nhds hy), jnorm_le_iff.mpr fun i hi => ?_⟩
  simpa only [one_pow,div_one,iteratedFDerivWithin_of_isOpen _ isOpen_ball hy]
    using ax.deriv_le one_pos one_pos dom (Nat.lt_succ_of_le hi) hy

end Ultra
end

namespace SP

open Ultra Micro

variable {ι X : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "V₀" => (ι → ℝ)

/-! ### Partial jets -/

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def pdRight (i : ι) (f : X × V₀ → F) (z : X × V₀) : F :=
  pd i (fun w => f (z.1,w)) z.2

private lemma pdRight_eq (i : ι) {f : X × V₀ → F} {z}
    (hf : DifferentiableAt ℝ f z) :
    pdRight i f z = fderiv ℝ f z (0,axes i) :=
  DFunLike.congr_fun ((hf.hasFDerivAt.comp (f := fun w => (z.1,w)) z.2
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id _))).fderiv) (axes i)

lemma pdRight_jet (i : ι) {B : Budget} {A : Hy ℝ} {f : Hy (X × V₀ → F)}
    {z : Hy (X × V₀)} (hf : AllJetAt B A f z) :
    AllJetAt B A (pdRight i f) z := by
  refine (hf.fderiv.map (ContinuousLinearMap.apply ℝ F (0, axes i))).congr ?_
  filter_upwards [(hf 1).cd] with _ hf
  filter_upwards [hf.eventually (by decide)] with z hf
  exact pdRight_eq i (hf.differentiableAt (by decide))

lemma pdRight_cd (i : ι) {m n : ℕ∞ω} {f : X × V₀ → F} {z}
    (hf : ContDiffAt ℝ n f z) (h : m + 1 ≤ n) :
    ContDiffAt ℝ m (pdRight i f) z := by
  have k := ContDiffAt.fderiv (x₀ := z)
    (f := fun z w => f (z.1,w)) (g := Prod.snd)
    (hf.comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd h
  exact k.clm_apply contDiffAt_const

end

omit [NormedSpace ℝ X] in
private lemma at_cube {b : Hy Box} {x : X} {q : HC X} (h : HaloBox x b q)
    (P : Hy (X → Prop)) (hp : ∀ y : Hy X, Near (𝓝 x) y → Ev (P y)) : Ev (b.At (P q)) :=
  ev_forall.mpr fun i => ev_imp.mpr fun hi => hp _ (h.near (fun {_} => @CIdx.bits i) hi)

private lemma halo_qb {b : Hy Box} {x : X} {q : HC X} (h : HaloBox x b q)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : V₀}
    {A : Hy ℝ} {f : Hy (X × V₀ → F)} {z : Hy V₀} (hz : Near (𝓝 a) z)
    (hf : ∀ t : Hy (X × V₀), Near (𝓝 (x,a)) t → AllJetAt .base A f t) :
    QB .base b axes (order ι b) z (fun w => f (q,w)) A := by
  obtain ⟨d,hd⟩ := h.dim
  obtain ⟨n,hn⟩ : ∃ n : ℕ, Ev (order ι b = n) := by
    unfold order steps
    exact ⟨_,hd.mono (congrArg (fun d => Fintype.card ι + 1 + 2*d + 3 + 1))⟩
  refine QB.of_le ?_ (hn.mono Eq.le)
  clear hn
  have hq : HaloBox (x,a) b (q,z) := ⟨h.dim,
    h.affine.mono (fun h => h.prod (b.aff_const zero_le_one _)),
    fun i hi => (h.near i hi).prodMk hz⟩
  induction n generalizing f <;>
    have hc (k : ℕ) : Ev (b.At (ContDiffAt ℝ k (fun w => f (q,w)) z)) := by
      exact at_cube h (fun y => ContDiffAt ℝ k (fun w => f (y,w)) z) fun y hy =>
        (hf _ (hy.prodMk hz) k).cd.mono fun cd => cd.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  · refine ⟨hc 0, fun l hl => .trans ?_ (hq.bound hf)⟩
    refine Budget.Bound.of_le (.of_forall (b.N_nonneg _)) ?_
    filter_upwards [hl] with _ hl
    rw [show l = [] by simpa using hl]
    exact le_rfl
  · rename_i n ih
    refine QB.build (by simpa using hc (n+1)) (hq.bound hf) (fun i => ?_)
    exact ih (fun t ht => pdRight_jet i (hf t ht))

/-! ## Ordinary stationary data -/

def wgrad (φ : X × V₀ → ℝ) (z : X × V₀) : V₀ := fun i => pdRight i φ z

def hess (φ : X × V₀ → ℝ) (z : X × V₀) : Matrix ι ι ℝ :=
  Matrix.of fun i j => pdRight j (pdRight i φ) z

/-- At parameter x. Stationary in the integration variable, uniformly
localizing to one critical point. Normalized phase value zero. -/
structure Station (φ : X × V₀ → ℝ) (p : X → V₀) (x : X) (S : Set V₀) : Prop where
  compact : IsCompact S
  nhds : S ∈ 𝓝 (p x)
  smooth : ∀ w ∈ S, ContDiffAt ℝ ∞ φ (x,w)
  graph : ContDiffAt ℝ ∞ p x
  critical : ∀ᶠ y in 𝓝 x, φ (y,p y) = 0 ∧ wgrad φ (y,p y) = 0
  nondeg : Function.Surjective (fderiv ℝ (fun w => wgrad φ (x,w)) (p x))
  unique : ∀ w ∈ S, wgrad φ (x,w) = 0 → w = p x

variable {φ : X × (ι → ℝ) → ℝ} {x : X} {w : ι → ℝ}

lemma wgrad_cd {n m : ℕ∞ω} {z} (hf : ContDiffAt ℝ n φ z) (h : m + 1 ≤ n) :
    ContDiffAt ℝ m (wgrad φ) z :=
  contDiffAt_pi.mpr fun i => pdRight_cd i hf h

lemma hess_cd {n m : ℕ∞ω} {z} (hf : ContDiffAt ℝ n φ z) (h : m+1+1 ≤ n) :
    ContDiffAt ℝ m (hess φ) z :=
  contDiffAt_pi.mpr fun i => wgrad_cd (pdRight_cd i hf h) le_rfl

lemma hess_symm (hf : ContDiffAt ℝ 2 φ (x,w)) :
    (hess φ (x,w)).IsSymm :=
  Matrix.IsSymm.ext fun i j => pd_comm
    (hf.comp w (contDiffAt_const.prodMk contDiffAt_id)) i j

lemma fderiv_wgrad (hf : ContDiffAt ℝ 2 φ (x,w)) (v) :
    fderiv ℝ (fun w => wgrad φ (x,w)) w v = (hess φ (x,w)) *ᵥ v := by
  let g := fun w => wgrad φ (x,w)
  have c : ContDiffAt ℝ 1 g w :=
    (wgrad_cd hf (by decide)).comp w (contDiffAt_const.prodMk contDiffAt_id)
  funext i
  refine Eq.trans (DFunLike.congr_fun (fderiv_apply (i := i)
    (c.differentiableAt (by decide))).symm v) ?_
  rw [fderiv_apply_eq_sum_pd]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma wgrad_surjective (hf : ContDiffAt ℝ 2 φ (x,w)) :
    Function.Surjective (fderiv ℝ (fun w => wgrad φ (x,w)) w) ↔
      (hess φ (x,w)).det ≠ 0 := by
  rw [show (fderiv ℝ (fun w => wgrad φ (x,w)) w : V₀ → V₀) =
    (hess φ (x,w)).mulVec from funext (fderiv_wgrad hf),
    Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

namespace Station

variable {p : X → ι → ℝ} {S : Set (ι → ℝ)} (h : Station φ p x S)

include h

private lemma at_pt : ContDiffAt ℝ ∞ φ (x,p x) := h.smooth _ (mem_of_mem_nhds h.nhds)

lemma good : Good (hess φ (x,p x)) := by
  have c := h.at_pt.of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)
  exact ⟨hess_symm c, (wgrad_surjective c).mp h.nondeg⟩

lemma fre_cd : ContDiffAt ℝ ∞ (fun x => fre (hess φ (x,p x))) x := by
  have g := (h.good.contDiffAt_fre.comp _ (hess_cd h.at_pt (by decide))).comp
    (f := fun y => (y,p y)) x
    (contDiffAt_id.prodMk h.graph)
  exact g

omit h in
lemma slice_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a : E} {g : X × E → E}
    (hg : ContDiffAt ℝ 1 g (x,a))
    (hs : Function.Surjective (fderiv ℝ (fun w => g (x,w)) a)) :
    ∃ C : ℝ, ∃ U ∈ 𝓝 (x,a), ∀ y u v, (y,u) ∈ U → (y,v) ∈ U →
      ‖u-v‖ ≤ C * ‖g (y,u) - g (y,v)‖ := by
  let L := (fderiv ℝ (fun w => g (x,w)) a).toLinearMap
  let A := (LinearEquiv.ofBijective L
    ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩).toContinuousLinearEquiv
  have d := hg.hasStrictFDerivAt one_ne_zero
  have eq (v) : A v = fderiv ℝ g (x,a) (0,v) :=
    DFunLike.congr_fun ((d.hasFDerivAt.comp (f := fun v => (x,v)) a
      ((hasFDerivAt_const x a).prodMk (hasFDerivAt_id _))).fderiv) v
  let c := ‖(A.symm : E →L[ℝ] E)‖ + 1
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp (d.isLittleO.def
    (show 0 < 1/2/c by positivity))
  refine ⟨2*c,U∩V,inter_mem hU hV, fun y u v hu hv => ?_⟩
  have r := h (show ((y,u),(y,v)) ∈ U ×ˢ V from ⟨hu.1,hv.2⟩)
  simp [-map_sub, Prod.mk_sub_mk, ←eq] at r
  have l := norm_sub_norm_le (A (u-v)) (g (y,u)-g (y,v))
  rw [norm_sub_rev (A _)] at l
  have m := mul_le_mul_of_nonneg_left (l.trans r) hc.le
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at m
  have z : ‖u-v‖ ≤ c * ‖A (u-v)‖ := by
    calc
      _ = ‖A.symm (A (u-v))‖ := by rw [A.symm_apply_apply]
      _ ≤ _ := (ContinuousLinearMap.le_opNorm (A.symm : E →L[ℝ] E) _).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  linarith only [m,z]

section

omit h
variable {E : Type} [NormedAddCommGroup E] {a : E} {z : Hy E}

private lemma near_bound (hz : Near (𝓝 a) z) : ‖z‖ ≲[Budget.base] 1 :=
  .trans (.of_le (.of_forall (norm_nonneg _))
    ((hz.norm.ev_lt (.const _) (lt_add_one _)).mono le_of_lt)) (.const _)

private lemma near_zero (hz : ‖z‖ ≺[Budget.base] 1) : Near (𝓝 0) z := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  simpa using! (Budget.strict_base.mp hz).lt_mul hε

private lemma near_lower (hz : Near (𝓝 a) z) (ha : a ≠ 0) : 1 ≲[Budget.base] ‖z‖ :=
  by_contra fun e => ha (hz.unique (near_zero e))

end

private lemma gradient {a : V₀} {z : Hy V₀} {y : Hy X}
    (hy : Near (𝓝 x) y) (hz : Near (𝓝 a) z) (hs : a + p x ∈ S) :
    ‖z‖ ≲[Budget.base] ‖wgrad φ (y,z+p y)‖ := by
  have hp := hy.map_nhds h.graph.continuousAt
  have hn := hy.prodMk (hz.add hp)
  by_cases e : a+p x = p x
  · obtain ⟨C,U,hU,hC⟩ := slice_bound (wgrad_cd h.at_pt (by decide)) h.nondeg
    refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (.mul_left (.const C) .rfl)
    rw [e] at hn
    filter_upwards [hn.mem hU,(hy.prodMk hp).mem hU, hy.ev h.critical] with _ hu hv h
    simpa [h.2] using hC _ _ _ hu hv
  · exact (near_bound hz).trans <| near_lower
      (hn.map_nhds (wgrad_cd (m := ∞) (h.smooth _ hs) (by decide)).continuousAt)
      (mt (h.unique _ hs) e)

private lemma good_ev : ∀ᶠ y in 𝓝 x, Good (hess φ (y,p y)) := by
  have n := continuousAt_id.prodMk_nhds h.graph.continuousAt
  have c := continuous_id.matrix_det.continuousAt.comp
    (hess_cd (m := ∞) h.at_pt (by decide)).continuousAt
  filter_upwards [n.eventually (((h.at_pt.of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)).eventually
    (by decide))), n.eventually (c.eventually_ne h.good.2)] with y hy h
  exact ⟨hess_symm hy,h⟩

section

omit h

private def shift {E : Type} (p : X → V₀) (f : X × V₀ → E) (z : X × V₀) : E :=
  f (z.1,z.2 + p z.1)

omit [NormedAddCommGroup X] [NormedSpace ℝ X]
private lemma shift_pd (p : X → V₀) (i : ι) (f : X × V₀ → ℝ) :
    pdRight i (shift p f) = shift p (pdRight i f) :=
  funext fun z => DFunLike.congr_fun
    (fderiv_comp_add_right (f := fun w => f (z.1,w)) (p z.1)) (axes i)

private lemma shift_grad (p : X → V₀) (x : X) (z : V₀) :
    slopeVec axes (fun w => shift p φ (x,w)) z = wgrad φ (x,z+p x) :=
  funext fun i => congrFun (shift_pd p i φ) (x,z)

end

private lemma center : ∀ᶠ y in 𝓝 x, Center (fun w => shift p φ (y,w)) (hess φ (y,p y)) := by
  filter_upwards [h.critical] with y hy
  refine ⟨by simpa [shift] using hy.1, fun i => ?_, fun i j => ?_⟩
  · exact congrFun ((shift_grad p y 0).trans (by simpa using hy.2)) i
  · change pdRight j (pdRight i (shift p φ)) (y,0) = _
    rw [shift_pd,shift_pd,shift]; dsimp; rw [zero_add]; rfl

/-! ### The central cube hypothesis on the union of translated patches -/

private def patch (S : Set V₀) (p : X → V₀) (b : Box) (q : Cu X) : Set V₀ :=
  {z | ∃ i ⊆ b.axes, z + p (vertex i q) ∈ S}

variable {b : Hy Box} {q : HC X}

private lemma locate (hq : HaloBox x b q) {z : Hy V₀}
    (hz : Ev (z ∈ patch S p b q)) :
    ∃ a, Near (𝓝 a) z ∧ a + p x ∈ S := by
  obtain ⟨i,hi⟩ := ev_exists.mp hz
  have n := (hq.near i (hi.mono And.left)).map_nhds h.graph.continuousAt
  obtain ⟨w,hw,m⟩ := h.compact.exists_near (hi.mono And.right)
  exact ⟨w-p x, by simpa using m.sub n, by simpa⟩

private lemma patch_qb {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (X × V₀ → E)} {A : Hy ℝ}
    (hf : ∀ w ∈ S, ∀ t : Hy (X × V₀), Near (𝓝 (x,w)) t → AllJetAt .base A f t)
    (hq : HaloBox x b q) {z : Hy V₀} (hz : Ev (z ∈ patch S p b q)) :
    QB .base b axes (order ι b) z (fun w => shift p f (q,w)) A := by
  obtain ⟨a,ha,hs⟩ := h.locate hq hz
  let g (z : X × V₀) := (z.1,z.2+p z.1)
  have c : ContDiffAt ℝ ∞ g (x,a) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.add (h.graph.comp _ contDiffAt_fst))
  refine halo_qb hq ha (f := shift p f) (fun t ht => ?_)
  exact (AllJetAt.of_near c ht).comp_left (hf _ hs _ (ht.map_nhds c.continuousAt))

private lemma central (hq : HaloBox x b q) :
    Central .base b (patch S p b q) (fun w => shift p φ (q,w))
      (hess φ (q,p q)) where
  pow := by
    obtain ⟨d,hd⟩ := hq.dim
    exact (Budget.PowClosed.const d).of_le (hd.mono Eq.le)
  halo z hz := by
    have n := (hq.near ∅ (.of_forall (by simp))).map_nhds h.graph.continuousAt
    have m := (near_zero hz).add n
    rw [zero_add] at m
    exact (m.mem h.nhds).mono (fun hs => ⟨∅,Finset.empty_subset _,hs⟩)
  bd z hz := by
    obtain ⟨a,ha,-⟩ := h.locate hq hz
    exact near_bound ha
  center := at_cube hq (fun y => Center (fun w => shift p φ (y,w)) (hess φ (y,p y)))
    fun _ hy => hy.ev h.center
  good := at_cube hq (fun y => Good (hess φ (y,p y))) fun _ hy => hy.ev h.good_ev
  jet z hz := h.patch_qb (fun w hw _ ht => AllJetAt.of_near (h.smooth w hw) ht) hq hz
  grad z hz i hi := by
    obtain ⟨a,ha,hs⟩ := h.locate hq hz
    change ‖z‖ ≲[Budget.base] ‖slopeVec axes (fun w => shift p φ (vertex i q,w)) z‖
    simp only [shift_grad]
    exact h.gradient (hq.near i hi) ha hs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit h [Fintype ι] [DecidableEq ι] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ E] in
private lemma patch_support (p : X → V₀) (hS : IsCompact S)
    (b : Box) (q : Cu X) (a : X × V₀ → E)
    (ha : b.At (∀ w, a (q,w) ≠ 0 → w ∈ S)) :
    b.At (HasCompactSupport (fun w => shift p a (q,w)) ∧
      tsupport (fun w => shift p a (q,w)) ⊆ patch S p b q) := by
  intro i hi
  let T := {w | w + p q ∈ S}
  have hT : IsCompact T := (Homeomorph.addRight (p q)).isCompact_preimage.mpr hS
  have s : (Function.support fun w => shift p a (q,w)) ⊆ T := fun _ hw => ha hi _ hw
  exact ⟨.of_support_subset_isCompact hT s, fun _ hw =>
    ⟨@CIdx.bits i,hi,closure_minimal s hT.isClosed hw⟩⟩

open MeasureTheory

omit h [DecidableEq ι] [NormedAddCommGroup X] [NormedSpace ℝ X] in
private lemma osci_shift (K : ℝ) (a : X × V₀ → E) (p : X → V₀) (y : X) :
    osci K (fun w => shift p φ (y,w)) (fun w => shift p a (y,w)) =
      osci K (fun w => φ (y,w)) (fun w => a (y,w)) :=
  congrArg (weight ι K • ·)
    (integral_add_right_eq_self (fun w => cis (K * φ (y,w)) • a (y,w)) (p y))

variable {A K : Hy ℝ} {a : Hy (X × (ι → ℝ) → E)} [CompleteSpace E]

theorem stationary (hK : Ev (1 ≤ K))
    (hs : ∀ y : Hy X, Near (𝓝 x) y → Ev (∀ w, a (y,w) ≠ 0 → w ∈ S))
    (ha : ∀ w ∈ S, ∀ t : Hy (X × V₀), Near (𝓝 (x,w)) t → AllJetAt .base A a t)
    {y : Hy X} (hy : Near (𝓝 x) y) :
    AllJetAt .base (A / √K)
      (fun y => osci K (fun w => φ (y,w)) (fun w => a (y,w)) -
        fre (hess φ (y,p y)) • a (y,p y)) y := by
  refine allJetAt_of_haloBox (fun b q hq => ?_) hy
  have s := (at_cube hq (fun y => ∀ w, a (y,w) ≠ 0 → w ∈ S) hs).mono
    (fun h' => patch_support p h.compact b q a h')
  have r := (h.central hq).stationary hK (s.mono fun h _ hi => (h hi).1)
    (s.mono fun h _ hi => (h hi).2) (fun _ hz => h.patch_qb ha hq hz)
  simp only [osci_shift] at r
  simpa only [shift,zero_add] using r

theorem bound (hK : Ev (1 ≤ K))
    (hs : ∀ y : Hy X, Near (𝓝 x) y → Ev (∀ w, a (y,w) ≠ 0 → w ∈ S))
    (ha : ∀ w ∈ S, ∀ t : Hy (X × V₀), Near (𝓝 (x,w)) t → AllJetAt .base A a t)
    {y : Hy X} (hy : Near (𝓝 x) y) :
    AllJetAt .base A (fun y => osci K (fun w => φ (y,w)) (fun w => a (y,w))) y := by
  have c := contDiffAt_id.prodMk h.graph
  have j := AllJetAt.bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
    (.of_near h.fre_cd hy) ((AllJetAt.of_near c hy).comp_left
      (ha _ (mem_of_mem_nhds h.nhds) _ (hy.map_nhds c.continuousAt)))
  simp only [one_mul] at j
  have k : A/√K ≲[Budget.base] A := by
    refine .of_abs_le ?_
    filter_upwards [hK] with _ hK
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_self (abs_nonneg _) (by simpa using Real.sqrt_le_sqrt hK)
  refine (((h.stationary hK hs ha hy).mono k).add j).congr
    (.of_forall (Eventually.of_forall fun y => (sub_add_cancel _ _).symm))

end Station
end SP

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

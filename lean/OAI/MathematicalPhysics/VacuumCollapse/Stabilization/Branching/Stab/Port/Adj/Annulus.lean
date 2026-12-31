module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj.Cuts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Bounded
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj

/-!
# The annulus estimate

Key bound for Hj5.2: after cutoff around the tip, the adjoint
gauge has a polynomial distribution bound. Pairing these cutoffs
against rapid errors is negligible in the limit.

We prove the bound separately for two masks making up the cutoff.
Each is independent of one spatial coordinate, so we can transport
the masked gauge field (with first derivatives) along that coordinate.
The equation initially known near the heart holds globally after
masking and extending coefficients from the wedge.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra SmoothBranching.Distr Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open scoped ContDiff Matrix

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "M" => V 4

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}

open Branching.WJ SmoothBranching.WJ

section

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {u v : Sq (M → E)} {x : M} {a : M → ℝ}

lemma to_sm {u : M → E} (h : ContDiff ℝ ∞ u) : Sm u x :=
  .of_forall fun _ => h.contDiffAt

lemma smul_weak (h : Weak u x) (ha : Sm a x) :
    Weak (fun y => a y • u y) x :=
  h.clm_apply (ha.clm (ContinuousLinearMap.lsmul ℝ ℝ))

lemma smul_same (h : u =ᵈ[x] v) (ha : Sm a x) :
    (fun y => a y • u y) =ᵈ[x] (fun y => a y • v y) :=
  h.clm_apply (ha.clm (ContinuousLinearMap.lsmul ℝ ℝ))

lemma pd_zero (h : u =ᵈ[x] 0) (i : Fin 4) : pd i u =ᵈ[x] 0 :=
  (h.pd .zero i).trans (.of_forall fun _ => by simp [pd])

lemma grad_zero (h : u =ᵈ[x] 0) : grad u =ᵈ[x] 0 :=
  .pi (pd_zero h)

lemma j1_zero (h : u =ᵈ[x] 0) : j1 u =ᵈ[x] 0 :=
  h.prodMk (grad_zero h)

lemma clm_zero (h : u =ᵈ[x] 0) {L : M → E →L[ℝ] F} (hL : Sm L x) :
    (fun y => L y (u y)) =ᵈ[x] 0 :=
  (h.clm_apply hL).trans (.of_forall fun _ => map_zero _)

lemma smul_zero' (h : u =ᵈ[x] 0) (ha : Sm a x) :
    (fun y => a y • u y) =ᵈ[x] 0 :=
  clm_zero h (ha.clm (ContinuousLinearMap.lsmul ℝ ℝ))

lemma smul_zero_near (ha : a =ᶠ[𝓝 x] 0) :
    (fun y => a y • u y) =ᵈ[x] 0 :=
  .of_eq (ha.mono fun _ he => by intro; rw [he]; exact zero_smul ..)

lemma weak_j1 (h : Weak u x) : Weak (j1 u) x :=
  h.prodMk (.pi fun i => h.pd i)

end

def mvc {ι σ : Type} [Fintype ι] [Fintype σ] :
    Matrix ι σ ℝ →L[ℝ] (σ → ℝ) →L[ℝ] (ι → ℝ) :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ)).toContinuousLinearMap

def Nstar (b : Scope e n) (x : M) : G →L[ℝ] G :=
  mvc ((matrixN b x)⁻¹)ᵀ

namespace Canopy
open SmoothBranching.Extensions

variable [Cal.SiteCore] (c : Canopy b)

lemma mild_Nstar : c.Mild (Nstar b) :=
  c.mild_Ninv.map (fun a => mvc aᵀ) fun _ _ => by
    exact ContinuousLinearMap.contDiff (@mvc SymIx SymIx _ _) |>.contDiffAt |>.comp _ contDiffAt_id.matrix_transpose

/-- A filled adjoint in a single real probe. -/
structure Rear [Tracks] (b : Scope e n) (v : V n) (X : Sq (M → M)) : Prop
    extends Tent.Rear b (b.hSend v) X where
  testing : b.Testing

def step (b : Scope e n) (i : Fin 4) (y : M) : Tent.Step :=
  Tent.prolong (j2 (Beat.phys b.g) y) i

lemma mild_step [Tent.API] (i) : c.Mild (step b i) :=
  c.mild_j2.map (fun q => Tent.prolong q i) fun x hz =>
    contDiffAt_pi.mp (Tent.API.prolongs.cd (q := j2 (Beat.phys b.g) x) (c.det_phys hz)) i

def state (X : M → M) (i : Fin 4) (δ : ℝ) (y : M) :=
  c.mask i δ y • j1 X y

variable [MoldStencilAPI] [Tracks]

def src (v : V n) (i : Fin 4) (δ : ℝ) : Sq (M → Fin 4 → G) :=
  fun y => c.mask i δ y •
    grad (fun z => c.coat δ (Nstar b) z (b.testerB v z)) y

variable {X : Sq (M → M)} {v : V n} (r : Rear b v X)

/-! ## Equation for a single cutoff -/

section

variable {i : Fin 4} {δ : ℝ} (hd : 0 < δ) {x : M}

omit [MoldStencilAPI] [Tracks] in
include hd in
lemma near_mask (hx : c.d x ≤ δ) : c.mask i δ =ᶠ[𝓝 x] 0 :=
  (c.continuous_d.continuousAt.eventually
    (gt_mem_nhds (show c.d x < 2 * δ by linarith))).mono
    fun _ hy => c.mask_zero i hd (le_of_lt hy)

include r hd

omit [MoldStencilAPI] in
lemma state_zero (hx : x ∉ b.heart) :
    c.state X i δ =ᵈ[x] 0 := by
  by_cases e : x ∈ b.punctured
  · exact smul_zero' (j1_zero (r.zero _ e (fun h => hx ⟨h, e⟩))) (to_sm (c.mask_cd i δ))
  · have h := le_of_not_gt (mt c.d_pos.mp e)
    exact smul_zero_near (c.near_mask hd (h.trans hd.le))

omit [MoldStencilAPI] in
lemma state_weak (x) : Weak (c.state X i δ) x := by
  by_cases hx : x ∈ b.heart
  · exact smul_weak (weak_j1 (r.weak _ hx.2)) (to_sm (c.mask_cd i δ))
  · exact (c.state_zero r hd hx).weak_zero

variable [Tent.API] (hi : i ≠ 0)
include hi

omit [MoldStencilAPI] hd in
lemma state_prolong (hx : x ∈ b.heart) :
    pd i (c.state X i δ) =ᵈ[x]
      (fun y => c.mask i δ y • step b i y (j1 X y, grad (Beat.scaled (b.hSend v)) y)) := by
  refine Same.trans ?_ (smul_same
    (Tent.API.rear_prolong c.hut.toRoof r.toRear hx i)
    (to_sm (c.mask_cd i δ)))
  refine .of_eq ?_
  filter_upwards [(weak_j1 (r.weak _ hx.2)).reps] with y hy
  intro
  change pd i (c.mask i δ • j1 X) y = _
  rw [pd_smul ((c.mask_cd ..).differentiable (by decide) y)
    (hy.differentiableAt (by decide)), c.pd_mask hi, zero_smul, zero_add]

lemma state_eq {L : M → Tent.Step} (hL : Sm L x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ c.D → δ ≤ c.d y → L y = step b i y) :
    pd i (c.state X i δ) =ᵈ[x] (fun y => L y (c.state X i δ y, c.src v i δ y)) := by
  by_cases he' : δ < c.d x
  · by_cases hx : x ∈ b.closedInside
    · have hh : x ∈ b.heart := ⟨hx, c.d_pos.mp (hd.trans he')⟩
      have h : ∀ᶠ y in 𝓝 x, y ∈ c.D ∧ δ < c.d y :=
        (c.isOpen.eventually_mem (c.heart hh)).and
          (c.continuous_d.continuousAt.eventually (lt_mem_nhds he'))
      refine (c.state_prolong r hi hh).trans (.of_eq ?_)
      filter_upwards [he, h.eventually_nhds] with y he hy
      intro
      have hg : Beat.scaled (b.hSend v) =ᶠ[𝓝 y]
          (fun z => c.coat δ (Nstar b) z (b.testerB v z)) := by
        filter_upwards [hy] with z hz
        rw [physical, c.coat_eq hd hz.1 hz.2.le]; rfl
      change _ • step b i y (_, (j1 (Beat.scaled (b.hSend v)) y).2) = _
      rw [he hy.self_of_nhds.1 hy.self_of_nhds.2.le, congrArg Prod.snd (j1_congr hg), ← map_smul]
      rfl
    · have hs := c.state_zero (i := i) r hd (fun h => hx h.1)
      have hg : c.src v i δ =ᵈ[x] 0 :=
        smul_zero' (grad_zero (clm_zero ((r.testing.B v).exterior hx)
          (to_sm (c.coat_cd hd c.mild_Nstar)))) (to_sm (c.mask_cd i δ))
      exact (pd_zero hs _).trans (clm_zero (hs.prodMk hg) hL).symm
  · have hm := c.near_mask (i := i) hd (le_of_not_gt he')
    have hs : c.state X i δ =ᵈ[x] 0 := smul_zero_near hm
    have hg : c.src v i δ =ᵈ[x] 0 := smul_zero_near hm
    exact (pd_zero hs _).trans (clm_zero (hs.prodMk hg) hL).symm

end

/-! ## Polynomial bound by spatial transport -/

variable [Transport]

section
omit [Cal.SiteCore] [MoldStencilAPI] [Tracks]

open ContinuousLinearMap

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma carry [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {B : Budget} (hb : DCountable B) {x : ℝ → M} {i}
    (hx : ∀ q, HasDerivAt x (Pi.single i 1) q)
    {U : Hy (Sq (M → E))} {V : Hy (Sq (M → F))}
    {L : Hy (M → E × F →L[ℝ] E)}
    (hu : ∀ q, HWeak U (x q))
    (hv : ∀ q, DB B V (x q) 1)
    (hl : ∀ q, CB B L (x q) 1)
    {C} (hc : Ev (∀ z, ‖L z‖ ≤ C))
    (he : ∀ q, HSame (x q) (pd i U) (fun y => L y (U y, V y)))
    {p} (hp : DB B U (x p) 1) (t) : DB B U (x t) 1 := by
  let P : (E × F →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    -(compL ℝ E (E × F) E).flip (inl ℝ E F)
  refine db_transport' (C := fun y => P (L y)) hb isPreconnected_univ (mem_univ p) (mem_univ t)
    (fun _ _ => .const (.const (Pi.single i 1))) (fun q _ => (hl q).clm P)
    (fun _ _ y _ => ?_) (fun q _ => hx q) (fun q _ => hu q) (fun q _ => ?_) hp
  · refine (Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans (Bound.const (‖P‖ * C))
    exact hc.mono fun h => (P.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (h y) (norm_nonneg _))
  · refine ((he q).add
      (HSame.rfl (u := fun y => P (L y) (U y)))).db ?_
    refine (((DB.zero.prodMk (hv q)).clm_apply (hl q)).one_mul).congr
      (fun y _ => .of_forall ?_)
    intro _ _
    change L y (U y, V y) + -(L y (U y, 0)) = L y (0, V y)
    rw [← sub_eq_add_neg, ← map_sub]
    simp

end

variable {δ : Hy ℝ} (hd : Size δ)
include r hd

omit [Transport] in
lemma src_db (i) (x : M) : DB (losses δ) (c.src v i δ) x 1 := by
  have hu := ((r.testing.B v).weak x).db.mono_budget (Budget.base_le (losses δ))
  have hg := (hu.clm_apply (c.coat_cb hd c.mild_Nstar x)).one_mul
  exact (DB.pi (fun _ => hg.fderiv_apply (Pi.single _ 1))).smul (c.mask_cb i hd x) |>.one_mul

omit r hd [MoldStencilAPI] [Tracks] [Transport] in
include c in
lemma outside {i : Fin 4} (hi : i ≠ 0) {y : M} (hy : y i = 1) : y ∉ b.closedInside := by
  intro hh
  have hm := ((norm_le_rad _).trans_lt (c.hut.radius hh))
  cases i using Fin.cases with
  | zero => exact hi rfl
  | succ j =>
    have h : ‖y j.succ‖ < 0.12 := (norm_le_pi_norm (sp y) j).trans_lt hm
    rw [hy] at h
    norm_num at h

variable [Tent.API]

lemma state_db {i} (hi : i ≠ 0) (x : M) :
    DB (losses δ) (c.state X i δ) x 1 := by
  obtain ⟨L, hl, ⟨C, hb⟩, he⟩ := c.extension (c.mild_step i) (|x 0| + 1)
  let γ := fun q : ℝ => x + q • Pi.single i 1
  have hγ q : HasDerivAt γ (Pi.single i 1) q := by
    simpa only [one_smul] using (((hasDerivAt_id' q).smul_const _).const_add x)
  have h₀ : γ 0 = x := by simp [γ]
  rw [← h₀]
  refine carry (p := 1 - x i) .poly hγ
    (fun _ => .of_ev (fun _ _ => hd.pos.mono fun h => c.state_weak r h _))
    (fun _ => c.src_db r hd i _) (fun _ => hl δ hd _) (.of_forall (hb _))
    ?_ ?_ 0
  · refine fun q => .of_ev fun y hy => ?_
    have hq : |γ q 0| < |x 0| + 1 := by simp [γ, Pi.single_eq_of_ne hi.symm]
    have g : Continuous (fun z : M => |z 0|) := (continuous_apply _).abs
    filter_upwards [hy.ev (g.continuousAt.eventually (gt_mem_nhds hq)), hd.pos]
      with _ hy hd
    apply c.state_eq r hd hi (to_sm (he δ hd).1)
    exact (g.continuousAt.eventually (gt_mem_nhds hy)).mono
      fun z hz hm => (he δ hd).2 z hm (le_of_lt hz)
  · have h : γ (1 - x i) ∉ b.closedInside := c.outside hi (by simp [γ])
    refine HSame.db (.of_ev fun y hy => ?_) .zero
    filter_upwards [hy.mem (c.zones.closedInside_closed.isOpen_compl.mem_nhds h), hd.pos]
      with _ hy hd
    exact c.state_zero r hd (fun he => hy he.1)

lemma mask_db {i} (hi : i ≠ 0) (x : M) :
    DB (losses δ) (fun y => c.mask i δ y • X y) x 1 :=
  (c.state_db r hd hi x).clm (.fst ..)

/-- Polynomial distribution bound at every point, including the red locus. -/
lemma cut_db (x : M) :
    DB (losses δ) (fun y => c.cut δ y • X y) x 1 := by
  have hm : CB (losses δ) (fun y => 1 - c.mask 1 δ y) x 1 :=
    (CB.const (by rw [norm_one])).sub (c.mask_cb 1 hd x)
  simp only [cut, add_smul, mul_smul]
  exact (c.mask_db r hd (by decide : (1 : Fin 4) ≠ 0) x).add
    ((c.mask_db r hd (by decide : (2 : Fin 4) ≠ 0) x).smul hm).one_mul

end Canopy

/-! ## Rapid errors -/

variable {I : Type} [Fintype I] {δ : Hy ℝ}

lemma rapid_pair (hd : Size δ) (hn : Near (𝓝 0) δ)
    {U : Hy (Sq (M → I → ℝ))} (hu : ∀ x, DB (losses δ) U x 1)
    {K : Set M} (hc : IsCompact K)
    {f : Hy (M → I → ℝ)} (ht : Ev (Test f K))
    (hf : ∀ {y : Hy M} {x}, Near (𝓝 x) y → Rapid δ f y) :
    Near (𝓝 0) (dotPair U f) := by
  obtain ⟨d, hg, hu'⟩ := DB.base_compact hc (fun x _ => hu x)
  obtain ⟨N, hb⟩ := hd.power hg
  have h : ‖dotPair U f‖ ≲ d * δ ^ (N+1) := by
    simp only [dotPair_eq]
    refine Budget.bound_base.mp (DB.pair_bound hc hu' (ht.mono fun h => h.dual) ?_)
    intro y hy k
    obtain ⟨_, _, hx⟩ := hc.exists_near hy
    exact ((hf hx (N+1)).map (dotDual (I := I)).toContinuousLinearMap k).bound
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine near_zero_iff.mpr (Bound.trans_strict ?_ (near_zero_iff.mp hn))
  refine h.trans ((hb.mul .rfl).trans (.of_ev_eq ?_))
  filter_upwards [hd.pos] with _ h
  rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h.ne', one_pow, one_mul]

lemma Canopy.chip_pair [Cal.SiteCore] [MoldStencilAPI] (c : Canopy b)
    (i : Option (Fin 4)) (hd : Size δ) (hn : Near (𝓝 0) δ)
    {U : Hy (Sq (M → I → ℝ))} (hu : ∀ x, DB (losses δ) U x 1)
    {φ : M → ℝ} (ht : Test φ univ)
    {f : M → I → ℝ} (hf : c.Fading f) :
    Near (𝓝 0) (dotPair U (fun x => φ x • c.chip i δ f x)) :=
  rapid_pair hd hn hu ht.compact
    (.of_forall (ht.tsupp.smul_right fun _ _ => to_sm (c.chip_cd i _ hf)))
    (fun hx => (c.chip_rapid i hd hf hx).smul hd (.of_near ht.cd.contDiffAt hx))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj

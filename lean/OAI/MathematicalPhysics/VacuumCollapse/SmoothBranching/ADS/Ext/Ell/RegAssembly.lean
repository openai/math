module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.RegTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
public import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Frozen.High
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Hol
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.InjectiveBox
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Analytic elliptic regularity; conclusion of RegTheory

We prove interior analyticity with uniform bounds, using
localized translation by `t`. The change `k` in the 2-jet satisfies:
`k + P(t, k)` is itself a jet of compact support, whose image under
the linearized operator is `W(t, k)`. Both P and W are pointwise
nonlinearities flat in k.

By our linear Schauder theorem (`Reg.High`), there is an inverse
estimate on jets of small support. We turn that into an actual bounded
linear operator `S` by Hahn-Banach on arrays. Then the equation reads
`k = S W(t, k) - P(t, k)` and the right hand side (lifted to
possibly inconsistent arrays) is still flat, so the implicit theorem
applies. See also `Reg.Hol` for flatness, implicit solution and the
pair lifting principle.

1. The shift system
2. Solving the system given a left inverse
3. Constructing a left inverse
4. Assembly
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions

/-! # Part 1. The localized shift

For analytic elliptic regularity we study reality data on a ball
and localize translations strictly inside that ball.
-/
section
namespace Reg.Shift

open Ultra Metric _root_.Set _root_.Filter
open scoped FastInstances FastInstances.Normed Ana.FastC Topology

variable {n : ℕ} {α : ℝ}

/-- Nonlinearities flat in one variable, Hölder in space. -/
structure Family {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (α : ℝ) (s : Set (V n)) (F : Hy (V n → CV n × A → B)) : Prop where
  flat : ∀ y : Hy (V n), Ev (y ∈ s) → Flat (F y)
  shift : ∀ p : Hy (CV n × A), Halo 0 p →
    ∀ y : Hy (V n), Ev (y ∈ s) → ∀ z : Hy (V n), Ev (z ∈ s) →
      dist (F y p) (F z p) ≲ dist y z ^ α

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]

/- Local instance shortcuts when restricting scalars. -/

namespace Restrict

scoped instance (priority := 1001) : IsScalarTower ℝ ℂ E := by infer_instance
scoped instance (priority := 1001) : SMulCommClass ℂ ℝ E := by infer_instance
scoped instance (priority := 1001) : LinearMap.CompatibleSMul E G ℝ ℂ := by infer_instance

@[reducible] scoped instance (priority := 1001) : NormedSpace ℝ (E →L[ℂ] G) := by infer_instance

end Restrict

open scoped Restrict

def cx : V n →L[ℝ] CV n :=
  .pi fun i => Complex.ofRealCLM.comp (.proj i)

theorem halo_cx {t : Hy (V n)} (ht : Halo 0 t) : Halo 0 (cx t) := by
  simpa only [map_zero] using (halo_std _ _).mpr
    (((halo_std _ _).mp ht).map cx.continuous.continuousAt)

/-! ## The chain rule correction -/

def move (χ : V n → ℝ) (t y : V n) : V n := y + χ y • t

def castJet : State n ℝ →L[ℝ] State n ℂ :=
  let c : Grad n ℝ →L[ℝ] Grad n ℂ := cx
  Complex.ofRealCLM.prodMap (c.prodMap (.pi fun i => c.comp (.proj i)))

/-- If `Q` is the jet of `χ` at `y`, and `J` the jet of u at the moved point,
the jet of the composition is `J + correction (t, Q, J)`. -/
def correction (z : CV n × State n ℂ × State n E) : State n E :=
  let t := z.1
  let b := z.2.1.2.1
  let c := z.2.1.2.2
  let g := z.2.2.2.1
  let H := z.2.2.2.2
  let G := ∑ k, t k • g k
  let H' i j := b i • (∑ k, t k • H k j)
  (0, fun i => b i • G,
    fun i j => H' i j + (c i j • G + b j • (∑ k, t k • (H i k + H' i k))))

omit [NormedSpace ℝ E] in
theorem correction_zero (Q : State n ℂ) (J : State n E) :
    correction (0, Q, J) = 0 := by
  simp [correction]
  exact ⟨rfl, rfl⟩

omit [NormedSpace ℝ E] in
theorem correction_diff : Differentiable ℂ (correction (n := n) (E := E)) := by
  intro z
  have ht := differentiableAt_pi.mp (differentiableAt_fst (𝕜 := ℂ) (p := z))
  have hz := differentiableAt_snd (𝕜 := ℂ) (p := z)
  have hb := differentiableAt_pi.mp hz.fst.snd.fst
  have hc i := differentiableAt_pi.mp (differentiableAt_pi.mp hz.fst.snd.snd i)
  have hg := differentiableAt_pi.mp hz.snd.snd.fst
  have hH i := differentiableAt_pi.mp (differentiableAt_pi.mp hz.snd.snd.snd i)
  have hG := DifferentiableAt.fun_sum (u := Finset.univ) fun k _ => (ht k).smul (hg k)
  have hH' i j := (hb i).smul (DifferentiableAt.fun_sum (u := Finset.univ)
    fun k _ => (ht k).smul (hH k j))
  exact (differentiableAt_const _).prodMk ((differentiableAt_pi.mpr
    fun i => (hb i).smul hG).prodMk (differentiableAt_pi.mpr
      fun i => differentiableAt_pi.mpr fun j => (hH' i j).add
        (((hc i j).smul hG).add ((hb j).smul (DifferentiableAt.fun_sum
          fun k _ => (ht k).smul ((hH i k).add (hH' i k)))))))

section

variable {χ : V n → ℝ} {t : V n} {u : V n → E} {y : V n}

theorem dmove (hχ : DifferentiableAt ℝ χ y) :
    DifferentiableAt ℝ (move χ t) y :=
  differentiableAt_id.add (hχ.smul_const _)

omit [NormedSpace ℂ E] in
theorem pd_move (hχ : DifferentiableAt ℝ χ y)
    (hu : DifferentiableAt ℝ u (move χ t y)) (j : Fin n) :
    pd j (u ∘ move χ t) y =
      pd j u (move χ t y) + pd j χ y • ∑ k, t k • pd k u (move χ t y) := by
  have hd : pd j (move χ t) y = Pi.single j 1 + pd j χ y • t := by
    change pd j (fun z => id z + χ z • t) y = _
    rw [pd_fun_add differentiableAt_id (hχ.smul_const _), pd_id, pd_smul_const hχ]
  rw [pd_comp hu (dmove hχ), hd, map_add, map_smul, ← fderiv_apply_eq_sum_pd]
  rfl

omit [NormedSpace ℂ E] in
theorem pd_pd_move (hχ : ContDiffAt ℝ 2 χ y)
    (hu : ContDiffAt ℝ 2 u (move χ t y)) (i j : Fin n) :
    hess (u ∘ move χ t) y i j =
      let z := move χ t y
      let H := hess u z
      let H' i j := pd i χ y • ∑ k, t k • H k j
      H i j + (H' i j + (hess χ y i j • (∑ k, t k • pd k u z) +
        pd j χ y • (∑ k, t k • (H i k + H' i k)))) := by
  let g k := pd k u ∘ move χ t
  let G z := ∑ k, t k • g k z
  have hc := hχ.differentiableAt (by norm_num)
  have hc' := (hχ.pd (m := 1) j le_rfl).differentiableAt (by simp)
  have ht := dmove (t := t) hc
  have e : pd j (u ∘ move χ t) =ᶠ[𝓝 y] fun z => g j z + pd j χ z • G z := by
    filter_upwards [hχ.eventually (by simp), ht.continuousAt.eventually (hu.eventually (by simp))]
      with z hχ hu
    exact pd_move (hχ.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num)) j
  have hu' k := (hu.pd (m := 1) k le_rfl).differentiableAt (by simp)
  have hg k : DifferentiableAt ℝ (g k) y := (hu' k).comp _ ht
  have hk k : DifferentiableAt ℝ (fun z => t k • g k z) y := (hg k).const_smul (t k)
  have hG : DifferentiableAt ℝ G y := .fun_sum fun k _ => hk k
  have eG : pd i G y = ∑ k, t k • pd i (g k) y := by
    dsimp only [G]
    rw [pd_fun_sum (fun k _ => hk k)]
    simp only [pd_fun_const_smul]
  change pd i (pd j _) _ = _
  rw [e.pd_eq, pd_fun_add (hg j) (hc'.fun_smul hG), pd_fun_smul hc' hG, eG]
  simp only [g, pd_move hc (hu' _) i]
  rw [add_assoc]
  rfl

theorem state_move (hχ : ContDiffAt ℝ 2 χ y)
    (hu : ContDiffAt ℝ 2 u (move χ t y)) :
    state (u ∘ move χ t) y =
      state u (move χ t y) + correction (cx t, castJet (state χ y), state u (move χ t y)) := by
  have ec (i) : cx t i = (t i : ℂ) := rfl
  have e₁ (i) : (castJet (state χ y)).2.1 i = Complex.ofReal (pd i χ y) := rfl
  have e₂ (i j) : (castJet (state χ y)).2.2 i j = Complex.ofReal (hess χ y i j) := rfl
  have sm (r : ℝ) (v : E) : (r : ℂ) • v = r • v := IsScalarTower.algebraMap_smul ℂ r v
  simp only [correction, ec, e₁, e₂, sm]
  refine Prod.ext (add_zero _).symm (Prod.ext (funext fun i => ?_)
    (funext fun i => funext fun j => pd_pd_move hχ hu i j))
  exact pd_move (hχ.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num)) i

end

/-! ## Flatness and spatial Hölder continuity -/

section

theorem post_hol {f : Hy (V n → E)} {g : Hy (E → G)} {U : Hy (V n) → Prop}
    (hf : HC α 0 U f 1) (hα : 0 < α) (hg : ∀ x : Hy (V n), U x → HolBound (f x) g) :
    HC α 0 U (fun x => g (f x)) 1 := by
  refine HC.order_zero (fun x hx => ?_) (fun x hx => (hg x hx).val) (fun x hx y hy => ?_)
  · obtain ⟨r, hr, C, h⟩ := holBound_iff.mp (hg x hx)
    filter_upwards [hf.cd x hx, h] with _ hf hg
    have hd : ContDiffAt ℝ 0 g (f x) := contDiffAt_zero.mpr
      ⟨_, ball_mem_nhds (f x) hr, fun _ hy => (hg _ hy).1.continuousAt.continuousWithinAt⟩
    exact hd.comp x hf
  · refine bnd_of_tiny hα.le (.of_forall dist_nonneg)
      (hg x hx).val (hg y hy).val fun ht => ?_
    have e := (hg y hy).lip (hf.halo hα hy hx ht) (.refl _)
    simp only [dist_eq_norm] at e
    exact e.trans (hf.diff x hx y hy)

end

abbrev Param (n : ℕ) (E : Type) := CV n × State n E
abbrev Lin (n : ℕ) (E G : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] :=
  State n E →L[ℂ] G

abbrev onBall (r : ℝ) (y : Hy (V n)) := Ev (y ∈ ball 0 r)

theorem onBall_mono {r s : ℝ} (hle : r ≤ s) :
    ∀ y : Hy (V n), onBall r y → onBall s y :=
  fun _ hy => hy.mono (fun h => ball_subset_ball hle h)

theorem id_hc (hα : α ∈ Ioo 0 1) (k : ℕ) (r : ℝ) :
    HC α k (onBall r) (fun x : V n => x) 1 :=
  HC.id (Ioo_subset_Icc_self hα) fun _ hx =>
    (Bound.of_le (.of_forall (norm_nonneg _)) (hx.mono fun h =>
      (mem_ball_zero_iff.mp h).le)).trans (.const r)

def arg (u : V n → E) (y : V n) : Param n E :=
  (cx y, state u y)

section

variable (op : Param n E → G) (u : V n → E) (χ : V n → ℝ)

def linearization (y : V n) : Lin n E G :=
  (fderiv ℂ op (arg u y)).comp (.inr ..)

def update (y : V n) (p : Param n E) : Param n E :=
  (cx y + χ y • p.1, state u y + p.2)

/-- Chain correction at virtual jet `J+k`, for input `p=(t,k)`.
Recall `J` is the jet at y. For the actual shift, `J+k` is
the jet at the moved point. -/
def P (y : V n) (p : Param n E) : State n E :=
  correction (p.1, castJet (state χ y), state u y + p.2)

/-- Residual, with the linear dependence on k cancelled. -/
def W (y : V n) (p : Param n E) : G :=
  linearization op u y (p.2 + P u χ y p) - op (update u χ y p)

theorem P_zero (y : V n) (v : State n E) : P u χ y (0, v) = 0 :=
  correction_zero _ _

theorem P_diff (y : V n) : Differentiable ℂ (P u χ y) := by
  intro p
  exact (correction_diff _).comp (f := fun q : Param n E =>
    (q.1, castJet (state χ y), state u y + q.2)) p
      (differentiableAt_fst.prodMk ((differentiableAt_const _).prodMk
        ((differentiableAt_const _).add differentiableAt_snd)))

omit [NormedSpace ℝ G]

theorem W_diff (y : V n) (p : Param n E)
    (hd : DifferentiableAt ℂ op (update u χ y p)) : DifferentiableAt ℂ (W op u χ y) p := by
  have he : DifferentiableAt ℂ (update u χ y) p :=
    ((differentiableAt_const _).add ((differentiableAt_fst
      (𝕜 := ℂ) (p := p)).const_smul (χ y))).prodMk
      ((differentiableAt_const _).add differentiableAt_snd)
  exact ((linearization op u y).differentiableAt.comp p
    (differentiableAt_snd.add (P_diff _ _ _ _))).sub (hd.comp p he)

theorem W_deriv (y : V n)
    (hd : DifferentiableAt ℂ op (arg u y)) (ho : op (arg u y) = 0) :
    W op u χ y 0 = 0 ∧
      HasFDerivAt (fun v => W op u χ y (0, v)) (0 : Lin n E G) 0 := by
  let i : State n E →L[ℂ] Param n E := .inr ..
  have e (v) : W op u χ y (0, v) =
      linearization op u y v - op (arg u y + i v) := by
    rw [W, P_zero, add_zero, update]
    dsimp only
    rw [smul_zero]
    rfl
  constructor
  · simpa only [map_zero, add_zero, ho, sub_self] using! e 0
  · have h : HasFDerivAt op (fderiv ℂ op (arg u y)) (arg u y + i 0) := by
      rw [map_zero, add_zero]; exact hd.hasFDerivAt
    have hd' : HasFDerivAt (fun v => op (arg u y + i v)) (linearization op u y) 0 :=
      h.comp (f := fun v => arg u y + i v) 0 (i.hasFDerivAt.const_add _)
    simp only [e]
    simpa only [sub_self] using! (linearization op u y).hasFDerivAt.sub hd'

end

omit [NormedSpace ℝ E] in
theorem family {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedSpace ℂ A] {F : Hy (V n → Param n E → A)} {R : ℝ}
    (hc : ∀ p : Hy (Param n E), Halo 0 p → HC α 0 (onBall R) (fun y => F y p) 1)
    (hd : ∀ y : Hy (V n), onBall R y → ∀ p : Hy (Param n E), Halo 0 p →
      Ev (DifferentiableAt ℂ (F y) p))
    (he : ∀ y : Hy (V n), onBall R y →
      Ev (F y 0 = 0 ∧ HasFDerivAt (fun v => F y (0, v)) (0 : Lin n E A) 0)) :
    Family α (ball 0 R) F where
  flat y hy := ⟨fun p hp => ⟨hd y hy p hp, (hc p hp).val y hy⟩, (he y hy).left, (he y hy).right⟩
  shift p hp y hy z hz := by
    simpa only [dist_eq_norm, one_mul] using (hc p hp).diff y hy z hz

structure Patch (α R : ℝ) (op : Hy (Param n E → G)) (u : Hy (V n → E)) : Prop where
  pos : 0 < R
  exponent : α ∈ Ioo 0 1
  hc : HC α 2 (onBall R) u 1
  hol : ∀ y : Hy (V n), onBall R y → HolBound (arg u y) op
  eqn : ∀ y : Hy (V n), onBall R y → Ev (op (arg u y) = 0)

namespace Patch

variable {R : ℝ} {op : Hy (Param n E → G)} {u : Hy (V n → E)}
    (h : Patch α R op u)

include h

section
omit [NormedSpace ℝ G]

theorem J : HC α 0 (onBall R) (state u) 1 := h.hc.state

theorem Y : HC α 0 (onBall R) (fun y : V n => cx y) 1 :=
  (id_hc h.exponent ..).map cx

end

theorem hc_lin [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] :
    HC α 0 (onBall R) (fun y => (linearization op u y).restrictScalars ℝ) 1 := by
  have : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ _ _
  have : CompleteSpace G := FiniteDimensional.complete ℝ G
  have harg : HC α 0 (onBall R) (arg u) 1 := h.Y.prodMk h.J
  have hd := post_hol harg h.exponent.1 (fun y hy => (h.hol y hy).fderiv)
  let i : State n E →L[ℂ] Param n E := .inr ..
  let pre : (Param n E →L[ℂ] G) →L[ℂ] Lin n E G := i.precomp G
  let T : Lin n E G →L[ℝ] Bulk n E G := .restrictScalarsL ℂ _ G ℝ ℝ
  exact (hd.map (pre.restrictScalars ℝ)).map T

end Patch

omit [NormedSpace ℝ G] in
theorem entire [FiniteDimensional ℝ E] {g : E → G} (hg : Differentiable ℂ g)
    {x : Hy E} (hx : ‖x‖ ≲ 1) : HolBound x g := by
  obtain ⟨d, _, hd⟩ := hx
  have : ProperSpace E := FiniteDimensional.proper_real E
  have he : Ev (x ∈ closedBall 0 d) := hd.mono fun h => by simpa using h
  obtain ⟨a, _, ha⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds (ultra.map @x)
    (le_principal_iff.mpr he)
  exact (HolBound.of_standard (.of_forall hg)).mono ((halo_std a x).mpr ha)

omit [NormedSpace ℂ E] in
theorem halo_smul {a : Hy ℝ} (ha : ‖a‖ ≲ 1) {x t : Hy E} (ht : Halo 0 t) :
    Halo x (x + a • t) := by
  rw [Halo]
  simp only [dist_eq_norm, add_sub_cancel_left, norm_smul]
  exact little_one_iff.mp (by simpa only [mul_one] using ha.mul_little (halo_zero.mp ht).little)

namespace Patch

variable {R : ℝ} {op : Hy (Param n E → G)} {u : Hy (V n → E)}
    (h : Patch α R op u) {χ : Hy (V n → ℝ)} (hc : HC α 2 (onBall R) χ 1)

include h hc

/-- The families have the required flatness and regularity.
Boundedness on the halo in the holomorphic variables, and estimates
for spatial variations in the same halo, both follow by fixing
the holomorphic input and using ordinary Hölder calculus. -/
theorem families [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] :
    Family α (ball 0 R) (P u χ) ∧ Family α (ball 0 R) (W op u χ) := by
  have hc₀ : HC α 0 (onBall R) χ 1 := hc.lower (by decide)
  have const (p : Hy (Param n E)) (hp : Halo 0 p) :
      HC α 0 (onBall (n := n) R) (fun _ => p) 1 :=
    HC.const (halo_zero.mp hp).bound
  have hP (p : Hy (Param n E)) (hp : Halo 0 p) :
      HC α 0 (onBall R) (fun y => P u χ y p) 1 := by
    have hc' := const p hp
    have hi := hc'.fst.prodMk ((hc.state.map castJet).prodMk (h.J.add hc'.snd))
    exact post_hol hi h.exponent.1 fun y hy => entire correction_diff (hi.val y hy)
  have he (p : Hy (Param n E)) (hp : Halo 0 p) (y : Hy (V n)) (hy : onBall R y) :
      HolBound (update u χ y p) op := by
    apply (h.hol y hy).mono
    obtain ⟨ht, hv⟩ := halo_prod.mp hp
    refine halo_prod.mpr ⟨halo_smul (hc₀.val y hy) ht, ?_⟩
    simpa only [one_smul] using! halo_smul (.const ‖(1 : ℝ)‖) (x := state u y) hv
  constructor
  · refine family hP (fun _ _ _ _ => .of_forall (P_diff ..)) ?_
    exact fun _ _ => .of_forall (by
      intro _
      refine ⟨P_zero .., ?_⟩
      simp only [P_zero]
      exact hasFDerivAt_const ..)
  · refine family ?_ ?_ ?_
    · intro p hp
      have hc' := const p hp
      have hi : HC α 0 (onBall R) (fun y => update u χ y p) 1 :=
        (h.Y.add (hc₀.smul hc'.fst).of_mul_one).prodMk (h.J.add hc'.snd)
      exact (h.hc_lin.clm_apply (hc'.snd.add (hP p hp))).of_mul_one.sub
        (post_hol hi h.exponent.1 (he p hp))
    · intro y hy p hp
      exact (he p hp y hy).diff.mono (W_diff _ _ _ _ _)
    · intro y hy
      filter_upwards [(h.hol y hy).diff, h.eqn y hy] with _ hd ho using W_deriv _ _ _ _ hd ho

end Patch

/-! ## The real solutions of the shift system -/

structure Cutoff (α R r : ℝ) (χ : V n → ℝ) : Prop where
  lt : r < R
  hc : HC α 2 (onBall R) χ 1
  center : χ 0 = 1
  zero : ∀ y, r ≤ ‖y‖ → χ y = 0

variable {R r : ℝ}

theorem cutoff (hα : α ∈ Ioo 0 1) (hr : 0 < r) (hlt : r < R) :
    ∃ χ : V n → ℝ, Cutoff α R r χ := by
  let b : ContDiffBump (0 : V n) :=
    { rIn := r / 2
      rOut := r
      rIn_pos := half_pos hr
      rIn_lt_rOut := half_lt_self hr }
  refine ⟨b, hlt, ?_, b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le),
    fun y hy => b.zero_of_le_dist (by rwa [dist_zero_right])⟩
  have hc : HC α 2 (fun y => Ev (y ∈ closedBall 0 R)) (fun y => b y) 1 :=
    HC.compact hα.1.le (isCompact_closedBall ..) fun _ _ =>
      (hAt_of_cd (Ioo_subset_Icc_self hα)
        (b.contDiff (n := 3)).contDiffAt).subset (fun _ hy => hy.1)
  exact hc.subset fun _ hy => hy.mono fun hy => ball_subset_closedBall hy

/-- Test class for the compact-support inverse. -/
structure Test (s : Set (V n)) (r : ℝ) (v : V n → E) : Prop where
  cd : ∀ y ∈ s, ContDiffAt ℝ 2 v y
  zero : ∀ y, r ≤ ‖y‖ → v y = 0

section
omit [NormedSpace ℝ G]

theorem shift_eq {χ : V n → ℝ} {y : V n} (hχ : ContDiffAt ℝ 2 χ y)
    {op : Param n E → G} {u : V n → E} (hu : ContDiffAt ℝ 2 u y)
    (t : V n) (hv : ContDiffAt ℝ 2 u (move χ t y))
    (he : op (arg u (move χ t y)) = 0) :
    let v z := u (move χ t z) - u z
    let k := state u (move χ t y) - state u y
    ContDiffAt ℝ 2 v y ∧
    k + P u χ y (cx t, k) = state v y ∧
    W op u χ y (cx t, k) = linearization op u y (state v y) := by
  intro v k
  have hd : ContDiffAt ℝ 2 (u ∘ move χ t) y :=
    hv.comp y (contDiffAt_id.add (hχ.smul contDiffAt_const))
  have hk : state u y + k = state u (move χ t y) := add_sub_cancel ..
  have ej : k + P u χ y (cx t, k) = state v y := by
    unfold P
    dsimp only
    change _ = state ((u ∘ move χ t) - u) y
    rw [hk, Frozen.state_sub hd hu, state_move hχ hv, add_sub_right_comm]
  refine ⟨hd.sub hu, ej, ?_⟩
  have ea : update u χ y (cx t, k) = arg u (move χ t y) :=
    Prod.ext (by simp only [update, arg, move, map_add, map_smul]) hk
  rw [W, ea, he, sub_zero, ← ej]

/-- What the PDE and chain rule tell us about real shifts.
The jet of v is `k + P`. Crucially, v has small support because
we localized the shift. -/
theorem Patch.real {op : Hy (Param n E → G)} {u : Hy (V n → E)} {χ : V n → ℝ}
    (h : Patch α R op u) (hc : Cutoff α R r χ) {t : Hy (V n)} (ht : Halo 0 t) :
    ∃ (k : Hy (V n → State n E)) (v : Hy (V n → E)),
      HC α 0 (onBall R) k 1 ∧ (∀ y : Hy (V n), onBall R y → Halo 0 (k y)) ∧
      Ev (u t = u 0 + (k 0).1) ∧ Ev (Test (ball 0 R) r v) ∧
      Ev (∀ y ∈ ball 0 R, k y + P u χ y (cx t, k y) = state v y ∧
        W op u χ y (cx t, k y) = linearization op u y (state v y)) := by
  let k : Hy (V n → State n E) := fun y => state u (move χ t y) - state u y
  let v : Hy (V n → E) := fun y => u (move χ t y) - u y
  have ht' (y : Hy (V n)) (hy : onBall R y) : Halo y (move χ t y) :=
    halo_smul (hc.hc.val y hy) ht
  have hm (y : Hy (V n)) (hy : onBall R y) : onBall R (move χ t y) := by
    filter_upwards [hy, (ht' y hy).ball (sub_pos.mpr hc.lt)] with _ hy hd
    by_cases hr : r ≤ ‖y‖
    · rw [move, hc.zero _ hr, zero_smul, add_zero]
      exact hy
    · exact (dist_triangle _ y _).trans_lt
        ((add_lt_add (mem_ball.mp hd) (by rwa [dist_zero_right, ← not_le])).trans_eq
          (sub_add_cancel R r))
  have he : Ev (∀ y ∈ ball 0 R, ContDiffAt ℝ 2 v y ∧
      k y + P u χ y (cx t, k y) = state v y ∧
      W op u χ y (cx t, k y) = linearization op u y (state v y)) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    have hym := hm y hy
    filter_upwards [hc.hc.cd y hy, h.hc.cd y hy, h.hc.cd _ hym, h.eqn _ hym]
      with _ hc hu hv he using shift_eq hc hu t hv he
  refine ⟨k, v, ?_, ?_, ?_, ?_, he.mono fun h y hy => (h y hy).2⟩
  · have hc' : HC α 2 (onBall R) (move χ t) 1 :=
      (id_hc h.exponent ..).add (hc.hc.smul (HC.const (halo_zero.mp ht).bound)).of_mul_one
    refine (h.J.precomp (hc'.lower (by decide)) h.exponent.1.le hm ?_).sub h.J
    intro x hx y hy
    simpa only [dist_eq_norm, one_mul] using
      hc'.lip (.convex (.of_forall (by intro; exact convex_ball ..))) x hx y hy
  · intro y hy
    simpa only [k, Halo, dist_eq_norm, sub_zero] using
      h.J.halo h.exponent.1 hy (hm y hy) (ht' y hy)
  · exact .of_forall (by
      intro
      change _ = u 0 + (u (move χ t 0) - u 0)
      rw [add_sub_cancel, move, hc.center, one_smul, zero_add])
  · filter_upwards [he] with _ he
    exact ⟨fun y hy => (he y hy).1, fun y hy => by simp [v, move, hc.zero y hy]⟩

end

/-! ## Reduction to a patch -/

variable {op : Hy (Param n E → G)} {u : Hy (V n → E)}

omit [NormedSpace ℝ G] in
theorem exists_patch (hα : α ∈ Ioo 0 1) (hu : HAt α 2 0 u)
    (hh : HolBound (arg u 0) op)
    (he : ∀ y : Hy (V n), Halo 0 y → Ev (op (arg u y) = 0)) :
    ∃ R : ℝ, Patch α R op u := by
  obtain ⟨d, hd, hd'⟩ := hc_halo_iff.mp hu
  obtain ⟨r, hr, c, hh⟩ := holBound_iff.mp hh
  obtain ⟨s, hs, hs'⟩ := halo_saturate
    (fun y => arg u y ∈ ball (arg u 0) (r / 2) ∧ op (arg u y) = 0) (x := 0) (by
      intro y hy
      have ha : Halo (arg u 0) (arg u y) :=
        halo_prod.mpr ⟨by simpa only [arg, map_zero] using halo_cx hy,
          hu.state.halo hα.1 (.refl _) hy hy⟩
      exact (ha.ball (half_pos hr)).and (he y hy))
  have hs'' (y : Hy (V n)) (hy : onBall (min d s) y) :
      Ev (arg u y ∈ ball (arg u 0) (r / 2) ∧ op (arg u y) = 0) := by
    filter_upwards [hs', onBall_mono (min_le_right ..) y hy] with _ h hy using h _ hy
  refine ⟨_, lt_min hd hs, hα,
    (hc_internal_iff.mpr hd').subset (onBall_mono (min_le_left ..)), ?_,
    fun y hy => (hs'' y hy).right⟩
  intro y hy
  refine holBound_iff.mpr ⟨r / 2, half_pos hr, c, ?_⟩
  filter_upwards [hh, (hs'' y hy).left] with _ hh hm z hz
  exact hh z ((dist_triangle _ _ _).trans_lt
    ((add_lt_add (mem_ball.mp hz) (mem_ball.mp hm)).trans_eq (add_halves r)))

abbrev bulkLin (L : Lin n E G) : Bulk n E G :=
  L.restrictScalars ℝ

def Extension (x : Hy (V n)) (u : Hy (V n → E)) : Prop :=
  ∃ v : Hy (CV n → E), HolBound (cx x) v ∧
    ∀ y : Hy (V n), Halo x y → Ev (v (cx y) = u y)

omit [NormedSpace ℂ E] in
theorem state_translate (f : V n → E) (x y : V n) :
    state (fun z => f (x + z)) y = state f (x + y) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => pd_translate ..)
    (funext fun i => funext fun j => ?_))
  change pd i (pd j _) _ = _
  rw [show pd j _ = _ from funext (pd_translate f j x), pd_translate]
  rfl

/-- Reduce to center 0, standard ball and positive dimension. -/
theorem reduce {A : BulkSym n E G} {x : Hy (V n)}
    (hα : α ∈ Ioo 0 1) (hu : HAt α 2 x u)
    (hh : HolBound (arg u x) op)
    (he : ∀ y : Hy (V n), Halo x y → Ev (op (arg u y) = 0))
    (hA : Halo A (linPrincipal op (arg u x)))
    (key : Nonempty (Fin n) → ∀ (R : ℝ) (op : Hy (Param n E → G)) (u : Hy (V n → E)),
      Patch α R op u → Halo A (principal (bulkLin (linearization op u 0))) → Extension 0 u) :
    Extension x u := by
  cases isEmpty_or_nonempty (Fin n)
  · exact ⟨fun _ => u x, HolBound.const (hu.val x (.refl _)), fun y _ =>
      .of_forall (congrArg u (Subsingleton.elim ..))⟩
  rename_i hn
  let a : Hy (Param n E) := (cx x, 0)
  let p : Hy (Param n E → G) := fun z => op (a + z)
  let v : Hy (V n → E) := fun y => u (x + y)
  have hmap (y : Hy (V n)) (hy : Halo 0 y) : Halo x (x + y) := by
    simpa only [Halo, dist_eq_norm, add_sub_cancel_left, sub_zero] using hy
  have e [UIdx] (y : V n) : a + arg v y = arg u (x + y) := by
    simp only [a, v, arg, state_translate, Prod.mk_add_mk, map_add, zero_add]
  have e₀ [UIdx] : a + arg v 0 = arg u x := by rw [e, add_zero]
  have hp : HolBound (arg v 0) p := by
    refine hh.precomp (g := fun z => a + z) fun z hz =>
      ⟨.of_forall (differentiableAt_id.const_add _), ?_⟩
    simpa only [Halo, ← e₀, dist_add_left] using hz
  obtain ⟨R, hR⟩ := exists_patch (u := v) hα (hu.translate x hα.1.le hmap) hp (fun y hy => by
    simp only [p, e]
    exact he _ (hmap y hy))
  have hs : Halo A (principal (bulkLin (linearization p v 0))) := by
    refine hA.trans (halo_iff.mpr fun _ hr => ?_)
    filter_upwards [hh.diff] with _ hd
    have he' : linPrincipal op (arg u x) =
        principal (bulkLin (linearization p v 0)) := by
      unfold linPrincipal linearization
      dsimp only [p]
      rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv, fderiv_comp_add_left, e₀]
      rfl
    rw [he']
    exact mem_ball_self hr
  obtain ⟨g, hg, hg'⟩ := key hn R p v hR hs
  simp only [map_zero] at hg
  refine ⟨fun z => g (z - cx x), HolBound.edge.comp ?_, fun y hy => ?_⟩
  · simpa only [sub_self] using hg
  · have hy' : Halo 0 (y-x) := by simpa only [Halo, dist_eq_norm, sub_zero] using hy
    simpa only [v, map_sub, add_sub_cancel] using hg' _ hy'

end Reg.Shift
end

/-! # Part 2. Solving the system

Use ℓ∞ of arrays on pairs of points for values and Hölder quotients.
The nonlinearities will be extended holomorphically even
to inconsistent arrays.
-/

section
namespace Reg.Shift

open Ultra Metric _root_.Set _root_.Filter
open scoped FastInstances FastInstances.Normed Ana.FastC Topology

variable {n : ℕ} {α : ℝ} {s : Set (V n)}

abbrev Box (s : Set (V n)) (E : Type) [NormedAddCommGroup E] :=
  InjectiveBox (s × s) (E × E)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def step (α : ℝ) (i : s × s) := dist (i.1 : V n) i.2 ^ α

theorem step_zero (i : s × s) (h : step α i = 0) : (i.1 : V n) = i.2 := by
  by_contra e
  exact (Real.rpow_pos_of_pos (dist_pos.mpr e) α).ne' h

/-- Array encoding f on s. -/
def Enc (α : ℝ) (f : V n → E) (a : Box s E) : Prop :=
  ∀ i : s × s, a i = Flat.pair (step α i) (f i.1) (f i.2)

namespace Enc

variable {f g : V n → E} {a b : Box s E}

theorem congr (h : Enc α f a) (e : EqOn f g s) : Enc α g a := by
  intro i
  rw [h, e i.1.property, e i.2.property]

theorem zero : Enc α (fun _ => (0 : E)) (0 : Box s E) := by
  intro i
  rw [Flat.pair, sub_self, smul_zero]
  rfl

theorem add (h : Enc α f a) (h' : Enc α g b) :
    Enc α (fun x => f x + g x) (a + b) := by
  intro i
  change a i + b i = _
  rw [h, h', Flat.pair, Flat.pair, Flat.pair, add_sub_add_comm, smul_add]
  rfl

theorem smul (h : Enc α f a) (c : ℂ) :
    Enc α (fun x => c • f x) (c • a) := by
  intro i
  change c • a i = _
  rw [h, Flat.pair, Flat.pair, ← smul_sub, smul_comm _ c]
  rfl

theorem pair_le (i : s × s) (f : V n → E) (c : ℝ) (hc : 0 ≤ c) :
    ‖Flat.pair (step α i) (f i.1) (f i.2)‖ ≤ c ↔
      ‖f i.1‖ ≤ c ∧ ‖f i.1 - f i.2‖ ≤ c * step α i := by
  have hi : 0 ≤ step α i := Real.rpow_nonneg dist_nonneg _
  simp only [Flat.pair, Prod.norm_def, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hi, max_le_iff]
  rw [norm_sub_rev]
  rcases hi.eq_or_lt with e|e
  · rw [step_zero i e.symm, ← e]
    simp [hc]
  · rw [inv_mul_le_iff₀ e, mul_comm]

variable [NormedSpace ℝ E]

theorem hb (h : Enc α f a) (hs : IsOpen s) (hα : 0 < α) :
    HB α 0 s f ‖a‖ := by
  have he (x : V n) (hx : x ∈ s) (y : V n) (hy : y ∈ s) :
      ‖f x‖ ≤ ‖a‖ ∧ ‖f x - f y‖ ≤ ‖a‖ * dist x y ^ α :=
    (pair_le (α := α) (s := s) (⟨x, hx⟩, ⟨y, hy⟩) f _ (norm_nonneg _)).mp
      (by rw [← h]; exact InjectiveBox.norm_apply_le ..)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    refine contDiffAt_zero.mpr ⟨s, hs.mem_nhds hx, fun y hy => ?_⟩
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hc : Continuous (fun z => ‖a‖ * dist z y ^ α) :=
      continuous_const.mul ((continuous_id.dist continuous_const).rpow_const (fun _ => .inr hα.le))
    exact squeeze_zero' (.of_forall (fun _ => norm_nonneg _))
      (mem_of_superset self_mem_nhdsWithin (fun z hz => (he z hz y hy).2))
      (by simpa [ContinuousWithinAt, Real.zero_rpow hα.ne'] using
        hc.continuousWithinAt (s := s) (x := y))
  · intro l hl x hx; simp at hl; subst l; exact (he x hx x hx).1
  · intro l hl x hx y hy; simp at hl; subst l; exact (he x hx y hy).2

variable {c : ℝ}

theorem enc_le (hc : 0 ≤ c) (hf : HB α 0 s f c) (i : s × s) :
    ‖Flat.pair (step α i) (f i.1) (f i.2)‖ ≤ c :=
  (pair_le _ _ _ hc).mpr
    ⟨hf.val _ i.1.property, hf.diff _ i.1.property _ i.2.property⟩

theorem exists_enc (hc : 0 ≤ c) (hf : HB α 0 s f c) :
    ∃ a : Box s E, Enc α f a :=
  ⟨InjectiveBox.mk (fun _ => Flat.pair _ _ _) ⟨c, enc_le hc hf⟩, fun _ => rfl⟩

theorem norm_le (h : Enc α f a) (hc : 0 ≤ c) (hf : HB α 0 s f c) :
    ‖a‖ ≤ c := by
  refine InjectiveBox.norm_le hc fun i => ?_
  rw [h]
  exact enc_le hc hf i

end Enc

section

variable [NormedSpace ℝ E] {f : Hy (V n → E)} {C : Hy ℝ} {a : Hy (Box s E)}

theorem enc_hc (h : Ev (Enc α f a)) (hs : IsOpen s) (hα : 0 < α) :
    HC α 0 (fun x => Ev (x ∈ s)) f ‖a‖ :=
  HC.of_ev (h.mono fun h => h.hb hs hα)

theorem enc_bound (h : Ev (Enc α f a))
    (hf : HC α 0 (fun x => Ev (x ∈ s)) f C) : ‖a‖ ≲ C := by
  obtain ⟨d, hd, he⟩ := hc_internal_iff.mp hf
  refine .of_at d ?_
  filter_upwards [h, he] with _ h he
  rw [abs_of_nonneg (norm_nonneg _)]
  exact h.norm_le (mul_nonneg hd.le (abs_nonneg _)) he

theorem enc_exists (hf : HC α 0 (fun x => Ev (x ∈ s)) f C) :
    ∃ a : Hy (Box s E), Ev (Enc α f a) :=
  let ⟨_, hd, he⟩ := hc_internal_iff.mp hf
  ev_exists.mp (he.mono (Enc.exists_enc (mul_nonneg hd.le (abs_nonneg _))))

end

/-! ## Box-valued holomorphic germs -/

section

variable {ι G : Type} [NormedAddCommGroup G]

open Classical in
def pack (u : ι → G) : InjectiveBox ι G :=
  if h : ∃ c, ∀ i, ‖u i‖ ≤ c then InjectiveBox.mk u h else 0

theorem pack_eq {u : ι → G} {c : ℝ} (h : ∀ i, ‖u i‖ ≤ c) (i : ι) :
    pack u i = u i := by
  unfold pack
  rw [dite_eq_left (show ∃ d, ∀ i, ‖u i‖ ≤ d from ⟨c, h⟩)]
  rfl

theorem pack_tiny {u : Hy (ι → G)} (h : ∀ i : Hy ι, Halo 0 (u i)) :
    Halo 0 (pack u) ∧ Ev (∀ i, pack u i = u i) := by
  have he (r : ℝ) (hr : 0 < r) :
      Ev (‖pack u‖ ≤ r ∧ ∀ i, pack u i = u i) := by
    have hb : Ev (∀ i, ‖u i‖ ≤ r) := ev_forall.mpr fun i =>
      ((h i).ball hr).mono fun h => (mem_ball_zero_iff.mp h).le
    filter_upwards [hb] with _ h
    exact ⟨InjectiveBox.norm_le hr.le (fun i => by rw [pack_eq h]; exact h i), pack_eq h⟩
  exact ⟨halo_iff.mpr fun _ hr => (he _ (half_pos hr)).mono fun h =>
    mem_ball_zero_iff.mpr (h.1.trans_lt (half_lt_self hr)), (he 1 zero_lt_one).right⟩

variable [NormedSpace ℂ G]

/-- Assemble uniformly bounded holomorphic germs into a box.
Uniform differentiability via the Cauchy estimates. -/
theorem packed {x : Hy E} {u : Hy (ι → E → G)}
    (h : ∀ i : Hy ι, HolBound x (u i)) :
    ‖pack (fun i => u i x)‖ ≲ 1 ∧
      Ev (∃ L : E →L[ℂ] InjectiveBox ι G,
        HasFDerivAt (fun y => pack (fun i => u i y)) L x ∧
        ∀ v i, L v i = fderiv ℂ (u i) x v) := by
  obtain ⟨r, hr, N, hb⟩ := halo_saturate_nat
    (fun y n => ∀ i, DifferentiableAt ℂ (u i) y ∧ ‖u i y‖ ≤ n)
    (x := x) (fun y m hy hm => ev_forall.mpr fun i => by
      refine ((h i) y hy).1.and ?_
      obtain ⟨d, _, e⟩ := ((h i) y hy).2
      filter_upwards [e, near_atTop.mp (hm.map tendsto_natCast_atTop_atTop) d] with _ h le
      exact le_trans (by simpa using h) le)
  have hn : 0 ≤ (N : ℝ) := by positivity
  constructor
  · refine (Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans (.const ↑N)
    filter_upwards [hb] with _ hb
    have he (i) := (hb _ (mem_ball_self hr) i).2
    refine InjectiveBox.norm_le hn fun i => ?_
    rw [pack_eq he]
    exact he i
  filter_upwards [hb] with _ hb
  have hd i : DifferentiableOn ℂ (u i) (ball x r) :=
    fun _ hy => (hb _ hy i).1.differentiableWithinAt
  have hn' (y) (hy : y ∈ ball x r) (i) := (hb y hy i).2
  let L := InjectiveBox.family (fun i => fderiv ℂ (u i) x)
    (by positivity) (fun i => Ana.Holo.norm_fderiv_le hr (hd i) (fun y hy => hn' y hy i))
  refine ⟨L, ?_, fun _ _ => rfl⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let d : ℝ := 4 * N / r ^ 2
  have ht : Tendsto (fun y => d * dist y x) (𝓝 x) (𝓝 0) := by
    have ht : Continuous (fun y => d * dist y x) :=
      continuous_const.mul (continuous_id.dist continuous_const)
    simpa using ht.tendsto x
  filter_upwards [ball_mem_nhds x hr, ht.eventually (ge_mem_nhds hc)] with y hy he
  refine InjectiveBox.norm_le (by positivity) fun i => ?_
  change ‖pack (fun i => u i y) i - pack (fun i => u i x) i - fderiv ℂ (u i) x (y-x)‖ ≤ _
  rw [pack_eq (hn' _ hy), pack_eq (hn' _ (mem_ball_self hr)), ← dist_eq_norm y x]
  refine (Ana.Holo.norm_remainder_le hr (hd i) (fun y hy => hn' y hy i) hy).trans ?_
  rw [div_pow, ← mul_div_assoc, mul_div_right_comm, pow_two (dist y x), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right he dist_nonneg

theorem pack_flat {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {u : Hy (ι → X × E → G)} (h : ∀ i : Hy ι, Flat (u i)) :
    Flat (fun z => pack (fun i => u i z)) where
  hol z hz :=
    let he := packed (fun i => (h i).hol.mono hz)
    ⟨he.2.mono (fun ⟨_, hd, _⟩ => hd.differentiableAt), he.1⟩
  zero := by
    have he : Ev (∀ i, u i 0 = 0) := ev_forall.mpr fun i => (h i).zero
    filter_upwards [he] with _ he
    have hb (i) : ‖u i 0‖ ≤ 0 := by simp [he i]
    exact lp.ext (funext fun i => (pack_eq hb i).trans (he i))
  deriv := by
    have hh (i : Hy ι) : HolBound 0 (fun y => u i (0, y)) :=
      (h i).hol.precomp fun _ hy =>
        ⟨.of_forall ((differentiableAt_const _).prodMk differentiableAt_id),
          halo_prod.mpr ⟨.refl _, hy⟩⟩
    have he : Ev (∀ i, fderiv ℂ (fun y => u i (0, y)) 0 = 0) :=
      ev_forall.mpr fun i => (h i).deriv.mono HasFDerivAt.fderiv
    filter_upwards [(packed (u := fun i y => u i (0, y)) hh).2, he] with _ h he
    obtain ⟨L, hd, hL⟩ := h
    have hz : L = 0 :=
      ContinuousLinearMap.ext fun v => lp.ext (funext fun i =>
        (hL v i).trans (by rw [he]; rfl))
    rwa [hz] at hd

end

/-! ## Lifting the nonlinearity -/

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]

def lifted (α : ℝ) (F : V n → CV n × E → G) (p : CV n × Box s E) : Box s G :=
  pack fun i => Flat.liftFn (step α i) (F i.1) (F i.2) (p.1, p.2 i)

variable {F : Hy (V n → CV n × E → G)}

theorem proj_bound {ι : Type} (i : Hy ι) :
    ‖InjectiveBox.proj ℂ i (E := E)‖ ≲ 1 :=
  Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]; exact InjectiveBox.norm_apply_le x i))

/-- The lift is flat: first lift to pairs, then assemble into the box. -/
theorem Family.lift (h : Family α s F)
    (hd : ∀ i : Hy (s × s), step α i ≲ 1) :
    Flat (lifted (s := s) α F) := by
  unfold lifted
  refine pack_flat (u := fun (i : s × s) (p : CV n × Box s E) =>
    Flat.liftFn (step α i) (F i.1) (F i.2) (p.1, p.2 i))
    (fun i => ?_)
  have hx : Ev (i.1.val ∈ s) := .of_forall i.1.property
  have hy : Ev (i.2.val ∈ s) := .of_forall i.2.property
  exact ((h.flat _ hx).lift (h.flat _ hy) (fun p hp => h.shift p hp _ hx _ hy)
    (hd i)).pull_clm (proj_bound i)

theorem ball_step (R : ℝ) (hα : 0 ≤ α)
    (i : Hy ((ball (0 : V n) R) × (ball (0 : V n) R))) : step α i ≲ 1 :=
  (Bound.of_le (.of_forall (Real.rpow_nonneg dist_nonneg α)) (.of_forall (by
    intro
    exact Real.rpow_le_rpow dist_nonneg ((dist_triangle _ 0 _).trans (add_le_add
      (mem_ball.mp i.1.property).le (mem_ball'.mp i.2.property).le)) hα))).trans
        (.const ((R + R)^α))

/-- At an array representing a pointwise tiny input the lift not only
encodes the output but is itself tiny (even though input difference
quotients are only known to be limited!). This is important because
the actual shift need not be known to vary continuously in the Hölder
norm — we don't assume *little* Hölder regularity. -/
theorem Family.lift_real [NormedSpace ℝ E] (h : Family α s F)
    {k : Hy (V n → E)} (hk : HC α 0 (fun x => Ev (x ∈ s)) k 1)
    (htiny : ∀ x : Hy (V n), Ev (x ∈ s) → Halo 0 (k x))
    {t : Hy (CV n)} (ht : Halo 0 t)
    {a : Hy (Box s E)} (ha : Ev (Enc α k a)) :
    Halo 0 (lifted α F (t, a)) ∧
      Ev (Enc α (fun x => F x (t, k x)) (lifted α F (t, a))) := by
  let g : Hy (V n → G) := fun x => F x (t, k x)
  let p : Hy (s × s → G × G) := fun i => Flat.pair (step α i) (g i.1) (g i.2)
  have hp (i : Hy (s × s)) : Halo 0 (p i) := by
    have hx : Ev (i.1.val ∈ s) := .of_forall i.1.property
    have hy : Ev (i.2.val ∈ s) := .of_forall i.2.property
    refine (h.flat _ hx).pair_halo (h.flat _ hy)
      (fun z hz => h.shift z hz _ hx _ hy) ht (htiny _ hx) (htiny _ hy) ?_
    refine (Bound.of_ev_eq (.of_forall (dist_comm ..))).trans ?_
    simpa only [dist_eq_norm, one_mul] using hk.diff _ hx _ hy
  have e : Ev (lifted α F (t, a) = pack p) := by
    filter_upwards [ha] with _ ha
    unfold lifted
    refine congrArg pack (funext fun i => ?_)
    dsimp only
    rw [ha, Flat.liftFn_pair _ _ _ _ _ _ (fun hd => congrArg k (step_zero i hd))]
  obtain ⟨hb, hb'⟩ := pack_tiny hp
  constructor
  · refine halo_iff.mpr fun r hr => ?_
    filter_upwards [hb.ball hr, e] with _ h e; rwa [e]
  · filter_upwards [hb', e] with _ h e
    rw [e]
    exact h

/-! ## Solving the shift system -/

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Real solutions to `y + p(t, y) = S w(t, y)` are holomorphic
in t if both nonlinearities are flat and known to be tiny there. -/
theorem solve [CompleteSpace E]
    {p : Hy (X × E → E)} {w : Hy (X × E → G)}
    (hp : Flat p) (hw : Flat w)
    {S : Hy (G →L[ℂ] E)} (hS : ‖S‖ ≲ 1) :
    ∃ g : Hy (X → E), HolBound 0 g ∧
      ∀ (t : Hy X) (y : Hy E), Halo 0 t →
        Halo 0 (p (t, y)) → Halo 0 (w (t, y)) → Ev (S (w (t, y)) = y + p (t, y)) →
        Ev (g t = y) := by
  have hs := hw.map_clm hS
  have hf : Flat (fun z => S (w z) - p z) := by
    refine ⟨hs.hol.sub hp.hol, ?_, ?_⟩
    · filter_upwards [hs.zero, hp.zero] with _ h₁ h₂
      rw [h₁, h₂, sub_self]
    · filter_upwards [hs.deriv, hp.deriv] with _ h₁ h₂
      simpa only [sub_self] using! h₁.sub h₂
  obtain ⟨g, hg, he⟩ := hf.solve
  refine ⟨g, hg, fun t y ht hp hw hy => (he t ht).2 y ?_
    (hy.mono fun h => by rw [h, add_sub_cancel_right])⟩
  have h0 : HolBound 0 (fun z => S z) :=
    HolBound.of_clm hS (by simp only [map_zero, norm_zero]; exact .zero)
  have hy' := h0.maps hw
  simp only [map_zero] at hy'
  refine hy'.trans (halo_iff.mpr fun r hr => ?_)
  filter_upwards [hy, hp.ball hr] with _ h hp
  rwa [h, mem_ball, dist_comm, dist_self_add_left, ← mem_ball_zero_iff]

end

variable [NormedSpace ℝ E]

def Data (α r : ℝ) (L : V n → Lin n E G) (b : Box s G) (a : Box s (State n E)) : Prop :=
  ∃ v : V n → E, Test s r v ∧ Enc α (state v) a ∧ Enc α (fun y => L y (state v y)) b

/-- Left inverse for L on jets of small support, extended to
arrays. -/
def LeftInverse (α r : ℝ) (L : V n → Lin n E G)
    (S : Box s G →L[ℂ] Box s (State n E)) : Prop :=
  ∀ b a, Data α r L b a → S b = a

variable [NormedSpace ℝ G] [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]

/-- Assuming a bounded left inverse, the implicit solution g in
arrays, evaluated at center, gives us the desired extension.
Indeed, for real t the shift system lets us identify g at t with
the encoding of k; then just read off `u(t)`. -/
theorem Patch.extension {R r : ℝ} {op : Hy (Param n E → G)} {u : Hy (V n → E)}
    (h : Patch α R op u) (hr : r ∈ Ioo 0 R)
    {S : Hy (Box (ball 0 R) G →L[ℂ] Box (ball 0 R) (State n E))}
    (hS : ‖S‖ ≲ 1) (hi : Ev (LeftInverse α r (linearization op u) S)) :
    Extension 0 u := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨χ, hc⟩ := cutoff (n := n) h.exponent hr.1 hr.2
  obtain ⟨hp, hw⟩ := h.families hc.hc
  obtain ⟨g, hg, he⟩ := solve (hp.lift (ball_step R h.exponent.1.le))
    (hw.lift (ball_step R h.exponent.1.le)) hS
  let x : ball (0 : V n) R := ⟨0, mem_ball_self h.pos⟩
  refine ⟨fun z => u 0 + (g z (x, x)).1.1, ?_, ?_⟩
  · simp only [map_zero]
    exact (HolBound.const (h.hc.val 0 (.of_forall x.property))).add
      (((hg.map (InjectiveBox.proj ℂ (x, x))).map (.fst ..)).map (.fst ..))
  · intro t ht
    obtain ⟨k, v, hk, htiny, hc, hv, hj⟩ := h.real hc ht
    obtain ⟨a, ha⟩ := enc_exists hk
    obtain ⟨hp₀, hp₁⟩ := hp.lift_real hk htiny (halo_cx ht) ha
    obtain ⟨hw₀, hw₁⟩ := hw.lift_real hk htiny (halo_cx ht) ha
    have e : Ev (g (cx t) = a) := by
      refine he _ a (halo_cx ht) hp₀ hw₀ ?_
      filter_upwards [hv, hj, hi, ha, hp₁, hw₁] with _ hv hj hi ha hp₁ hw₁
      exact hi _ _ ⟨v, hv, (ha.add hp₁).congr (fun y hy => (hj y hy).1),
        hw₁.congr fun y hy => (hj y hy).2⟩
    filter_upwards [e, ha, hc] with _ e ha hc
    rw [e, ha]
    exact hc.symm

end Reg.Shift
end

/-! # Part 3. Left inverse -/

section
namespace Reg.Shift

open Ultra Metric _root_.Set _root_.Filter
open scoped FastInstances FastInstances.Normed Ana.FastC Topology Restrict

/-! ## Extending a graph -/

theorem extend_graph {ι X E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {D : X → InjectiveBox ι E → Prop} (hz : D 0 0)
    (ha : ∀ ⦃x a y b⦄, D x a → D y b → D (x + y) (a + b))
    (hs : ∀ ⦃x a⦄, D x a → ∀ c : ℂ, D (c • x) (c • a))
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x a, D x a → ‖a‖ ≤ C * ‖x‖) :
    ∃ S : X →L[ℂ] InjectiveBox ι E, (∀ x a, D x a → S x = a) ∧
      ‖S‖ ≤ InjectiveBox.cost ℂ E * C := by
  let s : Submodule ℂ X :=
    { carrier := {x | ∃ a, D x a}
      zero_mem' := ⟨_, hz⟩
      add_mem' := fun ⟨_, hx⟩ ⟨_, hy⟩ => ⟨_, ha hx hy⟩
      smul_mem' := fun c _ ⟨_, hx⟩ => ⟨_, hs hx c⟩ }
  have unique ⦃x a b⦄ (ha' : D x a) (hb : D x b) : a = b := by
    have h := h _ _ (ha ha' (hs hb (-1)))
    rw [neg_one_smul, neg_one_smul, add_neg_cancel, norm_zero, mul_zero,
      ← sub_eq_add_neg] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  choose f hf using fun x : s => show ∃ a, D x a from x.property
  let l : s →ₗ[ℂ] InjectiveBox ι E :=
    { toFun := f
      map_add' := fun x y => unique (hf _) (ha (hf x) (hf y))
      map_smul' := fun c x => unique (hf _) (hs (hf x) c) }
  let L := l.mkContinuous C (fun x => h _ _ (hf x))
  have hl : ‖L‖ ≤ C := L.opNorm_le_bound hc (fun x => h _ _ (hf x))
  obtain ⟨S, hS, e⟩ := InjectiveBox.extend s L
  refine ⟨S, ?_, hS.trans (mul_le_mul_of_nonneg_left hl (InjectiveBox.cost_pos ..).le)⟩
  intro x a hx
  let y : s := ⟨x, _, hx⟩
  exact (e y).trans (unique (hf y) hx)

/-! ## Linearity of the data -/

variable {n : ℕ} {α : ℝ}
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {s : Set (V n)} {r : ℝ}

namespace Data

variable {L : V n → Lin n E G} {a c : Box s (State n E)} {b d : Box s G}

omit [NormedSpace ℂ E] in
theorem state_zero (y : V n) : state (0 : V n → E) y = 0 := by
  simpa using Frozen.state_smul (0 : V n → E) y 0

theorem zero : Data (s := s) α r L 0 0 :=
  ⟨0, ⟨fun _ _ => contDiffAt_const, fun _ _ => rfl⟩,
   Enc.zero.congr (fun y _ => (state_zero y).symm),
   Enc.zero.congr fun y _ => by rw [state_zero, map_zero]⟩

omit [NormedSpace ℂ E] in
theorem state_add {v w : V n → E} {y : V n} (hv : ContDiffAt ℝ 2 v y)
    (hw : ContDiffAt ℝ 2 w y) :
    state (v + w) y = state v y + state w y := by
  have hd : ContDiffAt ℝ 2 (v + w) y := hv.add hw
  rw [← sub_eq_iff_eq_add, ← Frozen.state_sub hd hw, add_sub_cancel_right]

theorem add (h : Data α r L b a) (h' : Data α r L d c) :
    Data α r L (b + d) (a + c) := by
  obtain ⟨v, hv, ha, hb⟩ := h
  obtain ⟨w, hw, hc, hd⟩ := h'
  refine ⟨v + w, ⟨fun y hy => (hv.cd y hy).add (hw.cd y hy), ?_⟩,
    (ha.add hc).congr fun y hy => (state_add (hv.cd y hy) (hw.cd y hy)).symm,
    (hb.add hd).congr fun y hy => ?_⟩
  · intro y hy
    rw [Pi.add_apply, hv.zero y hy, hw.zero y hy, add_zero]
  · rw [state_add (hv.cd y hy) (hw.cd y hy), map_add]

theorem smul (h : Data α r L b a) (c : ℂ) : Data α r L (c • b) (c • a) := by
  obtain ⟨v, hv, ha, hb⟩ := h
  let T : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ c
  have e (y) (hy : y ∈ s) : state (T ∘ v) y = c • state v y :=
    Prod.ext rfl (Prod.ext
      (funext fun _ => pd_clm_comp T (Frozen.diff (hv.cd y hy)))
      (funext fun i => funext fun j => pds_clm_comp (l := [i, j]) T (hv.cd y hy)))
  refine ⟨T ∘ v, ⟨fun y hy => T.contDiff.comp_contDiffAt y (hv.cd y hy), ?_⟩,
    (ha.smul c).congr fun y hy => (e y hy).symm,
    (hb.smul c).congr fun y hy => ?_⟩
  · intro y hy
    rw [Function.comp_apply, hv.zero y hy, map_zero]
  · rw [e y hy, map_smul]

end Data

/-! ## A left inverse for data of small support -/

section

variable {R : ℝ} {r : Hy ℝ} {v : Hy (V n → E)} {C : Hy ℝ}

omit [NormedSpace ℂ E]

theorem hc_of_state (ht : Ev (Test (ball 0 R) r v))
    (h : HC α 0 (onBall R) (state v) C) : HC α 2 (onBall R) v C := by
  have hd (y : Hy (V n)) (hy : onBall R y) : Ev (ContDiffAt ℝ 2 v y) := by
    filter_upwards [ht, hy] with _ ht hy using ht.cd _ hy
  refine HC.assembly hd h.fst.val h.fst.diff ?_
  intro m he i
  obtain rfl : m = 1 := Nat.succ.inj he.symm
  have hp : HC α 0 (onBall R) (pd i v) C := h.snd.fst.apply i
  refine HC.assembly (fun y hy => (hd y hy).mono fun hd => hd.pd i le_rfl)
    hp.val hp.diff ?_
  intro m he j
  obtain rfl : m = 0 := Nat.succ.inj he.symm
  exact (h.snd.snd.apply j).apply i

theorem sup_bound (hn : Nonempty (Fin n)) (hα : 0 ≤ α)
    (hr : Ev (r ∈ Ioo 0 R)) (ht : Ev (Test (ball 0 R) r v))
    (hv : HC α 2 (onBall R) v C) {y : Hy (V n)} (hy : onBall R y) :
    ‖v y‖ ≲ C * r ^ α := by
  by_cases hh : Ev (r ≤ ‖y‖)
  · refine (Bound.of_ev_eq ?_).trans .zero
    filter_upwards [hh, ht] with _ hh ht
    rw [ht.zero _ hh, norm_zero]
  obtain ⟨i⟩ := hn
  let z : Hy (V n) := Pi.single i r
  have e : Ev (‖z‖ = r) := hr.mono fun hr => by
    rw [show z = Pi.single i r from rfl, Pi.norm_single, Real.norm_of_nonneg hr.1.le]
  have hz : onBall R z := by
    filter_upwards [e, hr] with _ e hr
    rw [mem_ball_zero_iff, e]; exact hr.2
  have hv' : ‖v y‖ ≲ C * dist y z ^ α := by
    refine (hv.diff y hy z hz).congr ?_ (.of_forall rfl)
    filter_upwards [ht, e] with _ ht e
    rw [ht.zero _ e.ge, sub_zero]
  refine hv'.trans (Bound.rfl.mul (bnd_rpow hα (.of_forall dist_nonneg)
    (hr.mono fun hr => hr.1.le) ?_))
  refine (Bound.of_le (.of_forall dist_nonneg) ?_).trans ((Bound.refl r).add .rfl)
  filter_upwards [ev_not.mpr hh, e] with _ hh e
  exact (dist_le_norm_add_norm ..).trans (add_le_add (not_le.mp hh).le e.le)

theorem globalize (hα : 0 ≤ α) (hr : r ≺ 1)
    (ht : Ev (Test (ball 0 R) r v)) (hv : HC α 2 (Halo 0) v C) :
    HC α 2 (onBall R) v C := by
  refine HC.localize hα fun x _ => ?_
  by_cases hx : Halo 0 x
  · exact hv.subset fun _ hy => hx.trans hy.1
  refine HC.subset (HC.congrHalo (x := x) HC.zero ?_) (fun _ hy => hy.1)
  intro y hy
  have he : Ev (r ≤ ‖y‖) := by
    by_contra h
    exact hx ((halo_zero.mpr ((Bound.of_le (.of_forall (norm_nonneg _))
      ((ev_not.mpr h).mono fun h => (not_le.mp h).le)).trans_strict hr)).trans hy.symm)
  filter_upwards [ht, he] with _ ht he using (ht.zero _ he).symm

end

section

variable [Seeley.Theory] [NormedSpace ℝ G] [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    {A : BulkSym n E G} {R : ℝ} {L : Hy (V n → Lin n E G)}
    (hn : Nonempty (Fin n)) (hα : α ∈ Ioo 0 1) (hR : 0 < R)
    (hs : Stable α A) (ha : Halo A (principal (bulkLin (L 0))))
    (hl : HAt α 0 0 (fun y => bulkLin (L y)))

include hn hα hR hs ha hl

/-- Elliptic estimate on jets of tiny support. By the interior
Schauder estimate on a halo of zero, we can control the jet by
its L image plus sup-norm of the function. By tiny support we can
absorb the latter cost, and a halo suffices. -/
theorem estimate {r : Hy ℝ} (hr : Ev (r ∈ Ioo 0 R)) (htiny : r ≺ 1)
    {b : Hy (Box (ball 0 R) G)} {a : Hy (Box (ball 0 R) (State n E))}
    (hd : Ev (Data α r L b a)) : ‖a‖ ≲ ‖b‖ := by
  obtain ⟨v, he⟩ := ev_exists.mp hd
  have hv := hc_of_state he.left (enc_hc he.right.left isOpen_ball hα.1)
  have hf := enc_hc he.right.right isOpen_ball hα.1
  have sub (y : Hy (V n)) (hy : Halo 0 y) : onBall R y := hy.ball hR
  let d : Hy ℝ := ‖a‖ * r ^ α
  have hd : Ev (0 ≤ d) := hr.mono fun hr =>
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hr.1.le _)
  have hb : ‖b‖ ≲ ‖b‖ + d := .of_le (.of_forall (norm_nonneg _))
    (hd.mono le_add_of_nonneg_right)
  have hu : HC α 2 (Halo 0) v (‖b‖ + d) :=
    Frozen.regular_interior (L := fun y => bulkLin (L y)) hα hs ha hl ((hf.subset sub).mono hb)
      ⟨_, hv.subset sub⟩
      (fun y hy => (sup_bound hn hα.1.le hr he.left hv (sub y hy)).trans
        (.of_le hd (.of_forall (le_add_of_nonneg_left (norm_nonneg _)))))
      (fun _ _ => .of_forall rfl)
  have ht := enc_bound he.right.left (globalize hα.1.le htiny he.left hu).state
  have hdt : d ≺₀ ‖a‖ := by
    simpa only [mul_one] using (Bound.refl ‖a‖).mul_little (tiny_rpow hα.1 htiny).little
  by_contra h
  have h : ‖b‖ ≺ ‖a‖ := h
  exact (h.little.add hdt).strict h.nz ht

/-- Thus an estimate for jets supported on some standard ball.
The box extension property then gives us a bounded left inverse. -/
theorem left_inverse :
    ∃ r ∈ Ioo 0 R, ∃ S : Hy (Box (ball 0 R) G →L[ℂ] Box (ball 0 R) (State n E)),
      ‖S‖ ≲ 1 ∧ Ev (LeftInverse α r L S) := by
  have : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ _ _
  obtain ⟨s, hs', N, hN⟩ := halo_saturate_nat
    (fun r m => r ∈ Ioo 0 R → ∀ b a, Data (s := ball 0 R) α r L b a → ‖a‖ ≤ m * ‖b‖)
    (x := 0) (by
      intro r m ht hm
      have ht' : r ≺ 1 := (abs_same _).2.trans_strict (halo_zero.mp ht)
      refine ev_imp.mpr fun hr => ev_forall.mpr fun b => ev_forall.mpr fun a =>
        ev_imp.mpr fun hd => ?_
      obtain ⟨c, _, hc⟩ := estimate hn hα hR hs ha hl hr ht' hd
      filter_upwards [hc, near_atTop.mp (hm.map tendsto_natCast_atTop_atTop) c]
        with _ hc hm
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at hc
      exact hc.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)))
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hR hs')
  have hrR : r ∈ Ioo 0 R := ⟨hr, (lt_min_iff.mp hr').1⟩
  have hrs : r ∈ ball 0 s := by
    simpa only [mem_ball_zero_iff, Real.norm_of_nonneg hr.le] using (lt_min_iff.mp hr').2
  obtain ⟨S, hS⟩ := ev_exists.mp (hN.mono fun hN =>
    extend_graph Data.zero (fun _ _ _ _ => Data.add) (fun _ _ => Data.smul)
      (Nat.cast_nonneg _) (hN r hrs hrR))
  exact ⟨r, hrR, S, (Bound.of_le (.of_forall (norm_nonneg _)) hS.right).trans (.const _), hS.left⟩

end

/-! ## Holomorphic extension -/

theorem analytic [Seeley.Theory] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    {x : Hy (V n)} {A : BulkSym n E G}
    {op : Hy (Param n E → G)} {u : Hy (V n → E)}
    (hα : α ∈ Ioo 0 1)
    (hs : Stable α A) (hA : Halo A (linPrincipal op (arg u x)))
    (hh : HolBound (arg u x) op)
    (hu : HAt α 2 x u)
    (he : ∀ y : Hy (V n), Halo x y → Ev (op (arg u y) = 0)) :
    Extension x u := by
  refine reduce hα hu hh he hA ?_
  intro hn R op u p ha
  obtain ⟨r, hr, _, hS, hi⟩ := left_inverse (L := linearization op u) hn hα p.pos hs ha
    (p.hc_lin.subset fun _ hy => hy.ball p.pos)
  exact p.extension hr hS hi

end Reg.Shift
end

/-! # Part 4. Assembly -/

public theorem regTheory [Seeley.Theory] : RegTheory where
  stable_of_test ht hg hα :=
    Reg.Frozen.stable hα ⟨hg, ht, fun _ h => by cases h⟩
  stableSide_of_test hb ht hg hα :=
    Reg.Frozen.stable hα ⟨hg, ht, fun _ h => by cases h; exact hb⟩
  schauder := Reg.Frozen.regular_interior
  schauderSide hα hx hs ha hb hl hn hf hg hu hsup he hbe :=
    Reg.Frozen.regular
      ⟨hα, hx.mono (fun h _ e => by cases e; exact h), hs, ha, hb, hl, hn⟩
      ⟨hf, hg, hu, hsup, he, hbe⟩
  holomorphic_extension := Reg.Shift.analytic

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.regTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

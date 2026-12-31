module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase.Equations
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Dust.DustAPI

/-!
# The dust system

Assembly of the symmetric system used in erasure and
local recovery of the equations for physical metrics.
The setup allows us to choose a new coordinate system,
coframe, multiplier and various normalizations for the
wave and transport equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

sb_fix_matrix

open SmoothBranching.Extensions

open _root_.Filter
open scoped _root_.ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

-- Avoid costly delta during instance unification

attribute [local irreducible] Matrix.det

open Energy Matrix

/-! ## State -/

abbrev Pair := {q : I × I // q.1 ≤ q.2}

def entry (i j : I) : Pair :=
  ⟨(min i j, max i j), (min_le_left i j).trans (le_max_left ..)⟩

lemma entry_swap (i j : I) : entry i j = entry j i :=
  Subtype.ext (Prod.ext (min_comm ..) (max_comm ..))

lemma entry_of_le {i j : I} (h : i ≤ j) : entry i j = ⟨(i, j), h⟩ :=
  Subtype.ext (Prod.ext (min_eq_left h) (max_eq_right h))

lemma Pair.entry (q : Pair) : entry q.val.1 q.val.2 = q :=
  entry_of_le q.property

abbrev Index := Pair ⊕ (Pair × I) ⊕ I
abbrev State := Index → ℝ
abbrev Big := Matrix Index Index ℝ

abbrev pp (q : Pair) : Index := .inl q
abbrev zz (q : Pair) (i : I) : Index := .inr (.inl (q, i))
abbrev grainIndex (i : I) : Index := .inr (.inr i)

def changeAt (q : Pair) : State →L[ℝ] ℝ :=
  lin (fun v => v (pp q)) fun _ _ _ => rfl

def increment : State →L[ℝ] M4 :=
  lin (fun v => .of fun i j => changeAt (entry i j) v) fun _ _ _ => rfl

lemma increment_apply (v : State) (i j : I) :
    increment v i j = changeAt (entry i j) v := rfl

lemma increment_symm (v : State) : (increment v).IsSymm := by
  ext i j
  rw [transpose_apply, increment_apply, increment_apply, entry_swap]

def speed (q : Pair) : State →L[ℝ] X :=
  lin (fun v i => v (zz q i)) fun _ _ _ => rfl

def density : State →L[ℝ] X :=
  lin (fun v i => v (grainIndex i)) fun _ _ _ => rfl

lemma state_ext {v w : State}
    (h : ∀ q, changeAt q v = changeAt q w)
    (hz : ∀ q, speed q v = speed q w) (hl : density v = density w) :
    v = w := by
  funext k
  rcases k with q | (⟨q, i⟩ | i)
  · exact h q
  · exact congrFun (hz q) i
  · exact congrFun hl i

def assemble : ((Pair → ℝ) × (Pair → X) × X) →L[ℝ] State :=
  lin (fun v => Sum.elim v.1 (Sum.elim (fun q => v.2.1 q.1 q.2) v.2.2))
    fun _ _ _ => state_ext (fun _ => rfl) (fun _ => rfl) rfl

lemma state_dot (v w : State) :
    v ⬝ᵥ w = (∑ q, changeAt q v * changeAt q w) +
      ((∑ q, speed q v ⬝ᵥ speed q w) + density v ⬝ᵥ density w) := by
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

def act : (ℝ × M4 × X) →L[ℝ] State →L[ℝ] State :=
  lin₂ (fun b v => assemble (fun q => b.1 * changeAt q v, fun q => b.2.1 *ᵥ speed q v,
      b.2.2 * density v))
    (by
      intro b t c v
      rw [← map_smul, ← map_add]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_mul, add_mulVec,
        smul_mulVec, smul_mul_assoc]
      rfl)
    (by
      intro b v t w
      simp only [map_add, map_smul, mul_add, mulVec_add, mulVec_smul, mul_smul_comm]
      rw [← map_smul, ← map_add]
      rfl)

def blocks : (ℝ × M4 × X) →L[ℝ] Big :=
  lin (fun b => LinearMap.toMatrix' (act b).toLinearMap) fun b t c => by
    rw [← map_smul, ← map_add, map_add, map_smul]
    rfl

section
variable (b : ℝ × M4 × X)

lemma blocks_mul (v : State) : blocks b *ᵥ v = act b v :=
  LinearMap.toMatrix'_mulVec (act b).toLinearMap v

lemma blocks_p (q) (v) : changeAt q (blocks b *ᵥ v) = b.1 * changeAt q v := by
  rw [blocks_mul]; rfl

lemma blocks_z (q) (v) : speed q (blocks b *ᵥ v) = b.2.1 *ᵥ speed q v := by
  rw [blocks_mul]; rfl

lemma blocks_l (v) : density (blocks b *ᵥ v) = b.2.2 * density v := by
  rw [blocks_mul]; rfl

lemma blocks_one : blocks (1, 1, 1) = 1 := by
  refine ext_of_mulVec_single fun i => ?_
  rw [one_mulVec]
  exact state_ext (fun _ => (blocks_p ..).trans (one_mul _))
    (fun _ => (blocks_z ..).trans (one_mulVec _)) ((blocks_l ..).trans (one_mul _))

lemma blocks_symm (h : b.2.1.IsSymm) : (blocks b).IsSymm := by
  have swap' (v w : State) : v ⬝ᵥ blocks b *ᵥ w = w ⬝ᵥ blocks b *ᵥ v := by
    rw [state_dot, state_dot w]
    simp only [blocks_p, blocks_z, blocks_l]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring) ?_
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => swap h ..) ?_
    simp only [dotProduct, Pi.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring
  ext i j
  have e := swap' (Pi.single j 1) (Pi.single i 1)
  simp only [single_dotProduct, mulVec_single_one, one_mul] at e
  exact e

lemma blocks_pos (h : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ blocks b *ᵥ v) :
    ∀ x, x ≠ 0 → 0 < x ⬝ᵥ b.2.1 *ᵥ x := by
  intro x hx
  let v := assemble (0, fun _ => x, 0)
  have hn : v ≠ 0 := fun he =>
    hx (show speed (entry 0 0) v = 0 by rw [he, map_zero])
  have e := h v hn
  rw [state_dot] at e
  simp only [blocks_z] at e
  simp only [show ∀ q, changeAt q v = 0 from fun _ => rfl, show density v = 0 from rfl,
    zero_mul, Finset.sum_const_zero, zero_dotProduct, add_zero, zero_add] at e
  by_contra! he
  exact e.not_ge (Finset.sum_nonpos fun _ _ => he)

end

/-! ## The system -/

structure Setup where
  B : X → M4
  ψ : X → X
  a : ℝ
  δ : ℝ
  s : X → ℝ
  Y : X → X
  D : X → X →L[ℝ] X
  b : ℝ
  κ : X → ℝ
  e : I → X → X
  dual : X → X →L[ℝ] X
  gap : X → ℝ

def frame : ((X →L[ℝ] X) →L[ℝ] State →L[ℝ] DM) :=
  lin₂ (fun D v s => .of fun i j => D (speed (entry i j) v) s)
    (fun _ _ _ _ => rfl)
    (by
      intro D v t w
      simp only [map_add, map_smul]
      rfl)

namespace Setup

variable (p : Setup)

def val (x : X) (v : State) : M4 :=
  p.B x + p.a • increment v

def rate (x : X) (v : State) : DM :=
  grad p.B x + p.a • p.δ • frame (p.D x) v

def target (x : X) (v : State) : M4 :=
  withDust p.b (p.val x v) (stress p.B x) (p.κ x) (fun i => p.e i x) (density v)

def rhs (x : X) (v : State) : M4 :=
  force (p.B x) (p.val x v) (grad p.B x) (p.rate x v) (grad (grad p.B) x) (stress p.B x)
    (p.target x v)

def waveRHS (x : X) (v : State) (q : Pair) : ℝ :=
  p.rhs x v q.val.1 q.val.2 / (p.a * p.δ)

-- Freeze the densities in G (through the state),
-- vary them in the debt of the transported part.

def debt (x : X) (v : State) (l : X) : X :=
  net p.b (p.B x) (p.val x v) (grad p.B x) (p.rate x v) (stress p.B x) (grad (stress p.B) x)
    (p.κ x) (grad p.κ x) (fun i => p.e i x) (fun i => grad (p.e i) x) l

def repay (x : X) (v : State) (l : X) : X :=
  (-p.b⁻¹) • p.dual x ((p.val x v)⁻¹ *ᵥ p.debt x v l)

def principal (x : X) (v : State) (ξ : X) : Big :=
  blocks (p.Y x ⬝ᵥ ξ, block (p.s x) (p.val x v)⁻¹ (p.Y x) (p.D x) ξ,
    fun i => p.gap x * (p.e i x ⬝ᵥ ξ))

def A (x : X) (v : State) (i : I) : Big :=
  p.principal x v (row p.ψ x i)

def f (x : X) (v : State) : State :=
  assemble (fun q => p.δ * (p.Y x ⬝ᵥ p.D x (speed q v)),
    fun q => source (p.s x) (p.val x v)⁻¹ (p.Y x) (p.D x) (connection p.D x (speed q v))
      (p.waveRHS x v q),
    p.gap x • p.repay x v (density v))

variable {x : X}

lemma val_symm (h : (p.B x).IsSymm) (v : State) : (p.val x v).IsSymm :=
  h.add ((increment_symm v).smul _)

lemma symm_A (h : (p.B x).IsSymm) (v : State) (i : I) :
    (p.A x v i).IsSymm :=
  blocks_symm _ (block_symm (p.val_symm h v).inv ..)

lemma val_zero : p.val x 0 = p.B x := by simp [val]

lemma rate_zero : p.rate x 0 = grad p.B x := by simp [rate]

lemma repay_zero (v : State)
    (h : (stress p.B x = 0 ∧ grad (stress p.B) x = 0) ∨
      (p.κ x = 0 ∧ grad p.κ x = 0) ∨ (grad p.κ x = 0 ∧ v = 0)) :
    p.repay x v 0 = 0 := by
  rw [repay, debt, net_dry, coreNet_zero, mulVec_zero, map_zero, smul_zero]
  exact h.imp id (Or.imp id (by
    rintro ⟨he, rfl⟩
    exact ⟨he, (val_zero p).symm, (rate_zero p).symm⟩))

lemma f_zero
    (h : (stress p.B x = 0 ∧ grad (stress p.B) x = 0) ∨
      (p.κ x = 1 ∧ grad p.κ x = 0)) :
    p.f x 0 = 0 := by
  have ht : p.target x 0 = stress p.B x := by
    rw [target, map_zero, withDust_zero]
    rcases h with h|h
    · rw [h.1, smul_zero]
    · rw [h.1, one_smul]
  have hw (q) : p.waveRHS x 0 q = 0 := by
    rw [waveRHS, rhs, ht, val_zero, rate_zero, force_zero, Matrix.zero_apply, zero_div]
  have hr : p.repay x 0 0 = 0 :=
    p.repay_zero _ (h.imp id (fun h => Or.inr ⟨h.2, rfl⟩))
  simp only [f, hw, map_zero, dotProduct_zero, mul_zero, connection_zero, source_zero, hr,
    smul_zero]
  exact map_zero assemble

/-! ## Local equations -/

variable (u : X → State)

def here : X → State := u ∘ p.ψ

def G (x : X) := p.val x (p.here u x)

def F (x : X) := p.target x (p.here u x)

def l (x : X) := density (p.here u x)

def P (q : Pair) (x : X) := changeAt q (p.here u x)

def θ (q : Pair) := represented p.D p.ψ (speed q ∘ u)

def error (q : Pair) : X → X := p.δ • p.θ u q - grad (p.P u q)

lemma G_zero (hz : p.here u x = 0) : p.G u x = p.B x := by
  rw [G, hz, val_zero]

lemma l_zero (hz : p.here u x = 0) : p.l u x = 0 := by
  rw [l, hz, map_zero]

lemma error_zero (hz : p.here u =ᶠ[𝓝 x] 0) (q) : p.error u q x = 0 := by
  have hp : p.P u q =ᶠ[𝓝 x] (fun _ => 0) :=
    hz.mono fun y h => (congrArg (changeAt q) h).trans (map_zero _)
  have ht : p.θ u q x = 0 := by
    change p.D x (speed q (p.here u x)) = _
    rw [hz.self_of_nhds, Pi.zero_apply, map_zero, map_zero]
  rw [error, Pi.sub_apply, grad_congr hp, grad_const, Pi.smul_apply, ht, smul_zero, sub_self]

lemma F_zero (hz : p.l u x = 0) (h : p.κ x = 0) : p.F u x = 0 := by
  rw [F, target, ← l, hz, withDust_zero, h, zero_smul]

structure Sound (x : X) : Prop where
  regular : Regular p.B x
  coords : ContDiffAt ℝ ∞ p.ψ x
  mul : ContDiffAt ℝ ∞ p.Y x
  coframe : ContDiffAt ℝ ∞ p.D x
  cutoff : ContDiffAt ℝ ∞ p.κ x
  dust : ∀ i, ContDiffAt ℝ ∞ (p.e i) x
  smooth_dual : ContDiffAt ℝ ∞ p.dual x
  basis : ∀ v, ∑ i, p.dual x v i • p.e i x = v
  a_ne : p.a ≠ 0
  δ_ne : p.δ ≠ 0
  b_ne : p.b ≠ 0
  s_ne : p.s x ≠ 0
  gap_ne : p.gap x ≠ 0

structure Solved (x : X) : Prop extends p.Sound x where
  solution : ContDiffAt ℝ ∞ u (p.ψ x)
  eqn : ∑ i, p.A x (p.here u x) i *ᵥ pd i u (p.ψ x) = p.f x (p.here u x)
  pos : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ p.A x (p.here u x) 0 *ᵥ v
  nonsing : (p.G u x).det ≠ 0

namespace Solved

variable {p u} (h : p.Solved u x)
include h

lemma smooth_here : ContDiffAt ℝ ∞ (p.here u) x :=
  h.solution.comp x h.coords

lemma regular_G : Regular (p.G u) x where
  contDiffAt := h.regular.contDiffAt.add
    ((increment.contDiff.comp_contDiffAt x h.smooth_here).const_smul p.a)
  eventually_isSymm := h.regular.eventually_isSymm.mono fun _ hy => p.val_symm hy _
  det_ne := h.nonsing

lemma smooth_l : ContDiffAt ℝ ∞ (p.l u) x :=
  density.contDiff.comp_contDiffAt x h.smooth_here

lemma smooth_P (q) : ContDiffAt ℝ 2 (p.P u q) x :=
  ((changeAt q).contDiff.comp_contDiffAt x h.smooth_here).of_le (by decide)

lemma smooth_θ (q) : ContDiffAt ℝ ∞ (p.θ u q) x :=
  h.coframe.clm_apply ((speed q).contDiff.comp_contDiffAt x h.smooth_here)

lemma smooth_error (q) : ContDiffAt ℝ 1 (p.error u q) x :=
  (((h.smooth_θ q).const_smul p.δ).of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).sub
    ((h.smooth_P q).grad le_rfl)

lemma diff : DifferentiableAt ℝ u (p.ψ x) :=
  h.solution.differentiableAt (by simp)

lemma diff_coords : DifferentiableAt ℝ p.ψ x :=
  h.coords.differentiableAt (by simp)

attribute [local irreducible] blocks Energy.block Energy.source

lemma move (q) : p.Y x ⬝ᵥ grad (p.P u q) x = p.δ * (p.Y x ⬝ᵥ p.θ u q x) := by
  have e := congrArg (changeAt q) h.eqn
  simp only [map_sum, A, principal, blocks_p] at e
  refine (grad_change_dot (f := fun y => changeAt q (u y))
    ((changeAt q).differentiableAt.comp _ h.diff) h.diff_coords _).trans ?_
  simp only [pd_clm_comp _ h.diff]
  exact e

lemma carry (i) :
    p.e i x ⬝ᵥ grad (fun y => p.l u y i) x = p.repay x (p.here u x) (p.l u x) i := by
  have e := congrFun (congrArg density h.eqn) i
  simp only [map_sum, Finset.sum_apply, A, principal, blocks_l,
    Pi.mul_apply, mul_assoc, ← Finset.mul_sum] at e
  have hd : DifferentiableAt ℝ (fun y => density (u y)) (p.ψ x) :=
    density.differentiableAt.comp _ h.diff
  refine (grad_change_dot (differentiableAt_pi.mp hd i) h.diff_coords _).trans ?_
  simp only [pd_apply hd, pd_clm_comp _ h.diff]
  exact mul_left_cancel₀ h.gap_ne e

lemma wave (q) :
    trace₂ (F := ℝ) (p.G u x)⁻¹ (grad (p.θ u q) x) = p.waveRHS x (p.here u x) q ∧
      CurlAlong (p.Y x) (p.θ u q) x := by
  have e := congrArg (speed q) h.eqn
  simp only [map_sum, A, principal, blocks_z] at e
  have hp := h.pos
  unfold A principal at hp
  have hb := blocks_pos _ hp
  dsimp only at hb
  unfold G θ
  refine Energy.recover h.diff_coords (h.coframe.differentiableAt (by simp))
    ((speed q).differentiableAt.comp _ h.diff) h.s_ne
    hb ?_
  simp only [Function.comp_def, pd_clm_comp _ h.diff]
  exact e

omit h in
lemma propagate (h : ∀ᶠ y in 𝓝 x, p.Solved u y) (q) (i) :
    p.Y x ⬝ᵥ grad (fun y => p.error u q y i) x = -(pd i p.Y x ⬝ᵥ p.error u q x) :=
  have hx := h.self_of_nhds
  error_transport (hx.wave q).2 ((hx.smooth_θ q).differentiableAt (by simp))
    (hx.smooth_P q) (hx.mul.differentiableAt (by simp)) (h.mono fun _ hy => hy.move q) i

lemma true_rate (hz : ∀ q, p.error u q x = 0) :
    grad (p.G u) x = p.rate x (p.here u x) := by
  have hd := h.smooth_here.differentiableAt (by simp)
  have hc : grad (fun y => increment (p.here u y)) x = p.δ • frame (p.D x) (p.here u x) := by
    ext k i j
    have hp : grad (p.P u (entry i j)) x = p.δ • p.θ u (entry i j) x :=
      (sub_eq_zero.mp (hz _)).symm
    rw [grad, pd_clm_comp _ hd, increment_apply, ← pd_clm_comp _ hd]
    exact congrFun hp k
  change grad (fun y => p.B y + p.a • increment (p.here u y)) x = _
  rw [grad_add, grad_const_smul, hc]
  · rfl
  · exact h.regular.contDiffAt.differentiableAt (by simp)
  · exact (increment.differentiableAt.comp _ hd).const_smul p.a

omit h in
private lemma upper_ext {M : M4} (hs : M.IsSymm) (ht : ∀ q : Pair, M q.val.1 q.val.2 = 0) :
    M = 0 := by
  ext i j
  rcases le_total i j with hij|hji
  · exact ht ⟨(i, j), hij⟩
  · exact (hs.apply _ _).trans (ht ⟨(j, i), hji⟩)

variable [PDE.Ein.Reduction]

lemma reconstruct (hz : ∀ᶠ y in 𝓝 x, ∀ q, p.error u q y = 0) :
    reduced p.B (p.G u) x = p.F u x := by
  have hg := h.regular_G
  have hd : ContDiffAt ℝ 2 (p.here u) x := h.smooth_here.of_le (by decide)
  have hi : ContDiffAt ℝ 2 (fun y => increment (p.here u y)) x :=
    increment.contDiff.comp_contDiffAt x hd
  have hs : (p.F u x).IsSymm := withDust_symm hg.isSymm (stress_symm h.regular) ..
  refine sub_eq_zero.mp (upper_ext ((reduced_symm hg).sub hs) fun q => ?_)
  have he : grad (p.P u q) =ᶠ[𝓝 x] p.δ • p.θ u q :=
    hz.mono fun _ hy => (sub_eq_zero.mp (hy q)).symm
  have hw := wave_of_constraint (h.smooth_P q) he (h.wave q).1
  rw [reduced_move h.regular hg hi (a := p.a) rfl, h.true_rate hz.self_of_nhds,
    Matrix.sub_apply, Matrix.smul_apply, wavePrincipal_clm _ _ hd, increment_apply,
    Pair.entry, ← wavePrincipal_clm _ _ hd]
  change p.a * wavePrincipal _ (p.P u q) x - (p.rhs x (p.here u x)) _ _ = _
  rw [hw, ← mul_assoc, waveRHS, mul_div_cancel₀ _ (mul_ne_zero h.a_ne h.δ_ne), sub_self]

omit h in
lemma balanced (hs : ∀ᶠ y in 𝓝 x, p.Solved u y) (hz : ∀ q, p.error u q x = 0) :
    defectOf (p.G u) (p.F u) x = 0 := by
  have h := hs.self_of_nhds
  have hd := defect_stress (hs.mono fun _ h => h.regular)
  have ht : DifferentiableAt ℝ (stress p.B) x :=
    ((reduced_smooth h.regular h.regular).differentiableAt (by simp)).congr_of_eventuallyEq
      (hs.mono fun _ h => (reduced_self h.regular).symm)
  refine (defect_dust p.b h.regular_G hd ht (h.cutoff.differentiableAt (by simp))
    (fun i => (h.dust i).differentiableAt (by simp))
    (differentiableAt_pi.mp (h.smooth_l.differentiableAt (by simp)))).trans ?_
  rw [h.true_rate hz]
  let c := p.debt x (p.here u x) (p.l u x)
  let v := (p.G u x)⁻¹ *ᵥ c
  have carry (i) :
      (p.e i x ⬝ᵥ grad (fun y => p.l u y i) x) • p.e i x =
        (-p.b⁻¹) • (p.dual x v i • p.e i x) := by
    rw [h.carry, smul_smul]
    rfl
  simp only [carry, ← Finset.smul_sum, h.basis]
  rw [mulVec_smul, smul_smul, mul_neg, mul_inv_cancel₀ h.b_ne, neg_one_smul]
  dsimp only [v]
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.nonsing), one_mulVec]
  exact add_neg_cancel c

end Solved

end Setup

/-! ## Continuous variation of the system -/

variable {α : Type}

structure At (α E : Type) where
  along : Filter α
  index : α
  point : E

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def Moves (at_ : At α E) (f : α → E → F) : Prop :=
  TendsCAt ∞ at_.along f (f at_.index) at_.point

namespace Moves
variable {p : At α E} {f : α → E → F} {g : α → E → G}

lemma tends (hf : Moves p f) : TendsCAt ∞ p.along f (f p.index) p.point := hf

lemma smooth (hf : Moves p f) : ContDiffAt ℝ ∞ (f p.index) p.point := hf.tends.contDiffAt

lemma const (c : F) : Moves p (fun _ _ => c) := tendsCAt_fixed

lemma fixed {f : E → F} (h : ContDiffAt ℝ ∞ f p.point) : Moves p (fun _ => f) :=
  h.tendsCAt

lemma param {c : α → F} (h : Tendsto c p.along (𝓝 (c p.index))) :
    Moves p (fun i _ => c i) := tendsCAt_const h

lemma thenDo {g : α → F → G} (hf : Moves p f)
    (hg : Moves ⟨p.along, p.index, f p.index p.point⟩ g) :
    Moves p (fun i y => g i (f i y)) :=
  hf.tends.andThen hg

lemma post {g : F → G} (hf : Moves p f)
    (hg : ContDiffAt ℝ ∞ g (f p.index p.point)) :
    Moves p (fun i y => g (f i y)) :=
  hf.tends.post hg

lemma via (hf : Moves p f) (L : F →L[ℝ] G) :
    Moves p (fun i y => L (f i y)) :=
  hf.tends.clm L

lemma derivative (hf : Moves p f) : Moves p (fun i => fderiv ℝ (f i)) :=
  hf.tends.fderiv_right (by decide)

lemma add {g : α → E → F} (hf : Moves p f) (hg : Moves p g) :
    Moves p (fun i y => f i y + g i y) :=
  hf.tends.add hg

lemma sub {g : α → E → F} (hf : Moves p f) (hg : Moves p g) :
    Moves p (fun i y => f i y - g i y) :=
  hf.tends.sub hg

lemma mul {f : α → E → ℝ} {g : α → E → ℝ} (hf : Moves p f) (hg : Moves p g) :
    Moves p (fun i y => f i y * g i y) :=
  hf.tends.mul hg

lemma smul {f : α → E → ℝ} (hf : Moves p f) (hg : Moves p g) :
    Moves p (fun i y => f i y • g i y) :=
  hf.tends.smul hg

lemma pair (hf : Moves p f) (hg : Moves p g) :
    Moves p (fun i y => (f i y, g i y)) :=
  hf.tends.prodMk hg

lemma ev {f : α → E → F →L[ℝ] G} {g : α → E → F} (hf : Moves p f) (hg : Moves p g) :
    Moves p (fun i y => f i y (g i y)) :=
  hf.tends.clm_apply hg

lemma neg (hf : Moves p f) : Moves p (fun i y => -f i y) := hf.tends.neg

lemma inv {f : α → E → ℝ} (hf : Moves p f) (h : f p.index p.point ≠ 0) :
    Moves p (fun i y => (f i y)⁻¹) := hf.tends.inv h

lemma div {f g : α → E → ℝ} (hf : Moves p f) (hg : Moves p g)
    (h : g p.index p.point ≠ 0) :
    Moves p (fun i y => f i y / g i y) := hf.tends.div hg h

lemma fst {f : α → E → F × G} (hf : Moves p f) : Moves p (fun i y => (f i y).1) :=
  hf.tends.fst

lemma snd {f : α → E → F × G} (hf : Moves p f) : Moves p (fun i y => (f i y).2) :=
  hf.tends.snd

variable {J : Type} [Fintype J]

lemma sum {f : J → α → E → F} (h : ∀ j, Moves p (f j)) :
    Moves p (fun i y => ∑ j, f j i y) :=
  TendsCAt.sum (fun j _ => h j)

lemma pi {f : α → E → J → F} (h : ∀ j, Moves p (fun i y => f i y j)) :
    Moves p f := TendsCAt.pi h

lemma idx {f : α → E → J → F} (hf : Moves p f) (j : J) :
    Moves p (fun i y => f i y j) := hf.tends.apply j

lemma gradient {p : At α X} {f : α → X → F} (hf : Moves p f) :
    Moves p (fun i => grad (f i)) :=
  pi (fun j => hf.derivative.ev (const (unit j)))

lemma dot {f g : α → E → X} (hf : Moves p f) (hg : Moves p g) :
    Moves p (fun i y => f i y ⬝ᵥ g i y) :=
  sum (fun j => (hf.idx j).mul (hg.idx j))

lemma rows {f : α → E → M4} (hf : Moves p f) :
    Moves p (fun i y j => f i y j) := hf

lemma mat {f : α → E → M4} (h : ∀ j k, Moves p (fun i y => f i y j k)) :
    Moves p f :=
  pi (f := fun i y j => f i y j) fun j => pi (h j)

lemma mv {f : α → E → M4} {g : α → E → X} (hf : Moves p f) (hg : Moves p g) :
    Moves p (fun i y => f i y *ᵥ g i y) :=
  pi (fun j => (hf.rows.idx j).dot hg)

lemma transp {f : α → E → M4} (hf : Moves p f) :
    Moves p (fun i y => (f i y)ᵀ) :=
  mat fun j k => (hf.rows.idx k).idx j

lemma inv_mat {f : α → E → M4} (hf : Moves p f) (h : (f p.index p.point).det ≠ 0) :
    Moves p (fun i y => (f i y)⁻¹) :=
  hf.post (contDiffAt_id.matrix_inv h)

section
variable {m : α → E → M4} {z : α → E → DM}

lemma drive_one (hm : Moves p m) (hz : Moves p z) (h : (m p.index p.point).det ≠ 0) :
    Moves p (fun i y => drive 1 (m i y) (z i y)) :=
  (hm.pair hz).post (cd_drive contDiffAt_const contDiffAt_fst contDiffAt_snd h)

lemma contracted_move (hm : Moves p m) (hz : Moves p z) (h : (m p.index p.point).det ≠ 0) :
    Moves p (fun i y => contracted (m i y) (z i y)) :=
  (hm.inv_mat h).mv (((hm.inv_mat h).via gau).ev hz)

lemma grain_move {e : α → E → X} (hm : Moves p m) (he : Moves p e) :
    Moves p (fun i y => grain (m i y) (e i y)) :=
  (hm.pair he).post smooth_grain.contDiffAt

lemma cost {e : α → E → X} {de : α → E → I → X}
    (hm : Moves p m) (hz : Moves p z) (he : Moves p e) (hde : Moves p de)
    (h : (m p.index p.point).det ≠ 0) :
    Moves p (fun i y => grainCost (m i y) (z i y) (e i y) (de i y)) := by
  have hd : Moves p (fun i y => dGrain (m i y) (z i y) (e i y) (de i y)) :=
    pi fun j => ((hm.pair he).post ((smooth_grain.fderiv_right (by decide)).contDiffAt)).ev
      ((hz.idx j).pair (hde.idx j))
  exact (((hm.inv_mat h).via gau).ev hd).sub ((hm.grain_move he).mv (hm.contracted_move hz h))

end

lemma stress_move {p : At α X} {m : α → X → M4} (hm : Moves p m)
    (h : (m p.index p.point).det ≠ 0) :
    Moves p (fun i => stress (m i)) := by
  have lo : Moves p (fun i y => low 1 (m i y) (grad (m i) y)) :=
    (hm.pair hm.gradient).post (cd_low contDiffAt_const contDiffAt_fst contDiffAt_snd h)
  exact (((hm.inv_mat h).via lead).ev hm.gradient.gradient).sub lo

section
variable {s : α → E → ℝ} {m d : α → E → M4} {Y v : α → E → X}
  {D : α → E → X →L[ℝ] X}

lemma operator (hs : Moves p s) (hm : Moves p m) (hY : Moves p Y)
    (hv : Moves p v) (hd : Moves p d) :
    Moves p (fun i y => Energy.op (s i y) (m i y) (Y i y) (v i y) (d i y)) :=
  hs.mul ((hY.dot ((hd.sub hd.transp).mv (hm.mv hv))).sub
    ((hY.dot hv).mul ((hm.via (trace₂ (F := ℝ))).ev hd.rows)))

lemma waveMatrix {ξ : α → E → X}
    (hs : Moves p s) (hm : Moves p m) (hY : Moves p Y) (hD : Moves p D) (hξ : Moves p ξ) :
    Moves p (fun i y => block (s i y) (m i y) (Y i y) (D i y) (ξ i y)) := by
  refine mat fun a b => ?_
  have hv := hD.ev (const (unit a))
  have hw := hD.ev (const (unit b))
  have hd : Moves p (fun i y => vecMulVec (ξ i y) (D i y (unit b))) :=
    mat fun j k => (hξ.idx j).mul (hw.idx k)
  exact hs.operator hm hY hv hd

lemma waveSource {J : α → E → ℝ}
    (hs : Moves p s) (hm : Moves p m) (hY : Moves p Y)
    (hD : Moves p D) (hd : Moves p d) (hJ : Moves p J) :
    Moves p (fun i y => source (s i y) (m i y) (Y i y) (D i y) (d i y) (J i y)) :=
  pi fun j =>
    have hv := hD.ev (const (unit j))
    ((hs.neg.mul (hY.dot hv)).mul hJ).sub (hs.operator hm hY hv hd)
end

lemma connection_move {p : At α (X × X)} {D : α → X → X →L[ℝ] X}
    (hD : Moves ⟨p.along, p.index, p.point.1⟩ D) :
    Moves p (fun i y => connection (D i) y.1 y.2) := by
  have h : Moves p (fun i y => D i y.1 y.2) :=
    ((fixed contDiffAt_fst).thenDo hD).ev (fixed contDiffAt_snd)
  have d : Moves p (fun i y => fderiv ℝ (fun x => D i x y.2) y.1) :=
    h.tends.fderiv1 (by decide)
  exact mat fun j k => (d.ev (const (unit j))).idx k

end Moves

namespace Setup

/-- Variation data at a physical point. -/
structure Moving (p : At α X) (s : α → Setup) : Prop where
  metric : Moves p (fun i => (s i).B)
  coords : Moves p (fun i => (s i).ψ)
  mul : Moves p (fun i => (s i).Y)
  coframe : Moves p (fun i => (s i).D)
  cutoff : Moves p (fun i => (s i).κ)
  dust : ∀ j, Moves p (fun i => (s i).e j)
  smooth_dual : Moves p (fun i => (s i).dual)
  gap : Moves p (fun i => (s i).gap)
  scale : Moves p (fun i => (s i).s)
  a : Moves p (fun i _ => (s i).a)
  b : Moves p (fun i _ => (s i).b)
  δ : Moves p (fun i _ => (s i).δ)
  sound : (s p.index).Sound p.point

/-- Also varying the point and the state. -/
structure MovingAt (p : At α E) (s : α → Setup)
    (x : α → E → X) (v : α → E → State) : Prop where
  point : Moves p x
  state : Moves p v
  data : Moving ⟨p.along, p.index, x p.index p.point⟩ s
  det : ((s p.index).val (x p.index p.point) (v p.index p.point)).det ≠ 0

namespace MovingAt

variable {p : At α E} {s : α → Setup} {x : α → E → X} {v : α → E → State}
  (h : MovingAt p s x v)
include h

lemma val : Moves p (fun i y => (s i).val (x i y) (v i y)) :=
  (h.point.thenDo h.data.metric).add ((h.point.thenDo h.data.a).smul (h.state.via increment))

lemma rate : Moves p (fun i y => (s i).rate (x i y) (v i y)) :=
  (h.point.thenDo h.data.metric.gradient).add ((h.point.thenDo h.data.a).smul
    ((h.point.thenDo h.data.δ).smul (((h.point.thenDo h.data.coframe).via frame).ev h.state)))

lemma principal_move : Moves p (fun i y => (s i).A (x i y) (v i y)) := by
  have hm := h.val.inv_mat h.det
  have hs := h.point.thenDo h.data.scale
  have hY := h.point.thenDo h.data.mul
  have hD := h.point.thenDo h.data.coframe
  have hg := h.point.thenDo h.data.gap
  unfold A principal
  refine Moves.pi fun j => ?_
  have hξ : Moves p (fun i y => Energy.row (s i).ψ (x i y) j) :=
    h.point.thenDo (h.data.coords.idx j).gradient
  exact Moves.via ((hY.dot hξ).pair ((hs.waveMatrix hm hY hD hξ).pair
    (Moves.pi fun r => hg.mul ((h.point.thenDo (h.data.dust r)).dot hξ)))) blocks

lemma wave_rhs (q : Pair) :
    Moves p (fun i y => (s i).waveRHS (x i y) (v i y) q) := by
  have dn := h.data.sound.regular.det_ne
  have hb := h.point.thenDo h.data.metric
  have hd := h.point.thenDo h.data.metric.gradient
  have hdd := h.point.thenDo h.data.metric.gradient.gradient
  have hS := h.point.thenDo (h.data.metric.stress_move dn)
  have hl := h.state.via density
  have ht : Moves p (fun i y => (s i).target (x i y) (v i y)) := by
    unfold target withDust
    refine ((h.point.thenDo h.data.cutoff).smul hS).add ((h.point.thenDo h.data.b).smul ?_)
    exact Moves.sum fun j =>
      (hl.idx j).smul (h.val.grain_move (h.point.thenDo (h.data.dust j)))
  have hr : Moves p (fun i y => (s i).rhs (x i y) (v i y)) :=
    have hi := (hb.inv_mat dn).sub (h.val.inv_mat h.det)
    (((hi.via (trace₂ (F := M4))).ev hdd).add
      ((h.val.drive_one h.rate h.det).sub (hb.drive_one hd dn))).add (ht.sub hS)
  exact ((hr.rows.idx q.val.1).idx q.val.2).div
    ((h.point.thenDo h.data.a).mul (h.point.thenDo h.data.δ))
    (mul_ne_zero h.data.sound.a_ne h.data.sound.δ_ne)

lemma repay_move {l : α → E → X} (hl : Moves p l) :
    Moves p (fun i y => (s i).repay (x i y) (v i y) (l i y)) := by
  have dn := h.data.sound.regular.det_ne
  have hb := h.point.thenDo h.data.metric
  have hd := h.point.thenDo h.data.metric.gradient
  have hS := h.point.thenDo (h.data.metric.stress_move dn)
  have hdS := h.point.thenDo (h.data.metric.stress_move dn).gradient
  have hg := h.val.inv_mat h.det
  have hk := h.point.thenDo h.data.cutoff
  have hdk := h.point.thenDo h.data.cutoff.gradient
  have hc := h.point.thenDo h.data.b
  have hdue : Moves p (fun i y => (s i).debt (x i y) (v i y) (l i y)) := by
    unfold debt net coreNet drift
    have hcon := (h.val.contracted_move h.rate h.det).sub (hb.contracted_move hd dn)
    have hdiff := (((hg.sub (hb.inv_mat dn)).via gau).ev hdS).sub (hS.mv hcon)
    refine ((hk.smul hdiff).add ((hg.via gau).ev ((hdk.via dyad).ev hS))).add (hc.smul ?_)
    exact Moves.sum fun j =>
      (hl.idx j).smul (h.val.cost h.rate (h.point.thenDo (h.data.dust j))
        (h.point.thenDo (h.data.dust j).gradient) h.det)
  exact (hc.inv h.data.sound.b_ne).neg.smul
    ((h.point.thenDo h.data.smooth_dual).ev (hg.mv hdue))

lemma source_move : Moves p (fun i y => (s i).f (x i y) (v i y)) := by
  have hm := h.val.inv_mat h.det
  have hs := h.point.thenDo h.data.scale
  have hY := h.point.thenDo h.data.mul
  have hD := h.point.thenDo h.data.coframe
  have hg := h.point.thenDo h.data.gap
  have hδ := h.point.thenDo h.data.δ
  unfold f
  refine Moves.via (Moves.pair (Moves.pi ?_) (Moves.pair (Moves.pi ?_)
    (hg.smul (h.repay_move (h.state.via density))))) assemble
  · exact fun q => hδ.mul (hY.dot (hD.ev (h.state.via (speed q))))
  · intro q
    refine hs.waveSource hm hY hD ?_ (h.wave_rhs q)
    exact (h.point.pair (h.state.via (speed q))).thenDo (Moves.connection_move h.data.coframe)

end MovingAt

/-!
## Recovering the metric on a compact region

We need the result only on a short physical-time slab. Our solution
will have special support. We formulate propagation in a convenient
way: it has a zero germ at the edge of a compact set, except we allow
nonzero solution on the bottom.
-/

open _root_.Set

variable {lo hi : ℝ} {K : Set X} {p : Setup} {u : X → State}

structure SolvedOn (p : Setup) (u : X → State) (lo hi : ℝ) (K : Set X) : Prop where
  compact : IsCompact K
  le : lo ≤ hi
  time : ∀ x ∈ K, x 0 ∈ Icc lo hi
  edge : ∀ x ∈ K, p.here u =ᶠ[𝓝 x] 0 ∨
    (x 0 < hi ∧ ∀ᶠ y in 𝓝 x, lo ≤ y 0 → y ∈ K)
  near : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, p.Solved u y
  sliced : ∀ x ∈ K, Sliced (p.G u x)
  scale_gap : ∀ x ∈ K, ContDiffAt ℝ ∞ p.s x ∧ ContDiffAt ℝ ∞ p.gap x
  time_pos : ∀ x ∈ K, 0 < p.Y x 0 ∧ ∀ i, 0 < p.e i x 0

namespace SolvedOn

variable (h : p.SolvedOn u lo hi K)
include h

lemma solved {x} (hx : x ∈ K) : p.Solved u x := (h.near x hx).self_of_nhds

omit h in
private lemma diag_dot (v a : X) :
    v ⬝ᵥ diagonal a *ᵥ v = ∑ j, a j * v j ^ 2 := by
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma transport [PDE.Dust.Barrier]
    {r : I → X → X} {w : X → X} {φ : X → ℝ} {b : X × X → X}
    (hw : ∀ x ∈ K, ContDiffAt ℝ 1 w x)
    (hz : ∀ x ∈ K, p.here u =ᶠ[𝓝 x] 0 → w =ᶠ[𝓝 x] 0)
    (hr : ∀ x ∈ K, ∀ i, ContDiffAt ℝ 1 (r i) x)
    (hp : ∀ x ∈ K, ∀ i, 0 < r i x 0)
    (hh : ∀ x ∈ K, ContDiffAt ℝ 1 φ x)
    (hn : ∀ x ∈ K, ∀ i, 0 ≤ r i x ⬝ᵥ grad φ x)
    (hb : ∀ x ∈ K, ContDiffAt ℝ 1 b (x, 0))
    (he : ∀ x ∈ K, ∀ i, r i x ⬝ᵥ grad (fun y => w y i) x = b (x, w x) i)
    (hom : ∀ x ∈ K, 0 < φ x → b (x, 0) = 0) :
    ∀ x ∈ K, 0 < φ x → w x = 0 := by
  refine PDE.Dust.Barrier.zero (a := lo) (τ := hi)
    (A := fun x j => diagonal (fun i => r i x j)) h.compact ?_ hw hh ?_ hb ?_ ?_ ?_ ?_ hom ?_ ?_
  · rw [uIcc_of_le h.le]
    exact fun _ hx => h.time _ hx
  · intro x hx
    refine contDiffAt_pi.mpr fun j => contDiffAt_matrix.mpr fun k i => ?_
    simp only [diagonal_apply]
    split
    · exact contDiffAt_pi.mp (hr x hx _) j
    · exact contDiffAt_const
  · exact fun _ _ _ => by simp [Matrix.IsSymm]
  · intro x hx v hv
    rw [diag_dot]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hp x hx j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (hp x hx i) (sq_pos_of_ne_zero hi)⟩
  · intro x hx _ v
    apply mul_nonneg (sub_nonneg.mpr h.le)
    simp only [diag_dot, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_nonneg ((hn x hx i).trans_eq (dotProduct_comm ..)) (sq_nonneg _)
  · intro x hx _
    funext i
    rw [← he x hx i]
    simp only [Finset.sum_apply, mulVec_diagonal, dotProduct, grad,
      pd_apply ((hw x hx).differentiableAt one_ne_zero)]
  · intro x hx _ ht
    exact (hz x hx ((h.edge x hx).resolve_right (fun e => e.1.ne ht))).self_of_nhds
  · intro x hx _
    rcases h.edge x hx with e|e
    · exact Or.inr (hz x hx e)
    refine Or.inl ?_
    rw [uIcc_of_le h.le, mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨_, e.2, fun _ hy => hy.1 hy.2.1⟩

lemma smooth_repay {x} (hx : x ∈ K) :
    ContDiffAt ℝ ∞ (fun z : X × X => p.repay z.1 (p.here u z.1) z.2) (x, 0) := by
  have c := h.solved hx
  have d : MovingAt ⟨(⊥ : Filter Unit), (), (x, (0 : X))⟩ (fun _ => p)
      (fun _ z => z.1) (fun _ z => p.here u z.1) := {
    point := Moves.fixed contDiffAt_fst
    state := Moves.fixed (c.smooth_here.comp (x, 0) (f := Prod.fst) contDiffAt_fst)
    det := c.nonsing
    data := {
      metric := Moves.fixed c.regular.contDiffAt
      coords := Moves.fixed c.coords
      mul := Moves.fixed c.mul
      coframe := Moves.fixed c.coframe
      cutoff := Moves.fixed c.cutoff
      dust := fun j => Moves.fixed (c.dust j)
      smooth_dual := Moves.fixed c.smooth_dual
      gap := Moves.fixed (h.scale_gap x hx).2
      scale := Moves.fixed (h.scale_gap x hx).1
      a := Moves.const _
      b := Moves.const _
      δ := Moves.const _
      sound := c.toSound
    }
  }
  exact (d.repay_move (Moves.fixed contDiffAt_snd)).smooth

variable [PDE.Dust.Barrier]

lemma clear {φ : X → ℝ}
    (hc : ∀ x ∈ K, ContDiffAt ℝ 1 φ x)
    (hn : ∀ x ∈ K, ∀ i, 0 ≤ p.e i x ⬝ᵥ grad φ x)
    (hz : ∀ x ∈ K, 0 < φ x →
      (stress p.B x = 0 ∧ grad (stress p.B) x = 0) ∨
      (p.κ x = 0 ∧ grad p.κ x = 0)) :
    ∀ x ∈ K, 0 < φ x → p.l u x = 0 :=
  h.transport (fun _ hx => (h.solved hx).smooth_l.of_le (by decide))
    (fun _ _ he => he.mono fun _ hy => l_zero _ _ hy)
    (fun _ hx i => ((h.solved hx).dust i).of_le (by decide)) (fun x hx => (h.time_pos x hx).2)
    hc hn (fun _ hx => (h.smooth_repay hx).of_le (by decide))
    (fun _ hx => (h.solved hx).carry)
    (fun x hx hpos => repay_zero _ _ ((hz x hx hpos).imp id Or.inl))

lemma error {x} (hx : x ∈ K) (q) : p.error u q x = 0 := by
  refine h.transport (φ := fun _ => 1) (b := fun z i => -(pd i p.Y z.1 ⬝ᵥ z.2))
    (fun _ hy => (h.solved hy).smooth_error q)
    (fun _ _ he => he.eventually_nhds.mono fun _ hy => error_zero _ _ hy q)
    (fun _ hy _ => (h.solved hy).mul.of_le (by decide)) (fun y hy _ => (h.time_pos y hy).1)
    (fun _ _ => contDiffAt_const) (by simp [grad_const]) ?_
    (fun y hy => Solved.propagate (h.near y hy) q) (fun _ _ _ => funext fun _ => by simp) x hx one_pos
  intro y hy
  refine contDiffAt_pi.mpr fun i => ?_
  have hc : ContDiffAt ℝ 1 (pd i p.Y) y := (h.solved hy).mul.pd i (by decide)
  exact ((hc.comp (y, (0 : X)) (f := Prod.fst) contDiffAt_fst).dotProduct contDiffAt_snd).neg

lemma near_error {x} (hx : x ∈ K) (ht : lo < x 0) :
    ∀ᶠ y in 𝓝 x, ∀ q, p.error u q y = 0 := by
  rcases h.edge x hx with he|he
  · exact he.eventually_nhds.mono fun _ hy => error_zero _ _ hy
  filter_upwards [he.2, (continuous_apply (0 : I)).continuousAt.eventually (le_mem_nhds ht)]
    with y hy ht
  exact h.error (hy ht)

open PDE.Ein

variable [Reduction]

lemma near_reduced {x} (hx : x ∈ K) (ht : lo < x 0) :
    reduced p.B (p.G u) =ᶠ[𝓝 x] p.F u := by
  filter_upwards [h.near x hx, (h.near_error hx ht).eventually_nhds] with _ c he
  exact c.reconstruct he

def bound (p : Setup) (u : X → State) (x : X) :=
  ‖Q (settings p.B x) (grad (settings p.B) x) (p.G u x) (grad (p.G u) x)‖

omit [Reduction] [PDE.Dust.Barrier] in
lemma continuous_bound {x} (hx : x ∈ K) : ContinuousAt (bound p u) x :=
  have hb := settings_smooth (h.solved hx).regular
  have hg := (h.solved hx).regular_G
  (Q_cd hb (hb.grad (by decide)) hg.contDiffAt (hg.contDiffAt.grad (by decide))
    hg.det_ne).continuousAt.norm

lemma constraint_bound {x} (hx : x ∈ K) (ht : lo < x 0) :
    ‖wavePrincipal (p.G u x)⁻¹ (constraint p.B (p.G u)) x‖ ≤
      bound p u x * ‖(constraint p.B (p.G u) x, grad (constraint p.B (p.G u)) x)‖ := by
  rw [constraint_box (h.solved hx).regular (h.solved hx).regular_G (h.near_reduced hx ht),
    Solved.balanced (h.near x hx) (h.error hx), add_zero]
  apply le_trans (ContinuousLinearMap.le_opNorm ..)
  rw [Prod.norm_def, show ‖((0 : M4), (0 : DM))‖ = 0 from norm_zero,
    max_eq_left (norm_nonneg _)]
  exact le_rfl

omit h [Reduction] [PDE.Dust.Barrier] in
lemma edge_constraint {x} (he : p.here u =ᶠ[𝓝 x] 0) :
    constraint p.B (p.G u) x = 0 ∧ grad (constraint p.B (p.G u)) x = 0 := by
  have e : p.G u =ᶠ[𝓝 x] p.B := he.mono fun _ hz => G_zero p u hz
  have c : constraint p.B (p.G u) =ᶠ[𝓝 x] (fun _ => 0) := by
    rw [← constraint_self p.B]
    filter_upwards [e.eventually_nhds] with y ey
    simp only [constraint, PDE.Ein.C, grad_congr ey, ey.self_of_nhds]
  exact ⟨c.self_of_nhds, (grad_congr c).trans (grad_const ..)⟩

omit [Reduction] [PDE.Dust.Barrier] in
lemma dependence (t : ℝ) (ht : lo < t) :
    PDE.Depends (p.G u) (K ∩ {x | t ≤ x 0}) {x | p.here u =ᶠ[𝓝 x] 0} := by
  refine PDE.Depends.backward (h.compact.inter_right
    (isClosed_le continuous_const (continuous_apply _))) ?_
  rintro x ⟨hx, ht' : t ≤ x 0⟩
  rcases h.edge x hx with he|he
  · exact .inr he
  refine .inl (.inter (.of_mem_nhds ?_) ?_)
  · exact (he.2.and ((continuous_apply (0 : I)).continuousAt.eventually
      (le_mem_nhds (ht.trans_le ht')))).mono fun _ e => e.1 e.2
  · intro v hv _
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ht'.trans (le_add_of_nonneg_right (mul_nonneg (le_of_lt hs) hv.le))

variable [PDE.FinitePropagation]

lemma gauge {x} (hx : x ∈ K) (ht : lo < x 0) :
    constraint p.B (p.G u) x = 0 :=
  (PDE.FinitePropagation.zero (h.dependence _ ht)
    (fun _ hy => (h.solved hy.1).regular_G.contDiffAt.of_le (by decide))
    (fun _ hy => h.sliced _ hy.1)
    (fun _ hy =>
      (constraint_smooth (h.solved hy.1).regular (h.solved hy.1).regular_G).of_le (by decide))
    (fun _ hy => (h.continuous_bound hy.1).continuousWithinAt)
    (fun _ hy => h.constraint_bound hy.1 (ht.trans_le hy.2))
    (fun _ hy => edge_constraint hy.2)
    x ⟨hx, le_refl (x 0)⟩).1

lemma gauge_germ {x} (hx : x ∈ K) (ht : lo < x 0) :
    constraint p.B (p.G u) =ᶠ[𝓝 x] 0 := by
  rcases h.edge x hx with he|he
  · exact he.eventually_nhds.mono fun _ hy => (edge_constraint hy).1
  filter_upwards [he.2, (continuous_apply (0 : I)).continuousAt.eventually (lt_mem_nhds ht)]
    with y hy ht
  exact h.gauge (hy ht.le) ht

lemma vacuum {x} (hx : x ∈ K) (ht : lo < x 0) (hl : p.l u x = 0) (hk : p.κ x = 0) :
    Coord.ricci (p.G u) x = (-3 : ℝ) • p.G u x :=
  (vac_iff (h.solved hx).regular (h.solved hx).regular_G (h.gauge_germ hx ht)).mpr
    ((h.near_reduced hx ht).self_of_nhds.trans (F_zero p u hl hk))

end SolvedOn
end Setup

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase

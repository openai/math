module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Short spacetime Hamilton trajectories and chart sheets

Deterministic calculus of the flow, conservation of its quadratic Hamiltonian,
and first variation for its action.

Sheets here are launch parametrizations with a definite inverse selector G.
The stability criterion `Lens` (per-label, with a fixed launch center) yields
chart germs with both inverse identities around every ultraproduct point with
the corresponding standard part. This works purely under low regularity
and nonfocusing; high frequency estimates for the sheets are separate.

We also do deterministic matrix transport, including glue lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Filter _root_.Set Topology
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

abbrev State := V 4 × V 4

def H (A : Principal) (σ : ℝ) (z : State) := σ * (z.2 ⬝ᵥ (A z.1 *ᵥ z.2))

def rhs (A : Principal) (σ : ℝ) (z : State) : State :=
  ((2 * σ) • (A z.1 *ᵥ z.2),
   (-σ) • fun i => z.2 ⬝ᵥ ((pd i A z.1) *ᵥ z.2))

structure Good (A : Principal) (x : V 4) : Prop where
  cd : ContDiffAt ℝ 2 A x
  sym : ∀ᶠ y in 𝓝 x, (A y).IsSymm

variable {A : Principal} {x : V 4} {z : State} {σ : ℝ}

lemma grad_dot (f : V 4 → ℝ) (x v : V 4) :
    grad f x ⬝ᵥ v = fderiv ℝ f x v := by
  rw [fderiv_apply_eq_sum_pd, dotProduct_comm]
  rfl

lemma cd_grad {f : V 4 → ℝ} (h : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (grad f) x :=
  contDiffAt_pi.mpr fun i => h.pd i le_rfl

lemma euler (A : Principal) (σ : ℝ) (z : State) :
    z.2 ⬝ᵥ (rhs A σ z).1 = 2 * H A σ z := by
  rw [rhs, H, dotProduct_smul, smul_eq_mul, mul_assoc]

namespace Good

lemma near (h : Good A x) : ∀ᶠ y in 𝓝 x, Good A y := by
  filter_upwards [h.cd.eventually (by simp), h.sym.eventually_nhds] with y h₁ h₂
  exact ⟨h₁, h₂⟩

lemma cd₁ (h : Good A x) : ContDiffAt ℝ 1 A x :=
  h.cd.of_le (by decide)

lemma cd_rhs (h : Good A z.1) (σ : ℝ) :
    ContDiffAt ℝ 1 (rhs A σ) z :=
  ((contDiffAt_const (c := 2 * σ)).smul
    ((h.cd₁.comp z contDiffAt_fst).matrix_mulVec contDiffAt_snd)).prodMk
    ((contDiffAt_const (c := -σ)).smul (contDiffAt_pi.mpr fun i =>
      contDiffAt_snd.dotProduct
        (((h.cd.pd i le_rfl).comp z contDiffAt_fst).matrix_mulVec contDiffAt_snd)))

lemma cd_H (h : Good A z.1) (σ : ℝ) : ContDiffAt ℝ 1 (H A σ) z :=
  (contDiffAt_const (c := σ)).mul (contDiffAt_snd.dotProduct
    ((h.cd₁.comp z contDiffAt_fst).matrix_mulVec contDiffAt_snd))

lemma force (h : Good A x) (σ : ℝ) (p : V 4) :
    (rhs A σ (x, p)).2 = (-σ) • grad (fun y => p ⬝ᵥ (A y *ᵥ p)) x := by
  have hA := h.cd₁.differentiableAt_one
  refine congrArg ((-σ) • ·) (funext fun i => ?_)
  simp only [grad, pd_dotProduct (differentiableAt_const p)
    (hA.matrix_mulVec (differentiableAt_const p)), pd_matrix_mulVec hA (differentiableAt_const p),
    pd_const, zero_dotProduct, Matrix.mulVec_zero, add_zero, zero_add]

lemma grad₂ (h : Good A x) (σ : ℝ) (p : V 4) :
    grad (fun y => H A σ (x, y)) p = (rhs A σ (x, p)).1 := by
  have e : p ᵥ* A x = A x *ᵥ p := by
    rw [← Matrix.vecMul_transpose, h.sym.self_of_nhds.eq]
  ext i
  change pd i (fun y => σ * (id y ⬝ᵥ A x *ᵥ id y)) p = 2 * σ * (A x *ᵥ p) i
  rw [pd_const_mul, pd_dotProduct differentiableAt_id
    ((differentiableAt_const (A x)).matrix_mulVec differentiableAt_id),
    pd_matrix_mulVec (differentiableAt_const (A x)) differentiableAt_id,
    pd_const, pd_id, Matrix.zero_mulVec, zero_add]
  simp only [id_eq, Matrix.dotProduct_mulVec p, e]
  simp
  ring

lemma grad₁ (h : Good A x) (σ : ℝ) (p : V 4) :
    grad (fun y => H A σ (y, p)) x = -(rhs A σ (x, p)).2 := by
  rw [h.force, neg_smul, neg_neg]
  exact funext fun _ => pd_const_mul _

lemma dH (h : Good A z.1) (σ : ℝ) (v : State) :
    fderiv ℝ (H A σ) z v =
      (rhs A σ z).1 ⬝ᵥ v.2 - (rhs A σ z).2 ⬝ᵥ v.1 := by
  have hH := (h.cd_H σ).differentiableAt_one
  rw [sub_eq_add_neg, ← neg_dotProduct, ← h.grad₁, ← h.grad₂, grad_dot, grad_dot,
    fderiv_slice1 hH, fderiv_slice2 hH,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
  congr 1
  simp

end Good

variable {s t : ℝ}

lemma pair_dot {p q : ℝ → V 4} {p' q' : V 4}
    (hp : HasDerivAt p p' t) (hq : HasDerivAt q q' t) :
    HasDerivAt (fun u => p u ⬝ᵥ q u) (p t ⬝ᵥ q' + p' ⬝ᵥ q t) t :=
  ContinuousLinearMap.hasDerivAt_of_bilinear (B := dotProductB) (fun _ => hp) (fun _ => hq)

lemma dpos {f : ℝ → State} {v : State} (h : HasDerivAt f v t) :
    HasDerivAt (fun u => (f u).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ (V 4) (V 4)).hasFDerivAt.comp_hasDerivAt t h

lemma dmom {f : ℝ → State} {v : State} (h : HasDerivAt f v t) :
    HasDerivAt (fun u => (f u).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ (V 4) (V 4)).hasFDerivAt.comp_hasDerivAt t h

lemma Good.variation (h : Good A z.1) (σ : ℝ) (v : State) :
    z.2 ⬝ᵥ (fderiv ℝ (rhs A σ) z v).1 + (rhs A σ z).2 ⬝ᵥ v.1 =
      fderiv ℝ (H A σ) z v := by
  let c (t : ℝ) := z + t • v
  have e : c 0 = z := by simp [c]
  have hc : HasDerivAt c v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z)

  have h₁ := pair_dot (dmom hc) (dpos <|
    (h.cd_rhs σ).differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq _ hc e.symm)
  have h₂ :=
    ((h.cd_H σ).differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq _ hc e.symm).const_mul 2
  simp only [Function.comp_apply, euler, e] at h₁
  have h₃ := h₁.unique h₂
  rw [dotProduct_comm v.2] at h₃
  linear_combination h₃ + h.dH σ v

/-- Flow up to the boundary of the symmetric C² locus. -/
def domain (A : Principal) : Set (ℝ × State) := {p | Good A p.2.1}
def field (A : Principal) (σ : ℝ) : ℝ × State → State := fun p => rhs A σ p.2
def system (A : Principal) (σ : ℝ) := ode (domain A) (field A σ)
def Run (A : Principal) (σ : ℝ) (s : ℝ) (z : State) (t : ℝ) := (system A σ).Lives s z t
def move (A : Principal) (σ : ℝ) := (system A σ).flow

lemma cd_field (σ : ℝ) {p : ℝ × State} (hp : p ∈ domain A) :
    ContDiffAt ℝ 1 (field A σ) p :=
  (Good.cd_rhs hp σ).comp p contDiffAt_snd

lemma open_domain (A : Principal) : IsOpen (domain A) :=
  isOpen_iff_mem_nhds.mpr fun _ hp => continuousAt_snd.fst (Good.near hp)

lemma system_good (A : Principal) (σ : ℝ) : (system A σ).Good :=
  ode_good_of_contDiffOn (open_domain _) (fun _ h => (cd_field σ h).contDiffWithinAt)

@[simp] lemma move_self (A : Principal) (σ s : ℝ) (z : State) :
    move A σ s z s = z :=
  (system A σ).flow_self _ _

lemma Good.run (h : Good A z.1) (σ s : ℝ) : Run A σ s z s :=
  (system_good A σ).lives_refl h

namespace Run

variable (h : Run A σ s z t)
include h

lemma sub {u : ℝ} (hu : u ∈ uIcc s t) : Run A σ s z u :=
  (system_good _ _).uIcc_life h hu

lemma good : Good A (move A σ s z t).1 := (system_good _ _).finish h

lemma start : Good A z.1 := (system_good _ _).start h

lemma near : ∀ᶠ p : ℝ × State × ℝ in 𝓝 (s, z, t), Run A σ p.1 p.2.1 p.2.2 :=
  (system_good _ _).isOpen_flowSet.mem_nhds h

lemma along (u : ℝ) (hu : u ∈ uIcc s t) :
    ContDiffAt ℝ 1 (field A σ) (u, move A σ s z u) :=
  cd_field σ (h.sub hu).good

lemma cd : ContDiffAt ℝ 1 (system A σ).flowMap (s, z, t) :=
  (system_good _ _).contDiffAt_flowMap h le_rfl (by simp) h.along

lemma deriv : HasDerivAt (move A σ s z) (rhs A σ (move A σ s z t)) t :=
  (system_good _ _).hasDerivAt h

lemma traj : Trajectory A σ
    (fun u => (move A σ s z u).1) (fun u => (move A σ s z u).2) (uIcc s t) := by
  intro u hu
  have hh := h.sub hu
  exact ⟨dpos hh.deriv, (hh.good.force σ (move A σ s z u).2) ▸ dmom hh.deriv⟩

omit h in
lemma constant {f : ℝ → ℝ} (hd : ∀ u ∈ uIcc s t, HasDerivAt f 0 u) :
    f t = f s := by
  rw [← sub_eq_zero, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun _ => 0) hd intervalIntegrable_const]
  simp

lemma conserve : H A σ (move A σ s z t) = H A σ z := by
  have c := constant (f := fun u => H A σ (move A σ s z u)) (s := s) (t := t)
  rw [move_self] at c
  apply c
  intro u hu
  have hh := h.sub hu
  have hd := (hh.good.cd_H σ).differentiableAt_one.hasFDerivAt.comp_hasDerivAt _ hh.deriv
  rwa [hh.good.dH, dotProduct_comm, sub_self] at hd

lemma dstate : HasFDerivAt (fun y => move A σ s y t)
    ((system A σ).stateDeriv s z t) z :=
  (system_good _ _).hasFDerivAt_states h h.along

lemma dconserve (v : State) :
    fderiv ℝ (H A σ) (move A σ s z t) ((system A σ).stateDeriv s z t v) =
      fderiv ℝ (H A σ) z v := by
  have hc : ContinuousAt (fun y => (s, y, t)) z :=
    continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
  have hd := (h.good.cd_H σ).differentiableAt_one.hasFDerivAt.comp z h.dstate
  have hd' := hd.congr_of_eventuallyEq (f₁ := H A σ) <|
    (hc.eventually h.near).mono fun y hy => hy.conserve.symm
  rw [hd'.fderiv]
  rfl

lemma dcontact (v : State) :
    HasDerivAt (fun u => (move A σ s z u).2 ⬝ᵥ ((system A σ).stateDeriv s z u v).1)
      (fderiv ℝ (H A σ) z v) t := by
  rw [← h.dconserve, ← h.good.variation]
  exact pair_dot (dmom h.deriv)
    (dpos <| (system_good _ _).hasDerivAt_stateDeriv_apply h h.along v)

lemma contact (v : State) :
    (move A σ s z t).2 ⬝ᵥ ((system A σ).stateDeriv s z t v).1 =
      z.2 ⬝ᵥ v.1 + (t-s) * fderiv ℝ (H A σ) z v := by
  rw [add_comm, ← sub_eq_iff_eq_add]
  simpa [Evolution.stateDeriv_self] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => fderiv ℝ (H A σ) z v)
      (fun _ hu => (h.sub hu).dcontact v) intervalIntegrable_const).symm

end Run

section Unique

def canonical (A : Principal) (σ : ℝ) (p : ℝ × State) : State :=
  ((rhs A σ p.2).1, (-σ) • grad (fun y => p.2.2 ⬝ᵥ (A y *ᵥ p.2.2)) p.2.1)

lemma cd_canonical (σ : ℝ) {p : ℝ × State} (hp : p ∈ domain A) :
    ContDiffAt ℝ 1 (canonical A σ) p := by
  refine (cd_field σ hp).congr_of_eventuallyEq ?_
  filter_upwards [(open_domain _).mem_nhds hp] with y hy
  exact Prod.ext rfl (Good.force hy σ y.2.2).symm

variable {X P Y Q : ℝ → V 4} {I : Set ℝ}

lemma Trajectory.sol (h : Trajectory A σ X P I) :
    (ode univ (canonical A σ)).Sol (fun u => (X u, P u)) I :=
  fun u hu => ⟨mem_univ _, HasDerivAt.hasDerivWithinAt ((h u hu).1.prodMk (h u hu).2)⟩

lemma Trajectory.unique (h : Trajectory A σ X P I) (h' : Trajectory A σ Y Q I)
    (hI : IsPreconnected I) (hg : ∀ u ∈ I, Good A (X u))
    (hs : s ∈ I) (he : (X s, P s) = (Y s, Q s)) :
    ∀ u ∈ I, (X u, P u) = (Y u, Q u) :=
  Evolution.induction_clopen hI hs _ he
    (fun u hu =>
      (OdeAt.of_contDiffAt (p := (u, X u, P u)) (cd_canonical σ (hg u hu))).unique_local
        hI h.sol h'.sol hu)
    (fun u hu hf => isClosed_diagonal.mem_of_frequently_of_tendsto hf
      ((ode_continuousOn h.sol u hu).prodMk_nhds (ode_continuousOn h'.sol u hu)))

lemma Run.unique (h : Run A σ s z t) (h' : Trajectory A σ X P (uIcc s t))
    (he : z = (X s, P s)) : move A σ s z t = (X t, P t) :=
  h.traj.unique h' isPreconnected_uIcc (fun _ hu => (h.sub hu).good) left_mem_uIcc
    ((move_self _ _ _ _).trans he) t right_mem_uIcc

end Unique

/-! ## Launch coordinates and action -/

abbrev Label := ℝ × V 4

structure Sheet where
  A : Principal
  σ : ℝ
  ξ : V 4 → ℝ
  x : V 4

namespace Sheet

variable (S : Sheet)

def init (y : V 4) : State := (y, grad S.ξ y)
def orbit (l : Label) := move S.A S.σ 0 (S.init l.2) l.1
def Z (l : Label) : V 5 := tx l.1 (S.orbit l).1

@[simp] lemma Z_time (l : Label) : S.Z l 0 = l.1 := by simp [Z]
@[simp] lemma Z_sp (l : Label) : sp (S.Z l) = (S.orbit l).1 := by simp [Z]

def charge (y : V 4) := H S.A S.σ (S.init y)
def action (l : Label) := S.ξ l.2 + l.1 * S.charge l.2

@[simp] lemma orbit_zero (y : V 4) : S.orbit (0, y) = S.init y := move_self ..
@[simp] lemma Z_zero (y : V 4) : S.Z (0, y) = tx 0 y := by simp [Z, init]
@[simp] lemma action_zero (y : V 4) : S.action (0, y) = S.ξ y := by simp [action]

/-- The nearest preimage, when it exists. An exact minimizer will always
exist where we need it: local invertibility gives a unique, sufficiently close
preimage. -/
def G (z : V 5) : Label := Classical.epsilon fun l =>
  S.Z l = z ∧ ∀ k, S.Z k = z → dist l.2 S.x ≤ dist k.2 S.x

def p (z : V 5) := (S.orbit (S.G z)).2
def φ (z : V 5) := S.action (S.G z)

structure Regular (l : Label) : Prop where
  launch : ContDiffAt ℝ 2 S.ξ l.2
  run : Run S.A S.σ 0 (S.init l.2) l.1

structure Valid (l : Label) : Prop extends S.Regular l where
  cd : ContDiffAt ℝ 1 S.G (S.Z l)
  left : ∀ᶠ k in 𝓝 l, S.G (S.Z k) = k
  right : ∀ᶠ z in 𝓝 (S.Z l), S.Z (S.G z) = z

def Here (z : V 5) : Prop := S.Valid (S.G z) ∧ S.Z (S.G z) = z

variable {S} {l : Label} {z : V 5}

namespace Regular

variable (h : S.Regular l)
include h

lemma cdξ : ContDiffAt ℝ 1 S.ξ l.2 := h.launch.of_le (by decide)

lemma cd_init : ContDiffAt ℝ 1 S.init l.2 := contDiffAt_id.prodMk (cd_grad h.launch)

lemma near : ∀ᶠ k in 𝓝 l, S.Regular k := by
  have hc : ContinuousAt (fun k : Label => ((0:ℝ), S.init k.2, k.1)) l :=
    continuousAt_const.prodMk ((h.cd_init.continuousAt.comp continuousAt_snd).prodMk
      continuousAt_fst)
  filter_upwards [continuousAt_snd.eventually (h.launch.eventually (by simp)),
    hc.eventually h.run.near] with _ h₁ h₂ using ⟨h₁, h₂⟩

lemma cd_orbit : ContDiffAt ℝ 1 S.orbit l :=
  h.run.cd.comp (f := fun k : Label => (0, S.init k.2, k.1)) l (contDiffAt_const.prodMk
    ((h.cd_init.comp l contDiffAt_snd).prodMk contDiffAt_fst))

lemma cdZ : ContDiffAt ℝ 1 S.Z l := contDiffAt_fst.tx h.cd_orbit.fst

lemma cd_charge : ContDiffAt ℝ 1 S.charge l.2 :=
  (h.run.start.cd_H S.σ).comp l.2 h.cd_init

lemma cd_action : ContDiffAt ℝ 1 S.action l :=
  (h.cdξ.comp l contDiffAt_snd).add (contDiffAt_fst.mul (h.cd_charge.comp l contDiffAt_snd))

lemma dZ (v : Label) : fderiv ℝ S.Z l v = tx v.1 (fderiv ℝ S.orbit l v).1 := by
  have h₁ := h.cd_orbit.differentiableAt_one.hasFDerivAt
  have h₂ := (txCLE 4).hasFDerivAt.comp l ((hasFDerivAt_fst (𝕜 := ℝ)).prodMk h₁.fst)
  exact DFunLike.congr_fun h₂.fderiv v

lemma dorbit_t : fderiv ℝ S.orbit l (1, 0) = rhs S.A S.σ (S.orbit l) := by
  have ht : HasDerivAt (fun t => (t, l.2)) (1, 0) l.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact (h.cd_orbit.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq _
    ht rfl).unique h.run.deriv

lemma dorbit_x (w : V 4) : fderiv ℝ S.orbit l (0, w) =
    (system S.A S.σ).stateDeriv 0 (S.init l.2) l.1 (fderiv ℝ S.init l.2 w) := by
  have hd := h.run.dstate.comp l.2 h.cd_init.differentiableAt_one.hasFDerivAt
  exact DFunLike.congr_fun ((fderiv_slice2 h.cd_orbit.differentiableAt_one).symm.trans hd.fderiv) w

lemma dorbit (v : Label) : fderiv ℝ S.orbit l v =
    v.1 • rhs S.A S.σ (S.orbit l) +
    (system S.A S.σ).stateDeriv 0 (S.init l.2) l.1 (fderiv ℝ S.init l.2 v.2) := by
  rw [← h.dorbit_t, ← h.dorbit_x, ← map_smul, ← map_add]
  congr 1
  simp

lemma dinit (w : V 4) : fderiv ℝ S.init l.2 w = (w, fderiv ℝ (grad S.ξ) l.2 w) :=
  DFunLike.congr_fun
    ((hasFDerivAt_id l.2).prodMk (cd_grad h.launch).differentiableAt_one.hasFDerivAt).fderiv w

lemma daction (v : Label) : fderiv ℝ S.action l v =
    fderiv ℝ S.ξ l.2 v.2 +
    (l.1 * fderiv ℝ S.charge l.2 v.2 + S.charge l.2 * v.1) := by
  have hd := (h.cdξ.differentiableAt_one.hasFDerivAt.comp l hasFDerivAt_snd).add
    (hasFDerivAt_fst.mul (h.cd_charge.differentiableAt_one.hasFDerivAt.comp l hasFDerivAt_snd))
  exact DFunLike.congr_fun hd.fderiv v

lemma dcharge (w : V 4) : fderiv ℝ S.charge l.2 w =
    fderiv ℝ (H S.A S.σ) (S.init l.2) (fderiv ℝ S.init l.2 w) :=
  DFunLike.congr_fun ((h.run.start.cd_H S.σ).differentiableAt_one.hasFDerivAt.comp l.2
    h.cd_init.differentiableAt_one.hasFDerivAt).fderiv w

lemma derivZ : HasDerivAt (fun t => S.Z (t, l.2)) (tx 1 (rhs S.A S.σ (S.orbit l)).1) l.1 :=
  (hasDerivAt_id' _).tx (dpos h.run.deriv)

/-- First variation, allowing spacetime endpoint and Hamilton time to vary. -/
lemma variation (v : Label) : fderiv ℝ S.action l v =
    (S.orbit l).2 ⬝ᵥ sp (fderiv ℝ S.Z l v) -
      H S.A S.σ (S.orbit l) * fderiv ℝ S.Z l v 0 := by
  rw [h.dZ, sp_tx, tx_zero, h.dorbit, Prod.fst_add, Prod.smul_fst, dotProduct_add,
    dotProduct_smul, euler, h.daction, h.dcharge, ← grad_dot, orbit,
    h.run.contact, h.run.conserve, h.dinit]
  simp only [charge, init, smul_eq_mul]
  ring

end Regular

lemma Valid.GZ (h : S.Valid l) : S.G (S.Z l) = l := h.left.self_of_nhds

lemma Valid.here (h : S.Valid l) : S.Here (S.Z l) := by
  rw [Here, h.GZ]
  exact ⟨h, rfl⟩

lemma Valid.eventually (h : S.Valid l) {P : V 5 → Prop}
    (hp : ∀ᶠ k in 𝓝 l, P (S.Z k)) : ∀ᶠ z in 𝓝 (S.Z l), P z := by
  have ht : Tendsto S.G (𝓝 (S.Z l)) (𝓝 l) := by simpa [h.GZ] using h.cd.continuousAt.tendsto
  filter_upwards [ht.eventually hp, h.right] with z hp he
  exact he ▸ hp

lemma Valid.near (h : S.Valid l) : ∀ᶠ k in 𝓝 l, S.Valid k := by
  have hc := h.cdZ.continuousAt
  filter_upwards [h.toRegular.near, hc.eventually (h.cd.eventually (by simp)),
    h.left.eventually_nhds, hc.eventually h.right.eventually_nhds] with _ h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

namespace Here

variable (h : S.Here z)
include h

lemma valid : S.Valid (S.G z) := h.1

lemma ZG : S.Z (S.G z) = z := h.2

lemma time : (S.G z).1 = z 0 := congrFun h.ZG 0

lemma orbit : S.orbit (S.G z) = (sp z, S.p z) :=
  Prod.ext ((S.Z_sp _).symm.trans (congrArg sp h.ZG)) rfl

lemma cd : ContDiffAt ℝ 1 S.G z := h.ZG ▸ h.valid.cd

lemma right : ∀ᶠ y in 𝓝 z, S.Z (S.G y) = y := h.ZG ▸ h.valid.right

lemma near : ∀ᶠ y in 𝓝 z, S.Here y :=
  (h.cd.continuousAt.eventually h.valid.near).and h.right

lemma cdp : ContDiffAt ℝ 1 S.p z := h.valid.cd_orbit.snd.comp z h.cd

lemma cdφ : ContDiffAt ℝ 1 S.φ z := h.valid.cd_action.comp z h.cd

lemma dφ (w : V 5) : fderiv ℝ S.φ z w =
    S.p z ⬝ᵥ sp w - H S.A S.σ (sp z, S.p z) * w 0 := by
  have hd := h.cd.differentiableAt_one.hasFDerivAt
  have he := h.valid.cdZ.differentiableAt_one.hasFDerivAt.comp z hd
  have he' : fderiv ℝ S.Z (S.G z) (fderiv ℝ S.G z w) = w :=
    DFunLike.congr_fun
      (he.unique ((hasFDerivAt_id z).congr_of_eventuallyEq h.right)) w
  have hφ := h.valid.cd_action.differentiableAt_one.hasFDerivAt.comp z hd
  calc
    _ = fderiv ℝ S.action (S.G z) (fderiv ℝ S.G z w) := DFunLike.congr_fun hφ.fderiv w
    _ = _ := by rw [h.valid.toRegular.variation, he', h.orbit]

open Laser.Cross in
lemma cov : cov S.φ z = S.p z := by
  funext i
  rw [Laser.Cross.cov, pd, h.dφ, ← tx_single_succ]
  simp

lemma time_pde : pd 0 S.φ z = - H S.A S.σ (sp z, S.p z) := by
  rw [pd, h.dφ, ← tx_single_zero]
  simp

lemma solves (hs : S.σ = 1 ∨ S.σ = -1) :
    S.σ * pd 0 S.φ z +
      Laser.Cross.cov S.φ z ⬝ᵥ S.A (sp z) *ᵥ Laser.Cross.cov S.φ z = 0 := by
  rw [h.time_pde, h.cov, H]
  rcases hs with hs|hs <;> simp [hs]

lemma start (hz : z 0 = 0) : S.G z = (0, sp z) := by
  have he : S.G z = (0, (S.G z).2) := Prod.ext (h.time.trans hz) rfl
  have hd := h.ZG
  rw [he, Z_zero] at hd
  exact he.trans (Prod.ext rfl ((sp_tx ..).symm.trans (congrArg sp hd)))

lemma initial (hz : z 0 = 0) : S.φ z = S.ξ (sp z) := by
  rw [φ, h.start hz, action_zero]

end Here

/-- Vector field on the sheet in time-spacetime coordinates. -/
def Velo (S : Sheet) (z : V 5) : V 5 := tx 1 (rhs S.A S.σ (sp z, S.p z)).1

lemma Valid.derivZ (h : S.Valid l) :
    HasDerivAt (fun t => S.Z (t, l.2)) (S.Velo (S.Z l)) l.1 := by
  rw [Velo, ← h.here.orbit, h.GZ]
  exact h.toRegular.derivZ

lemma Valid.dp (h : S.Valid l) :
    HasDerivAt (fun t => S.p (S.Z (t, l.2)))
      (rhs S.A S.σ (sp (S.Z l), S.p (S.Z l))).2 l.1 := by
  rw [← h.here.orbit, h.GZ]
  change HasDerivAt (fun t => (S.orbit (S.G (S.Z (t, l.2)))).2) _ _
  have hc : ContinuousAt (fun t => (t, l.2)) l.1 :=
    continuousAt_id.prodMk continuousAt_const
  refine HasDerivAt.congr_of_eventuallyEq
    (f := fun t => (S.orbit (t, l.2)).2) (dmom h.run.deriv) ?_
  filter_upwards [hc.eventually h.left] with t ht
  rw [ht]

lemma Here.dp (h : S.Here z) :
    fderiv ℝ S.p z (S.Velo z) = (rhs S.A S.σ (sp z, S.p z)).2 := by
  rw [← h.ZG]
  exact (h.valid.here.cdp.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq
    _ h.valid.derivZ rfl).unique h.valid.dp

/-! ## Inverse chart selection -/

lemma G_eq (h : ∀ k : Label, S.Z k = S.Z l → dist k.2 S.x ≤ dist l.2 S.x → k = l) :
    S.G (S.Z l) = l := by
  let Pred (q : Label) :=
    S.Z q = S.Z l ∧ ∀ k, S.Z k = S.Z l → dist q.2 S.x ≤ dist k.2 S.x
  have hex : ∃ q, Pred q := by
    refine ⟨l, rfl, fun k he => ?_⟩
    by_cases hd : dist k.2 S.x ≤ dist l.2 S.x
    · exact le_of_eq (congrArg (fun k : Label => dist k.2 S.x) (h k he hd).symm)
    · exact le_of_not_ge hd
  have hg : Pred (S.G (S.Z l)) := Classical.epsilon_spec hex
  exact h _ hg.1 (hg.2 _ rfl)

variable {ι : Type} {F : Filter ι} {Si : ι → Sheet}

/-- Uniform exact G selection with fixed launch center. -/
lemma eventually_left
    (ht : TendsCAt 1 F (fun i => (Si i).Z) S.Z l)
    (hd : (fderiv ℝ S.Z l).IsInvertible) (hx : ∀ i, (Si i).x = l.2) :
    ∀ᶠ w in F ×ˢ 𝓝 l, (Si w.1).G ((Si w.1).Z w.2) = w.2 := by
  obtain ⟨s, hs, hi⟩ := ht.eventually_injOn le_rfl hd
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [tendsto_fst.eventually hi, tendsto_snd.eventually (Metric.ball_mem_nhds l hr)]
    with ⟨i, y⟩ hi hy

  dsimp only at *
  apply G_eq
  intro k he hk
  refine hi (hs ?_) (hs hy) he
  have he' : k.1 = y.1 := congrFun he 0
  rw [hx] at hk
  refine lt_of_le_of_lt ?_ hy
  rw [Prod.dist_eq, Prod.dist_eq, he']
  exact max_le_max le_rfl hk

lemma tends_G
    (ht : TendsCAt 1 F (fun i => (Si i).Z) S.Z l)
    (hd : (fderiv ℝ S.Z l).IsInvertible)
    (hx : ∀ i, (Si i).x = l.2) (hx₀ : S.x = l.2) :
    TendsCAt 1 F (fun i => (Si i).G) S.G (S.Z l) ∧ S.G (S.Z l) = l := by
  have he := eventually_left (F := pure ()) (Si := fun _ => S)
    ht.contDiffAt.tendsCAt hd (fun _ => hx₀)
  have he' : ∀ᶠ y in 𝓝 l, S.G (S.Z y) = y :=
    (tendsto_const_pure.prodMk tendsto_id).eventually he
  exact ⟨ht.inverse le_rfl hd (eventually_left ht hd hx) he', he'.self_of_nhds⟩

lemma eventually_valid
    (ht : TendsCAt 1 F (fun i => (Si i).Z) S.Z l)
    (hd : (fderiv ℝ S.Z l).IsInvertible)
    (hx : ∀ i, (Si i).x = l.2) (hx₀ : S.x = l.2)
    (hr : ∀ᶠ w in F ×ˢ 𝓝 l, (Si w.1).Regular w.2) :
    (∀ᶠ w in F ×ˢ 𝓝 l, (Si w.1).Valid w.2) ∧
      ∀ᶠ w in F ×ˢ 𝓝 (S.Z l), (Si w.1).Here w.2 := by
  have hm := ht.map_eq le_rfl hd
  have he := eventually_left ht hd hx
  have he' : ∀ᶠ w in F ×ˢ 𝓝 (S.Z l), (Si w.1).Z ((Si w.1).G w.2) = w.2 := by
    rw [← hm, eventually_map]
    exact he.mono fun _ hw => congrArg _ hw
  have hc := (tends_G ht hd hx hx₀).1.eventually_contDiffAt le_rfl (by simp)
  have hv : ∀ᶠ w in F ×ˢ 𝓝 l, (Si w.1).Valid w.2 := by
    filter_upwards [hr, he.eventually_snd,
      (tendsto_fst.prodMk ht.tendsto).eventually (hc.and he'.eventually_snd)]
      with w hr he h
    exact ⟨hr, h.1, he, h.2⟩
  refine ⟨hv, ?_⟩
  rw [← hm, eventually_map]
  exact hv.mono fun _ hw => hw.here

end Sheet

/-! ## Uniform non-focusing for short times -/

structure Clear (A : Principal) (σ K : ℝ) (z : State) (t : ℝ) : Prop where
  run : Run A σ 0 z t
  bound : ‖ContinuousLinearMap.id ℝ State - (system A σ).stateDeriv 0 z t‖ *
    max 1 K < 1

lemma Run.continuous_stateDeriv (h : Run A σ 0 z t) :
    ContinuousAt (fun p : State × ℝ => (system A σ).stateDeriv 0 p.1 p.2) (z, t) := by
  let f (p : State × ℝ) (y : State) := move A σ 0 y p.2
  have hd : ContDiffAt ℝ 1 (Function.uncurry f) ((z, t), z) :=
    h.cd.comp (f := fun p : (State × ℝ) × State => ((0:ℝ), p.2, p.1.2)) ((z, t), z)
      (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd))
  exact (hd.fderiv contDiffAt_fst (show 0 + 1 ≤ _ from le_of_eq (zero_add _))).continuousAt

lemma Good.clear_near (h : Good A z.1) (σ K : ℝ) :
    ∀ᶠ p : State × ℝ in 𝓝 (z, 0), Clear A σ K p.1 p.2 := by
  have hr := h.run σ 0
  have hc := ((continuousAt_const (y := ContinuousLinearMap.id ℝ State)).sub
    hr.continuous_stateDeriv).norm.mul (continuousAt_const (y := max 1 K))

  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hr.near,
    hc.eventually (gt_mem_nhds (a := 1) (by simp [Evolution.stateDeriv_self]))]
    with _ h₁ h₂ using ⟨h₁, h₂⟩

lemma invertible_of_ker (L : Label →L[ℝ] V 5) (h : ∀ w, L w = 0 → w = 0) :
    L.IsInvertible := by
  have hi := (injective_iff_map_eq_zero L.toLinearMap).mpr h
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (txCLE 4).toLinearEquiv.finrank_eq).mp hi
  exact ⟨(LinearEquiv.ofBijective _ ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩

lemma kernel_small (T : State →L[ℝ] State) (B : V 4 →L[ℝ] V 4) {K : ℝ}
    (hT : ‖ContinuousLinearMap.id ℝ State - T‖ * max 1 K < 1)
    (hB : ‖B‖ ≤ K) (w : V 4) (he : (T (w, B w)).1 = 0) :
    w = 0 := by
  let L := ContinuousLinearMap.id ℝ State - T
  have hz : ‖(w, B w)‖ ≤ max 1 K * ‖w‖ :=
    max_le (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..))
      ((B.le_opNorm w).trans (mul_le_mul_of_nonneg_right (hB.trans (le_max_right ..))
        (norm_nonneg _)))

  by_contra hw
  exact (lt_irrefl ‖w‖) (calc
    ‖w‖ = ‖(L (w, B w)).1‖ := by simp [L, he]
    _ ≤ ‖L (w, B w)‖ := le_max_left ..
    _ ≤ ‖L‖ * ‖(w, B w)‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (max 1 K * ‖w‖) := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    _ < ‖w‖ := by
      rw [← mul_assoc]
      exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hw) hT)

lemma Sheet.Regular.invertible {S : Sheet} {l : Label} {K : ℝ}
    (h : S.Regular l)
    (hc : Clear S.A S.σ K (S.init l.2) l.1)
    (hK : ‖fderiv ℝ (grad S.ξ) l.2‖ ≤ K) :
    (fderiv ℝ S.Z l).IsInvertible := by
  apply invertible_of_ker
  rintro ⟨r, w⟩ he
  rw [h.dZ] at he
  have : r = 0 := congrFun he 0
  subst r
  rw [h.dorbit_x, h.dinit] at he
  exact Prod.ext rfl <| kernel_small _ _ hc.bound hK w
    ((sp_tx ..).symm.trans (congrArg sp he))

/-! ## Matching backgrounds and stability of the charts -/

section Stability
open Ultra

lemma tends_pd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Hy (V 4 → E)} {a₀ : V 4 → E} (h : TendsCAt 2 uf (@a) a₀ x) (i : Fin 4) :
    TendsCAt 1 uf (fun j => pd i (@a j)) (pd i a₀) x :=
  (h.fderiv_right le_rfl).clm (ContinuousLinearMap.apply ℝ E (Pi.single i 1))

variable {M : Hy Principal}

namespace Matches

lemma near (h : Matches M A x) : ∀ᶠ y in 𝓝 x, Matches M A y :=
  h.eventually_nhds

lemma tends (h : Matches M A x) : TendsCAt 2 uf (@M) A x := h.self_of_nhds.1

lemma eventually_good (h : Matches M A x) :
    ∀ᶠ w in uf ×ˢ 𝓝 x, Good (@M w.1) w.2 := by
  filter_upwards [h.tends.eventually_contDiffAt le_rfl (by simp),
    h.self_of_nhds.2.eventually_snd] with _ hd hs using ⟨hd, hs⟩

lemma good (h : Matches M A x) : Good A x := by
  refine ⟨h.tends.contDiffAt, h.mono fun y hy => ?_⟩
  have ht := hy.1.tendsto
  have hc : ContinuousAt Matrix.transpose (A y) := by fun_prop
  exact tendsto_nhds_unique (hc.tendsto.comp ht) (ht.congr' (hy.2.mono fun _ h => h.eq.symm))

lemma field_tends {p : ℝ × State} (h : Matches M A p.2.1) (σ : ℝ) :
    TendsCAt 1 uf (fun i => field (@M i) σ) (field A σ) p := by
  have ht := (tendsCAt_id (n := 1) (l := uf) (x := p)).snd
  have hA := ht.fst.andThen (h.tends.of_le (by decide))
  refine TendsCAt.prodMk
    ((contDiffAt_const (c := 2 * σ)).tendsCAt.smul ((hA.clm mulVecB).clm_apply ht.snd))
    ((contDiffAt_const (c := -σ)).tendsCAt.smul (TendsCAt.pi fun i => ?_))
  exact (ht.snd.clm dotProductB).clm_apply
    (((ht.fst.andThen (tends_pd h.tends i)).clm mulVecB).clm_apply ht.snd)

end Matches

lemma Run.tends (h : Run A σ s z t)
    (hm : ∀ u ∈ uIcc s t, Matches M A (move A σ s z u).1) :
    TendsCAt 1 uf (fun i => (system (@M i) σ).flowMap) (system A σ).flowMap (s, z, t) ∧
    ∀ᶠ w in uf ×ˢ 𝓝 (s, z, t), Run (@M w.1) σ w.2.1 w.2.2.1 w.2.2.2 := by
  refine (system_good _ _).tendsCAt_flowMap h
    (.of_forall fun _ => system_good _ _) le_rfl (by simp) ?_
    (fun u hu => (hm u hu).field_tends σ)
  intro u hu
  exact (tendsto_fst.prodMk ((show ContinuousAt (fun p => p.2.1) (u, move A σ s z u)
    from continuousAt_snd.fst).tendsto.comp tendsto_snd)).eventually
    (hm u hu).eventually_good

namespace Sheet

/-- Pure chart stability at a single launch-time label. -/
structure Lens (Si : Hy Sheet) (S : Sheet) (l : Label) : Prop where
  x : S.x = l.2
  xi (i : UIdx) : (@Si i).x = l.2
  orbit : TendsCAt 1 uf (fun i => (@Si i).orbit) S.orbit l
  invertible : (fderiv ℝ S.Z l).IsInvertible
  regular : ∀ᶠ w in uf ×ˢ 𝓝 l, (@Si w.1).Regular w.2

lemma makeLens {ξ : Hy (V 4 → ℝ)} {S : Sheet}
    (hl : TendsCAt 2 uf (@ξ) S.ξ S.x) {K : ℝ}
    (hK : ‖fderiv ℝ (grad S.ξ) S.x‖ ≤ K)
    (hc : Clear S.A S.σ K (S.init S.x) t)
    (hm : ∀ u ∈ uIcc 0 t, Matches M S.A (S.orbit (u, S.x)).1) :
    Lens ⟨M, S.σ, ξ, S.x⟩ S (t, S.x) := by
  have hr : S.Regular (t, S.x) := ⟨hl.contDiffAt, hc.run⟩
  obtain ⟨ht, he⟩ := hc.run.tends hm
  have hg : TendsCAt 1 uf (fun i => grad (@ξ i)) (grad S.ξ) S.x :=
    TendsCAt.pi (tends_pd hl)
  have idt := tendsCAt_id (n := 1) (l := uf) (x := (t, S.x))
  have hi := idt.snd.prodMk (idt.snd.andThen hg)
  have hp := (contDiffAt_const (c := (0 : ℝ))).tendsCAt.prodMk (hi.prodMk idt.fst)

  refine ⟨rfl, fun _ => rfl, hp.andThen ht, hr.invertible hc hK, ?_⟩
  filter_upwards [(tendsto_fst.prodMk hp.tendsto).eventually he,
    (tendsto_fst.prodMk idt.snd.tendsto).eventually
      (hl.eventually_contDiffAt le_rfl (by simp))] with w hw hx
  exact ⟨hx, hw⟩

namespace Lens

variable {Si : Hy Sheet} {S : Sheet} {l : Label}
variable (h : Lens Si S l)
include h

lemma tends_Z : TendsCAt 1 uf (fun i => (@Si i).Z) S.Z l :=
  (tendsCAt_id.fst.prodMk h.orbit.fst).clm (txCLE 4).toContinuousLinearMap

lemma tends_inv : TendsCAt 1 uf (fun i => (@Si i).G) S.G (S.Z l) :=
  (tends_G h.tends_Z h.invertible h.xi h.x).1

lemma GZ : S.G (S.Z l) = l :=
  (tends_G h.tends_Z h.invertible h.xi h.x).2

variable {k : Hy Label} {z : Hy (V 5)}

lemma valid (hk : Near (𝓝 l) k) : Ev (Si.Valid k) :=
  (tendsto_id.prodMk hk).eventually
    (eventually_valid h.tends_Z h.invertible h.xi h.x h.regular).1

lemma here (hz : Near (𝓝 (S.Z l)) z) : Ev (Si.Here z) :=
  (tendsto_id.prodMk hz).eventually
    (eventually_valid h.tends_Z h.invertible h.xi h.x h.regular).2

lemma near_orbit (hk : Near (𝓝 l) k) : Near (𝓝 (S.orbit l)) (Si.orbit k) :=
  h.orbit.tendsto_apply hk

lemma near_Z (hk : Near (𝓝 l) k) : Near (𝓝 (S.Z l)) (Si.Z k) :=
  h.tends_Z.tendsto_apply hk

lemma near_G (hz : Near (𝓝 (S.Z l)) z) : Near (𝓝 l) (Si.G z) := by
  rw [← h.GZ]
  exact h.tends_inv.tendsto_apply hz

lemma near_p (hz : Near (𝓝 (S.Z l)) z) : Near (𝓝 (S.orbit l).2) (Si.p z) :=
  Tendsto.snd_nhds (h.near_orbit (h.near_G hz))

lemma near_dZ (hk : Near (𝓝 l) k) :
    Near (𝓝 (fderiv ℝ S.Z l)) (fderiv ℝ Si.Z k) :=
  (h.tends_Z.fderiv_right (show 0 + 1 ≤ _ from le_of_eq (zero_add _))).tendsto_apply hk

lemma near_dG (hz : Near (𝓝 (S.Z l)) z) :
    Near (𝓝 (fderiv ℝ S.G (S.Z l))) (fderiv ℝ Si.G z) :=
  (h.tends_inv.fderiv_right (show 0 + 1 ≤ _ from le_of_eq (zero_add _))).tendsto_apply hz

end Lens
end Sheet
end Stability

/-! ## Glue where backgrounds agree -/

lemma Trajectory.congr {I : Set ℝ} {X P : ℝ → V 4} {B : Principal}
    (h : Trajectory A σ X P I)
    (he : ∀ u ∈ I, A =ᶠ[𝓝 (X u)] B) :
    Trajectory B σ X P I := by
  intro u hu
  have he' : (fun y => P u ⬝ᵥ (A y *ᵥ P u)) =ᶠ[𝓝 (X u)] (fun y => P u ⬝ᵥ (B y *ᵥ P u)) :=
    (he u hu).mono fun _ hy => by simp only [hy]
  have hg : grad (fun y => P u ⬝ᵥ (A y *ᵥ P u)) (X u) =
      grad (fun y => P u ⬝ᵥ (B y *ᵥ P u)) (X u) := by
    funext i
    rw [grad, grad, pd, pd, he'.fderiv_eq]
  rw [← hg, ← (he u hu).eq_of_nhds]
  exact h u hu

namespace Sheet

/-- Predicate along the backwards interval of a label. -/
def Back (l : Label) (P : Label → Prop) : Prop :=
  ∀ u ∈ uIcc 0 l.1, P (u, l.2)

variable {S T : Sheet} {l : Label}

lemma back_germ {P : Label → Prop} (h : Back l (fun k => ∀ᶠ b in 𝓝 k, P b)) :
    ∀ᶠ k in 𝓝 l, Back k P := by

  unfold Back
  refine Evolution.eventually_uIcc tendsto_const_nhds continuousAt_fst (fun u hu => ?_)
  exact (tendsto_snd.prodMk_nhds (continuousAt_snd.tendsto.comp tendsto_fst)).eventually (h u hu)

structure Match (S T : Sheet) (l : Label) : Prop where
  left : Back l S.Valid
  right : Back l T.Valid
  σ : S.σ = T.σ
  ξ : S.ξ = T.ξ
  agree : Back l (fun k => S.A =ᶠ[𝓝 (S.orbit k).1] T.A)

lemma Back.self {P : Label → Prop} (h : Back l P) : P l :=
  h _ right_mem_uIcc

lemma Back.sub {P : Label → Prop} (h : Back l P) : Back l (fun k => Back k P) :=
  fun _ hu _ hv => h _ (uIcc_subset_uIcc_left hu hv)

lemma Back.valid_near (h : Back l S.Valid) : ∀ᶠ k in 𝓝 l, Back k S.Valid :=
  back_germ fun u hu => (h u hu).near

namespace Match
variable (h : Match S T l)
include h

lemma sub : Back l (Match S T) :=
  fun u hu => ⟨h.left.sub u hu, h.right.sub u hu, h.σ, h.ξ, h.agree.sub u hu⟩

lemma near : ∀ᶠ k in 𝓝 l, Match S T k := by
  have ha : ∀ᶠ k in 𝓝 l, Back k (fun q => S.A =ᶠ[𝓝 (S.orbit q).1] T.A) :=
    back_germ fun u hu =>
      (h.left u hu).cd_orbit.continuousAt.fst.eventually (h.agree u hu).eventually_nhds
  filter_upwards [h.left.valid_near, h.right.valid_near, ha] with _ hs ht he
    using ⟨hs, ht, h.σ, h.ξ, he⟩

lemma orbit_eq : S.orbit l = T.orbit l := by
  have ht : Trajectory T.A T.σ (fun u => (S.orbit (u, l.2)).1)
      (fun u => (S.orbit (u, l.2)).2) (uIcc 0 l.1) := by
    rw [← h.σ]
    exact h.left.self.run.traj.congr h.agree
  refine (h.right.self.run.unique ht ?_).symm
  rw [orbit_zero, init, init, h.ξ]

lemma action_eq : S.action l = T.action l := by
  have he := (h.agree _ left_mem_uIcc).eq_of_nhds
  rw [orbit_zero] at he
  rw [action, action, charge, charge, H, H, he, init, init, h.σ, h.ξ]

lemma Z_eq : S.Z l = T.Z l := by rw [Z, Z, h.orbit_eq]

lemma glue : ∀ᶠ z in 𝓝 (S.Z l), S.G z = T.G z ∧ S.p z = T.p z ∧ S.φ z = T.φ z := by
  have hs := h.left.self
  have ht : Tendsto S.G (𝓝 (S.Z l)) (𝓝 l) := by simpa [hs.GZ] using hs.cd.continuousAt.tendsto
  filter_upwards [hs.right, ht.eventually h.near] with z hz hm
  have e : T.G z = S.G z := by simpa only [← hm.Z_eq, hz] using hm.right.self.GZ
  rw [p, p, φ, φ, e, hm.orbit_eq, hm.action_eq]
  exact ⟨rfl, rfl, rfl⟩

end Match
end Sheet

/-! ## Deterministic transport -/

open Sheet

structure Load (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  M : V 5 → E →L[ℝ] E
  F : V 5 → E
  c : V 4 → E

namespace Load

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (L : Load E) (S : Sheet)

def rhs (r : ℝ × V 4 × E) : V 4 × E :=
  let z := S.Z (r.1, r.2.1)
  (0, L.M z r.2.2 + L.F z)

/-- Linear transport in launch coordinates. The spatial launch label is
included as a (constant) ODE component to get joint differentiability. -/
def w (l : Label) : E :=
  ((odeC (L.rhs S)).flow 0 (l.2, L.c l.2) l.1).2

def f (z : V 5) := L.w S (S.G z)

@[simp] lemma w_zero (y : V 4) : L.w S (0, y) = L.c y := by simp [w, Evolution.flow_self]

structure At (l : Label) : Prop where
  valid : S.Valid l
  matrix : ContDiffAt ℝ 1 L.M (S.Z l)
  force : ContDiffAt ℝ 1 L.F (S.Z l)
  launch : ContDiffAt ℝ 1 L.c l.2

def Along (l : Label) : Prop := Back l (L.At S)

variable {S} {l : Label} {z : V 5}

lemma fZ (hl : S.Valid l) : L.f S (S.Z l) = L.w S l := by rw [f, hl.GZ]

lemma f_initial (h : S.Here z) (hz : z 0 = 0) : L.f S z = L.c (sp z) := by
  rw [f, h.start hz, w_zero]

variable {L}

lemma At.near (h : L.At S l) : ∀ᶠ k in 𝓝 l, L.At S k := by
  have hc := h.valid.cdZ.continuousAt
  filter_upwards [h.valid.near,
    hc.eventually (h.matrix.eventually (by simp)),
    hc.eventually (h.force.eventually (by simp)),
    continuousAt_snd.eventually (h.launch.eventually (by simp))]
    with k hv hm hf hl
  exact ⟨hv, hm, hf, hl⟩

lemma At.cd_rhs (h : L.At S l) (a : E) :
    ContDiffAt ℝ 1 (L.rhs S) (l.1, l.2, a) := by
  let zf (r : ℝ × V 4 × E) := S.Z (r.1, r.2.1)
  have hz : ContDiffAt ℝ 1 zf (l.1, l.2, a) :=
    h.valid.cdZ.comp (f := fun r : ℝ × V 4 × E => (r.1, r.2.1)) (l.1, l.2, a)
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  exact (contDiffAt_const (c := (0 : V 4))).prodMk
    (((h.matrix.comp (f := zf) (l.1, l.2, a) hz).clm_apply contDiffAt_snd.snd).add
      (h.force.comp (f := zf) (l.1, l.2, a) hz))

namespace Along
variable (h : L.Along S l)
include h

lemma sub : Back l (L.Along S) := Back.sub h
lemma here : L.At S l := Back.self h
lemma near : ∀ᶠ k in 𝓝 l, L.Along S k := back_germ fun u hu => (h u hu).near

lemma continuousOn_M :
    ContinuousOn (fun u => L.M (S.Z (u, l.2))) (uIcc 0 l.1) :=
  fun u hu => ((h u hu).matrix.continuousAt.comp_of_eq
    (h u hu).valid.derivZ.continuousAt rfl).continuousWithinAt

lemma continuousOn_F :
    ContinuousOn (fun u => L.F (S.Z (u, l.2))) (uIcc 0 l.1) :=
  fun u hu => ((h u hu).force.continuousAt.comp_of_eq
    (h u hu).valid.derivZ.continuousAt rfl).continuousWithinAt

variable [CompleteSpace E]

lemma flow : (odeC (L.rhs S)).Lives 0 (l.2, L.c l.2) l.1 ∧
    ((odeC (L.rhs S)).flow 0 (l.2, L.c l.2) l.1).1 = l.2 := by
  obtain ⟨γ, he, hγ⟩ := exists_linear_ode isPreconnected_uIcc h.continuousOn_M h.continuousOn_F
    left_mem_uIcc (L.c l.2)
  have hs : (odeC (L.rhs S)).Sol (fun u => (l.2, γ u)) (uIcc 0 l.1) :=
    fun u hu => ⟨(h u hu).cd_rhs (γ u), (hasDerivWithinAt_const ..).prodMk (hγ u hu)⟩

  have hg := odeC_good (L.rhs S)
  rw [← he]
  exact ⟨hg.lives_of_sol isPreconnected_uIcc hs left_mem_uIcc right_mem_uIcc,
    congrArg Prod.fst (hg.eq_of_sol isPreconnected_uIcc hs left_mem_uIcc right_mem_uIcc)⟩

lemma cdw : ContDiffAt ℝ 1 (L.w S) l :=
  ((odeC_contDiffAt_flowMap h.flow.1).comp
    (f := fun k : Label => ((0 : ℝ), (k.2, L.c k.2), k.1)) l
    (contDiffAt_const.prodMk ((contDiffAt_snd.prodMk
      (h.here.launch.comp l contDiffAt_snd)).prodMk contDiffAt_fst))).snd

lemma deriv : HasDerivAt (fun u => L.w S (u, l.2))
    (L.M (S.Z l) (L.w S l) + L.F (S.Z l)) l.1 := by
  have hd := (odeC_good _).hasDerivAt h.flow.1
  have hd' := (ContinuousLinearMap.snd ℝ (V 4) E).hasFDerivAt.comp_hasDerivAt _ hd
  have he := h.flow.2
  unfold odeC at he
  simp only [rhs, he] at hd'
  exact hd'

lemma cdf : ContDiffAt ℝ 1 (L.f S) (S.Z l) := by
  have hw : ContDiffAt ℝ 1 (L.w S) (S.G (S.Z l)) := h.here.valid.GZ.symm ▸ h.cdw
  exact hw.comp (S.Z l) h.here.valid.cd

lemma equation : fderiv ℝ (L.f S) (S.Z l) (S.Velo (S.Z l)) =
    L.M (S.Z l) (L.f S (S.Z l)) + L.F (S.Z l) := by
  have hv := h.here.valid
  have hd := h.cdf.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq _ hv.derivZ rfl
  rw [L.fZ hv]
  apply hd.unique
  refine h.deriv.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun u => (u, l.2)) l.1 := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hc.eventually hv.near] with u hu using L.fZ hu

lemma unique {v : ℝ → E} (hv : v 0 = L.c l.2)
    (hd : ∀ u ∈ uIcc 0 l.1, HasDerivAt v
      (L.M (S.Z (u, l.2)) (v u) + L.F (S.Z (u, l.2))) u) :
    L.w S l = v l.1 :=
  unique_linear_ode (γ := fun u => L.w S (u, l.2)) isPreconnected_uIcc h.continuousOn_M
    (fun u hu => (h.sub u hu).deriv.hasDerivWithinAt)
    (fun u hu => (hd u hu).hasDerivWithinAt) left_mem_uIcc
    ((L.w_zero ..).trans hv.symm) right_mem_uIcc

lemma zero_germ
    (hc : ∀ᶠ y in 𝓝 l.2, L.c y = 0)
    (hf : Back l fun k => ∀ᶠ z in 𝓝 (S.Z k), L.F z = 0) :
    ∀ᶠ z in 𝓝 (S.Z l), L.f S z = 0 := by
  have hf' : ∀ᶠ k in 𝓝 l, Back k fun b => L.F (S.Z b) = 0 :=
    back_germ fun u hu => (h u hu).valid.cdZ.continuousAt.eventually (hf u hu)
  apply h.here.valid.eventually
  filter_upwards [h.near, continuousAt_snd.eventually hc, hf'] with k hk hc hf
  rw [L.fZ hk.here.valid]
  apply hk.unique (v := fun _ => 0) hc.symm
  intro u hu
  rw [hf _ hu, map_zero, add_zero]
  exact hasDerivAt_const _ _

lemma glue {T : Sheet} {R : Load E} (hm : Match S T l) (hr : R.Along T l) (hc : L.c = R.c)
    (he : Back l fun k => ∀ᶠ z in 𝓝 (S.Z k), L.M z = R.M z ∧ L.F z = R.F z) :
    L.f S =ᶠ[𝓝 (S.Z l)] R.f T := by
  have he' : ∀ᶠ k in 𝓝 l, Back k fun b =>
      L.M (S.Z b) = R.M (S.Z b) ∧ L.F (S.Z b) = R.F (S.Z b) :=
    back_germ fun u hu => (h u hu).valid.cdZ.continuousAt.eventually (he u hu)
  apply h.here.valid.eventually
  filter_upwards [h.near, hr.near, hm.near, he'] with k hk hr hm he
  rw [L.fZ hk.here.valid, hm.Z_eq, R.fZ hr.here.valid]
  apply hk.unique (v := fun u => R.w T (u, k.2)) (by rw [R.w_zero, hc])
  intro u hu
  rw [(he u hu).1, (he u hu).2, (hm.sub u hu).Z_eq]
  exact (hr.sub u hu).deriv

end Along
end Load

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ

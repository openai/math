module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EqJet

/-! # Normal jets at a characteristic

The system has principal normal part
`N ∂x` (with `N` a constant projection); the rest can involve `x ∂x`
and tangential derivatives. Write `K = id - N`. On the characteristic
(`x = 0`) the symbol from K into K is pure transport along the generators.

Given constraint-compatible trace on the face, plus corner jets,
solve formally for normal jets. At each step, solve for N component algebraically
from the order n residual, then obtain the K component via an ODE
for the order n+1 compatibility to hold.

* `Normal.InputAt.jet` gives regularity and stability of the recursively
  assigned jets.
* `Normal.Valid.kills`: realizing these jets suffices to kill residual
  jets. Conversely (`Normal.Valid.realizes`), if a solution exists the
  procedure predicts its jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Passing from normal flatness to joint jet vanishing -/

section
open SmoothBranching

variable {D E F : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : D → E} {x : D} {j k n : ℕ}

/-- Flatness: zero jet (including regularity through the given order). -/
abbrev Flat (n : ℕ) (f : D → E) (x : D) : Prop := EqJet n f (fun _ => 0) x

namespace Flat

lemma lower (h : Flat n f x) (hk : k ≤ n) : Flat k f x := h.of_le hk

lemma zero : Flat n (fun _ => (0 : E)) x := EqJet.const _

lemma iter (h : Flat n f x) (hj : j ≤ n) : iteratedFDeriv ℝ j f x = 0 := by
  rw [h.eq _ hj, iteratedFDeriv_fun_zero]; rfl

lemma start (hc : CD 0 f x) (hz : f x = 0) : Flat 0 f x :=
  EqJet.of_zero hc contDiffAt_const hz

lemma succ (hc : CD (n+1) f x) (hz : f x = 0) (h : Flat n (fderiv ℝ f) x) :
    Flat (n+1) f x :=
  EqJet.of_succ hc contDiffAt_const hz (by rw [fderiv_fun_const]; exact h)

lemma fd (h : Flat (n+1) f x) : Flat n (fderiv ℝ f) x := by
  have hh := h.fderiv
  rw [fderiv_fun_const] at hh
  exact hh

lemma step (h : Flat (n+1) f x) (v : D) : Flat n (dir v f) x :=
  h.fd.clm_apply (EqJet.const v)

lemma dn_zero (h : Flat n f x) (v : D) (hk : k ≤ n) : dn v k f x = 0 := by
  replace h := h.lower hk
  clear hk
  induction k generalizing f with
  | zero => exact h.value
  | succ k ih => exact ih (h.step v)

end Flat

namespace Coord.Determines

variable {c : Coord D} {S : Set D}

lemma fd_zero (hs : c.Determines S) (hx : x ∈ S)
    (hf : DifferentiableAt ℝ f x) (hz : ∀ p ∈ S, f p = 0)
    (hv : dir c.v f x = 0) :
    fderiv ℝ f x = 0 := by
  refine ContinuousLinearMap.ext fun w => ?_
  have e := hs.dir_eq hx hf (differentiableAt_const (c := (0 : E))) (fun p => hz p) (c.get_tan w)
  unfold dir at e hv
  rw [fderiv_fun_const, Coord.tan_apply, map_sub, map_smul,
    hv, smul_zero, sub_zero] at e
  exact e

/-- Vanishing of normal derivatives along the sheet implies flatness. -/
lemma flat (hs : c.Determines S) (hc : ∀ p ∈ S, CD n f p)
    (hz : ∀ j ≤ n, ∀ p ∈ S, dn c.v j f p = 0) (hx : x ∈ S) :
    Flat n f x := by
  induction n generalizing E with
  | zero => exact Flat.start (hc _ hx) (hz 0 le_rfl x hx)
  | succ n ih =>
    refine .succ (hc _ hx) (hz 0 (Nat.zero_le _) x hx) (ih (fun p hp => (hc p hp).fd) ?_)
    intro j hj p hp
    have hj' : j+1 ≤ n+1 := Nat.succ_le_succ hj
    have hc' := (hc p hp).lower hj'
    rw [dn_fd _ hc']
    refine hs.fd_zero hp (hc'.da_dn _) (hz j hj.step) ?_
    rw [← dn_succ']
    exact hz _ hj' p hp

lemma dn_eq (hs : c.Determines S)
    (hf : ∀ p ∈ S, CD n f p) (hg : ∀ p ∈ S, CD n g p)
    (he : EqOn f g S) {v : D} (hv : c.get v = 0) :
    EqOn (dn v n f) (dn v n g) S := by
  induction n generalizing f g with
  | zero => exact he
  | succ n ih =>
    rw [dn_succ, dn_succ]
    exact ih (fun p hp => (hf p hp).dir v) (fun p hp => (hg p hp).dir v)
      (fun p hp => hs.dir_eq hp (hf p hp).diff (hg p hp).diff he hv)

end Coord.Determines

namespace Flat

variable {u : D × E → F} {y : E}

private lemma dir_param {v : D} (hc : DifferentiableAt ℝ u (x, y))
    (hz : ∀ᶠ p in 𝓝 x, u (p, y) = 0) :
    dir (v, 0) u (x, y) = 0 := by
  have h := DFunLike.congr_fun (fderiv_slice1 hc) v
  have e : (fun p => u (p, y)) =ᶠ[𝓝 x] (fun _ => 0) := hz
  rw [e.fderiv_eq, fderiv_fun_const] at h
  exact h.symm

/-- Parameter derivatives preserve joint flatness along the slice, without losing order.
Commute the parameter derivative through the other derivatives. -/
private lemma param (hc : CD (n+1) u (x, y)) (h : ∀ᶠ p in 𝓝 x, Flat n u (p, y)) (v : D) :
    Flat n (dir (v, 0) u) (x, y) := by
  induction n generalizing F with
  | zero => exact start (hc.dir _) (dir_param hc.diff (h.mono fun _ h => h.value))
  | succ n ih =>
    refine succ (hc.dir _) (dir_param hc.diff (h.mono fun _ h => h.value)) ?_
    exact (ih hc.fd (h.mono fun _ h => h.fd)).congr_left (hc.near.mono fun _ h =>
      (dir_fd _ (h.lower (by omega))).symm)

/-- Flatness in space for all parameters near x implies joint flatness.
At step n+1, we thus have joint flatness through n for both
the original field (hence also its parameter derivatives, as above)
and its first space derivatives. -/
lemma joint (hc : CD n u (x, y)) (h : ∀ᶠ p in 𝓝 x, Flat n (fun q => u (p, q)) y) :
    Flat n u (x, y) := by
  induction n generalizing u x with
  | zero => exact start hc h.self_of_nhds.value
  | succ n ih =>
    refine succ hc h.self_of_nhds.value (EqJet.of_clm_apply hc.fd contDiffAt_const ?_)
    rintro ⟨v, w⟩
    have ht : Tendsto (fun p => (p, y)) (𝓝 x) (𝓝 (x, y)) :=
      continuousAt_id.prodMk_nhds continuousAt_const
    have h₁ : Flat n (dir (v, 0) u) (x, y) := by
      refine param hc ?_ v
      filter_upwards [ht.eventually hc.near, h.eventually_nhds] with p hp h
      exact ih hp.pred (h.mono fun _ h => h.lower (Nat.le_succ n))
    have h₂ : Flat n (dir (0, w) u) (x, y) := by
      refine ih (hc.dir _) ?_
      filter_upwards [ht.eventually hc.near, h] with p hp h
      have ht' : Tendsto (fun q => (p, q)) (𝓝 y) (𝓝 (p, y)) :=
        continuousAt_const.prodMk_nhds continuousAt_id
      exact (h.step w).congr_left ((ht'.eventually hp.near).mono fun _ hq =>
        DFunLike.congr_fun (fderiv_slice2 hq.diff).symm w)
    refine (h₁.add h₂).congr (.of_forall ?_) (.of_forall fun _ => (zero_add _).symm)
    intro q
    beta_reduce
    rw [dir, dir, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

end Flat

end

/-! ## Normal model -/

/-- Inputs: coefficient field z, trace tr and a field ic providing
the initial condition for the transport (normal derivatives at the
corner). -/
structure Seed (D E Z : Type) where
  z : D → Z
  tr : D → E
  ic : D → E

/-- Model with coordinates c (normal) and t (along the generators),
with initial values a and b respectively. Thus x = c.get - a.
See R below for the system. -/
structure Normal (D E Z : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  c : Coord D
  t : Coord D
  tan : c.get t.v = 0
  a : ℝ
  b : ℝ
  N : E →L[ℝ] E
  idempotent : ∀ y, N (N y) = N y
  G : Z × E × (D →L[ℝ] E) × E → E

namespace Normal

variable {D E Z : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable (M : Normal D E Z) (d : Seed D E Z)

def K : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - M.N

def arg (u : D → E) (p : D) : Z × E × (D →L[ℝ] E) × E :=
  (d.z p, u p, M.c.tang u p, (M.c.get p - M.a) • dir M.c.v u p)

def reg (u : D → E) (p : D) : E :=
  M.G (M.arg d u p)

/-- Residual. -/
def R (u : D → E) (p : D) : E :=
  M.N (dir M.c.v u p) + M.reg d u p

abbrev Slab (S : Set D) : Prop := M.c.Slab M.t M.a M.b S

/-- We ask smoothness for all derivative slots over the given trace values. -/
def Guard (S : Set D) : Prop :=
  ∀ p ∈ S, ∀ L y, ContDiffAt ℝ ∞ M.G (d.z p, d.tr p, L, y)

variable {A : Type}

/-- Convergence (or just regularity, using `Test.single`) of inputs. -/
structure InputAt (S : Set D) (T : Test A) (d : A → Seed D E Z) (k : ℕ) : Prop where
  slab : M.Slab S
  guard : M.Guard (d T.base) S
  z (p : D) : p ∈ S → T.At k (fun a => (d a).z) p
  tr (p : D) : p ∈ S → T.At k (fun a => (d a).tr) p
  ic (p : D) : p ∈ S → M.t.get p = M.b → T.At k (fun a => (d a).ic) p

/-! ## Stepping up from the first n+1 jets

We keep a trial field v, the Taylor polynomial of degree n assembled
from jets already found; thus its order n+1 jet is zero.

* Let q be the N part of the next jet, forced by differentiating R
  n times.
* Obtain the K part by solving along t. The right hand side is minus
  the order n+1 jet of K reg with the next jet set to q + K y but
  ignoring the tangential derivative of the K y part. This is affine.
  By the symbol assumption the omitted term in K reg is precisely
  a t derivative. For the formulas see `expansion` and `transport`.
  We project the result of solving the ODE (it again solves the ODE).
-/

def forced (n : ℕ) (v : D → E) (p : D) : E :=
  - M.N (dn M.c.v n (M.reg d v) p)

/-- Top-order variation of arg; see `dn_arg`. -/
def slot (k : ℕ) (w : E) (H : D →L[ℝ] E) : Z × E × (D →L[ℝ] E) × E :=
  (0, w, H, (k : ℝ) • w)

def rhs (n : ℕ) (v : D → E) (z : D × E) : E :=
  let p := z.1
  let q := M.forced d n v;
  -M.K (dn M.c.v (n+1) (M.reg d v) p +
    fderiv ℝ M.G (M.arg d v p) (slot (n+1) (q p + M.K z.2) (M.c.tang q p)))

def solve (n : ℕ) (v : D → E) : D → E :=
  M.t.solve M.b (M.rhs d n v) (fun p => M.K (dn M.c.v (n+1) d.ic p))

/-- The new jet. -/
def step (n : ℕ) (v : D → E) (p : D) : E :=
  M.forced d n v p + M.K (M.solve d n v p)

def trial : ℕ → D → E
  | 0 => M.c.term M.a 0 d.tr
  | n+1 => trial n + M.c.term M.a (n+1) (M.step d n (trial n))

/-- Recursively specified normal jet of order n. -/
def jet : ℕ → D → E
  | 0 => d.tr
  | n+1 => M.step d n (M.trial d n)

lemma trial_poly (n : ℕ) : M.trial d n = M.c.poly M.a (n+1) (M.jet d) := by
  funext p
  induction n with
  | zero => rw [Coord.poly, Coord.poly, zero_add]; rfl
  | succ n ih => rw [Coord.poly, ← ih]; rfl

/-- Field u realizes the specified normal jets. -/
def Realizes (S : Set D) (n : ℕ) (u : D → E) : Prop :=
  ∀ i ≤ n, EqOn (dn M.c.v i u) (M.jet d i) S

/-- A derivative budget for computing and validating jets through n. -/
def need : ℕ → ℕ
  | 0 => 2
  | n+1 => need n + n+2

lemma need_mono : Monotone need :=
  monotone_nat_of_le_succ fun n => by rw [need]; omega

lemma le_need (n : ℕ) : n+2 ≤ need n := by
  induction n with
  | zero => exact le_rfl
  | succ _ ih => rw [need]; omega

/-- Trace compatibility and symbol condition, in addition to regularity.
We don't need to assume any compatibility with ic here. -/
structure Valid (S : Set D) (n : ℕ) : Prop where
  data : M.InputAt S (Test.single ()) (fun _ => d) (need n)
  det : M.c.Determines S
  trace (p : D) : p ∈ S → M.K (M.R d d.tr p) = 0
  symbol (p : D) : p ∈ S → ∀ L y (H : D →L[ℝ] E),
    (∀ w, M.K (H w) = H w) →
    M.K (fderiv ℝ M.G (d.z p, d.tr p, L, y) (0, 0, H, 0)) = H M.t.v

/-! ### Projection algebra -/

lemma K_apply (y) : M.K y = y - M.N y := rfl

lemma KN (y) : M.K (M.N y) = 0 := by
  rw [K_apply, idempotent, sub_self]

lemma NK (y) : M.N (M.K y) = 0 := by
  rw [K_apply, map_sub, idempotent, sub_self]

lemma KK (y) : M.K (M.K y) = M.K y := by
  rw [K_apply, NK, sub_zero]

lemma N_add_K (y) : M.N y + M.K y = y := add_sub_cancel ..

lemma N_step (n v p) : M.N (M.step d n v p) = M.forced d n v p := by
  rw [step, map_add, NK, add_zero, forced, map_neg, idempotent]

lemma K_step (n v p) : M.K (M.step d n v p) = M.K (M.solve d n v p) := by
  rw [step, forced, map_add, map_neg, KN, neg_zero, zero_add, KK]

lemma rhs_K (n v p y) : M.rhs d n v (p, M.K y) = M.K (M.rhs d n v (p, y)) := by
  dsimp only [rhs]
  rw [KK, map_neg, KK]

lemma rhs_homog (n v p) : Homog (fun y => M.rhs d n v (p, y)) := by
  intro r y
  rw [← sub_eq_iff_eq_add]
  dsimp only [rhs]
  rw [map_zero, add_zero]
  simp only [← neg_sub', ← map_sub, add_sub_add_left_eq_sub, ← map_smul, smul_neg]
  simp only [slot, Prod.mk_sub_mk, ← smul_sub, sub_self, add_sub_cancel_left]
  rw [map_smul, smul_comm _ r]
  simp only [Prod.smul_mk, smul_zero]

lemma K_R (v : D → E) (p : D) :
    M.K (M.R d v p) = M.K (M.reg d v p) := by
  rw [R, map_add, KN, zero_add]

variable {M d}
variable {S : Set D} {p : D} {u v : D → E} {k n cap : ℕ}

lemma Guard.cd (h : M.Guard d S) (hp : p ∈ S) (he : u p = d.tr p) :
    CD k M.G (M.arg d u p) := by
  unfold arg
  rw [he]
  exact (h p hp _ _).of_le (castBelow k)

lemma trial_trace (hp : M.c.get p = M.a) : M.trial d n p = d.tr p := by
  rw [trial_poly, M.c.poly_value hp]
  rfl

/-! ## Regularity and convergence

A step from n to n+1 differentiates v up to n+2 times (for q it
uses n+1 derivatives, and rhs also uses tangential derivatives of q).
This accounts for our budget, since v is assembled from lower jets.
-/

section

variable (M)
variable {T : Test A} {d : A → Seed D E Z} {v : A → D → E}

lemma arg_at (hz : T.At k (fun a => (d a).z) p) (hv : T.At (k+1) v p) :
    T.At k (fun a => M.arg (d a) (v a)) p :=
  hz.prod (hv.pred.prod ((hv.tang M.c).prod
    ((Test.At.fixed (M.c.cd_diff M.a)).smul (hv.dir M.c.v))))

lemma rhs_at
    (hz : T.At (k+n+1) (fun a => (d a).z) p)
    (hv : T.At (k+n+1+1) v p)
    (hc : CD (k+n+1) M.G (M.arg (d T.base) (v T.base) p)) :
    T.At k (fun a => M.forced (d a) n (v a)) p ∧
    ∀ y, T.At k (fun a => M.rhs (d a) n (v a)) (p, y) := by
  have ha := M.arg_at hz hv
  have hr : T.At (k+n+1) (fun a => M.reg (d a) (v a)) p := ha.post hc
  have hq : T.At (k+1) (fun a => M.forced (d a) n (v a)) p :=
    ((hr.dn M.c.v (n := n) (by omega)).map M.N).neg
  have hq' := hq.pred
  refine ⟨hq', fun y => ?_⟩
  have hf : CD k Prod.fst (p, y) := contDiffAt_fst
  have hs : CD k Prod.snd (p, y) := contDiffAt_snd
  have hd := (hr.dn M.c.v (n := n+1) le_rfl).pre hf
  have dg := ((ha.pred.post hc.fd).lower (Nat.le_add_right k n)).pre hf
  refine ((hd.add (dg.apply ?_)).map M.K).neg
  have hw := (hq'.pre hf).add ((Test.At.fixed hs).map M.K)
  exact .prod .const (hw.prod (((hq.tang M.c).pre hf).prod (.smul .const hw)))

/-- Regularity throughout one step, ending with a C^k jet. -/
structure Ready (S : Set D) (T : Test A) (d : A → Seed D E Z) (n k : ℕ) : Prop where
  lower (p : D) : p ∈ S → ∀ i ≤ n, T.At (k+n+2) (fun a => M.jet (d a) i) p
  trial (p : D) : p ∈ S → T.At (k+n+2) (fun a => M.trial (d a) n) p
  forced (p : D) : p ∈ S → T.At k (fun a => M.forced (d a) n (M.trial (d a) n)) p
  rhs (p : D) : p ∈ S → ∀ y, T.At k (fun a => M.rhs (d a) n (M.trial (d a) n)) (p, y)
  solve (p : D) : p ∈ S →
    let u a := M.solve (d a) n (M.trial (d a) n)
    let b := T.base
    T.At k u p ∧ dir M.t.v (u b) p = M.rhs (d b) n (M.trial (d b) n) (p, u b p)

variable {M}

lemma Ready.next (h : M.Ready S T d n k) (hp : p ∈ S) :
    T.At k (fun a => M.jet (d a) (n+1)) p :=
  (h.forced p hp).add ((h.solve p hp).1.map M.K)

namespace InputAt

variable [CompleteSpace D] [CompleteSpace E] (h : M.InputAt S T d cap)
include h

lemma ready (hc : k + need (n+1) ≤ cap) : M.Ready S T d n (k+1) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rw [need] at hc
    have hz : k+1+n+2 ≤ cap := by have := le_need n; omega
    have lower p (hp : p ∈ S) i (hi : i ≤ n) : T.At (k+1+n+2) (fun a => M.jet (d a) i) p := by
      cases i with
      | zero => exact (h.tr p hp).lower hz
      | succ i =>
        exact (ih i hi (k := k+1+n+1) (by have := need_mono hi; omega)).next hp
    have trial p (hp : p ∈ S) : T.At (k+1+n+2) (fun a => M.trial (d a) n) p := by
      simp only [trial_poly]
      apply M.c.poly_at
      rw [M.c.put_eq (h.slab.face p hp)]
      exact fun i hi => lower _ hp i (Nat.le_of_lt_succ hi)
    have hr p (hp : p ∈ S) :=
      M.rhs_at ((h.z p hp).lower (Nat.le_of_succ_le hz)) (trial p hp)
        (h.guard.cd hp (trial_trace (h.slab.face p hp)))
    refine ⟨lower, trial, fun p hp => (hr p hp).1, fun p hp => (hr p hp).2, fun p hp => ?_⟩
    unfold solve
    refine M.t.at_solve (Nat.succ_pos _) (fun t ht => (hr _ (h.slab.along p hp t ht)).2)
      (fun _ _ => M.rhs_homog _ _ _ _) ?_
    have hq := h.slab.along p hp _ left_mem_uIcc
    exact ((h.ic _ hq (M.t.get_put ..)).dn M.c.v (n := n+1) (Nat.le_of_succ_le hz)).map M.K

/-- Convergence of the normal jets. -/
theorem jet (hc : k + need n ≤ cap) (hp : p ∈ S) : T.At k (fun a => M.jet (d a) n) p := by
  cases n with
  | zero => exact (h.tr p hp).lower ((Nat.le_add_right ..).trans hc)
  | succ n => exact ((h.ready hc).next hp).pred

end InputAt

end

/-! ## Differentiating the residual -/

lemma arg_cd (hz : CD k d.z p) (hu : CD (k+1) u p) :
    CD k (M.arg d u) p :=
  (M.arg_at (T := Test.single ()) (d := fun _ => d) (.fixed hz) (.fixed hu)).cd

lemma reg_cd (hz : CD k d.z p) (hu : CD (k+1) u p) (hc : CD k M.G (M.arg d u p)) :
    CD k (M.reg d u) p :=
  hc.comp p (arg_cd hz hu)

lemma dn_R (hz : CD k d.z p) (hu : CD (k+1) u p) (hc : CD k M.G (M.arg d u p)) :
    dn M.c.v k (M.R d u) p =
      M.N (dn M.c.v (k+1) u p) + dn M.c.v k (M.reg d u) p := by
  have hd := hu.dir M.c.v
  have hd' : CD k (fun p => M.N (dir M.c.v u p)) p := M.N.contDiff.comp_contDiffAt _ hd
  unfold R
  rw [dn_add _ hd' (reg_cd hz hu hc), dn_map _ _ hd]
  rfl

lemma dn_arg (hp : M.c.get p = M.a) (hz : CD k d.z p) (hu : CD (k+1) u p) :
    dn M.c.v k (M.arg d u) p = (dn M.c.v k d.z p, dn M.c.v k u p,
      M.c.tang (dn M.c.v k u) p, (k : ℝ) • dn M.c.v k u p) := by
  have he : CD k (fun q => (M.c.get q - M.a) • dir M.c.v u q) p :=
    (M.c.cd_diff M.a).smul (hu.dir M.c.v)
  have hu' := hu.pred
  have ht := M.c.cd_tang hu
  unfold arg
  rw [dn_prod _ hz (hu'.prodMk (ht.prodMk he)), dn_prod _ hu' (ht.prodMk he),
    dn_prod _ ht he, M.c.dn_tang hu, M.c.dn_euler hp hu]

lemma dn_arg_eq (hs : M.Slab S) (ht : M.c.Determines S) (hp : p ∈ S)
    (hz : CD k d.z p) (hu : CD (k+1) u p) (hv : CD (k+1) v p)
    (he : EqOn (dn M.c.v k u) (dn M.c.v k v) S) :
    dn M.c.v k (M.arg d u) p = dn M.c.v k (M.arg d v) p := by
  rw [dn_arg (hs.face p hp) hz hu, dn_arg (hs.face p hp) hz hv, he hp,
    ht.tang_eq hp (hu.da_dn _) (hv.da_dn _) he]

/-! ## Verification

At every step we prove both that realizing the
new jet kills the corresponding residuals, and (by ODE uniqueness)
that solutions must have that jet. -/

lemma Realizes.lower (h : M.Realizes d S n u) (hk : k ≤ n) : M.Realizes d S k u :=
  fun i hi => h i (hi.trans hk)

lemma Realizes.trace (h : M.Realizes d S n u) : EqOn u d.tr S :=
  h 0 (Nat.zero_le _)

namespace Valid

lemma base (h : M.Valid d S n) (hp : p ∈ S)
    (hu : DifferentiableAt ℝ u p) (he : EqOn u d.tr S) :
    M.K (M.R d u p) = 0 := by
  have hd := (h.data.tr p hp).cd.da ((by omega : 1 ≤ n+2).trans (le_need n))
  rw [← h.trace p hp, K_R, K_R, reg, reg, arg, arg, he hp,
    h.det.tang_eq hp hu hd he, h.data.slab.face p hp, sub_self, zero_smul, zero_smul]

variable [CompleteSpace D] [CompleteSpace E]

section

-- Compare any field u realizing lower jets through n against
-- the trial polynomial V. Look for the next jet w and its K-part y.

variable (h : M.Valid d S cap)
  (hu : ∀ p ∈ S, CD (cap+1) u p) (hn : n < cap) (hr : M.Realizes d S n u)

local notation "V" => M.trial d n
local notation "q" => M.forced d n V
local notation "w" => dn M.c.v (n+1) u
local notation "y" => (fun p => M.K (w p))

include h hn

lemma ready : M.Ready S (Test.single ()) (fun _ => d) n 1 :=
  h.data.ready ((zero_add _).le.trans (need_mono hn))

lemma dn_trial (hp : p ∈ S) (hk : k ≤ n+1) :
    dn M.c.v k V p = if k < n+1 then M.jet d k p else 0 := by
  rw [trial_poly, M.c.poly_dn (h.data.slab.face p hp)]
  exact fun i hi => ((h.ready hn).lower p hp i (Nat.le_of_lt_succ hi)).cd.lower (by omega)

include hu hr

/-- At residual order n (N part) only N w appears; at order n+1
(K part) the dependence on w is linearized G applied to the slot
`(0, w, tang w, (n+1) • w)`. -/
lemma expansion (hp : p ∈ S) :
    M.N (dn M.c.v n (M.R d u) p) = M.N (w p) - q p ∧
    M.K (dn M.c.v (n+1) (M.R d u) p) =
      M.K (dn M.c.v (n+1) (M.reg d V) p +
        fderiv ℝ M.G (M.arg d V p) (slot (n+1) (w p) (M.c.tang w p))) := by
  have hs := h.data.slab
  have hf := hs.face p hp
  have hz : CD (n+1) d.z p := (h.data.z p hp).cd.lower (by have := le_need cap; omega)
  have cu : CD (n+2) u p := (hu p hp).lower (Nat.succ_le_succ hn)
  have cv : CD (n+2) V p := ((h.ready hn).trial p hp).cd.lower (by omega)
  have gu : CD (n+1) M.G (M.arg d u p) := h.data.guard.cd hp (hr.trace hp)
  have gv : CD (n+1) M.G (M.arg d V p) := h.data.guard.cd hp (trial_trace hf)
  have au := M.arg_cd hz cu
  have av := M.arg_cd hz cv
  have low i (hi : i ≤ n) :
      dn M.c.v i (M.arg d u) p = dn M.c.v i (M.arg d V) p := by
    have h1 := Nat.succ_le_succ hi.step
    apply dn_arg_eq hs h.det hp (hz.lower hi.step) (cu.lower h1) (cv.lower h1)
    intro x hx
    rw [hr i hi hx, h.dn_trial hn hx hi.step, ite_eq_left (Nat.lt_succ_of_le hi)]
  constructor
  · have e : dn M.c.v n (M.reg d u) p = dn M.c.v n (M.reg d V) p :=
      dn_post au.pred av.pred gv.pred low
    rw [dn_R hz.pred cu.pred gu.pred, map_add, idempotent,
      e, forced, sub_neg_eq_add]
  · have zero : EqOn (dn M.c.v (n+1) V) (fun _ => 0) S := by
      intro x hx; rw [h.dn_trial hn hx le_rfl, ite_eq_right (lt_irrefl _)]
    have tz := h.det.tang_eq hp (cv.da_dn _) (differentiableAt_const _) zero
    have tz' : M.c.tang (dn M.c.v (n+1) V) p = 0 := by rw [tz]; simp [Coord.tang]
    have diff : dn M.c.v (n+1) (M.arg d u) p - dn M.c.v (n+1) (M.arg d V) p =
        slot (n+1) (w p) (M.c.tang w p) := by
      rw [dn_arg hf hz cu, dn_arg hf hz cv, tz', zero hp]
      simp only [Prod.mk_sub_mk, sub_self, smul_zero, sub_zero, slot]
    rw [dn_R hz cu gu, map_add, KN, zero_add, ← diff]
    exact congrArg M.K (sub_eq_iff_eq_add'.mp (dn_top au av gv low))

omit h hr [CompleteSpace D] [CompleteSpace E] in
lemma diff (hp : p ∈ S) : DifferentiableAt ℝ w p ∧ DifferentiableAt ℝ y p :=
  have hw := ((hu p hp).lower (Nat.succ_le_succ hn)).da_dn M.c.v
  ⟨hw, M.K.differentiableAt.comp p hw⟩

/-- If the N component is correct, the K part of the residual jet
is precisely the residual in the transport equation for y := K w. -/
lemma transport (he : ∀ p ∈ S, M.N (w p) = q p) (hp : p ∈ S) :
    M.K (dn M.c.v (n+1) (M.R d u) p) =
      dir M.t.v y p - M.rhs d n V (p, y p) := by
  have dw := (diff (M := M) hu hn hp).1
  have dq := ((h.ready hn).forced p hp).cd.diff
  -- Split also tangential derivatives of w in N and K parts.
  have ty x : M.c.tang y p x = M.K (M.c.tang w p x) := dir_map _ _ dw
  have tq := h.det.tang_eq hp dq (M.N.differentiableAt.comp p dw) (fun _ hx => (he _ hx).symm)
  have tw : M.c.tang w p = M.c.tang q p + M.c.tang y p := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [add_apply, ty, tq, Coord.tang_apply, Coord.tang_apply]
    exact (M.N_add_K _).symm.trans (congrArg (· + _) (dir_map _ _ dw).symm)
  have sym : M.K (fderiv ℝ M.G (M.arg d V p) (0, 0, M.c.tang y p, 0)) = dir M.t.v y p := by
    have hy x : M.K (M.c.tang y p x) = M.c.tang y p x := by rw [ty, KK]
    rw [arg, trial_trace (h.data.slab.face p hp), h.symbol p hp _ _ _ hy,
      Coord.tang_apply, M.c.tan_eq M.tan]
  have sp : slot (Z := Z) (n+1) (w p) (M.c.tang w p) =
      slot (n+1) (w p) (M.c.tang q p) + (0, 0, M.c.tang y p, 0) := by
    rw [tw]
    simp only [slot, Prod.mk_add_mk, add_zero]
  rw [(h.expansion hu hn hr hp).2, sp, map_add (fderiv ..), ← add_assoc, map_add, sym]
  dsimp only [rhs]
  rw [KK, ← he p hp, N_add_K, sub_neg_eq_add, add_comm]

-- If w agrees with the computed jet, residuals vanish by the ODE.

lemma forward (hj : EqOn w (M.jet d (n+1)) S) (hp : p ∈ S) :
    M.N (dn M.c.v n (M.R d u) p) = 0 ∧ M.K (dn M.c.v (n+1) (M.R d u) p) = 0 := by
  have he p (hp : p ∈ S) : M.N (w p) = q p := by rw [hj hp, jet, N_step]
  rw [(h.expansion hu hn hr hp).1, h.transport hu hn hr he hp]
  refine ⟨sub_eq_zero.mpr (he p hp), sub_eq_zero.mpr ?_⟩
  have r := h.ready hn
  have hy : EqOn y (fun x => M.K (M.solve d n V x)) S := fun _ hx => by
    dsimp only; rw [hj hx, jet, K_step]
  have ds := (r.solve p hp).1.cd.diff
  have dk : DifferentiableAt ℝ (fun x => M.K (M.solve d n V x)) p :=
    M.K.differentiableAt.comp p ds
  rw [h.det.dir_eq hp (diff hu hn hp).2 dk hy M.tan, dir_map _ _ ds, hy hp, rhs_K]
  exact congrArg M.K (r.solve p hp).2

-- Conversely by uniqueness.

lemma backward
    (hic : ∀ p ∈ S, M.t.get p = M.b → w p = dn M.c.v (n+1) d.ic p)
    (hv : ∀ p ∈ S, Flat cap (M.R d u) p) :
    EqOn w (M.jet d (n+1)) S := by
  have he p (hp : p ∈ S) : M.N (w p) = q p := by
    rw [← sub_eq_zero, ← (h.expansion hu hn hr hp).1, (hv p hp).dn_zero _ hn.le, map_zero]
  intro p hp
  have hy : y p = M.solve d n V p := by
    apply M.t.eq_solve (u := y)
    · exact congrArg M.K (hic _ (h.data.slab.along p hp _ left_mem_uIcc) (M.t.get_put ..))
    · intro t ht x
      have hx : x ∈ S := h.data.slab.along p hp t ht
      refine ⟨(diff hu hn hx).2, ((h.ready hn).rhs x hx _).cd, ?_⟩
      rw [← sub_eq_zero, ← h.transport hu hn hr he hx, (hv x hx).dn_zero _ hn, map_zero]
  dsimp only at hy
  rw [jet, step, ← hy, KK, ← he p hp, N_add_K]

end

/-- Realizing the normal jets implies vanishing residual jets. -/
theorem kills (h : M.Valid d S n) (hu : ∀ p ∈ S, CD (n+1) u p)
    (hr : M.Realizes d S n u) (hk : k < n) (hp : p ∈ S) :
    Flat k (M.R d u) p := by
  refine h.det.flat ?_ ?_ hp
  · intro p hp
    have hz : CD n d.z p := (h.data.z p hp).cd.lower (by have := le_need n; omega)
    have hc : CD n (M.R d u) p :=
      (M.N.contDiff.comp_contDiffAt _ ((hu p hp).dir _)).add
        (reg_cd hz (hu p hp) (h.data.guard.cd hp (hr.trace hp)))
    exact hc.lower hk.le
  · intro i hi p hp
    have f j (hj : j < n) := h.forward hu hj (hr.lower hj.le) (hr _ hj) hp
    rw [← M.N_add_K (dn M.c.v i _ p), (f i (hi.trans_lt hk)).1, zero_add]
    cases i with
    | zero => exact h.base hp (hu p hp).diff hr.trace
    | succ i => exact (f i (hi.trans hk.le)).2

/-- Conversely (with the correct trace and IC). We allow one more
vanishing residual jet as input here. -/
theorem realizes (h : M.Valid d S n) (hu : ∀ p ∈ S, CD (n+1) u p)
    (ht : EqOn u d.tr S)
    (hic : ∀ i ≤ n, ∀ p ∈ S, M.t.get p = M.b → dn M.c.v i u p = dn M.c.v i d.ic p)
    (hv : ∀ p ∈ S, Flat n (M.R d u) p) :
    M.Realizes d S n u := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact ht
    | succ i =>
      have hr : M.Realizes d S i u := fun j hj => ih j (Nat.lt_succ_of_le hj) (le_trans hj.step hi)
      exact h.backward hu hi hr (hic _ hi) hv

end Valid

end Normal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep

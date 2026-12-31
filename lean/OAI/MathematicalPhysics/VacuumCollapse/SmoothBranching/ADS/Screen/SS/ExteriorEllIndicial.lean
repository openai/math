module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.EarDevice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TipPoisson
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.RegKEll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterKAPI

/-!
# AF expansion by the indicial method

Proofs of the regularity theorem in `SSExpansion` and the mapping property
`EarExtraTheory` for the rough operator (rooted in `EarDevice`).

For AF problems involving ordinary powers, indicial methods would
essentially work modulo any fixed large order of decay. Here we need to go
all the way out to a log-Laurent expansion that actually converges, in
a specified valuation range. So in the familiar expansion-by-induction,
watch for avoiding any deterioration in this range.

* The principal part: the flat operators for the vector and tensor
  problem are both essentially the Laplacian. Reduce to perturbations.
* The Frobenius iteration itself, given an improvement-by-a-power
  estimate for the pure Poisson equation.
* Single-mode estimates, by the maximum principle.
* Proof of the improvement estimate. Interfacing to the spectral
  calculus; reassembling *all* frequencies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FastAdd

/-!
# Principal part at infinity

The flat operators in both the vector and tensor problem are essentially
the spatial Laplacian. This allows a common interface: rewrite each
problem as a general perturbation of the Poisson equation, for purposes
of proving the expansion theorem.
-/

section
namespace Principal

open ZoomCalc AxK Ext Ext.EE.Spot Filter
open scoped Matrix

variable [Zoom]

local notation "I" => Fin 4
local notation "M" => KMat 4 4
local notation "V" => KV 4
local notation "∂" => Cal.D
local notation "η" => keta 4
local notation "flat" => Grades.flat

variable {x : V} {u : Vec} {h : Ten}

def sign (i : I) : K := if i.val = 0 then -1 else 1

lemma sign_sq (i) : sign i * sign i = 1 := by
  unfold sign
  split <;> simp

section

variable {E F : Type}
  [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
  [AddCommGroup F] [Module K F] [Prices F] [Arcs F]

def grad (f : V → E) (x : V) (i : I) := ∂ i f x

def Hess (f : V → E) (x : V) (i j : I) := ∂ i (∂ j f) x

variable [Cart E] [Cart F] {f : V → E}

lemma time (s : StationaryAt f x) : ∂ 0 f x = 0 := by
  rw [Cal.D_zoom, ← difZ_line]
  have e : (fun t : K => f (x + t • Pi.single 0 1)) = fun _ => f x := by
    funext t
    rw [show x + t • Pi.single 0 (1:K) = shiftT t x by
      funext i
      cases i using Fin.cases <;> simp [shiftT, ksp]]
    exact s t
  rw [e, difZ_const]

lemma lap (s : ∀ᶠ y in nhdsZ x, StationaryAt f y) :
    Tip.lap f x = ∑ i, sign i • Hess f x i i := by
  have e : Hess f x 0 0 = 0 :=
    (difZ_congr (show ∂ 0 f =ᶠ[nhdsZ x] fun _ => 0 from s.mono (fun _ => time)) _).trans
      (difZ_const ..)
  rw [Fin.sum_univ_succ, e, smul_zero, zero_add, Tip.lap, Finset.sum_apply]
  simp [sign, Hess]

variable [ArcTheory]

lemma hol_grad (a : HolAt f x) : HolAt (grad f) x :=
  Cal.niceV_zoom.mp (fun _ => a.holAt_difZ_const _)

lemma d_grad (a : HolAt f x) (i) : ∂ i (grad f) x = Hess f x i := by
  funext j
  exact (((hol_grad a).hasDifZ (Pi.single i 1)).apply j).difZ.symm

lemma through (a : HolAt f x) {g : V → F}
    (L : (I → E) →ₗ[K] F) (eq : ∀ y, HolAt f y → g y = L (grad f y)) :
    HolAt g x ∧ grad g x = fun i => L (Hess f x i) := by
  have e : g =ᶠ[nhdsZ x] fun y => L (grad f y) := a.eventually.mono eq
  refine ⟨((hol_grad a).linear L).congr e.symm, funext fun i => ?_⟩
  rw [← d_grad a]
  exact (difZ_congr e _).trans ((hol_grad a).difZ_linear _ _)

lemma comm (a : HolAt f x) (i j) : Hess f x i j = Hess f x j i :=
  a.difZ_comm _ _

end

lemma eta_inv : η⁻¹ = η := Matrix.inv_eq_left_inv (keta_mul_self _)

lemma eta_apply (i j) : η i j = if i = j then sign i else 0 := Matrix.diagonal_apply _ _ _

lemma eta_sum (i) (f : I → K) : ∑ j, η i j * f j = sign i * f i := by
  simp [eta_apply, ite_mul]

lemma eta_sum' (i) (f : I → K) : ∑ j, f j * η j i = f i * sign i := by
  simp [eta_apply, mul_ite]

def rev : M →ₗ[K] M where
  toFun := EE.rev η η
  map_add' := EE.rev_add η η
  map_smul' _ _ := EE.rev_smul ..

def undo : M →ₗ[K] M := (-2 : K) • rev

def tr (x : M) := ∑ i, sign i * x i i

lemma rev_eq (x) : rev x = x - (EE.half * tr x) • η := by
  have e : EE.pair η x = tr x :=
    Finset.sum_congr rfl fun _ _ => eta_sum _ _
  rw [← e]
  rfl

lemma rev_rev (x) : rev (rev x) = x := by
  have h : EE.IsMetric η :=
    ⟨Matrix.isSymm_diagonal _, by simp [Grades.det_eta]⟩
  have e := h.rev_rev (by simp) x
  rw [eta_inv] at e
  exact e

def shear : (I → V) →ₗ[K] M where
  toFun du := Matrix.of fun i j => EE.half * (du i j + du j i)
  map_add' _ _ := by
    ext
    simp [add_add_add_comm, mul_add]
  map_smul' _ _ := by
    ext
    simp [← mul_add, mul_left_comm]

lemma shear_eq (du i j) : shear du i j = EE.half * (du i j + du j i) := rfl

def div (dh : I → M) (j : I) := ∑ i, sign i * dh i i j

def bianchi : (I → M) →ₗ[K] V where
  toFun dh := div (fun i => rev (dh i))
  map_add' _ _ := by
    ext
    simp [div, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext
    simp [div, Finset.mul_sum, mul_left_comm]

lemma bianchi_div (dh) : bianchi dh = div (fun i => rev (dh i)) := rfl

lemma bianchi_eq (dh j) :
    bianchi dh j = div dh j - EE.half * tr (dh j) := by
  simp only [bianchi_div, div, rev_eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
  rw [eta_sum']
  congr 1
  linear_combination (EE.half * tr (dh j)) * sign_sq j

lemma g (x : V) : (flat).g x = η := rfl

lemma dg (x) : dm (flat).g x = 0 := by
  ext
  exact difZ_const ..

lemma ddg (x) : ddm (flat).g x = 0 := by
  ext
  simp [ddm, dm, g, Cal.D_zoom, difZ_const]

lemma cg (x) : christ (flat).g x = 0 := by
  rw [christ, dg, (EE.christ_linear _).map_zero]

lemma rev_field (h : Ten) : reverse flat h = fun y => rev (h y) := by
  funext y
  rw [reverse, g, eta_inv]
  rfl

section

variable [ArcTheory]

lemma dm_grad (a : HolAt h x) : dm h x = grad h x := funext (EarDevice.Lie.dm_eq a)

lemma D_eq (a : HolAt h x) : D flat h x = div (grad h x) := by
  funext j
  simp [D, divCov, g, cg, eta_inv, EE.divCov, EE.nabla, dm_grad a, div, eta_apply, ite_mul]

lemma B_eq (a : HolAt h x) : B flat h x = bianchi (grad h x) := by
  have r : grad (fun y => rev (h y)) x = fun i => rev (grad h x i) :=
    funext fun _ => a.difZ_linear _ _
  rw [B, rev_field, D_eq (a.linear _), r, bianchi_div]

lemma Bstar_eq (a : HolAt u x) : Bstar flat u x = - rev (shear (grad u x)) := by
  have d : dv u x = grad u x := by
    funext i j
    exact ((a.hasDifZ (Pi.single i 1)).apply j).difZ
  rw [Bstar, rev_field, Pi.neg_apply]
  congr 2
  ext
  simp [DeT.symD, nablaCov, cg, EE.nablaCov, d, shear_eq]

lemma grad_B (a : HolAt h x) :
    HolAt (B flat h) x ∧ grad (B flat h) x = fun i => bianchi (Hess h x i) :=
  through a bianchi fun _ => B_eq

lemma grad_Bstar (a : HolAt u x) :
    HolAt (Bstar flat u) x ∧ grad (Bstar flat u) x = fun i => -rev (shear (Hess u x i)) :=
  through a (-rev.comp shear) fun _ => Bstar_eq

lemma ddm_eq (a : HolAt h x) : ddm h x = Hess h x := by
  funext i j
  have e : (fun y => dm h y j) =ᶠ[nhdsZ x] ∂ j h :=
    a.eventually.mono fun _ b => congrFun (dm_grad b) j
  have r : HolAt (∂ j h) x := a.holAt_difZ_const _
  rw [ddm, dm_grad (r.congr e.symm)]
  exact difZ_congr e _

end

lemma half : (EE.half : K) = 1/2 := by linear_combination (EE.two_mul_half (R := K))/2

/-! ### Vector case -/

lemma rough_alg (H : I → I → V) (c : ∀ i j, H i j = H j i) (j : I) :
    2 * bianchi (fun i => shear (H i)) j = ∑ i, sign i * H i i j := by
  rw [bianchi_eq, div, tr, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shear_eq, shear_eq, c j i, half]
  ring

lemma rough_lap [ArcTheory] (a : HolAt u x) (s : ∀ᶠ y in nhdsZ x, StationaryAt u y) :
    rough flat u x = Tip.lap u x := by
  obtain ⟨e, g⟩ := grad_Bstar a
  rw [rough, Pi.smul_apply, D_eq e, g, lap s]
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [← rough_alg _ (comm a), bianchi_div]
  simp [div]

/-! ### Tensor case -/

section

variable (g : M) (H : I → I → M)

lemma ricci_zero : EE.ricci g 0 0 = 0 := by
  have e : EE.dChrist g 0 0 = 0 := by
    funext i
    rw [EE.dChrist, Pi.zero_apply, Pi.zero_apply, (EE.linChrist_linear ..).zero]
    rfl
  ext
  simp [EE.ricci, EE.contract, EE.riemannUp, EE.curl, EE.wedge, e,
    (EE.christ_linear _).map_zero]

def Ric := EE.contract (EE.curl fun i => EE.christ g (H i))

lemma lin_Ric (v dv) : EE.linRicci g 0 0 v dv H = Ric g H := by
  have e : EE.linDChrist g 0 0 v dv H = fun i => EE.christ g (H i) := by
    funext i
    rw [EE.linDChrist, Pi.zero_apply, Pi.zero_apply, (EE.linInv_linear ..).map_zero,
      (EE.christ_linear_left ..).map_zero, (EE.christ_linear ..).map_zero, add_zero, add_zero,
      EE.linChrist, (EE.christ_linear ..).map_zero, add_zero]
  rw [EE.linRicci, Ric]
  congr 1
  funext i j k l
  simp [EE.linRiemannUp, EE.wedge, e, (EE.christ_linear _).map_zero]

lemma einstein (v dv) :
    EE.linEinstein 0 η η 0 0 v dv H = rev (Ric η H) := by
  rw [EE.linEinstein, EE.scalar, EE.linScalar, ricci_zero, EE.pair_zero, EE.pair_zero,
    add_zero, mul_zero, sub_zero, zero_smul, add_zero, lin_Ric]
  rfl

lemma christ_eta (d : I → M) (i j k) :
    EE.christ η d i j k = EE.half * (sign i * (d j k i + d k j i - d i j k)) := by
  simp [EE.christ, eta_apply, ite_mul]

lemma tensor_alg (c : ∀ i j, H i j = H j i) (s : ∀ i j, (H i j).IsSymm) :
    (-2 : K) • (Ric η H - shear (fun i => bianchi (H i))) =
      ∑ i, sign i • H i i := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Ric, EE.contract, Matrix.of_apply, EE.curl, shear_eq, bianchi_eq, div, tr,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [christ_eta, christ_eta, half, c k j, c k i, c j i]
  rw [(s i k).apply k j, (s k k).apply i j]
  ring

end

lemma dm_symm (s : ∀ᶠ y in nhdsZ x, (h y).IsSymm) (i) : (dm h x i).IsSymm := by
  ext j k
  have e : (fun y => h y k j) =ᶠ[nhdsZ x] fun y => h y j k :=
    s.mono fun _ g => g.apply j k
  exact difZ_congr e _

lemma app_lap [ArcTheory] (a : HolAt h x)
    (s : ∀ᶠ y in nhdsZ x, StationaryAt h y) (m : ∀ᶠ y in nhdsZ x, (h y).IsSymm) :
    undo (App flat h x) = Tip.lap h x := by
  have e : A flat h x = rev (Ric η (Hess h x)) := by
    rw [A, linEinstein, g, eta_inv, dg, ddg, einstein, ddm_eq a]
  obtain ⟨b, d⟩ := grad_B a
  rw [App, Pi.add_apply, Bstar_eq b, d, e, ← sub_eq_add_neg, ← map_sub,
    undo, LinearMap.smul_apply, rev_rev, tensor_alg _ (comm a), lap s]
  rw [← ddm_eq a]
  exact fun i j => dm_symm ((eventually_eventually_nhdsZ m).mono fun _ h => dm_symm h j) i

lemma price_undo {x : M} {q} (h : Price q x) : Price q (undo x) := by
  have s (i) : Price 0 (sign i) := by
    unfold sign; split
    · exact Price.one.neg
    · exact Price.one
  have t : Price q (tr x) :=
    .sum fun i _ => by simpa only [zero_add] using (s i).mul (h i i)
  have d : Price 0 (EE.half : K) := by rw [half]; exact Price.one.of_le (by norm_num) (by norm_num)
  have r : Price q (rev x) := by
    rw [rev_eq]
    exact h.sub (by simpa only [zero_add, add_zero] using (d.mul t).smul Grades.price_eta)
  rw [undo, LinearMap.smul_apply]
  simpa only [zero_add] using (Price.ofNat (A := K) 2).neg.smul r

end Principal
end

section

open ZoomCalc AxK Filter

/-- Linear perturbation of Poisson that gains a power of decay. -/
structure Perturb [Zoom] {E R : Type}
    [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Reps E R]
    (w a : ℝ) (T : K) (P : (KV 4 → E) → KV 4 → E) : Prop where
  tuned : Tuned w a T
  sub {u v} : RegAF w u → RegAF w v → Set.EqOn (P (u-v)) (P u-P v) (extAF w)
  ear {u k} : Ear w a T k u → Ear w a T (k-3) (P u)
  price {u x s q} :
    x ∈ extAF w → ExactPrice (-s) (srad x) →
    SafeJet 2 s q u x → Price (q+3*s) (P u x)

def Frobenius : Prop :=
  ∀ [Zoom] {E R : Type}
    [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
    {w a T} {P : (KV 4 → E) → KV 4 → E},
  Perturb w a T P → ∀ {u : KV 4 → E} {q},
    RegAF w u → (∀ x ∈ extAF w, StationaryAt u x) →
    BoundAF w 0 0.8 q u → Ear w a T (-3) (Tip.lap u + P u) →
    Ear w a T (-1) u

namespace Principal

variable [ArcTheory] [AFTheory] [AxK.Theory] [Neck.NeckTheory] [Tip.EarTheory] [ToolsTheory]

theorem extra : EarExtraTheory where
  rough_ear ok i j l u k e :=
    let t : Tuned _ _ _ := ⟨i, j, l⟩
    have h := EarDevice.flat_result ok t Grades.graded_rough le_rfl e
    by
      rw [sub_sub] at h
      refine ⟨h.1, h.2.congr t fun x hx => ?_⟩
      rw [Pi.sub_apply, Pi.sub_apply, rough_lap (e.reg.holAt hx)
        (eventually_of_mem (extAF_mem t.nonneg' hx) e.sta)]

variable [FilterTheory] [TransferTheory]

section

open Grades

variable [Zoom] {E R : Type}
    [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
    {Q : Pilot → (KV 4 → E) → KV 4 → E} {w a : ℝ} {T : K} {p : Pilot}

lemma perturb (ok : Okay p w) (t : Tuned w a T) (g : Graded 2 Q) (L : E →ₗ[K] E)
    (price : ∀ {x q}, Price q x → Price q (L x)) :
    Perturb w a T (fun u x => L (Q p u x - Q Grades.flat u x)) := by
  have b := EarDevice.pairing ok
  refine ⟨t, ?_, ?_, ?_⟩
  · intro u v hu hv x hx
    dsimp only
    rw [(g.linear b.here.toRegularPair).sub hu hv hx,
      (g.linear b.there.toRegularPair).sub hu hv hx,
      Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, map_sub]
    rfl
  · intro u k e
    have h := (EarDevice.flat_result ok t g le_rfl e).2
    rw [sub_sub] at h
    exact h.linear L
  · intro u x s q hx r e
    exact price ((g.pairing b (j := 0) le_rfl hx r e).diff.val.mono (by push_cast; linarith only))

lemma run (hf : Frobenius) (ok : Okay p w) (t : Tuned w a T)
    (g : Graded 2 Q) (L : E →ₗ[K] E) (price : ∀ {x q}, Price q x → Price q (L x))
    {u f : KV 4 → E} {q} (h : RegAF w u) (s : ∀ x ∈ extAF w, StationaryAt u x)
    (b : BoundAF w 0 0.8 q u) (eq : Set.EqOn (Q p u) f (extAF w))
    (ear : Ear w a T (-3) f)
    (principal : ∀ x ∈ extAF w, L (Q Grades.flat u x) = Tip.lap u x) :
    Ear w a T (-1) u := by
  refine hf (perturb ok t g L price) h s b ((ear.linear L).congr t fun x hx => ?_)
  simp only [Pi.add_apply, eq hx, map_sub, principal x hx]
  abel

lemma expansion (hf : Frobenius) (ok : Okay p w) (t : Tuned w a T) :
    Expansion p w a T where
  ten h b eq ear :=
    run hf ok t graded_App undo price_undo h.toRegAF h.sta b eq ear fun _ hx =>
      let m := extAF_mem t.nonneg' hx
      app_lap (h.toRegAF.holAt hx) (eventually_of_mem m h.sta) (eventually_of_mem m h.symm)
  vec h b eq ear :=
    run hf ok t graded_rough LinearMap.id (fun z => z) h.toRegAF h.sta b eq ear fun _ hx =>
      rough_lap (h.toRegAF.holAt hx) (eventually_of_mem (extAF_mem t.nonneg' hx) h.sta)

end

end Principal
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.SS.Principal.extra

/-!
# AF Frobenius iteration

Isolate the pure Poisson estimate on the spherical end. Use it repeatedly
on the solution, with a particular indicial solution subtracted to match
the leading source, and prove the expansion theorem.
-/

section
namespace Indicial

open ZoomCalc AxK Tip

/-! We work toward the end past radius cost τ. Write s for the cost
of the radius at the current point. -/

section

variable [Zoom] {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Reps E R]

structure Static (w : ℝ) (u : KV 4 → E) : Prop where
  reg : RegAF w u
  sta : ∀ x ∈ extAF w, StationaryAt u x

def Jets (τ q d : ℝ) (u : KV 4 → E) : Prop :=
  ∀ x s, τ < s → ExactPrice (-s) (srad x) → SafeJet 2 s (q+d*(s-τ)) u x

def Source (τ q d : ℝ) (u : KV 4 → E) : Prop :=
  ∀ x s, τ < s → ExactPrice (-s) (srad x) → Price (q+d*(s-τ)+2*s) (lap u x)

end

/-- Improvement for stationary Poisson on the end, beyond a given scale.
At the crossing of the power `-n`, remove a harmonic indicial field. -/
def Crossing : Prop :=
  ∀ [Zoom], ∀note E, ∀ {w τ q} {n : ℤ} {u : KV 4 → E},
    0 ≤ w → 0 ≤ τ → 1 ≤ n → Static w u →
    Jets τ q (n-0.5) u → Source τ q (n+0.5) u →
    ∃ y, Note 0 (-n) y ∧ Harmonic y ∧ InTune (-n) (q-n*τ) y ∧
      Jets τ q (n+0.5) (u-y)

variable [Zoom] {E R : Type}
  [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Reps E R]
  {w a τ q : ℝ} {T : K} {u v : KV 4 → E}

/-! ### Stages -/

def force (P : (KV 4 → E) → KV 4 → E) (u : KV 4 → E) : KV 4 → E :=
  lap u + P u

/-- The load at stage n. Expected radial decay power n+2 with price
q-nτ for the coefficient. In particular r² times load has price
q+n(s-τ). Required at ALL radii to get the coefficient estimates
via the profile algebra. -/
structure Tail (w a : ℝ) (T : K) (τ q : ℝ) (n : ℤ) (f : KV 4 → E) : Prop where
  ear : Ear w a T (-n-2) f
  bound : BoundAF w 0 (-((-n-2 : ℤ) : ℝ)) (q-n*τ) f

/-- Load is at `Tail` rate; the residual solution is known almost to
decay like power n. This last estimate is only needed at the end. -/
structure Stage (w a : ℝ) (T : K) (P : (KV 4 → E) → KV 4 → E)
    (τ q : ℝ) (n : ℤ) (u : KV 4 → E) : Prop extends Static w u where
  jets : Jets τ q (n-0.5) u
  tail : Tail w a T τ q n (force P u)

variable {P : (KV 4 → E) → KV 4 → E} {n : ℤ}

structure Stroke (a τ q : ℝ) (n : ℤ) (v : KV 4 → E) : Prop where
  note : Note a (-n) v
  tune : InTune (-n) (q-n*τ) v
  lap : InTune (-n-2) (q-n*τ) (Tip.lap v)

lemma ear_static {k} (e : Ear w a T k v) : Static w v := ⟨e.reg, e.sta⟩

variable [Cart E]

section

omit [Reps E R]

lemma lap_sub [ArcTheory] {x} (a : HolAt u x) (b : HolAt v x) :
    lap (u-v) x = lap u x - lap v x := by
  rw [lap, lap, lap, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let d : KV 4 := Pi.single i.succ 1
  have e : Cal.D i.succ (u-v) =ᶠ[nhdsZ x] fun y => difZ u y d - difZ v y d :=
    (a.eventually.and b.eventually).mono fun _ h => h.1.difZ_sub h.2 d
  exact (difZ_congr e d).trans
    ((a.holAt_difZ_const d).difZ_sub (b.holAt_difZ_const d) d)

end

variable [AddCommGroup R] [Module ℝ R] [RepsCart E R]
variable [AFTheory]

lemma Static.sub (h : Static w u) (g : Static w v) : Static w (u-v) :=
  ⟨h.reg.sub g.reg, fun x hx t => by
    rw [Pi.sub_apply, h.sta x hx t, g.sta x hx t]
    rfl⟩

lemma force_sub [ArcTheory] (b : Perturb w a T P) (h : Static w u) (g : Static w v)
    {x} (hx : x ∈ extAF w) :
    force P (u-v) x = force P u x - lap v x - P v x := by
  simp only [force, Pi.add_apply, lap_sub (h.reg.holAt hx) (g.reg.holAt hx),
    b.sub h.reg g.reg hx, Pi.sub_apply]
  abel

section

variable [EarTheory]

lemma Tail.sub (h : Tail w a T τ q n u) (g : Tail w a T τ q n v) :
    Tail w a T τ q n (u-v) :=
  ⟨h.ear.sub g.ear, h.bound.sub g.bound h.ear.reg g.ear.reg⟩

lemma Tail.congr (h : Tail w a T τ q n u) (t : Tuned w a T)
    (e : Set.EqOn u v (extAF w)) : Tail w a T τ q n v :=
  ⟨h.ear.congr t e, BoundAF.of_val fun _ hx _ r => e hx ▸ h.bound.val hx r⟩

omit [EarTheory] in
lemma Tail.price (h : Tail w a T τ q n v) {x s} (hx : x ∈ extAF w)
    (r : ExactPrice (-s) (srad x)) :
    Price (q+n*(s-τ)+2*s) (v x) :=
  (h.bound.val hx r).mono (by push_cast; linarith only)

/-- In dropping an order, new price weight relative to old is s-τ.
No new estimate needed for s ≤ τ. And by `sentinel` any small window
past τ suffices to also settle the bound for s > τ. -/
lemma Tail.advance (h : Tail w a T τ q n u) (t : Tuned w a T)
    (r : ExactPrice (-τ) T) (e : Ear w a T (-(n+1)-2) u) :
    Tail w a T τ q (n+1) u := by
  refine ⟨e, e.sentinel t fun p hp => ⟨_, sub_pos.mpr hp, ?_⟩⟩
  intro x hx z
  rw [show -(-(n+1)-2) = 1 + -(-n-2) by ring,
    zpow_add₀ (srad_pos t.nonneg' hx).ne', zpow_one, mul_smul]
  have d := z.mul r.price
  rw [div_mul_cancel₀ _ r.ne_zero] at d
  have g := (boundAF_iff t.nonneg').mp h.bound x hx
  exact (d.smul g).mono (by push_cast; linarith only [hp])

lemma Tail.remainder (h : Tail w a T τ q n u) (t : Tuned w a T)
    (r : ExactPrice (-τ) T) :
    Tail w a T τ q (n+1) (u - Ear.top T (-n-2) u) := by
  have g : Tail w a T τ q n (Ear.top T (-n-2) u) :=
    ⟨(h.ear.note_top t).ear t, (h.ear.price_top t h.bound).bound t.nonneg'⟩
  apply (h.sub g).advance t r
  rw [show -(n+1)-2 = -n-2-1 by ring]
  exact h.ear.remainder t

variable [NoteElliptic]

omit [AFTheory] in
lemma Stroke.jet (h : Stroke a τ q n v) (ha : 0 ≤ a)
    {x s} (hx : x ∈ punctured) (r : ExactPrice (-s) (srad x)) :
    SafeJet 2 s (q+n*(s-τ)) v x :=
  ⟨h.note.holAt x hx, fun k hk z hz =>
    (h.note.jet ha h.tune h.lap _ hx s r k hk z hz).mono (by push_cast; linarith only)⟩

lemma Stroke.error (h : Stroke a τ q n v)
    (b : Perturb w a T P) (ht : 0 ≤ τ) :
    Tail w a T τ q (n+1) (P v) := by
  refine ⟨?_, BoundAF.of_val fun x hx s r => ?_⟩
  · rw [show -(n+1)-2 = -n-3 by ring]
    exact b.ear (h.note.ear b.tuned)
  · exact (b.price hx r
      (h.jet b.tuned.nonneg (srad_pos b.tuned.nonneg' hx) r)).mono
      (by push_cast; linarith only [ht])

variable [ArcTheory]

/-- Poisson improvement when the load has already been advanced.
Subtracting off the harmonic modifies the load, but only at the new
order. Similarly for the particular solution in the next lemma. -/
lemma cross (c : Crossing) (b : Perturb w a T P) (ht : 0 ≤ τ) (hn : 1 ≤ n)
    (h : Static w u) (j : Jets τ q (n-0.5) u)
    (tail : Tail w a T τ q (n+1) (force P u)) :
    ∃ y, Ear w a T (-n) y ∧ Stage w a T P τ q (n+1) (u-y) := by
  have f : Source τ q (n+0.5) u := by
    intro x s m r
    have hx : x ∈ extAF w := EarDevice.deep_mem r (ht.trans_lt m)
    rw [show lap u x = force P u x - P u x from (add_sub_cancel_right ..).symm]
    exact ((tail.price hx r).mono (by push_cast; linarith only [m])).sub
      ((b.price hx r (j x s m r)).mono (by linarith only [ht]))
  obtain ⟨y, e, z, p, jets⟩ := c b.tuned.nonneg' ht hn h j f
  have stroke : Stroke a τ q n y :=
    ⟨e.mono b.tuned.nonneg, p, InTune.zero.congr (Set.EqOn.symm z)⟩
  have g := stroke.note.ear b.tuned
  refine ⟨y, g, h.sub (ear_static g), ?_, (tail.sub (stroke.error b ht)).congr b.tuned ?_⟩
  · rwa [show ((n+1 : ℤ) : ℝ)-0.5 = n+0.5 by push_cast; ring]
  · intro x hx
    rw [force_sub b h (ear_static g) hx, z (srad_pos b.tuned.nonneg' hx), Pi.zero_apply, sub_zero]
    rfl

variable [PoissonTheory]

/-- Compute the degree -n correction (particular indicial solution,
plus homogeneous solution). We state only the `Ear` output for it. -/
lemma Stage.step (h : Stage w a T P τ q n u)
    (c : Crossing) (b : Perturb w a T P)
    (ht : 0 ≤ τ) (r : ExactPrice (-τ) T) (hn : 1 ≤ n) :
    ∃ y, Ear w a T (-n) y ∧ Stage w a T P τ q (n+1) (u-y) := by
  have t := b.tuned
  have e := h.tail.ear.note_top t
  have p := h.tail.ear.price_top t h.tail.bound
  let v := poisson (-n) (Ear.top T (-n-2) (force P u))
  have s := e.solves t.nonneg
  have stroke : Stroke a τ q n v :=
    ⟨s.note, e.price_poisson t.nonneg p, p.congr s.lap_eq.symm⟩
  have g : Ear w a T (-n) v := s.note.ear t
  have j : Jets τ q (n-0.5) (u-v) := by
    intro x σ m r
    exact (h.jets x σ m r).sub ((stroke.jet t.nonneg
      (EarDevice.deep r (ht.trans_lt m) .zero) r).mono (by linarith only [m]))
  have z : Tail w a T τ q (n+1) (force P (u-v)) := by
    refine ((h.tail.remainder t r).sub (stroke.error b ht)).congr t fun x hx => ?_
    rw [force_sub b h.toStatic (ear_static g) hx, Pi.sub_apply, Pi.sub_apply,
      ← s.lap_eq (srad_pos t.nonneg' hx)]
  obtain ⟨y, k, m⟩ := cross c b ht hn (h.toStatic.sub (ear_static g)) j z
  exact ⟨v+y, g.add k, by rwa [← sub_sub]⟩

lemma Stage.iterate (h : Stage w a T P τ q 1 u)
    (c : Crossing) (b : Perturb w a T P)
    (ht : 0 ≤ τ) (r : ExactPrice (-τ) T) (hn : 1 ≤ n) :
    ∃ y, Ear w a T (-1) y ∧ Stage w a T P τ q n (u-y) := by
  induction n, hn using Int.leInduction with
  | base => exact ⟨0, .zero, by rwa [sub_zero]⟩
  | succ n hn ih =>
    obtain ⟨y, e, s⟩ := ih
    obtain ⟨z, g, m⟩ := s.step c b ht r hn
    exact ⟨y+z, e.add (g.up b.tuned (by omega)), by rwa [← sub_sub]⟩

lemma Stage.approx (h : Stage w a T P τ q 1 u)
    (c : Crossing) (b : Perturb w a T P)
    (ht : 0 ≤ τ) (r : ExactPrice (-τ) T)
    {d : ℝ} (hd : 0 < d) (p : ℝ) :
    ∃ v, Ear w a T (-1) v ∧
      ∀ x s, τ + d ≤ s → ExactPrice (-s) (srad x) → Price (p+s) (u x - v x) := by
  obtain ⟨n, hn⟩ := exists_int_gt (max 2 ((p+τ-q)/d+1.5))
  have a := (max_lt_iff.mp hn).1
  have z := (div_lt_iff₀ hd).mp (lt_sub_iff_add_lt.mpr (max_lt_iff.mp hn).2)
  have g : (1:ℝ) ≤ n := by linarith only [a]
  obtain ⟨v, e, y⟩ := h.iterate c b ht r (n := n) (by exact_mod_cast g)
  refine ⟨v, e, fun x s m k => (y.jets x s (by linarith only [m, hd]) k).val.mono ?_⟩
  linarith only [z, mul_nonneg (show 0 ≤ (n:ℝ)-1.5 by linarith only [a])
    (show 0 ≤ s-τ-d by linarith only [m])]

lemma Stage.bounded (h : Stage w a T P τ q 1 u)
    (c : Crossing) (b : Perturb w a T P)
    (ht : 0 ≤ τ) (r : ExactPrice (-τ) T)
    {p} (g : BoundAF w 0 0.8 p u) :
    ∃ p, BoundAF w 0 (-((-1:ℤ):ℝ)) p u := by
  obtain ⟨v, e, j⟩ := h.iterate c b ht r (n := 2) (by decide)
  obtain ⟨p', B⟩ := e.bounded
  let m := min p' (min (p-0.2*τ) (q-τ))
  obtain ⟨d, d₁, d₂⟩ : m ≤ p' ∧ m ≤ p-0.2*τ ∧ m ≤ q-τ := by rw [← le_min_iff, ← le_min_iff]
  refine ⟨m, BoundAF.of_val fun x hx s r => ?_⟩
  rcases le_or_gt s τ with h|h
  · exact (g.val hx r).mono (by push_cast; linarith only [d₁, h])
  · rw [← sub_add_cancel (u x) (v x)]
    exact ((j.jets x s h r).val.mono (by push_cast; linarith only [d₂, h])).add
      ((B.mono d).val hx r)

/-- Convergence: on any restricted end with uniformly positive s-τ,
`Ear` approximations get arbitrarily accurate (`approx`). Apply
two closure criteria to conclude `Ear`. -/
lemma Stage.finish [Neck.NeckTheory] (h : Stage w a T P τ q 1 u)
    (c : Crossing) (b : Perturb w a T P)
    (ht : 0 ≤ τ) (r : ExactPrice (-τ) T)
    {p} (g : BoundAF w 0 0.8 p u) :
    Ear w a T (-1) u := by
  have t := b.tuned
  have z := h.bounded c b ht r g
  refine ⟨h.reg, h.sta, z, fun n => Neck.Both.of_approx ?_ ?_, ?_⟩
  · obtain ⟨p, B⟩ := z
    refine ⟨p, fun y hy => ?_⟩
    have m := (boundAF_iff t.nonneg').mp B _ (EarDevice.point_mem t.one_le hy n)
    rw [EarDevice.point_rad t.one_le hy.1] at m
    exact m
  · intro d hd p
    obtain ⟨v, e, j⟩ := h.approx c b ht r hd p
    refine ⟨_, e.neck n, fun y hy b _ => ?_⟩
    obtain ⟨s, k⟩ := exists_exact hy.1.ne'
    have f : ExactPrice (-(τ+s)) (T/y) := by rw [show -(τ+s) = -τ-s by ring]; exact r.div k
    have a := j (EarDevice.point T n y) (τ+s)
      (add_le_add le_rfl (b.le k.low)) (by rwa [EarDevice.point_rad t.one_le hy.1])
    rw [Ear.ray, Ear.ray, neg_neg, zpow_one, ← smul_sub]
    exact (f.price.smul a).mono (by linarith only)
  · intro x hx i f hf hm
    obtain ⟨s, k, l⟩ := exists_cost t.nonneg' hx
    obtain ⟨q, pos, p⟩ := i
    have d : 0 < s-τ := by linarith only [pos, p.le (r.div l).low]
    refine arc_of_approx fun a ha p => ?_
    obtain ⟨v, e, j⟩ := h.approx c b ht r d p
    refine ⟨_, e.wide x hx ⟨q, pos, by assumption⟩ hf hm, fun y hy => ?_⟩
    exact (j _ s (by linarith only)
      (cost_discAF l t.nonneg (hm (mem_delta.mpr (hy.high ha))))).mono (by linarith only [k])

end

lemma start (s : Static w u) (g : BoundAF w 0 0.8 q u)
    (f : Ear w a T (-3) (force P u)) (hw : 0 ≤ w) (ht : 0 ≤ τ) :
    ∃ p, Stage w a T P τ p 1 u := by
  obtain ⟨p, b⟩ := f.bounded
  have ⟨i, j⟩ := le_min_iff.mp (le_refl (min p (q-2*w)))
  refine ⟨min p (q-2*w), s, ?_, f, b.mono (by push_cast; linarith only [i, ht])⟩
  intro x σ k r
  have hx : x ∈ extAF w := EarDevice.deep_mem r (ht.trans_lt k)
  have z : SafeJet 2 σ _ u x := ⟨s.reg.holAt hx, (g.more s.reg hw 2).jet hx r⟩
  exact z.mono (by push_cast; linarith only [j, ht, k])

omit [AFTheory] in
lemma cost (h : 1 ≤ T) : ∃ τ : ℝ, 0 ≤ τ ∧ ExactPrice (-τ) T := by
  obtain ⟨p, r⟩ := exists_exact (by positivity : T ≠ 0)
  exact ⟨-p, neg_nonneg.mpr ((r.price.of_le zero_le_one h).le ExactPrice.one.low),
    by rwa [neg_neg]⟩

end Indicial
end

section
namespace Indicial

open ZoomCalc Tip

theorem result [AFTheory] [ArcTheory] [EarTheory] [PoissonTheory] [NoteElliptic]
    [Neck.NeckTheory] (c : Crossing) : Frobenius := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ w a T P b u q r s g f
  obtain ⟨τ, k, m⟩ := cost b.tuned.one_le
  obtain ⟨_, h⟩ := start (P := P) ⟨r, s⟩ g f b.tuned.nonneg' k
  exact h.finish c b k m g

end Indicial
end

/-!
# Dilation equations at the AF end

One-dimensional estimates used in the Poisson improvement.
Spectral label `l ≥ 0` has cost `m` when `l+1` has exact price `-m`.
Inverting both Euler factors *gains* price `2m`. No losses on the
non-resonant side.

We can work from the derivative laws themselves, not estimating any
large powers of the radial variable (the exponent in the homogeneous
solution can be a zoom integer). Instead, apply a maximum principle
with weights of standard power growth.
-/

section
namespace Dilation

open ZoomCalc Set

variable [Zoom]

/-! ## An interval maximum principle -/

def Exit (a x y : K) : Prop := (0 < a ∧ x ≤ y) ∨ (a < 0 ∧ y ≤ x)

variable {a x y : K}

lemma tiny {z : K} (zp : 0 < z) (d : ℝ) :
    ∃ t : K, 0 < t ∧ t ≤ z ∧ Price d t :=
  ⟨min z (mon d), lt_min zp (mon_pos _), min_le_left ..,
    (Price.mon d).of_le (le_min zp.le (mon_pos _).le) (min_le_right ..)⟩

lemma Exit.move (h : Exit a x y) {z} (hz : z ∈ uIcc x y) (n : z ≠ y) (p : 0 < z) (d : ℝ) :
    ∃ t : K, 0 < t*a ∧ z + t*z ∈ uIcc x y ∧ Price d t := by
  rcases h with ⟨ap, g⟩|⟨an, g⟩
  · rw [uIcc_of_le g] at hz ⊢
    obtain ⟨t, u, v, w⟩ := tiny (div_pos (sub_pos.mpr (hz.2.lt_of_ne n)) p) d
    exact ⟨t, mul_pos u ap,
      ⟨hz.1.trans (le_add_of_nonneg_right (mul_nonneg u.le p.le)),
        by linarith only [(le_div_iff₀ p).mp v]⟩, w⟩
  · rw [uIcc_of_ge g] at hz ⊢
    obtain ⟨t, u, v, w⟩ := tiny (div_pos (sub_pos.mpr (hz.1.lt_of_ne n.symm)) p) d
    refine ⟨-t, mul_pos_of_neg_of_neg (neg_neg_of_pos u) an, ⟨?_, ?_⟩, w.neg⟩
    · linarith only [(le_div_iff₀ p).mp v]
    · linarith only [hz.2, mul_pos u p]

section

variable [IntegrationTheory] [GenericTheory] {m p : ℝ}

-- Scalar maximum: at a positive maximum, test the derivative
-- relation using a tiny displacement toward the exit.

lemma positive {f g : K → K} (e : Exit a x y)
    (xp : 0 < x) (yp : 0 < y) (k : Low (-m) a)
    (l : LiftsOn f (uIcc x y))
    (h : ∀ z ∈ uIcc x y, HasDifZ f z z (a * f z + g z))
    (b : ∀ z ∈ uIcc x y, Price (p-m) (g z))
    (s : Price p (f y)) (n : 0 ≤ f x) :
    Price p (f x) := by
  have c : CompactZ (uIcc x y) := by
    rw [← boxZ_set_k]
    exact (boxZ x y).compact_set
  obtain ⟨z, hz, u⟩ := c.exists_isMaxOn ⟨_, left_mem_uIcc⟩ l
  have fx : f x ≤ f z := u left_mem_uIcc
  by_cases r : z = y
  · subst z; exact s.of_le n fx
  obtain ⟨d, j⟩ := h z hz (p-m)
  obtain ⟨t, ta, zt, pt⟩ := e.move hz r ((lt_min xp yp).trans_le hz.1) d
  let v := (f (z + t*z) - f z)/t
  have w : Price (p-m) (v - (a*f z + g z)) := by
    unfold v; rw [div_eq_inv_mul]
    exact j t pt (left_ne_zero_of_mul ta.ne')
  have D : Price p (f z - v/a) := by
    have P := (((w.add (b z hz)).neg).div k).mono (by linarith only : p ≤ _)
    convert P using 1
    field_simp [k.ne_zero]
    ring
  suffices v/a ≤ 0 from D.of_le n (by linarith only [fx, this])
  rw [show v/a = (f (z+t*z)-f z)/(t*a) from div_div _ _ _]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (u zt)) ta.le

lemma scalar {f g : K → K} (e : Exit a x y)
    (xp : 0 < x) (yp : 0 < y) (k : Low (-m) a)
    (l : LiftsOn f (uIcc x y))
    (h : ∀ z ∈ uIcc x y, HasDifZ f z z (a * f z + g z))
    (b : ∀ z ∈ uIcc x y, Price (p-m) (g z))
    (s : Price p (f y)) :
    Price p (f x) := by
  by_cases d : 0 ≤ f x
  · exact positive e xp yp k l h b s d
  have v : Price p (- f x) :=
    positive (f := fun z => -f z) (g := fun z => -g z) e xp yp k l.neg
      (fun z hz => (h z hz).neg.congr_value (by ring))
      (fun z hz => (b z hz).neg) s.neg (by linarith only [d])
  simpa using v.neg

end

variable {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]
  {m p : ℝ}

lemma max_principle [IntegrationTheory] [GenericTheory]
    {f g : K → E} (e : Exit a x y)
    (xp : 0 < x) (yp : 0 < y) (k : Low (-m) a)
    (l : LiftsOn f (uIcc x y))
    (h : ∀ z ∈ uIcc x y, HasDifZ f z z (a • f z + g z))
    (b : ∀ z ∈ uIcc x y, Price (p-m) (g z))
    (s : Price p (f y)) : Price p (f x) := by
  refine Cart.price_iff.mpr fun i => ?_
  let L := (LinearMap.proj i).comp Cart.coord.toLinearMap
  refine scalar (f := fun z => L (f z)) (g := fun z => L (g z))
    e xp yp k (l.linear L) ?_ (fun z hz => Cart.price_iff.mp (b z hz) i)
    (Cart.price_iff.mp s i)
  intro z hz q
  obtain ⟨d, j⟩ := h z hz q
  refine ⟨d, fun t ht n => ?_⟩
  rw [← smul_eq_mul, ← map_smul, ← map_add, ← map_sub, ← map_smul, ← map_sub]
  exact Cart.price_iff.mp (j t ht n) i

/-! ### Quarter weights -/

def weight (N : ℤ) (x : K) := x.sqrt.sqrt ^ N.toNat

lemma weight_price {N : ℤ} (h : 0 ≤ N) (xp : 0 < x) (b : ExactPrice p x) :
    ExactPrice (N/4*p) (weight N x) := by
  have eq : (N.toNat:ℝ) = N := by exact_mod_cast Int.toNat_of_nonneg h
  rw [show (N:ℝ)/4*p = N.toNat*(p/2/2) by rw [eq]; ring]
  exact ((b.sqrt xp.le).sqrt (K.sqrt_nonneg _)).pow _

lemma root_dif [ElemTheory] (xp : 0 < x) :
    HasDifZ K.sqrt x x (x.sqrt/2) := by
  have r := (K.sqrt_pos.mpr xp).ne'
  exact (hasDifZ_sqrt xp x).congr_value (by
    field_simp; linear_combination -K.sq_sqrt xp.le)

lemma weight_dif [ElemTheory] {N : ℤ} (h : 0 ≤ N) (xp : 0 < x) :
    HasDifZ (weight N) x x (N/4 * weight N x) := by
  have r := K.sqrt_pos.mpr xp
  have d : HasDifZ (fun y : K => y.sqrt.sqrt) x x (x.sqrt.sqrt/4) :=
    ((root_dif xp).sqrt r).congr_value (by
      have t := (K.sqrt_pos.mpr r).ne'
      field_simp; linear_combination -4*K.sq_sqrt r.le)
  unfold weight
  refine (d.pow _).congr_value ?_
  rw [← show (N.toNat:K) = N by exact_mod_cast Int.toNat_of_nonneg h]
  cases N.toNat with
  | zero => simp
  | succ _ => rw [pow_succ, Nat.succ_sub_one]; ring

/-! ### Price levels -/

structure Level (τ : ℝ) (x : K) (t : ℝ) : Prop where
  pos : 0 < x
  depth : 0 < t
  price : ExactPrice (-(τ+t)) x

variable {τ t u : ℝ}

def tail (τ : ℝ) : Set K := {x | ∃ t, Level τ x t}

lemma Level.mem (h : Level τ x t) : x ∈ tail τ := ⟨_, h⟩

lemma Level.exists (τ : ℝ) (h : 0 < t) : ∃ x, Level τ x t :=
  ⟨mon _, mon_pos _, h, ExactPrice.mon _⟩

lemma Level.mono (h : Level τ x t) (g : Level τ y u) (e : x ≤ y) : t ≤ u := by
  have := (g.price.price.of_le h.pos.le e).le h.price.low
  linarith only [this]

lemma Level.le (h : Level τ x t) (g : Level τ y u) (e : t < u) : x ≤ y :=
  le_of_not_ge fun z => (g.mono h z).not_gt e

lemma Level.above (h : Level τ x t) (e : x ≤ y) : y ∈ tail τ := by
  have p := h.pos.trans_le e
  obtain ⟨u, g⟩ := exists_exact p.ne'
  have := (g.price.of_le h.pos.le e).le h.price.low
  refine ⟨-u-τ, p, by linarith only [this, h.depth], ?_⟩
  rwa [show -(τ+(-u-τ)) = u by ring]

lemma Level.between (h : Level τ x t) (g : Level τ y u) : uIcc x y ⊆ tail τ :=
  fun _ z => (min_le_iff.mp z.1).elim h.above g.above

/-! ### A first-order inhomogeneous mode -/

structure Equation (τ : ℝ) (a : K) (g f : K → E) : Prop where
  lifts : LiftsOn f (tail τ)
  dif : ∀ x ∈ tail τ, HasDifZ f x x (a • f x + g x)

def Rate (τ p d : ℝ) (g : K → E) : Prop :=
  ∀ x t, Level τ x t → Price (p+d*t) (g x)

variable {g f : K → E} {N : ℤ} {q d b : ℝ}

/-- To estimate in the range of a decay rate, use weights of the form
r^(N/4) and apply the same maximum principle. -/
lemma Equation.weighted [IntegrationTheory] [GenericTheory] [ElemTheory]
    (eq : Equation τ a g f) (r : Rate τ q d g) (hx : Level τ x t) (hy : Level τ y u)
    (n : 0 ≤ N) (k : Low (-m) (a + N/4)) (e : Exit (a + N/4) x y)
    (bound : ∀ z ∈ uIcc x y, ∀ v, Level τ z v →
      p ≤ q+d*v + m + N/4*(t-v))
    (data : Price (p + N/4*(u-t)) (f y)) :
    Price p (f x) := by
  have s := hx.between hy
  have wx := weight_price n hx.pos hx.price
  have l : LiftsOn (weight N) (uIcc x y) := LiftsOn.id.sqrt.sqrt.pow _
  have B : Price (p + N/4*(-(τ+t))) (weight N x • f x) := by
    refine max_principle (f := fun z => weight N z • f z)
      (g := fun z => weight N z • g z)
      e hx.pos hy.pos k (l.smul (eq.lifts.mono s)) ?_ ?_ ?_
    · intro z hz
      obtain ⟨_, h⟩ := s hz
      exact ((weight_dif n h.pos).smul (eq.dif z h.mem)).congr_value (by
        rw [mul_smul, smul_add, smul_comm _ a, add_smul]
        abel)
    · intro z hz
      obtain ⟨v, h⟩ := s hz
      exact ((weight_price n h.pos h.price).price.smul (r z v h)).mono
        (by linarith only [bound z hz v h])
    · exact ((weight_price n hy.pos hy.price).price.smul data).mono (by linarith only)
  have c := wx.low.inv.smul B
  rw [inv_smul_smul₀ wx.ne_zero] at c
  exact c.mono (by linarith only)

section

variable [IntegrationTheory] [GenericTheory] [ElemTheory] {c : ℝ}

/-- Outward gain, using the weak rate to exclude a homogeneous solution. -/
lemma Equation.outward
    (eq : Equation τ a g f) (r : Rate τ q d g) (w : Rate τ b c f)
    (n : 0 ≤ N) (k : Low (-m) (a + N/4)) (e : 0 < a + N/4)
    (dc : N/4 < c) (dd : N/4 ≤ d) :
    Rate τ (q+m) d f := by
  intro x t hx
  obtain ⟨u, h⟩ := exists_gt (max t ((q+m+(d-N/4)*t-b)/(c-N/4)))
  obtain ⟨tu, h⟩ := max_lt_iff.mp h
  obtain ⟨y, hy⟩ := Level.exists τ (hx.depth.trans tu)
  have xy := hx.le hy tu
  refine eq.weighted r hx hy n k (.inl ⟨e, xy⟩) ?_ ((w y u hy).mono ?_)
  · rw [uIcc_of_le xy]
    intro z hz v hv
    linarith only [mul_nonneg (sub_nonneg.mpr dd) (sub_nonneg.mpr (hx.mono hv hz.1))]
  · linarith only [(div_lt_iff₀ (sub_pos.mpr dc)).mp h]

/-- Inward gain, if weight makes up any initial loss. -/
lemma Equation.inward
    (eq : Equation τ a g f) (r : Rate τ q d g) (w : Rate τ b c f)
    (n : 0 ≤ N) (k : Low (-m) (a + N/4)) (e : a + N/4 < 0)
    (dc : c < N/4) (dd : d ≤ N/4)
    (hx : Level τ x t) (gain : q + m + (d-N/4)*t < b) :
    Price (q+m+d*t) (f x) := by
  obtain ⟨u, h, g⟩ := exists_between (lt_min hx.depth
    (div_pos (sub_pos.mpr gain) (sub_pos.mpr dc)))
  obtain ⟨tu, g⟩ := lt_min_iff.mp g
  obtain ⟨y, hy⟩ := Level.exists τ h
  have xy := hy.le hx tu
  refine eq.weighted r hx hy n k (.inr ⟨e, xy⟩) ?_ ((w y u hy).mono ?_)
  · rw [uIcc_of_ge xy]
    intro z hz v hv
    linarith only [mul_nonneg (sub_nonneg.mpr dd) (sub_nonneg.mpr (hv.mono hx hz.2))]
  · linarith only [(lt_div_iff₀ (sub_pos.mpr dc)).mp g]

end

/-! ## Application to spherical modes -/

/-- Parameter k = spectral label plus one. -/
structure Frequency (k : K) (m : ℝ) : Prop where
  one : 1 ≤ k
  int : IntK k
  cost : ExactPrice (-m) k

variable {k : K} {n : ℤ}

lemma Frequency.nonneg (h : Frequency k m) : 0 ≤ m := by
  have := (h.cost.price.of_le zero_le_one h.one).le ExactPrice.one.low
  linarith only [this]

lemma Frequency.prev (h : Frequency k m) : Price (-m) (k-1) :=
  h.cost.price.sub (Price.one.mono (by linarith only [h.nonneg]))

lemma Frequency.cost_zero (h : Frequency k m) (e : k ≤ n) : m = 0 := by
  have p := (Price.intCast n).of_le (zero_le_one.trans h.one) e
  linarith only [p.le h.cost.low, h.nonneg]

lemma Frequency.integer (n : ℤ) (h : 1 ≤ n) : Frequency n 0 := by
  have i : 1 ≤ (n:K) := by exact_mod_cast h
  exact ⟨i, .intCast n, by
    rw [neg_zero]
    exact ⟨.intCast n, ExactPrice.one.low.of_abs_le (by simpa using i.trans (le_abs_self _))⟩⟩

lemma low_pos (h : Frequency k m) (d : k/4 ≤ a) : Low (-m) a ∧ 0 < a := by
  have c : Price 0 (4:K) := Price.ofNat 4
  have b := h.cost.low.div c (by norm_num)
  rw [sub_zero] at b
  have p : 0 < k/4 := by linarith only [h.one]
  exact ⟨b.of_abs_le (by rw [abs_of_pos p]; exact d.trans (le_abs_self _)), p.trans_le d⟩

lemma low_quarter (d : 1/4 ≤ a) : Low (-0) a ∧ 0 < a :=
  low_pos (Frequency.integer 1 le_rfl) (by simpa using d)

section

variable [IntegrationTheory] [GenericTheory] [ElemTheory]

/-- First factor, applied to `f = (Euler + k) y`. -/
lemma first (h : Frequency k m) (hn : 1 ≤ n)
    (eq : Equation τ (k-1) g f)
    (r : Rate τ (q-m) (n+0.5) g)
    (w : Rate τ b (n-0.5) f) : Rate τ q (n+0.5) f := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨l, e⟩ := low_pos (a := k-1+(1:ℤ)/4) h (by push_cast; linarith only [h.one])
  simpa only [sub_add_cancel] using eq.outward r w (N := 1) (by decide) l e
    (by push_cast; linarith only [hn]) (by push_cast; linarith only [hn])

/-- Second factor, nonresonant frequencies. -/
lemma second (h : Frequency k m) (hn : 1 ≤ n) (ne : k ≠ n)
    (eq : Equation τ (-k) g f)
    (r : Rate τ q (n+0.5) g)
    (w : Rate τ (q-m) (n-0.5) f) : Rate τ (q+m) (n+0.5) f := by
  -- k < n: use weight n-3/4, leaving a positive gap on both
  -- the decay and the frequency side. k > n with cost zero:
  -- inward, weight n+3/4. k of positive cost is larger
  -- than any standard integer, so at any given radius x we
  -- may use a still larger weight to suppress the slow-rate
  -- data near the inner end (even overcoming the 2m deficit).
  rcases lt_or_gt_of_ne ne with d | d
  · obtain rfl := h.cost_zero d.le
    obtain ⟨l, e⟩ := low_quarter (a := -k+(4*n-3 : ℤ)/4)
      (by push_cast; linarith only [h.int.add_one_le (.intCast n) d])
    exact eq.outward r w (by omega) l e (by push_cast; linarith only) (by push_cast; linarith only)
  intro x t hx
  by_cases cost : m = 0
  · subst m
    obtain ⟨l, e⟩ := low_quarter (a := -(-k+(4*n+3 : ℤ)/4))
      (by push_cast; linarith only [(IntK.intCast n).add_one_le h.int d])
    exact eq.inward r w (N := 4*n+3) (by omega) (by simpa using l.neg) (by linarith only [e])
      (by push_cast; linarith only) (by push_cast; linarith only) hx
      (by push_cast; linarith only [hx.depth])
  obtain ⟨N, j⟩ := exists_int_gt (max (4*n+2:ℝ) (4*n+2+8*m/t))
  obtain ⟨j, p⟩ := max_lt_iff.mp j
  have n' : 0 ≤ N := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact_mod_cast (show (0:ℝ) ≤ N by linarith only [this, j])
  have u : (N:K) < k := lt_of_not_ge fun a => cost (h.cost_zero a)
  obtain ⟨l, e⟩ := low_pos (a := -(-k+N/4)) h (by linarith only [h.one, u])
  exact eq.inward r w n' (by simpa using l.neg) (by linarith only [e])
    (by linarith only [j]) (by linarith only [j]) hx
    (by linarith only [(div_lt_iff₀ hx.depth).mp (lt_sub_iff_add_lt'.mpr p)])

end

/-! ### Resonance -/

lemma zpow_nat (n : ℤ) (h : 0 ≤ n) (x : K) : x ^ n = x ^ n.toNat := by
  rw [← zpow_natCast, Int.toNat_of_nonneg h]

lemma power_dif (x : K) (hn : 0 ≤ n) :
    HasDifZ (fun x => x ^ n) x x (n * x ^ n) := by
  simp only [zpow_nat _ hn]
  rw [← show (n.toNat:K) = n by exact_mod_cast Int.toNat_of_nonneg hn]
  refine ((HasDifZ.id (x := x) (v := x)).pow _).congr_value ?_
  cases n.toNat with
  | zero => simp
  | succ _ => rw [pow_succ, Nat.succ_sub_one]; ring

lemma power_price (hn : 0 ≤ n) (h : ExactPrice p x) : ExactPrice (n*p) (x^n) := by
  rw [zpow_nat _ hn, ← show (n.toNat:ℝ) = n by exact_mod_cast Int.toNat_of_nonneg hn]
  exact h.pow _

variable [IntegrationTheory] [GenericTheory] [ElemTheory]

lemma oscillation (hn : 0 ≤ n) (eq : Equation τ (-n) g f)
    (r : Rate τ q (n+0.5) g)
    (hx : Level τ x t) (hy : Level τ y u) (xy : x ≤ y) :
    Price (q-n*τ+0.5*t) (x^n • f x - y^n • f y) := by
  have e : Equation τ 0 (fun x => x^n • g x) (fun x => x^n • f x - y^n • f y) := by
    constructor
    · simp only [zpow_nat _ hn]
      exact ((LiftsOn.id.pow _).smul eq.lifts).sub (.const _)
    · intro z h
      refine (((power_dif z hn).smul (eq.dif z h)).sub (.const _)).congr_value ?_
      rw [zero_smul, zero_add, sub_zero, smul_add, neg_smul, smul_neg, ← mul_smul,
        mul_comm, ← add_assoc, add_neg_cancel, zero_add]
  have b : Rate τ (q-n*τ) 0.5 (fun x => x^n • g x) := fun z t h =>
    ((power_price hn h.price).price.smul (r z t h)).mono (by linarith only)
  obtain ⟨l, d⟩ := low_quarter (a := 0+(1:ℤ)/4) (by norm_num)
  refine e.weighted b hx hy (by decide) l (.inl ⟨d, xy⟩) ?_ ?_
  · rw [uIcc_of_le xy]
    intro z hz v h
    push_cast; linarith only [hx.mono h hz.1]
  · simp only [sub_self]
    exact Price.zero

open Filter

/-- At resonance: the oscillation estimate for r^n times the
function gives convergence at an explicit rate. To get the
bound on the limiting coefficient itself, use the rate for
arbitrarily small positive depth. -/
lemma resonant (hn : 0 ≤ n) (eq : Equation τ (-n) g f)
    (r : Rate τ q (n+0.5) g) (w : Rate τ q (n-0.5) f) :
    ∃ c : E, Price (q-n*τ) c ∧
      ∀ x t, Level τ x t → Price (q-n*τ+0.5*t) (x^n • f x - c) := by
  choose y h using fun i : ℕ => Level.exists τ (show 0 < (i:ℝ)+1 by positivity)
  let F (x) := x^n • f x
  have late (x t) (hx : Level τ x t) :
      ∀ᶠ i in atTop, Price (q-n*τ+0.5*t) (F x - F (y i)) := by
    obtain ⟨j, b⟩ := exists_nat_gt t
    refine (eventually_ge_atTop j).mono fun i hi =>
      oscillation hn eq r hx (h i) (hx.le (h i) ?_)
    have : (j:ℝ) ≤ i := by exact_mod_cast hi
    linarith only [this, b]
  have k : PriceCauchy (fun i => F (y i)) := by
    intro p
    obtain ⟨j, b⟩ := exists_nat_gt (2*(p-(q-n*τ)))
    obtain ⟨m, l⟩ := eventually_atTop.mp (late _ _ (h j))
    refine ⟨m, fun i hi u hu => ?_⟩
    change Price p (F (y i) - F (y u))
    rw [show F (y i) - F (y u) = (F (y j)-F (y u)) - (F (y j)-F (y i)) by abel]
    exact ((l u hu).sub (l i hi)).mono (by linarith only [b])
  obtain ⟨c, d⟩ := k.complete
  have z (x t) (hx : Level τ x t) : Price (q-n*τ+0.5*t) (F x - c) := by
    obtain ⟨i, u, v⟩ := ((late x t hx).and (d (q-n*τ+0.5*t))).exists
    simpa using u.add v
  refine ⟨c, Price.close fun p hp => ?_, z⟩
  obtain ⟨x, hx⟩ := Level.exists τ (sub_pos.mpr hp)
  have g : Price p (F x) :=
    ((power_price hn hx.price).price.smul (w _ _ hx)).mono (by linarith only [hp])
  rw [← sub_sub_self (F x) c]
  exact g.sub ((z _ _ hx).mono (by linarith only [hp]))

end Dilation
end

/-!
# Poisson improvement

Resolve angularly, obtaining second-order dilation equations along each
ray. At frequency cost m, projecting costs m, solving gains 2m. Thus
we can afford reconstruction. This proves the improvement (by a full
power) and so completes the AF expansion theorem.
-/

section
namespace Indicial

open ZoomCalc SS.Dilation
open KS2 (project)

variable [Zoom] {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]

/-! ## Weights for reconstruction -/

namespace Sum

def cut (d : ℝ) (x : K) := max 0 (min 1 (2-mon d * |x|))

lemma price_cut (d x) : Price 0 (cut d x) :=
  Price.one.of_le (le_max_left ..) (max_le zero_le_one (min_le_left ..))

lemma price_radius {d x} (h : cut d x ≠ 0) : Price (-d) x := by
  have e : mon d * |x| ≤ 2 := by
    by_contra! v
    exact h (max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr v.le)))
  have z : Price (-d) (2 / mon d) := by
    simpa using (Price.ofNat (A := K) 2).div (ExactPrice.mon d).low
  exact z.of_abs_le (((le_div_iff₀' (mon_pos d)).mpr e).trans (le_abs_self _))

lemma low_radius {d x} (h : cut d x ≠ 1) : Low (-d) x := by
  have e : 1 ≤ mon d * |x| := by
    by_contra! v
    exact h (by rw [cut, min_eq_left (by linarith only [v]), max_eq_right zero_le_one])
  have z : Low (-d) (1 / mon d) := by
    simpa using (ExactPrice.one.div (ExactPrice.mon d)).low
  exact z.of_abs_le (by
    rw [abs_of_pos (one_div_pos.mpr (mon_pos d))]
    exact (div_le_iff₀' (mon_pos d)).mpr e)

variable [IntegrationTheory] {f : K → E} {q d : ℝ}

lemma easy (hd : 0 ≤ d) (l : LiftsOn f gridZ.set) (p : ∀ x, Price q (f x))
    (s : ∀ x, f x ≠ 0 → Price (-d) x) :
    Price (q-d) (integralZ gridZ f) := by
  have h := price_gridZ l (fun x _ => p x) (fun x _ => s x)
  have c : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp
  simpa only [c, Nat.cast_one, one_mul, min_eq_left (neg_nonpos.mpr hd), sub_eq_add_neg] using h

/-- Spend grid mass price on successive shells, splitting into
two liftable pieces. Outer shell costs (n+1)d but integrand gains
nd; inner piece is handled inductively. Total loss d, to be sent
to zero. -/
lemma gain (hd : 0 ≤ d) (l : LiftsOn f gridZ.set) (p : ∀ x, Price q (f x))
    (w : ∀ x a, Low (-a) x → Price (q+a) (f x))
    (n : ℕ) (s : ∀ x, f x ≠ 0 → Price (-(n*d)) x) :
    Price (q-d) (integralZ gridZ f) := by
  induction n generalizing f with
  | zero =>
    exact easy hd l p (fun x h => (s x h).mono (by push_cast; linarith only [hd]))
  | succ n ih =>
    let a := n*d
    let g := fun x => cut a x • f x
    have t : LiftsOn g gridZ.set :=
      ((LiftsOn.const 0).max ((LiftsOn.const 1).min ((LiftsOn.const 2).sub
        ((LiftsOn.const _).mul LiftsOn.id.abs)))).smul l
    have b (x r) (h : Price r (f x)) : Price r (g x) := by
      simpa only [zero_add] using (price_cut a x).smul h
    rw [← sub_add_cancel (integralZ gridZ f) (integralZ gridZ g), ← integralZ_sub]
    apply Price.add
    · rw [show q-d = q+a-((n+1:ℕ)*d) by unfold a; push_cast; ring]
      refine easy (by positivity) (l.sub t) ?_ ?_
      · intro x
        by_cases h : cut a x = 1
        · simp only [g, h, one_smul, sub_self]
          exact Price.zero
        · have e := w x a (low_radius h)
          exact e.sub (b _ _ e)
      · intro x hx
        exact s x fun e => hx (by simp [g, e])
    · exact ih t (fun x => b _ _ (p x)) (fun x a h => b _ _ (w x a h)) fun x hx =>
        price_radius (d := a) (fun e => hx (by simp [g, e]))

end Sum

local notation "Sp" => KS2.Peter.forTarget E

attribute [local irreducible] KS2.project

lemma reconstruct [IntegrationTheory] [KS2.Peter]
    {f : KS2 → E} {w q} (hw : 0 ≤ w) (r : RegularZ w f Set.univ)
    (x : KS2)
    (p : ∀ l m, Frequency (l+1) m → Price (q+m) (project l f x)) :
    Price q (f x) := by
  obtain ⟨t, h⟩ := ((Sp).regular_iff hw).mp r
  rw [← (Sp).reconstruct ⟨w, r⟩ x]
  have s (l) (e : project l f x ≠ 0) : l ∈ KS2.labels := by
    by_contra v
    rw [(Sp).project_none v] at e
    exact e rfl
  have freq (l) (e : project l f x ≠ 0) : ∃ m, Frequency (l+1) m := by
    obtain ⟨a, b⟩ := s l e
    obtain ⟨d, k⟩ := exists_exact (by linarith only [a] : l+1 ≠ 0)
    exact ⟨-d, by linarith only [a], b.add .one, by simpa⟩
  refine Price.close fun z hz => ?_
  obtain ⟨n, m⟩ := exists_nat_gt (w/(q-z))
  rw [← sub_sub_self q z]
  refine Sum.gain (sub_nonneg.mpr hz.le)
    (((Sp).liftsOn_project t).comp (LiftsOn.id.pair (.const x))
      (fun _ l => ⟨cartInt_k.mp (mem_gridZ_set.mp l), Set.mem_univ _⟩))
    ?_ ?_ n ?_
  · intro l
    by_cases e : project l f x = 0
    · rw [e]; exact Price.zero
    obtain ⟨i, d⟩ := freq l e
    exact (p l i d).mono (by linarith only [d.nonneg])
  · intro l a h
    by_cases e : project l f x = 0
    · rw [e]; exact Price.zero
    obtain ⟨i, d⟩ := freq l e
    have b := d.prev
    rw [add_sub_cancel_right] at b
    exact (p l i d).mono (by linarith only [b.le h])
  · intro l e
    have b : Price (-w) l := by
      by_contra v
      exact e (congrFun (h l (s l e) v) x)
    exact b.mono (by linarith only [(div_lt_iff₀ (sub_pos.mpr hz)).mp m])

/-! ## Spectral components of analytic families -/

section

variable [KS2.Peter] [ArcTheory]

/-- Projected derivative from a common disc. -/
lemma derivative (l : K) (n : KS2) {F : K → KS2 → E}
    {x : K} {p : ℝ}
    (hol : ∀ n, Hol (fun y => F y n) (disc p x))
    (lift : ∀ y ∈ disc p x, Lifts (F y))
    (v : K) (g : KS2 → E)
    (eq : ∀ n, difZ (fun y => F y n) x v = g n)
    (lg : Lifts g) :
    HasDifZ (fun y => project l (F y) n) x v (project l g n) := by
  obtain ⟨q, b⟩ := exists_price v
  let c := mon (p-q)
  have d : Price p (c • v) := by simpa using (Price.mon (p-q)).smul b
  let G (t : K) (n : KS2) := slopeZ (fun y => F y n) x (c • v) t
  have a : Arc G := by
    intro n
    change Arc (slopeZ _ _ _)
    rw [slopeZ_eq_shiftZ]
    exact ((hol n).line d).shift
  have e (t : K) : t • G t = F (x+t • (c • v)) - F x :=
    funext fun _ => smul_slopeZ ..
  have z : G 0 = c • g := by
    funext n
    dsimp only [G]
    rw [slopeZ_zero, ((hol n).at_disc mem_disc_self).difZ_dir_smul, eq]
    rfl
  have i := lift x mem_disc_self
  have j (t : K) (ht : t ∈ delta) : Lifts (G t) := by
    by_cases h : t = 0
    · rw [h, z]
      exact (LiftsOn.const c).smul lg
    rw [← inv_smul_smul₀ h (G t), e]
    exact (LiftsOn.const _).smul ((lift _ (mapsTo_line_disc x d ht)).sub i)
  let P := fun y => project l (F y) n
  have hp : HolAt P x :=
    ⟨p, fun _ b m => (Sp).arc_project (fun n => hol n b m)
      (fun _ ht => lift _ (m ht)) l n⟩
  have pg : Arc (fun t => project l (G t) n) := (Sp).arc_project a j l n
  have u := (((HasDifZ.id (x := 0) (v := 1)).smul
    ((pg.atZ zero_mem_delta).hasDifZ _)).add (.const (P x)))
  rw [zero_smul, add_zero, one_smul, z, (Sp).project_smul lg, add_zero] at u
  have dz : delta ∈ nhdsZ 0 :=
    ⟨0, fun w h => mem_delta.mpr (by simpa using mem_disc.mp h)⟩
  have eg : (fun t => t • project l (G t) n + P x) =ᶠ[nhdsZ 0]
      (fun t => P (x + t • (c • v))) :=
    Filter.eventually_of_mem dz (fun t ht => by
      have h := (Sp).project_smul (j t ht) l t
      rw [e, (Sp).project_sub (lift _ (mapsTo_line_disc x d ht)) i] at h
      exact eq_sub_iff_add_eq.mp (congrFun h.symm n))
  have k := u.difZ
  rw [difZ_congr eg, difZ_line, hp.difZ_dir_smul] at k
  exact (hp.hasDifZ v).congr_value (smul_right_injective E (mon_pos _).ne' k)

end

/-! ## Slicing -/

open AxK Tip

def pos (T r : K) (n : KS2) := ktx T (r • n.val)

lemma pos_lifts : Lifts (Function.uncurry (pos 0)) :=
  ⟨fun x => tx 0 (x.1 • x.2.val), fun _ _ _ h =>
    Reads.zero.ktx (h.fst.smul h.snd.ksph_val)⟩

lemma radius (T : K) {r} (h : 0 < r) (n) : srad (pos T r n) = r := by
  simp only [pos, srad, ksp_ktx, smul_dotProduct, dotProduct_smul, n.property,
    smul_eq_mul, mul_one, ← sq, K.sqrt_sq h.le]

lemma pos_eq (x : KV 4) :
    pos (x 0) (srad x) (KSph.toSph (ksp x)) = x := by
  have e : srad x • (KSph.toSph (ksp x)).val = ksp x := by
    rw [srad, K.sqrt_eq (krad_nonneg _) (krad_sq (ksp x))]
    exact KSph.krad_smul_toSph _
  rw [pos, e, ktx_ksp]

lemma ang (T : K) {r} (h : 0 < r) (n : KS2) : KSph.toSph (ksp (pos T r n)) = n := by
  have e := pos_eq (pos T r n)
  rw [radius T h] at e
  have d := congrArg ksp e
  rw [pos, ksp_ktx] at d
  exact Subtype.ext (smul_right_injective _ h.ne' (d.trans (ksp_ktx ..)))

variable {w τ q : ℝ} {r t : K} {d : ℝ}

lemma cost_level (h : Level τ r d) (n) : ExactPrice (-(τ+d)) (srad (pos 0 r n)) :=
  (radius 0 h.pos n).symm ▸ h.price

lemma mem_tail (ht : 0 ≤ τ) (h : r ∈ tail τ) (n : KS2) :
    pos 0 r n ∈ extAF w :=
  let ⟨_, k⟩ := h
  EarDevice.deep_mem (cost_level k n) (add_pos_of_nonneg_of_pos ht k.depth)

lemma tail_disc (h : Level τ r d) (hw : 0 ≤ w)
    (e : t ∈ disc (w-(τ+d)) r) : t ∈ tail τ := by
  have g := (mem_disc.mp e).mono (by linarith only [hw] : -(τ+d) ≤ _)
  have z := g.abs_lt h.price.low
  rw [abs_of_pos h.pos] at z
  exact ⟨d, by linarith only [(abs_lt.mp z).1], h.depth, by simpa using h.price.add g⟩

omit [AddCommGroup E] [Module K E] [Prices E] [Cart E] [AddCommGroup R]
  [Module ℝ R] [RepsCart E R] in
lemma slice_lift {u : KV 4 → E} (hu : RegAF w u) (ht : 0 ≤ τ) :
    LiftsOn (fun x => u (pos 0 x.1 x.2)) (tail τ ×ˢ Set.univ) :=
  hu.lifts.comp (pos_lifts.restrict _) (fun _ z => mem_tail ht z.1 _)

def slice (u : KV 4 → E) (r : K) (n : KS2) := u (pos 0 r n)

def mode (k : K) (u : KV 4 → E) (n : KS2) (r : K) :=
  project (k-1) (slice u r) n

variable {u : KV 4 → E}

section
omit [AddCommGroup E] [Module K E] [Prices E] [Cart E] [AddCommGroup R]
  [Module ℝ R] [RepsCart E R]

lemma lift (hu : RegAF w u) (ht : 0 ≤ τ) (hr : r ∈ tail τ) :
    Lifts (slice u r) :=
  (slice_lift hu ht).comp ((LiftsOn.const r).pair LiftsOn.id) fun _ h => ⟨hr, h⟩

variable [AFTheory]

lemma slice_reg (hu : RegAF w u) (ht : 0 ≤ τ) (hr : r ∈ tail τ) :
    RegularZ w (slice u r) Set.univ := by
  refine ⟨by rw [kThick_univ]; exact lift hu ht hr, fun n _ f b m => ?_⟩
  refine hu.hol _ (mem_tail ht hr n) ((Arc.const _).ktx ((Arc.const r).smul b.ksph_val)) ?_
  obtain ⟨d, h⟩ := hr
  rw [discAF_eq (cost_level h n)]
  intro t e
  have a : High w ((f t).val-n.val) := m e
  simp only [mem_disc, pos]
  rw [← ktx_sub, ← smul_sub, sub_zero]
  exact High.zero.ktx ((h.price.price.smul_high a).mono (by linarith only))

lemma slice_hol (hu : RegAF w u) (ht : 0 ≤ τ) (h : Level τ r d) (n) :
    Hol (fun y => slice u y n) (disc (w-(τ+d)) r) := by
  refine fun _ b m => hu.hol _ (mem_tail ht h.mem n)
    ((Arc.const _).ktx (b.smul (.const n.val))) ?_
  rw [discAF_eq (cost_level h n)]
  intro t e
  simp only [mem_disc, pos]
  rw [← ktx_sub, ← sub_smul, sub_zero]
  exact High.zero.ktx (by
    simpa using (mem_disc.mp (m e)).smul_price
      (show Price 0 n.val from n.price_zero))

end

variable [AFTheory]

lemma euler_reg (hu : RegAF w u) (hw : 0 ≤ w) : RegAF w (euler u) := by
  have h (i : Fin 3) : RegAF w (fun x => x i.succ • Cal.D i.succ u x) :=
    RegAF.smul ⟨LiftsOn.id.apply _, fun _ _ _ b _ => b.apply _⟩ (hu.dif hw _)
  unfold euler
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

lemma lap_reg (hu : RegAF w u) (hw : 0 ≤ w) : RegAF w (lap u) := by
  have h (i : Fin 3) : RegAF w (Cal.D i.succ (Cal.D i.succ u)) :=
    (hu.dif hw _).dif hw _
  rw [lap, Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

omit [AFTheory] in
lemma mode_lift [KS2.Peter]
    (hu : RegAF w u) (ht : 0 ≤ τ) {k} (i : IntK k) (n : KS2) :
    LiftsOn (mode k u n) (tail τ) :=
  (Sp).liftsOn_project_param (f := slice u) (slice_lift hu ht)
    |>.comp (LiftsOn.id.pair (.const (k-1, n))) (fun _ hr => ⟨hr, i.sub .one, Set.mem_univ _⟩)

variable [KS2.Peter] [PoissonTheory]

lemma mode_dif [ArcTheory]
    (hu : RegAF w u) (hw : 0 ≤ w) (ht : 0 ≤ τ) (hr : r ∈ tail τ) (k n) :
    HasDifZ (mode k u n) r r (mode k (euler u) n r) := by
  obtain ⟨_, h⟩ := hr
  exact derivative _ _ (slice_hol hu ht h)
    (fun _ e => lift hu ht (tail_disc h hw e)) _ _
    (fun m => euler_radial (hu.holAt (mem_tail ht h.mem m)))
    (lift (euler_reg hu hw) ht h.mem)

lemma mode_lap
    (hu : RegAF w u) (hw : 0 ≤ w) (ht : 0 ≤ τ) (hr : r ∈ tail τ) (k n) :
    r^2 • mode k (lap u) n r =
      mode k (euler (euler u)) n r + mode k (euler u) n r -
      ((k-1)*k) • mode k u n r := by
  let A := slice (lap u) r
  let B := slice (euler (euler u)) r
  let C := slice (euler u) r
  have e : r^2 • A - (B+C) = KS2.lap (slice u r) := by
    ext m
    rw [Pi.sub_apply, Pi.smul_apply]
    have d : r^2 • A m = (B+C) m + KS2.lap (slice u r) m :=
      lap_polar (hu.holAt (mem_tail ht hr m))
    rw [d, add_sub_cancel_left]
  have a : Lifts A := lift (lap_reg hu hw) ht hr
  have b : Lifts B := lift (euler_reg (euler_reg hu hw) hw) ht hr
  have c : Lifts C := lift (euler_reg hu hw) ht hr
  have f := (Sp).project_eigen ⟨_, slice_reg hu ht hr⟩ (k-1)
  have aa : Lifts (r^2 • A) := (LiftsOn.const _).smul a
  have bc : Lifts (B+C) := b.add c
  rw [← e, (Sp).project_sub aa bc, (Sp).project_smul a, (Sp).project_add b c,
    sub_add_cancel, neg_mul, neg_smul] at f
  exact eq_sub_iff_add_eq.mpr (by
    rw [← sub_neg_eq_add, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add']
    exact congrFun f n)

/-! ## The estimates for individual spectral components -/

structure Data (w τ q : ℝ) (n : ℤ) (u : KV 4 → E) : Prop extends Static w u where
  width : 0 ≤ w
  cost : 0 ≤ τ
  pos : 1 ≤ n
  jets : Jets τ q (n-0.5) u
  source : Source τ q (n+0.5) u

variable {k : K} {n : ℤ} {m : ℝ}

def plus (k : K) (u : KV 4 → E) (x : KS2) (r : K) :=
  mode k (euler u) x r + k • mode k u x r

section
omit [AFTheory] [PoissonTheory]

variable (D : Data w τ q n u)

include D

lemma Data.weak (h : Frequency k m) (x : KS2) :
    Rate τ (q-m) (n-0.5) (mode k u x) := by
  intro r d hx
  have p : Price (q+(n-0.5)*((τ+d)-τ)) (slice u r) := fun y =>
    (D.jets _ _ (lt_add_of_pos_right _ hx.depth) (cost_level hx y)).val
  exact ((Sp).price_project h.nonneg h.prev (lift D.reg D.cost hx.mem) p x).mono
    (by linarith only)

end

variable [ArcTheory]

section
variable (D : Data w τ q n u)

include D

omit [PoissonTheory] in
lemma Data.weakPlus (h : Frequency k m) (x : KS2) :
    Rate τ (q-2*m) (n-0.5) (plus k u x) := by
  intro r d hx
  have p : Price (q+(n-0.5)*d) (slice (euler u) r) := by
    intro y
    have a : Price (-(τ+d)) (ktx 0 (r • y.val)) :=
      Price.ktx Price.zero (by
        simpa using hx.price.price.smul (show Price 0 y.val from y.price_zero))
    rw [slice, euler]
    refine Price.sum fun i _ => ?_
    have j := D.jets _ _ (lt_add_of_pos_right _ hx.depth) (cost_level hx y)
    have z : Price 0 (Pi.single i.succ 1 : KV 4) := by
      intro j
      rw [Pi.single_apply]
      split
      · exact Price.one
      · exact Price.zero
    exact ((a.apply i.succ).smul (j.dif z).val).mono (by linarith only)
  have l := lift (euler_reg D.reg D.width) D.cost hx.mem
  exact (((Sp).price_project h.nonneg h.prev l p x).mono
    (by linarith only [h.nonneg])).add
      ((h.cost.price.smul (D.weak h x _ _ hx)).mono (by linarith only))

lemma Data.eq (h : Frequency k m) (x : KS2) :
    Equation τ (-k) (plus k u x) (mode k u x) :=
  ⟨mode_lift D.reg D.cost h.int x, fun r hr => by
    rw [plus, neg_smul, add_comm _ (k • _), ← add_assoc, neg_add_cancel, zero_add]
    exact mode_dif D.reg D.width D.cost hr k x⟩

variable [IntegrationTheory] [GenericTheory] [ElemTheory]

lemma Data.plus_rate (h : Frequency k m) (x : KS2) :
    Rate τ q (n+0.5) (plus k u x) := by
  refine first (g := fun r => r^2 • mode k (lap u) x r) h D.pos
    ⟨(mode_lift (euler_reg D.reg D.width) D.cost h.int x).add
      ((LiftsOn.const _).smul (mode_lift D.reg D.cost h.int x)), ?_⟩ ?_ (D.weakPlus h x)
  · intro r hr
    exact ((mode_dif (euler_reg D.reg D.width) D.width D.cost hr k x).add
      ((mode_dif D.reg D.width D.cost hr k x).const_smul k)).congr_value (by
        rw [mode_lap D.reg D.width D.cost hr, plus, smul_add, ← mul_smul,
          sub_smul, one_smul]; abel)
  · intro r d hx
    have p : Price (q+(n+0.5)*(τ+d-τ)+2*(τ+d)) (slice (lap u) r) :=
      fun y => D.source _ _ (lt_add_of_pos_right _ hx.depth) (cost_level hx y)
    have l := lift (lap_reg D.reg D.width) D.cost hx.mem
    exact ((hx.price.price.pow 2).smul ((Sp).price_project h.nonneg h.prev l p x)).mono
      (by push_cast; linarith only)

lemma Data.off (h : Frequency k m) (ne : k ≠ n) (x : KS2) :
    Rate τ (q+m) (n+0.5) (mode k u x) :=
  second h D.pos ne (D.eq h x) (D.plus_rate h x) (D.weak h x)

lemma Data.central :
    ∃ c : KS2 → E, KS2.HasDegree (n-1) c ∧ Price (q-n*τ) c ∧
      ∀ r d, Level τ r d → ∀ x, Price (q-n*τ+0.5*d) (r^n • mode n u x r - c x) := by
  have g := Frequency.integer n D.pos
  have hn : 0 ≤ n := by linarith only [D.pos]
  choose c a b using fun x =>
    resonant hn (D.eq g x) (D.plus_rate g x) (by simpa using D.weak g x)
  refine ⟨c, ?_, a, fun _ _ h x => b x _ _ h⟩
  have ap (p : ℝ) : ∃ v, KS2.HasDegree (n-1) v ∧ Price p (v-c) := by
    obtain ⟨d, h⟩ := exists_gt (max 0 (2*(p-(q-n*τ))))
    obtain ⟨j, k⟩ := max_lt_iff.mp h
    obtain ⟨r, l⟩ := Level.exists τ j
    have i := lift D.reg D.cost l.mem
    refine ⟨_, (Sp).project_deg ((LiftsOn.const (r^n)).smul i) _, ?_⟩
    change Price p (project _ (r^n • slice u r) - c)
    rw [(Sp).project_smul i]
    exact fun x => (b x _ _ l).mono (by linarith only [k])
  have l : Lifts c := by
    refine LiftsOn.limit fun p => ?_
    obtain ⟨v, e, r⟩ := ap p
    exact ⟨v, e.1, fun x _ => r x⟩
  refine ⟨l, funext fun x => eq_of_price fun p => ?_⟩
  obtain ⟨v, e, r⟩ := ap p
  have s : Lifts (v-c) := e.1.sub l
  have z := (Sp).price_project le_rfl g.prev s r
  rw [(Sp).project_sub e.1 l, e.2, sub_zero] at z
  rw [← sub_sub_sub_cancel_left (c x) (project (n-1) c x) (v x)]
  exact (r x).sub (z x)

end

end Indicial
end

section
namespace Indicial

open ZoomCalc AxK Tip SS.Dilation
open KS2 (project)

variable [Zoom] {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]

variable {n : ℤ} {u : KV 4 → E} {c : KS2 → E} {q w τ : ℝ}

local notation "Sp" => KS2.Peter.forTarget E
attribute [local irreducible] KS2.project

/-! ## Central harmonic -/

def central (n : ℤ) (c : KS2 → E) := Note.make (-n) (fun x _ => c x)

omit [Prices E] [Arcs E] [Cart E] [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R] in
lemma central_pos (t : K) {r} (h : 0 < r) (x : KS2) :
    central n c (pos t r x) = r^(-n) • c x := by
  rw [central, Note.make, radius t h, ang t h]

lemma central_note [KS2.Peter] [EarTheory]
    (hn : 1 ≤ n) (h : KS2.HasDegree (n-1) c) (g : Price q c) :
    Note 0 (-n) (central n c) ∧ InTune (-n) q (central n c) := by
  have r := (Sp).regular le_rfl (Frequency.integer n hn).prev h
  have k : Note.Coeff 0 (fun x _ => c x) :=
    ⟨fun _ => .const _, h.1.comp LiftsOn.id.fst (fun _ z => z.1),
      fun _ _ x => r.hol x trivial, ⟨_, fun x _ _ => g x⟩⟩
  refine ⟨k.note_make le_rfl _, fun x hx => ?_⟩
  rw [central, Note.make, zpow_neg (srad x) (-n),
    inv_smul_smul₀ (zpow_ne_zero _ (ne_of_gt hx))]
  exact g _

lemma central_slice [KS2.Peter] (h : KS2.HasDegree (n-1) c)
    (t : K) {r} (p : 0 < r) :
    KS2.HasDegree (n-1) (fun x => central n c (pos t r x)) := by
  rw [show (fun x => central n c (pos t r x)) = r^(-n) • c from
    funext (central_pos t p)]
  exact ⟨(LiftsOn.const _).smul h.1, by rw [(Sp).project_smul h.1, h.2]⟩

lemma pos_ev {r : K} (p : 0 < r) : ∀ᶠ z in nhdsZ r, 0 < z := by
  obtain ⟨q, h⟩ := exists_low p.ne'
  refine ⟨q, fun z e => ?_⟩
  have a := (mem_disc.mp e).abs_lt h
  rw [abs_of_pos p] at a
  change 0 < z
  linarith only [(abs_lt.mp a).1]

section
variable [EarTheory] [PoissonTheory] [ArcTheory]

omit [EarTheory] [PoissonTheory] [RepsCart E R] [AddCommGroup R] [Module ℝ R] [Reps E R] in
lemma hol_euler {x} (h : HolAt u x) : HolAt (euler u) x := by
  have z (i : Fin 3) : HolAt (fun x => x i.succ • Cal.D i.succ u x) x :=
    (HolAt.id.apply i.succ).smul (h.holAt_difZ_const _)
  unfold euler
  simp only [Fin.sum_univ_three]
  exact ((z 0).add (z 1)).add (z 2)

attribute [local irreducible] euler KS2.lap Tip.lap central difZ

lemma central_harmonic [KS2.Peter]
    (hn : 1 ≤ n) (h : KS2.HasDegree (n-1) c) (g : Note 0 (-n) (central n c)) :
    Harmonic (central n c) := by
  intro y hy
  rw [Pi.zero_apply, ← pos_eq y]
  let r := srad y
  let t := y 0
  let x := KSph.toSph (ksp y)
  have p : 0 < r := hy
  let f := central n c
  let v z := pos t z x
  have a (z) (hz : 0 < z) : HolAt f (v z) :=
    g.holAt _ (show 0 < srad (pos t z x) by rwa [radius t hz])
  have d (z) (hz : 0 < z) :
      HasDifZ (fun z => f (v z)) z z ((-(n:K)) • f (v z)) := by
    have e : (fun z => (z^n)⁻¹ • c x) =ᶠ[nhdsZ z] (fun z => f (v z)) :=
      (pos_ev hz).mono (fun _ b => by simp [f, v, central_pos _ b])
    have u := zpow_ne_zero n hz.ne'
    have b : HasDifZ (fun z => (z^n)⁻¹) z z ((-n : K)*(z^n)⁻¹) :=
      ((power_dif z (by omega)).inv u).congr_value (by field_simp)
    have j := b.smul (HasDifZ.const (c x))
    rw [smul_zero, add_zero, mul_smul] at j
    unfold f v
    rw [central_pos t hz, zpow_neg]
    exact j.congr e
  have j (z) (hz : 0 < z) : euler f (v z) = (-(n:K)) • f (v z) :=
    (euler_radial (a z hz)).symm.trans (d z hz).difZ
  have k : euler (euler f) (v r) = (-(n:K)) • (-(n:K)) • f (v r) :=
    (euler_radial (hol_euler (a r p))).symm.trans
      ((difZ_congr ((pos_ev p).mono j) r).trans ((d r p).const_smul _).difZ)
  have l : (n:K)-1 ∈ KS2.labels :=
    ⟨sub_nonneg.mpr (by exact_mod_cast hn), (IntK.intCast n).sub .one⟩
  have e := ((Sp).deg_iff l |>.mp (central_slice h t p)).2
  change KS2.lap (fun z => f (ktx t (r • z.val))) =
    (-((n:K)-1)*((n:K)-1+1)) • (fun z : KS2 => f (ktx t (r • z.val))) at e
  have lap := lap_polar (a r p)
  rw [e] at lap
  change r^2 • Tip.lap f (v r) = euler (euler f) (v r) + euler f (v r) +
    (-((n:K)-1)*((n:K)-1+1)) • f (v r) at lap
  rw [k, j r p, ← mul_smul, ← add_smul, ← add_smul,
    show (- (n:K)) * (-n) + -n + (-((n:K)-1)*((n:K)-1+1)) = 0 by ring, zero_smul] at lap
  exact (smul_eq_zero.mp lap).resolve_left (by positivity)

end

/-! ## Interior elliptic estimate -/

section

open Ext.Ell SmoothBranching.Reg Ext.Ell.Reg

variable [ArcTheory]

section

omit [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]

lemma dir_bound {x v} (h : HolAt u x)
    (p : ∀ i, Price q (Cal.D i u x)) (b : Price 0 v) :
    Price q (difZ u x v) := by
  rw [show v = ∑ i, v i • (Pi.single i 1 : KV 4) by
    ext; simp [Finset.sum_apply, Pi.single_apply]]
  rw [h.difZ_dir_sum]
  refine Price.sum fun i _ => ?_
  rw [h.difZ_dir_smul]
  simpa only [Cal.D_zoom, zero_add] using (b.apply i).smul (p i)

lemma safe {s x} (h : HolAt u x) (j : JetPrice (-s) q u x) :
    SafeJet 2 s q u x := by
  refine SafeJet.succ h j.val fun v b => ?_
  have g := h.holAt_difZ_const v
  refine SafeJet.succ g (by simpa using dir_bound h j.d b) fun w c =>
    SafeJet.of_val (g.holAt_difZ_const w) (dir_bound g ?_ c)
  intro i
  rw [Cal.D_zoom, h.difZ_comm]
  exact dir_bound (h.holAt_difZ_const _) (fun k => (j.dd k i).mono (by linarith only)) b

end

variable [AFTheory]

omit [ArcTheory] [AddCommGroup R] [Module ℝ R] [RepsCart E R] in
lemma kLap_eq (h : Static w u) (hw : 0 ≤ w) {x} (hx : x ∈ extAF w) :
    kLap 1 u x = lap u x := by
  have e : Cal.D 0 u =ᶠ[nhdsZ x] fun _ => 0 :=
    Filter.eventually_of_mem (extAF_mem hw hx) fun y hy => Principal.time (h.sta y hy)
  rw [kLap_one, Fin.sum_univ_succ, Cal.D_zoom, difZ_congr e, difZ_const,
    zero_add, lap, Finset.sum_apply]

lemma upgrade [KEllTheory] {d}
    (h : Static w u) (hw : 0 ≤ w) (ht : 0 ≤ τ)
    (s : Source τ q d u)
    (b : ∀ x r, τ < r → ExactPrice (-r) (srad x) → Price (q+d*(r-τ)) (u x)) :
    Jets τ q d u := by
  intro x r m e
  have l := ht.trans_lt m
  have hx : x ∈ extAF w := EarDevice.deep_mem e l
  have i : disc (-r) x ⊆ extAF w := fun _ y =>
    EarDevice.deep_mem (EarDevice.cost e y) l
  refine safe (h.reg.holAt hx) (jetPrice_kLap KSPD.one (h.reg.lifts.mono i)
    ⟨w-r, fun _ y => ?_⟩
    (fun _ y => b _ _ m (EarDevice.cost e y))
    (fun _ y => ?_))
  · have g := h.reg.hol _ (i y)
    rwa [discAF_eq (EarDevice.cost e y)] at g
  · rw [kLap_eq h hw (i y)]
    exact (s _ _ m (EarDevice.cost e y)).mono (by linarith only)

end

/-! ## End improvement -/

variable [ArcTheory] [AFTheory] [EarTheory] [PoissonTheory] [KS2.Peter]
  [IntegrationTheory] [GenericTheory] [ElemTheory]

lemma improve [Ext.Ell.KEllTheory] (D : Data w τ q n u) :
    ∃ y, Note 0 (-n) y ∧ Harmonic y ∧ InTune (-n) (q-n*τ) y ∧
      Jets τ q (n+0.5) (u-y) := by
  classical
  obtain ⟨c, h, p, b⟩ := D.central
  let y := central n c
  obtain ⟨a, t⟩ := central_note D.pos h p
  have g := central_harmonic D.pos h a
  have ey : Static w y := ear_static (a.ear ⟨le_rfl, D.width, le_refl _⟩)
  have s := D.toStatic.sub ey
  refine ⟨y, a, g, t, upgrade s D.width D.cost ?_ ?_⟩
  · intro x σ m e
    have hx : x ∈ extAF w := EarDevice.deep_mem e (D.cost.trans_lt m)
    have z : lap y x = 0 := g (srad_pos D.width hx)
    rw [lap_sub (D.reg.holAt hx) (ey.reg.holAt hx), z, sub_zero]
    exact D.source _ _ m e
  intro v σ m e
  have hv : v ∈ extAF w := EarDevice.deep_mem e (D.cost.trans_lt m)
  let r := srad v
  let x := KSph.toSph (ksp v)
  have l : Level τ r (σ-τ) :=
    ⟨srad_pos D.width hv, sub_pos.mpr m, by rw [add_sub_cancel]; exact e⟩
  have eq : pos 0 r x = shiftT (-(v 0)) v := by
    have k := congrArg ksp (pos_eq v)
    rw [pos, ksp_ktx] at k
    rw [shiftT, add_neg_cancel, ← k]
    rfl
  rw [← s.sta v hv (-(v 0)), ← eq]
  refine reconstruct D.width (slice_reg s.reg D.cost l.mem) x (fun k j h' => ?_)
  change Price _ (project _ (slice u r - slice y r) x)
  have yh : KS2.HasDegree (n-1) (slice y r) := central_slice h 0 l.pos
  rw [(Sp).project_sub (lift D.reg D.cost l.mem) yh.1]
  by_cases i : k+1 = n
  · obtain rfl := h'.cost_zero i.le
    have z : slice y r x = (r^n)⁻¹ • c x := by
      rw [slice]; unfold y; rw [central_pos _ l.pos, zpow_neg]
    rw [eq_sub_iff_add_eq.mpr i, yh.2, Pi.sub_apply, z]
    have rp := power_price (n := n) (by linarith only [D.pos]) l.price
    have v := rp.low.inv.smul (b _ _ l x)
    rw [smul_sub, inv_smul_smul₀ rp.ne_zero] at v
    exact v.mono (by linarith only)
  · have z : project k (slice y r) = 0 := by
      rw [(Sp).project_of_deg yh, ite_eq_right (mt eq_sub_iff_add_eq.mp i)]
    rw [z, sub_zero]
    have v := D.off h' i x _ _ l
    rw [mode, add_sub_cancel_right] at v
    exact v.mono (by linarith only)

omit [Zoom]

theorem crossing [Ext.Ell.KEllTheory] : Crossing := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw ht hn s j p
  exact improve ⟨s, hw, ht, hn, j, p⟩

theorem provider [Ext.Ell.KEllTheory] [NoteElliptic] [Neck.NeckTheory]
    [AxK.Theory] [ToolsTheory] [FilterTheory] [TransferTheory] : ExpansionTheory where
  expansion ok a b c := Principal.expansion (result crossing) ok ⟨a, b, c⟩

end Indicial
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.SS.Indicial.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS

module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Extract
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Modes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.LeakagePlus
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef

/-!
# Inner columns — decay and bandwidth

Ordinary far-shape calculus. We allow arbitrary Laurent order for high columns. For the low-column comparison, we use sharper orders and spatial differentiation gain.

We also use the growth bounds to differentiate in longitudinal bands:
re-modulated components have polynomial growth, locally uniform in slow time,
to all derivative orders.

The key argument allowing the Helmholtz solver to return a *single-phase*
answer with the required angular localization. See [V] K3. Our bandwidth
accounting is relative: we can start with arbitrarily small fixed cap fractions.

* `Wire`, `Thin` are bandwidth tests. The calculation `Playing.thin` (and abstract
  `wire_nonlinear`) isolates the new, possibly broad-band contribution to the
  residual column: it's precisely the wave operator on the new column. Thus at
  any harmonic, Helmholtz of the corresponding mode + the (normalized)
  source harmonic is narrow-band. This gives the spectral part of eligibility.
* The calculation requires bandwidth control of earlier columns. To propagate,
  we use vanishing of earlier residuals, the leakage lemma on individual modes,
  and reassembly including derivatives. See `tier`; `Choir` handles derivatives.
* `eligible` is the resulting theorem for actual traces.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
open scoped Extensions.Matrix

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open SmoothBranching.Extensions

open Shop _root_.Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Asymptotics Branching.Stab.Laser.Quart SmoothBranching.Stab.Laser.Quart

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
variable {d d' t : ℝ} {a b : ℤ} {f g : V 4 → E} {z : V 4}

/-- Laurent shape of given order. -/
def Fall (d : ℝ) (a : ℤ) (f : V 4 → E) : Prop :=
  FarShape d (fun z ↦ kap 1 z ^ (-a) • f z)

namespace Fall

lemma of_shape (hf : FarShape d f) : Fall d 0 f := by simpa [Fall] using hf

lemma shape (hf : Fall d 0 f) : FarShape d f := by simpa [Fall] using hf

lemma congr (hf : Fall d a f) (he : ∀ z, slab d z → f z = g z) :
    Fall d a g := fun _ h ↦
  (hf _ h).congr (.of_forall fun z hz ↦ by rw [he z (hz.mono h.le)])

lemma const (c : E) : Fall d 0 (fun _ ↦ c) :=
  of_shape (fun _ _ ↦ .standard _)

lemma zero : Fall d a (fun _ ↦ (0 : E)) := by
  intro d' hd
  simpa using Far.zero (E := E) (d := d') (β := .base)

lemma add (hf : Fall d a f) (hg : Fall d a g) : Fall d a (fun z ↦ f z + g z) := by
  intro d' hd
  simpa [smul_add] using (hf _ hd).add (hg _ hd)

lemma clm (hf : Fall d a f) (L : E →L[ℝ] F) : Fall d a (fun z ↦ L (f z)) := by
  intro d' hd
  simpa using (hf _ hd).map L

lemma neg (hf : Fall d a f) : Fall d a (fun z ↦ - f z) :=
  hf.clm (-ContinuousLinearMap.id ℝ E)

lemma sub (hf : Fall d a f) (hg : Fall d a g) : Fall d a (fun z ↦ f z - g z) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma kap_pow (a : ℤ) : Fall d a (fun z ↦ kap 1 z ^ a) := by
  intro d' hd
  exact (Far.standard 1).congr (.of_forall fun z _ ↦ by
    dsimp only; rw [smul_eq_mul, ← zpow_add₀ (kap_one_pos z).ne', neg_add_cancel, zpow_zero])

lemma smul {r : V 4 → ℝ} (hr : Fall d a r) (hf : Fall d b f) :
    Fall d (a+b) (fun z ↦ r z • f z) := fun _ hd ↦
  ((hr _ hd).smul (hf _ hd)).congr (.of_forall fun z _ ↦ by
    dsimp only
    rw [smul_eq_mul, smul_smul, smul_smul, neg_add, zpow_add₀ (kap_one_pos z).ne',
      mul_right_comm])

lemma mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : V 4 → R}
    (hf : Fall d a f) (hg : Fall d b g) : Fall d (a+b) (fun z ↦ f z * g z) :=
  fun _ hd ↦ ((hf _ hd).mul (hg _ hd)).congr (.of_forall fun z _ ↦ by
    dsimp only
    rw [neg_add, zpow_add₀ (kap_one_pos z).ne', smul_mul_assoc, mul_smul_comm, smul_smul])

lemma weaken (hf : Fall d a f) : Fall d (a+1) f := fun _ hd ↦
  (Far.inv_radius.smul (hf _ hd)).congr (.of_forall fun z _ ↦ by
    rw [neg_add_rev, zpow_add₀ (kap_one_pos z).ne', zpow_neg _ 1, zpow_one, smul_smul])

lemma mono (hf : Fall d a f) (h : a ≤ b) : Fall d b f := by
  induction b, h using Int.leInduction with
  | base => exact hf
  | succ _ _ ih => exact ih.weaken

lemma split (hf : Fall d a f) :
    ∃ v : V 4 → ℝ, ∃ g : V 4 → E, FarShape d v ∧ FarShape d g ∧
      Fall d a (Real.exp ∘ v) ∧ f = (Real.exp ∘ v) • g := by
  let v z := Real.log (kap 1 z) * a
  have eq : Real.exp ∘ v = fun z ↦ kap 1 z ^ a := funext fun z ↦ by
    dsimp only [Function.comp_apply, v]
    rw [← Real.rpow_def_of_pos (kap_one_pos z), Real.rpow_intCast]
  refine ⟨v, _, fun _ _ ↦ Far.log_radius.mul (.standard _), hf, ?_, ?_⟩
  · rw [eq]; exact kap_pow _
  · rw [eq]; funext z
    change _ = kap 1 z ^ a • kap 1 z ^ (-a) • f z
    rw [ smul_smul, ← zpow_add₀ (kap_one_pos z).ne']
    simp

lemma smooth (hf : Fall d a f) (hz : slab d z) : ContDiffAt ℝ ∞ f z := by
  obtain ⟨_, _, hv, hg, -, rfl⟩ := hf.split
  exact (hv.smooth hz).exp.smul (hg.smooth hz)

private lemma pd_aux (hf : Fall d a f) (i : Fin 4) (c : ℤ)
    (h : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : V 4 → G},
      FarShape d g → Fall d c (pd i g)) :
    Fall d (a+c) (pd i f) := by
  obtain ⟨v, g, hv, hg, he, rfl⟩ := hf.split
  refine ((((he.mul (h hv)).smul (.of_shape hg)).mono (add_zero _).le).add
    (he.smul (h hg))).congr fun z hz ↦ ?_
  have vd := (hv.smooth hz).differentiableAt (by simp)
  have ed : DifferentiableAt ℝ (Real.exp ∘ v) z := vd.exp
  rw [pd_smul ed ((hg.smooth hz).differentiableAt (by simp)),
    pd_comp Real.differentiableAt_exp vd,
    (Real.hasDerivAt_exp _).hasFDerivAt.fderiv]
  simp [mul_comm]

lemma deriv (hf : Fall d a f) (i : Fin 4) : Fall d a (pd i f) :=
  (hf.pd_aux i 0 (fun hg ↦ of_shape (hg.pd i))).mono (add_zero _).le

lemma deriv_space (hf : Fall d a f) (i : Fin 3) : Fall d (a-1) (pd i.succ f) :=
  hf.pd_aux _ _ (fun hg _ hd ↦ by simpa using (hg _ hd).pd_space i)

lemma laurent {f : V 4 → ℂ} (hf : Fall d a f) (ht : |t| < d) : Laurent (vSec f t) := by
  constructor
  · exact contDiff_iff_contDiffAt.mpr fun x ↦
      (hf.smooth (z := tx t x) ht).comp x (contDiffAt_const.tx contDiffAt_id)
  let n := a.toNat
  obtain ⟨d', ht', hd⟩ := exists_between ht
  have hs : FarShape d (fun z ↦ kap 1 z ^ (-(n:ℤ)) • f z) :=
    hf.mono (show a ≤ (n:ℤ) by unfold n; omega)
  obtain ⟨k,g,hg⟩ := hs.model hd
  let v : (ℝ × V 3) × ℝ → ℝ × V 4 := fun w ↦ (w.1.1, tx t w.1.2)
  refine ⟨n,k,2,by norm_num,fun w ↦ kap (v w).1 (v w).2 ^ n • g (v w,w.2),
    fun p hp hlo x xl xu ↦ ?_⟩
  have ha : ann p (tx t x) := by
    unfold ann; rw [rz_tx]
    exact ⟨xl.trans_le (le_max_left ..), max_lt xu hlo⟩
  have hm := (mem_farDom (d:=d')).mpr ⟨hp,ha,ht'⟩
  refine ⟨(hg.poly _ hm).const_smul (kap p (tx t x)^n), fun L ↦ ?_, fun h ↦ ?_⟩
  · have hv : ContDiffAt ℝ ∞ v ((p,x),L) :=
      contDiffAt_fst.fst.prodMk (contDiffAt_const.tx contDiffAt_fst.snd)
    exact (((contDiffAt_kap ha.kap_pos).comp (f:=v) _ hv).pow n).smul
      ((hg.smooth _ hm L).comp (f:=fun w ↦ (v w,w.2)) _ (hv.prodMk contDiffAt_snd))
  · dsimp only [v, vSec]
    rw [← hg.rep _ _ hm h, kap_far h, sh_tx, smul_smul, zpow_neg, zpow_natCast,
      div_pow, inv_div, mul_div_cancel₀ _ (pow_pos ha.kap_pos n).ne']

private lemma cont_pw {k : ℕ} {q : ℝ → ℝ} (hq : P1 k q) :
    Continuous (fun p ↦ p * q (Real.log p)) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  by_cases h : p = 0
  · subst p
    rw [← continuousWithinAt_compl_self]
    simp only [ContinuousWithinAt, zero_mul]
    exact (Weak.id.mul hq.weak_log).tendsto
  · exact continuousAt_id.mul (hq.continuous.continuousAt.comp (Real.continuousAt_log h))

lemma bound (hf : Fall d a f) (hd' : d' < d) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, slab d' z → ‖f z‖ ≤ C * kap 1 z ^ ((a : ℝ)+ε) := by
  obtain ⟨r, hd, hr⟩ := exists_between hd'
  obtain ⟨k,g,hg⟩ := FarShape.model hf hr
  let K := {x : ℝ × V 4 | 0 ≤ x.1 ∧ kap x.1 x.2 = 1 ∧ |x.2 0| ≤ d'}
  have sub : K ⊆ farDom r :=
    fun _ hx => ⟨hx.1, ann_of_kap_one hx.1 hx.2.1, hx.2.2.trans_lt hd⟩
  have compact : IsCompact K := by
    refine (isCompact_closedBall 0 (max r 2)).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_eq continuous_kap continuous_const).inter
          (isClosed_le ((continuous_apply 0).comp continuous_snd).abs continuous_const))
    · intro x hx
      simpa [Metric.mem_closedBall] using farDom_norm (sub hx)
  let p (x : ℝ × V 4) := x.1 ^ ε
  let w := fun x ↦ ∑ i ∈ Finset.range (k+1),
    (p x * P1.pw k i (ε⁻¹ * Real.log (p x))) • g (x,i)
  have hp : Continuous p := continuous_fst.rpow_const (fun _ ↦ .inr he.le)
  have cw : ContinuousOn w K := by
    refine continuousOn_finsetSum _ fun i hi ↦ ?_
    have hq := P1.pw_poly (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    exact ((cont_pw (hq.comp (P1.id.const_smul ε⁻¹))).comp hp).continuousOn.smul
      (fun x hx ↦ (((hg.smooth x (sub hx) i).continuousAt).comp (f:=fun x ↦ (x, (i:ℝ)))
        (continuousAt_id.prodMk_nhds tendsto_const_nhds)).continuousWithinAt)
  obtain ⟨C,hC⟩ := compact.exists_bound_of_continuousOn cw
  refine ⟨max C 0, le_max_right .., fun z hz ↦ ?_⟩
  have h := kap_one_pos z
  have h' := inv_pos.mpr h
  let x := ((kap 1 z)⁻¹, sh (kap 1 z)⁻¹ z)
  have hx : x ∈ K := ⟨h'.le, by simpa [x, div_self h.ne'] using kap_div h 1 z, le_of_lt hz⟩
  have weq : w x = p x • g (x,Real.log x.1) := by
    rw [(hg.poly _ (sub hx)).interp, Finset.smul_sum]
    simp only [w, p, Real.log_rpow (show 0 < x.1 from h'), inv_mul_cancel_left₀ he.ne', smul_smul]
  specialize hC x hx
  rw [weq] at hC
  dsimp only [x,p] at hC
  have he' := Real.rpow_pos_of_pos h ((a:ℝ)+ε)
  rw [← hg.rep _ _ (sub hx) h', inv_inv, sh_sh_inv h.ne', smul_smul, Real.inv_rpow h.le,
    zpow_neg, ← mul_inv_rev, ← Real.rpow_intCast, ← Real.rpow_add h,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he'.le), ← div_eq_inv_mul] at hC
  exact (div_le_iff₀ he').mp (le_max_of_le_left hC)

lemma decay (hf : Fall d a f) (ht : |t| < d) : Decay a (vSec f t) := by
  intro ε he
  obtain ⟨d', ht', hd⟩ := exists_between ht
  let r := (a:ℝ) + ε
  obtain ⟨C,hC,h⟩ := hf.bound hd he
  have hc : ContinuousOn (fun x : ℝ ↦ x ^ r) (Set.Icc 1 2) :=
    continuousOn_id.rpow_const (fun _ hx ↦ .inl (one_pos.trans_le hx.1).ne')
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine isBigO_iff.mpr ⟨C*B, ?_⟩
  filter_upwards [rad_far.eventually (eventually_ge_atTop 1)] with x hx
  have hx' := one_pos.trans_le hx
  let z := tx t x
  have hm : kap 1 z / rad x ∈ Set.Icc (1:ℝ) 2 := by
    rw [← rz_tx t x]
    refine ⟨(one_le_div ?_).mpr (rz_le_kap ..), (div_le_iff₀ ?_).mpr ?_⟩
    all_goals try simpa using hx'
    refine (kap_upper zero_le_one (tx t x)).trans ?_
    rw [rz_tx]; linarith only [hx]
  specialize hB _ hm
  have hp := Real.rpow_pos_of_pos hx' r
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hm.1) _),
    Real.div_rpow (kap_nonneg ..) hx'.le] at hB
  rw [Real.norm_of_nonneg hp.le, mul_assoc]
  exact (h z ht').trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp hB) hC)

end Fall

/-- Polynomial growth, locally uniformly in slow time. -/
def Modest (d : ℝ) (f : V 4 → E) : Prop :=
  ∀ d' < d, ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ z, slab d' z → ‖f z‖ ≤ C * kap 1 z ^ n

lemma Fall.modest (hf : Fall d a f) : Modest d f := by
  intro d' hd
  let n := a.toNat
  obtain ⟨C,hC,h⟩ := (hf.mono (show a ≤ (n:ℤ) by unfold n; omega)).bound hd one_pos
  refine ⟨n+1,C,hC,fun z hz ↦ ?_⟩
  simpa [← Real.rpow_natCast] using h z hz

/-- Laurent shape with unspecified order. -/
def Drift (d : ℝ) (f : V 4 → E) := ∃ a, Fall d a f

lemma Fall.drift (hf : Fall d a f) : Drift d f := ⟨_, hf⟩

namespace Drift

lemma const (c : E) : Drift d (fun _ ↦ c) := (Fall.const _).drift

lemma congr (hf : Drift d f) (he : ∀ z, slab d z → f z = g z) :
    Drift d g := hf.imp fun _ h ↦ h.congr he

lemma add (hf : Drift d f) (hg : Drift d g) : Drift d (fun z ↦ f z + g z) := by
  obtain ⟨_,hf⟩ := hf; obtain ⟨_,hg⟩ := hg
  exact ((hf.mono (le_max_left ..)).add (hg.mono (le_max_right ..))).drift

lemma clm (hf : Drift d f) (L : E →L[ℝ] F) : Drift d (fun z ↦ L (f z)) :=
  hf.imp fun _ h ↦ h.clm L

lemma smul {r : V 4 → ℝ} (hr : Drift d r) (hf : Drift d f) :
    Drift d (fun z ↦ r z • f z) := by
  obtain ⟨_,hr⟩ := hr; obtain ⟨_,hf⟩ := hf
  exact (hr.smul hf).drift

lemma mul {f g : V 4 → ℂ} (hf : Drift d f) (hg : Drift d g) :
    Drift d (fun z ↦ f z * g z) := by
  obtain ⟨_,hf⟩ := hf; obtain ⟨_,hg⟩ := hg
  exact (hf.mul hg).drift

lemma sum {ι : Type} {s : Finset ι} {f : ι → V 4 → E}
    (hf : ∀ i ∈ s, Drift d (f i)) : Drift d (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (d:=d) (0 : E)
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    simpa [hi] using hf.1.add (ih hf.2)

lemma deriv (hf : Drift d f) (i : Fin 4) : Drift d (pd i f) :=
  hf.imp fun _ h ↦ h.deriv i

lemma smooth (hf : Drift d f) (hz : slab d z) : ContDiffAt ℝ ∞ f z :=
  hf.elim fun _ h ↦ h.smooth hz

lemma modest (hf : Drift d f) : Modest d f := hf.elim fun _ h ↦ h.modest

lemma inside {f : ℝ → V 4 → E} (hf : BShape d f) (n : ℕ) (L : ℝ) :
    Drift d (Polar.inside n f L) := ⟨n, by simpa [Fall] using hf.inside_high n L⟩

end Drift

/-- Rapid on each ray away from prescribed caps. -/
def Shy (d δ : ℝ) (f : V 4 → E) :=
  ∀ z, slab d z → rz z = 1 → |sp z 2| < 1 - δ → FarFlat f z

namespace Shy

variable {δ : ℝ}

lemma clm (hf : Shy d δ f) (L : E →L[ℝ] F) : Shy d δ (fun z ↦ L (f z)) :=
  fun _ hz h k ↦ FlatAlong.clm (hf _ hz h k) L

omit [NormedSpace ℝ E]

lemma congr (hf : Shy d δ f) (he : ∀ z, slab d z → f z = g z) : Shy d δ g :=
  fun _ hz h k ↦ FlatAlong.congr (hf _ hz h k) (.of_forall fun _ ↦ he _ hz)

lemma zero : Shy d δ (fun _ ↦ (0:E)) := fun _ _ _ _ ↦ FlatAlong.zero

lemma add (hf : Shy d δ f) (hg : Shy d δ g) : Shy d δ (fun z ↦ f z + g z) :=
  fun _ hz h k ↦ FlatAlong.add (hf _ hz h k) (hg _ hz h k)

lemma sum {ι : Type} {s : Finset ι} {f : ι → V 4 → E}
    (hf : ∀ i ∈ s, Shy d δ (f i)) : Shy d δ (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (d:=d) (δ:=δ) (E:=E)
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    simpa [hi] using hf.1.add (ih hf.2)

lemma smul {K : Type} [NormedRing K] [Module K E] [IsBoundedSMul K E]
    (hf : Shy d δ f) {r : V 4 → K} (hr : Modest d r) :
    Shy d δ (fun z ↦ r z • f z) := by
  intro z hz h k m
  obtain ⟨d', hz', hd⟩ := exists_between (show |z 0| < d from hz)
  obtain ⟨n,C,hC,hB⟩ := hr _ hd
  have h' : (fun p ↦ r (sh p⁻¹ z)) =O[𝓝[>] 0] (fun p ↦ (p^n)⁻¹) := by
    refine isBigO_iff.mpr ⟨C*2^n, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 from one_pos)] with p hp
    refine (hB (sh p⁻¹ z) hz').trans ?_
    rw [kap_far hp.1, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hp.1.le _)),
      mul_assoc, ← div_eq_mul_inv, ← div_pow]
    have u : kap p z ≤ 2 := (kap_upper hp.1.le z).trans (by rw [h]; linarith only [hp.2])
    gcongr
    · exact div_nonneg (kap_nonneg ..) hp.1.le
    · exact hp.1.le
  exact (h'.smul (hf z hz h k (n+m))).congr' .rfl (by
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [smul_eq_mul, pow_add, inv_mul_cancel_left₀ (pow_ne_zero _ (show 0 < p from hp).ne')])

lemma mul {f g : V 4 → ℂ} (hg : Shy d δ g) (hf : Drift d f) :
    Shy d δ (fun z ↦ f z * g z) := hg.smul hf.modest

lemma rapid {f : V 4 → ℂ} (hf : Shy d δ f) (ht : |t| < d) : RapidOff δ (vSec f t) := by
  intro x hx hx'
  simpa [FarFlat, sh_tx, vSec] using hf (tx t x) ht (by simpa [rz_tx]) (by simpa)

end Shy

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
lemma Fall.sum {s : Finset ι} {f : ι → V 4 → E}
    (hf : ∀ i ∈ s, Fall d a (f i)) : Fall d a (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (d:=d) (a:=a) (E:=E)
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    simpa [hi] using hf.1.add (ih hf.2)

lemma Fall.pi {f : V 4 → ι → E}
    (hf : ∀ i, Fall d a (fun z ↦ f z i)) : Fall d a f := by
  classical
  refine (Fall.sum (s:=Finset.univ) (fun i _ ↦
    (hf i).clm (.single ℝ (fun _ : ι ↦ E) i))).congr fun z _ ↦ ?_
  funext j; simp [Finset.sum_apply, Pi.single_apply]

lemma Drift.pi {f : V 4 → ι → E}
    (hf : ∀ i, Drift d (fun z ↦ f z i)) : Drift d f := by
  classical
  refine (Drift.sum (s:=Finset.univ) (fun i _ ↦
    (hf i).clm (.single ℝ (fun _ : ι ↦ E) i))).congr fun z _ ↦ ?_
  funext j; simp [Finset.sum_apply, Pi.single_apply]

lemma Shy.pi {δ : ℝ} {f : V 4 → ι → E}
    (hf : ∀ i, Shy d δ (fun z ↦ f z i)) : Shy d δ f := by
  classical
  refine (Shy.sum (s:=Finset.univ) (fun i _ ↦
    (hf i).clm (.single ℝ (fun _ : ι ↦ E) i))).congr fun z _ ↦ ?_
  funext j; simp [Finset.sum_apply, Pi.single_apply]

lemma Drift.csmul {u : V 4 → ℂ} {f : V 4 → ι → ℂ}
    (hu : Drift d u) (hf : Drift d f) : Drift d (fun z ↦ u z • f z) :=
  pi fun i ↦ hu.mul (hf.clm (.proj i))

/-! ## Columns -/

namespace Cove

open Complex SmoothBranching.Stab.Laser.Columns

variable {m n : ℕ} {k : ℤ} {j : Bool} {δ : ℝ}
  {c : Cove} {r : Roll duo}

/-- Unspecified Laurent regularity on primitive columns, after fixing logs. -/
structure Coast (d : ℝ) (r : Roll duo) : Prop where
  mean (j : Bool) (n : ℕ) : Drift d (column r.M j n)
  carrier (j : Bool) (n : ℕ) (θ) : Drift d (fun z ↦ column r.A j n (z,θ))
  phase (j : Bool) (n : ℕ) : Drift d (column r.χ j n)

/-- All carrier columns rapidly decreasing off small caps. -/
def Beyond (d δ : ℝ) (r : Roll duo) : Prop :=
  ∀ j n θ, Shy d δ (fun z ↦ column r.A j n (z,θ))

lemma Beyond.mono (h : Beyond d δ r) {δ' : ℝ} (h' : δ ≤ δ') :
    Beyond d δ' r := fun j n θ z hz hx hx' ↦
  h j n θ z hz hx (hx'.trans_le (sub_le_sub_left h' 1))

lemma Beyond.ring (w : Beyond d δ r) (h : c.Free d m r) :
    Shy d δ (r.ring j n k) := by
  have hb : Shy d δ (fun z ↦ samples m (fun θ ↦ column r.A j n (z,θ))) :=
    Shy.pi fun i ↦ w j n (Trig.node i)
  exact (hb.clm (tuneMap m k)).congr fun _ hz ↦
    (harmon_eq (h.A_trig_col hz) k).symm

namespace Coast

variable (w : Coast d r) (h : c.Free d m r)
include w h

lemma ring : Drift d (r.ring j n k) := by
  have hb : Drift d (fun z ↦ samples m (fun θ ↦ column r.A j n (z,θ))) :=
    Drift.pi fun i ↦ w.carrier j n (Trig.node i)
  exact (hb.clm (tuneMap m k)).congr fun _ hz ↦
    (harmon_eq (h.A_trig_col hz) k).symm

lemma gust : Drift d (r.gust j n k) := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    cases n with
    | zero =>
      cases j
      · exact (Drift.const 1).congr fun _ _ ↦ h.gust_init.symm
      · exact ((w.phase true 0).smul (.const (I*k))).congr fun _ hz ↦ (h.gust_var hz).symm
    | succ n =>
      refine Drift.congr ?_ (fun _ hz ↦ (h.gust_step hz).symm)
      refine Drift.smul (.const _) (Drift.sum fun a ha ↦ Drift.smul (.const _) ?_)
      have lt : a.1 < n+1 := by rw [Finset.mem_antidiagonal] at ha; omega
      have hh (i j) := (w.phase j (a.2+1)).smul
        ((Drift.const (I*k)).mul (ih _ lt (j:=i)))
      cases j
      · exact hh false false
      · exact (hh true false).add (hh false true)

lemma dry : Drift d (r.dry j n k) := by
  by_cases hk : k = 0
  · subst k
    exact ((w.mean j n).clm cVec).congr fun _ hz ↦ (h.dry_mean hz).symm
  refine Drift.congr ?_ (fun _ hz ↦ (h.dry_mode hz hk).symm)
  refine Drift.sum fun a _ ↦ ?_
  have hh (i j) := (w.gust h (k:=k) (n:=a.1) (j:=i)).csmul (w.ring h (k:=k) (n:=a.2) (j:=j))
  cases j
  · exact hh false false
  · exact (hh true false).add (hh false true)

lemma shy (b : Beyond d δ r) (hk : k ≠ 0) : Shy d δ (r.dry j n k) := by
  refine Shy.congr ?_ (fun _ hz ↦ (h.dry_mode hz hk).symm)
  refine Shy.sum fun a _ ↦ ?_
  have hh (i j) := (b.ring h (k:=k) (n:=a.2) (j:=j)).smul
    (w.gust h (k:=k) (n:=a.1) (j:=i)).modest
  cases j
  · exact hh false false
  · exact (hh true false).add (hh false true)

end Coast

end Cove

lemma Fall.radius : Fall d 1 (fun z ↦ kap 1 z) := by simpa using (kap_pow (d:=d) 1)

lemma Fall.inv_kap : Fall d (-1) (fun z ↦ (Polar.kap 1 z)⁻¹) := by
  simpa using (kap_pow (d:=d) (-1))

namespace Cove

variable {m : ℕ} {δ : ℝ} {c : Cove}

/-- Input from cold silence. -/
def Margin (d δ : ℝ) (H : Story) :=
  ∀ θ n L, Shy d δ (inside n (hem H θ) L)

namespace Concert

variable {f : MeanFn} {H D : Story} {K : ℕ} {r : Roll (Panel K)}
  (h : c.Concert d m f H D r)
include h

lemma coast (L) : Coast d (r.slice L) where
  mean j n := (Drift.inside (h.meal j) n L).congr fun _ hz ↦
    (h.col_M h.room hz j (h.meal j) n L).symm
  carrier j n θ := (Fall.inv_kap.drift.smul
    (Drift.inside (h.hem j θ) n L)).congr fun _ hz ↦
      (h.col_A hz j θ (h.hem j θ) n L).symm
  phase j n := (Fall.radius.drift.smul
    (Drift.inside (h.silk j) n L)).congr fun _ hz ↦
      (h.col_χ h.room hz j (h.silk j) n L).symm

lemma beyond (hH : Margin d δ H) (hD : Margin d δ D) (L) :
    Beyond d δ (r.slice L) := by
  intro j n θ
  have hj : Margin d δ (lane j H D) := by cases j; exact hH; exact hD
  exact ((hj θ n L).smul Fall.inv_kap.modest).congr fun _ hz ↦
    (h.col_A hz j θ (h.hem j θ) n L).symm

open SmoothBranching.Stab.Laser.Columns

lemma mean_low (L j) {n} (hn : n < 4) : Fall d 0 (column (r.slice L).M j n) :=
  (Fall.of_shape ((h.meal j).inside_low hn L)).congr fun _ hz ↦
    (h.col_M h.room hz j (h.meal j) n L).symm

lemma phase_low (L j) {n} (hn : n < 4) : Fall d 1 (column (r.slice L).χ j n) :=
  (Fall.radius.smul (Fall.of_shape ((h.silk j).inside_low hn L))).congr fun _ hz ↦
    (h.col_χ h.room hz j (h.silk j) n L).symm

lemma carrier_low (L j) {n} (hn : n < 4) (θ) :
    Fall d (-1) (fun z ↦ column (r.slice L).A j n (z,θ)) :=
  (Fall.inv_kap.smul (Fall.of_shape ((h.hem j θ).inside_low hn L))).congr fun _ hz ↦
    (h.col_A hz j θ (h.hem j θ) n L).symm

lemma ring_low (L j) {n} (hn : n < 4) (k) :
    Fall d (-1) ((r.slice L).ring j n k) := by
  have hb : Fall d (-1) (fun z ↦ samples m (fun θ ↦ column (r.slice L).A j n (z,θ))) :=
    Fall.pi fun i ↦ h.carrier_low L j hn (Trig.node i)
  exact (hb.clm (tuneMap m k)).congr fun _ hz ↦
    (harmon_eq ((h.slice L).A_trig_col hz) k).symm

end Concert

lemma Coast.drift_phase {r : Roll duo} (w : Coast d r) (h : c.Free d m r) :
    Drift d (fun z ↦ innerPhase (sp z)) :=
  (w.phase false 0).congr fun _ _ ↦ by simp [Columns.column, Columns.jetCol_zero, h.χz]

/-! ### Spatial and slow-time derivatives of remodulated modes -/

open Complex

def hum (k : ℤ) (u : V 4 → ℂ) (z : V 4) := chirp k (sp z) * u z

variable {k : ℤ} {u : V 4 → ℂ}

lemma hum_smooth (hp : Drift d (fun z ↦ innerPhase (sp z))) (hu : Drift d u)
    (hz : slab d z) : ContDiffAt ℝ ∞ (hum k u) z :=
  ((contDiff_oscK k).contDiffAt.comp z (hp.smooth hz)).mul (hu.smooth hz)

lemma hum_modest (hu : Drift d u) : Modest d (hum k u) := by
  simpa only [Modest, hum, chirp, norm_mul, norm_oscK, one_mul] using hu.modest

def pulse (k : ℤ) (i : Fin 4) (u : V 4 → ℂ) (z) :=
  I*k*pd i (fun z ↦ innerPhase (sp z)) z * u z + pd i u z

lemma pulse_drift (hp : Drift d (fun z ↦ innerPhase (sp z))) (hu : Drift d u)
    (i : Fin 4) : Drift d (pulse k i u) :=
  (((Drift.const (I*k)).mul ((hp.deriv i).clm ofRealCLM)).mul hu).add (hu.deriv i)

lemma pd_hum (hp : Drift d (fun z ↦ innerPhase (sp z))) (hu : Drift d u)
    (i : Fin 4) (hz : slab d z) :
    pd i (hum k u) z = hum k (pulse k i u) z := by
  have dx := (hp.smooth hz).differentiableAt (by simp)
  have dy := hasDerivAt_oscK k (innerPhase (sp z))
  have du := (hu.smooth hz).differentiableAt (by simp)
  change pd i ((oscK k ∘ (fun z ↦ innerPhase (sp z))) * u) z = _
  rw [pd_mul (dy.differentiableAt.comp z dx) du, pd_comp (x:=z) dy.differentiableAt dx,
    dy.hasFDerivAt.fderiv]
  simp [hum, pulse, chirp, real_smul]
  ring

def croon (k : ℤ) (u : V 4 → ℂ) (x : SiteT) := oscK k x.2 * hum k u x.1

/-- Finite sums of re-modulated components. -/
inductive Carol (d : ℝ) : (SiteT → ℂ) → Prop
  | zero : Carol d (fun _ ↦ 0)
  | note (k : ℤ) {u : V 4 → ℂ}
      (hp : Drift d (fun z ↦ innerPhase (sp z))) (hu : Drift d u) : Carol d (croon k u)
  | add {f g : SiteT → ℂ} (hf : Carol d f) (hg : Carol d g) : Carol d (fun x ↦ f x + g x)
  | congr {f g : SiteT → ℂ} (hf : Carol d f) (he : ∀ x, slab d x.1 → f x = g x) : Carol d g

def north : V 3 := Pi.single (2 : Fin 3) (1 : ℝ)

def rush (s : ℝ) : SiteT := (tx 0 (s • north),s)

lemma rush_slab (x : SiteT) (hx : slab d x.1) (s) : slab d (x + rush s).1 := by
  simpa [slab,rush]

lemma rush_ct : Continuous rush :=
  (((contDiff_const (n:=∞)).tx (contDiff_id.smul contDiff_const)).continuous).prodMk continuous_id

lemma valid_near {x : SiteT} (hx : slab d x.1) :
    ∀ᶠ y in 𝓝 x, slab d y.1 := continuousAt_fst.eventually hx.eventually

namespace Carol

variable {f : SiteT → ℂ} {x : SiteT}

lemma diff (hf : Carol d f) (hx : slab d x.1) : DifferentiableAt ℝ f x := by
  induction hf with
  | zero => exact differentiableAt_const _
  | note k hp hu =>
    exact (((contDiff_oscK (r:=∞) k).comp contDiff_snd).differentiable (by simp) x).mul
      (((hum_smooth hp hu (k:=k) hx).differentiableAt (by simp)).comp x differentiableAt_fst)
  | add _ _ ih ig => exact ih.add ig
  | congr _ he ih =>
    exact ih.congr_of_eventuallyEq ((valid_near hx).mono fun _ hy ↦ (he _ hy).symm)

lemma deriv (hf : Carol d f) (v : SiteT) :
    Carol d (fun x ↦ fderiv ℝ f x v) := by
  induction hf with
  | zero => simpa using zero (d:=d)
  | add hf hg ih ig =>
    exact (ih.add ig).congr fun _ hx ↦ by rw [fderiv_fun_add (hf.diff hx) (hg.diff hx)]; rfl
  | @congr f g _ he ih =>
    refine ih.congr fun x hx ↦ ?_
    have e : f =ᶠ[𝓝 x] g := (valid_near hx).mono fun _ hy ↦ he _ hy
    rw [e.fderiv_eq]
  | @note k u hp hu =>
    refine (note k hp
      (((Drift.const (I*k*v.2)).mul hu).add (Drift.sum (s:=Finset.univ)
        (fun i _ ↦ (Drift.const (v.1 i)).smul (pulse_drift (k:=k) hp hu i))))).congr fun x hx ↦ ?_
    have dh := ((hum_smooth hp hu (k:=k) hx).differentiableAt (by simp)).hasFDerivAt
    have dj := (((hasDerivAt_oscK k x.2).hasFDerivAt.comp x hasFDerivAt_snd).mul
      (dh.comp x hasFDerivAt_fst)).fderiv
    change fderiv ℝ (croon k u) x = _ at dj
    rw [dj]
    simp [fderiv_apply_eq_sum_pd, pd_hum hp hu _ hx, real_smul]
    simp only [croon, hum]
    simp only [mul_left_comm _ (chirp k (sp x.1)), ← Finset.mul_sum]
    ring

lemma growth (hf : Carol d f) (hd : d' < d) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x : SiteT, slab d' x.1 → ‖f x‖ ≤ C * kap 1 x.1 ^ n := by
  induction hf with
  | zero => exact ⟨0, 0, by simp⟩
  | note k _ hu =>
    obtain ⟨n,C,hC,h⟩ := hum_modest (k:=k) hu _ hd
    exact ⟨n,C,hC,fun x hx ↦ by simpa [croon] using h _ hx⟩
  | congr _ he ih =>
    obtain ⟨n,C,hC,h⟩ := ih
    exact ⟨n,C,hC,fun x hx ↦ by rw [← he x (hx.mono hd.le)]; exact h x hx⟩
  | add _ _ ih ig =>
    obtain ⟨n,C,hC,h⟩ := ih
    obtain ⟨m,B,hB,k⟩ := ig
    refine ⟨max n m,C+B,add_nonneg hC hB,fun x hx ↦ ?_⟩
    refine ((norm_add_le ..).trans (add_le_add (h x hx) (k x hx))).trans ?_
    rw [add_mul]
    gcongr <;> simp [le_kap]

lemma bound (hf : Carol d f) (hx : slab d x.1) :
    ∃ (n : ℕ) (C : ℝ), ∀ᶠ y in 𝓝 x, ∀ s, ‖f (y + rush s)‖ ≤ C * (1+|s|)^n := by
  obtain ⟨d',hx',hd⟩ := exists_between (show |x.1 0| < d from hx)
  obtain ⟨n,C,hC,h⟩ := hf.growth hd
  obtain ⟨B,hB⟩ := exists_gt (rz x.1)
  refine ⟨n,C*(B+1+rad north)^n,?_⟩
  filter_upwards [valid_near (x:=x) hx',
    (continuous_rz.comp continuous_fst).continuousAt.eventually_lt_const hB] with y hy hr s
  refine (h _ (rush_slab y hy s)).trans ?_
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (kap_nonneg ..)
    ((kap_upper zero_le_one _).trans ?_) _) hC
  simp only [rz,rush,Prod.fst_add,sp_add,sp_tx]
  refine (add_le_add_left (rad_add_le ..) _).trans ?_
  rw [rad_smul]
  change rad (sp y.1) < B at hr
  have h0 := (rz_nonneg _).trans hB.le
  nlinarith only [hr, rad_nonneg north, abs_nonneg s, h0]

end Carol

structure Choir (d δ : ℝ) (f : SiteT → ℂ) : Prop where
  regular : Carol d f
  band {x} : slab d x.1 → Band1 δ (fun s ↦ f (x + rush s))

namespace Choir

variable {f g : SiteT → ℂ}

lemma congr (hf : Choir d δ f) (he : ∀ x, slab d x.1 → f x = g x) : Choir d δ g where
  regular := hf.regular.congr he
  band {x} hx := by
    have eq : (fun s ↦ f (x + rush s)) = fun s ↦ g (x + rush s) :=
      funext fun s ↦ he _ (rush_slab x hx s)
    rw [← eq]
    exact hf.band hx

variable [BandTheory]

lemma add (hf : Choir d δ f) (hg : Choir d δ g) : Choir d δ (fun x ↦ f x + g x) :=
  ⟨hf.regular.add hg.regular,fun hx ↦ (hf.band hx).add (hg.band hx)⟩

lemma sum {ι : Type} {s : Finset ι} {f : ι → SiteT → ℂ} (hδ : 0 ≤ δ)
    (hf : ∀ i ∈ s, Choir d δ (f i)) : Choir d δ (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨.zero,fun _ ↦ (Band1.const 0).mono hδ⟩
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    simpa [hi] using hf.1.add (ih hf.2)

lemma deriv (hf : Choir d δ f) (v : SiteT) :
    Choir d δ (fun x ↦ fderiv ℝ f x v) := by
  have hg := hf.regular.deriv v
  refine ⟨hg, fun {x} hx ↦ ?_⟩
  let y (h : ℝ) := x + h • v
  have hy : Tendsto y (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).add
      ((tendsto_id (x:=𝓝 (0:ℝ))).smul (tendsto_const_nhds (x:=v)))
  have ev := hy.eventually (valid_near hx)
  obtain ⟨n,C,h⟩ := hg.bound hx
  have e : y 0 = x := by simp [y]
  rw [← e]
  refine Band1.derivative (g:=fun t s ↦ fderiv ℝ f (y t + rush s) v)
    (f:=fun t s ↦ f (y t + rush s)) (ev.mono fun _ ha ↦ hf.band ha) ?_ ?_ (hy.eventually h)
  · refine ev.mono fun t ha s ↦ ?_
    have path : HasDerivAt (fun t ↦ y t + rush s) v t := by
      simpa only [one_smul] using ((((hasDerivAt_id' t).smul_const v).const_add x).add_const (rush s))
    exact (hf.regular.diff (rush_slab _ ha s)).hasFDerivAt.comp_hasDerivAt t path
  · rw [e]
    exact continuous_iff_continuousAt.mpr fun s ↦
      (hg.diff (rush_slab _ hx s)).continuousAt.comp (x:=s)
        (f:=fun s ↦ x + rush s) (continuousAt_const.add rush_ct.continuousAt)

lemma note (hp : Drift d (fun z ↦ innerPhase (sp z))) (hu : Drift d u)
    (hb : ∀ t, |t| < d → ModeBand δ k (vSec (hum k u) t)) :
    Choir d δ (croon k u) where
  regular := Carol.note k hp hu
  band {x} hx := by
    convert (hb _ hx (sp x.1)).const_mul (oscK k x.2) using 1
    funext s
    simp [croon,rush,north,vSec,oscK_add,mul_assoc]
    congr 1
    rw [show x.1 = tx (x.1 0) (sp x.1) by simp]
    rw [← tx_add]; simp

end Choir

end Cove

end

end

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section

open Shop Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Complex SmoothBranching.Stab.Laser.Columns

namespace Cove

local notation "G" => Ten ℝ

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type} {δ ε : ℝ} {m n : ℕ} {k : ℤ} {j : Bool}

/-! ## Band algebra for the nonlinearities -/

def Wire (δ : ℝ) (f : ℝ → E) :=
  ∀ L : E →L[ℝ] ℂ, Band1 δ (fun s ↦ L (f s))

namespace Wire

variable {f g : ℝ → E}

lemma mono (hf : Wire δ f) (h : δ ≤ ε) : Wire ε f :=
  fun L ↦ (hf L).mono h

lemma congr (hf : Wire δ f) (he : ∀ s, f s = g s) : Wire δ g :=
  funext he ▸ hf

lemma clm (hf : Wire δ f) (L : E →L[ℝ] F) : Wire δ (fun s ↦ L (f s)) :=
  fun K ↦ hf (K.comp L)

lemma const_smul (hf : Wire δ f) (c : ℝ) : Wire δ (fun s ↦ c • f s) :=
  hf.clm (c • ContinuousLinearMap.id ℝ E)

variable [BandTheory]

lemma const (hd : 0 ≤ δ) (x : E) : Wire δ (fun _ ↦ x) :=
  fun _ ↦ (Band1.const _).mono hd

lemma real {r : ℝ → ℝ} (hr : Band1 δ (fun s ↦ r s)) : Wire δ r := by
  intro L
  have eq : (fun s ↦ L (r s)) = fun s ↦ L 1 * (r s : ℂ) := funext fun s ↦ by
    rw [mul_comm, ← real_smul, ← map_smul, smul_eq_mul, mul_one]
  rw [eq]; exact hr.const_mul _

lemma id : Wire 0 (fun s ↦ s) := real Band1.id

lemma add (hf : Wire δ f) (hg : Wire δ g) : Wire δ (fun s ↦ f s + g s) := by
  intro L; simp only [map_add]; exact (hf L).add (hg L)

lemma sum {s : Finset ι} {f : ι → ℝ → E} (hd : 0 ≤ δ)
    (hf : ∀ i ∈ s, Wire δ (f i)) : Wire δ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const hd (0 : E)
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    simpa [hi] using hf.1.add (ih hf.2)

lemma prodMk {g : ℝ → F} (hf : Wire δ f) (hg : Wire δ g) :
    Wire δ (fun s ↦ (f s, g s)) :=
  ((hf.clm (.inl ℝ E F)).add (hg.clm (.inr ℝ E F))).congr (by simp)

lemma pi [Fintype ι] {f : ℝ → ι → E} (hd : 0 ≤ δ)
    (hf : ∀ i, Wire δ (fun s ↦ f s i)) : Wire δ f := by
  classical
  refine (sum (s:=Finset.univ) hd (fun i _ ↦
    (hf i).clm (.single ℝ (fun _ : ι ↦ E) i))).congr fun s ↦ ?_
  funext j; simp [Finset.sum_apply, Pi.single_apply]

lemma smul {r : ℝ → ℝ} (hr : Wire ε r) (hf : Wire δ f) :
    Wire (ε+δ) (fun s ↦ r s • f s) := by
  intro L
  simp only [map_smul, real_smul]
  exact (hr ofRealCLM).mul (hf L)

variable [FiniteDimensional ℝ E]

lemma of_apply {u : ℝ → E →L[ℝ] F} (hu : ∀ v, Wire δ (fun s ↦ u s v)) :
    Wire δ u := by
  let b := Module.finBasis ℝ E
  let c := fun i ↦ (b.coord i).toContinuousLinearMap
  refine (sum (s:=Finset.univ) (hu 0 0).nonneg (fun i _ ↦
    (hu (b i)).clm (ContinuousLinearMap.smulRightL ℝ E F (c i)))).congr fun s ↦ ?_
  apply ContinuousLinearMap.ext; intro v
  rw [sum_apply]
  change ∑ i, b.repr v i • u s (b i) = _
  simp only [← map_smul, ← map_sum, b.sum_repr]

lemma apply {u : ℝ → E →L[ℝ] F} (hu : Wire δ u) (hf : Wire ε f) :
    Wire (δ+ε) (fun s ↦ u s (f s)) := by
  rw [add_comm]
  let b := Module.finBasis ℝ E
  refine (sum (s:=Finset.univ) (add_nonneg (hf 0).nonneg (hu 0).nonneg) (fun i _ ↦
    (hf.clm (b.coord i).toContinuousLinearMap).smul
      (hu.clm (ContinuousLinearMap.apply ℝ F (b i))))).congr fun s ↦ ?_
  change ∑ i, b.repr (f s) i • u s (b i) = _
  simp only [← map_smul, ← map_sum, b.sum_repr]

end Wire

variable [BandTheory]

/-- Graded bandwidth propagates to the nonlinear part of any column
at a spatially constant base point, using only information on lower columns. -/
lemma wire_nonlinear [FiniteDimensional ℝ E] [CompleteSpace F] {v : ℝ → duo → E} {x : E}
    (hv : ∀ s, ContDiffAt ℝ ∞ (v s) 0) (hx : ∀ s, v s 0 = x)
    (hz : ∀ s, jetCol 0 (v s) true = 0)
    {g : E → F} (hg : ContDiffAt ℝ ∞ g x)
    (hd : 0 ≤ δ)
    (hw : ∀ i < n, ∀ b ≤ j, Wire (i*δ) (fun s ↦ jetCol i (v s) b)) :
    Wire (n*δ) (fun s ↦ jetCol n (fun p ↦ g (v s p)) j -
      fderiv ℝ g x (jetCol n (v s) j)) := by
  induction n using Nat.strong_induction_on generalizing F j with
  | h n ih =>
    have cg (s) : ContDiffAt ℝ ∞ g (v s 0) := by rw [hx]; exact hg
    have nn : 0 ≤ (n:ℝ)*δ := by positivity
    cases n with
    | zero =>
      cases j
      · exact (Wire.const nn (g x - fderiv ℝ g x x)).congr fun s ↦ by simp [jetCol_zero,hx]
      · exact (Wire.const nn 0).congr fun s ↦ by
          rw [jetCol_first_var (hv s) (cg s), hx, sub_self]
    | succ n =>
      have next (i : ℕ) (hi : i < n+1) (b) (hb : b ≤ j) :
          Wire (i*δ) (fun s ↦ jetCol i (fun p ↦ fderiv ℝ g (v s p)) b) := by
        have r := ih i hi (j:=b) (hg.fderiv_right (by simp))
          (fun l hl a ha ↦ hw _ (hl.trans hi) _ (ha.trans hb))
        exact (r.add ((hw i hi b hb).clm (fderiv ℝ (fderiv ℝ g) x))).congr
          fun _ ↦ sub_add_cancel ..
      have rem (s : ℝ) := (sub_eq_iff_eq_add'.mpr
        (jetCol_comp_center (j:=j) (n:=n) (hv s) (cg s) (fun _ ↦ hz s)))
      simp only [hx] at rem
      refine Wire.congr ?_ (fun s ↦ (rem s).symm)
      refine Wire.const_smul (Wire.sum nn fun a ha ↦ Wire.const_smul ?_ _) _
      rcases a with ⟨k,l⟩
      simp only [Finset.mem_erase,Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at ha
      have hh i b (hi : i ≤ j) (hb : b ≤ j) :=
        ((next k (by omega) _ hi).apply (hw (l+1) (by omega) _ hb)).mono
          (show _ ≤ ((n+1:ℕ):ℝ)*δ by rw [← add_mul, ← Nat.cast_add,
            ← add_assoc, ha.2])
      cases j
      · exact hh false false le_rfl le_rfl
      · exact (hh true false le_rfl (Bool.false_le _)).add
          (hh false true (Bool.false_le _) le_rfl)

variable {d t : ℝ}

lemma Choir.proj_deriv {u : SiteT → E}
    (cd : ∀ x, slab d x.1 → ContDiffAt ℝ ∞ u x)
    (L : E →L[ℝ] ℂ) (hu : Choir d δ (L ∘ u)) (v : SiteT) :
    Choir d δ (fun x ↦ L (fderiv ℝ u x v)) :=
  (hu.deriv v).congr fun x hx ↦ by
    rw [(L.hasFDerivAt.comp x ((cd x hx).differentiableAt (by simp)).hasFDerivAt).fderiv]
    rfl

lemma choir_jet {u : SiteT → G} (hd : 0 ≤ δ)
    (cd : ∀ x, slab d x.1 → ContDiffAt ℝ ∞ u x)
    (hu : ∀ i, Choir d δ (fun x ↦ u x i))
    {x : SiteT} (hx : slab d x.1) :
    Wire δ (fun s ↦ fullJet u (x + rush s)) := by
  let c := fun i ↦ ofRealCLM.comp (.proj (φ:=fun _ : SymIx ↦ ℝ) i)
  have h i v := Choir.proj_deriv cd (c i) (hu i) v
  have cd' (y) (hy : slab d y.1) : ContDiffAt ℝ ∞ (fderiv ℝ u) y :=
    (cd y hy).fderiv_right (by simp)
  have h' i v := Choir.proj_deriv cd'
    ((c i).comp (ContinuousLinearMap.apply ℝ G v)) (h i v)
  refine Wire.prodMk (Wire.pi hd fun i ↦ Wire.real ((hu i).band hx)) (Wire.prodMk ?_ ?_)
  · exact Wire.of_apply fun v ↦ Wire.pi hd fun i ↦ Wire.real ((h i v).band hx)
  · exact Wire.of_apply fun w ↦ Wire.of_apply fun v ↦ Wire.pi hd fun i ↦
      Wire.real ((h' i v w).band hx)

def rail (T : ℝ) (x : V 3) (s : ℝ) := tx (T+s) (x+s • north)

omit [BandTheory] in
lemma stage_rail (t T x s) :
    stage t (rail T x s) = (tx t x,T) + rush s := by
  simp [stage,rail,rush,Prod.mk_add_mk,← tx_add]

def Thin (δ : ℝ) (u : V 4 → E) :=
  ∀ T x, Wire δ (fun s ↦ u (rail T x s))

omit [BandTheory] in
lemma Thin.mono {u : V 4 → E} (hu : Thin δ u) (h : δ ≤ ε) :
    Thin ε u := fun _ _ ↦ (hu _ _).mono h

lemma Thin.mode {u : V 4 → G} (hu : Thin δ u)
    (ht : ∀ x, Trig m (fun T ↦ u (tx T x))) (k i) :
    ModeBand δ k (fun x ↦ pitch u k x i) := by
  intro x
  have hd := (hu 0 x 0).nonneg
  have w : Wire δ (fun s ↦ samples m (fun T ↦ u (rail T x s))) :=
    Wire.pi hd fun _ ↦ hu _ _
  convert w ((ContinuousLinearMap.proj i).comp (tuneMap m k)) using 1
  funext s
  have hx := ht (x + s • north)
  change (oscK k s • harmon k (fun T ↦ u (tx T (x+s • north)))) i =
    tuneMap m k (samples m (fun T ↦ u (rail T x s))) i
  rw [← harmon_shift hx.periodic, harmon_eq (hx.shift s)]
  rfl

lemma setup_thin (j n t) :
    Thin 0 (fun x ↦ jetCol n (fun p ↦ setup p.1 p.2 (stage t x).1) j) := by
  intro T x
  simp only [setup_jetCol,stage,rail,sp_tx]
  refine Wire.add (Wire.const le_rfl (jetCol _ (fun _ ↦ central t) _)) (Wire.const_smul ?_ _)
  split
  · exact Wire.const le_rfl _
  · refine Wire.prodMk (.const le_rfl _) (Wire.prodMk (.const le_rfl _) ?_)
    exact ((Wire.const le_rfl (tx 0 x)).add
      ((Wire.id.smul (Wire.const le_rfl (tx 0 north))).mono (add_zero _).le)).congr
      (fun s ↦ by rw [← tx_smul, ← tx_add]; simp)

/-! ## Isolating the linear term -/

def Tier (d : ℝ) (r : Roll duo) (δ : ℝ) (j : Bool) (n : ℕ) :=
  ∀ i < n, ∀ b ≤ j, ∀ t, |t| < d →
    Thin (i*δ) (fun x ↦ jetCol i (r.asset t x) b)

def haze (c : Cove) (f : MeanFn) (r : Roll duo) (j : Bool) (n : ℕ) (t : ℝ)
    (x : V 4) :=
  (c.factor t)⁻¹ • column (c.loud f r) j n (stage t x) +
    surface (column (r.probe t) j n) x

variable {c : Cove} {f : MeanFn} {r : Roll duo}

structure Playing (c : Cove) (d : ℝ) (m : ℕ) (f : MeanFn) (r : Roll duo) : Prop
    extends Free c d m r where
  room : c.Shell d
  oil : c.Oil d f
  mild : Mild d r
  coast : Coast d r

namespace Playing

variable (h : c.Playing d m f r)
include h

lemma thin [Reduced.ReducedAPI] (hd : 0 ≤ δ) (tier : Tier d r δ j n) (ht : |t| < d) :
    Thin (n*δ) (c.haze f r j n t) := by
  intro T x
  have hw := wire_nonlinear (v:=fun s ↦ r.asset t (rail T x s))
    (fun _ ↦ h.asset_cd ht _) (fun _ ↦ h.asset_start _ _)
    (fun _ ↦ h.mild.asset_z h.toFree ht _) (h.room.engine_start h.oil ht)
    hd (fun i hi b hb ↦ tier i hi b hb t ht T x)
  let L := fderiv ℝ (c.engine f) (c.start t)
  have geo := (((setup_thin j n t T x).prodMk (Wire.const le_rfl (0 : FilmJet))).clm L).mono
    (show 0 ≤ (n:ℝ)*δ by positivity)
  refine ((hw.add geo).const_smul (c.factor t)⁻¹).congr fun s ↦ ?_
  generalize rail T x s = y
  rw [h.asset_col ht y]
  have e := h.room.linear h.oil ht
    (u:=column r.U j n) ((column_cd (h.at_stage ht y)).of_le (show (2:ℕ∞ω) ≤ ∞ by decide))
  dsimp only [L]
  rw [sub_add_eq_add_sub, ← sub_sub_eq_add_sub, ← map_sub, Prod.mk_sub_mk, sub_self, sub_zero, e, neg_smul,
    sub_neg_eq_add, smul_add, inv_smul_smul₀ (h.room.factor_pos ht).ne']
  rfl

end Playing

omit [BandTheory] in
lemma blend : BlendPhase innerPhase := ⟨innerPhase_cd, innerPhase_far⟩

variable {i : SymIx}

def Roll.part (r : Roll duo) (j : Bool) (n : ℕ) (k : ℤ) (i : SymIx) :=
  fun z ↦ r.dry j n k z i

omit [BandTheory] in
lemma Roll.ph_part :
    ph innerPhase k (vSec (r.part j n k i) t) =
      (fun x ↦ pitch (column (r.probe t) j n) k x i) := by
  funext x
  rw [r.peek, ← r.play, sp_tx]
  rfl

namespace Playing

variable (h : c.Playing d m f r)
include h

omit [BandTheory] in
lemma part : Drift d (r.part j n k i) := (h.coast.dry h.toFree).clm (.proj _)

omit [BandTheory] in
lemma laurent (ht : |t| < d) : Laurent (vSec (r.part j n k i) t) := by
  obtain ⟨_,h⟩ := h.part (j:=j) (n:=n) (k:=k) (i:=i)
  exact h.laurent ht

omit [BandTheory] in
lemma rapid (b : Beyond d δ r) (ht : |t| < d) (hk : k ≠ 0) :
    RapidOff δ (vSec (r.part j n k i) t) :=
  ((h.coast.shy h.toFree b hk).clm (.proj _)).rapid ht

lemma band_mix (ht : |t| < d) (hw : Thin ε (c.haze f r j n t))
    {l : ℕ} {q : V 3 → ℝ → G} (hq : ∀ x, Trig l (q x))
    (hs : ∀ T x,
      (c.factor t)⁻¹ • column (c.loud f r) j n (stage t (tx T x)) = q x (T+innerPhase x))
    (k : ℤ) (i : SymIx) :
    ModeBand ε k (helm k (ph innerPhase k (vSec (r.part j n k i) t))
      + ph innerPhase k (fun x ↦ harmon k (q x) i)) := by
  let v := column (r.probe t) j n
  have hv : Strum m v := h.strum ht
  have eq x (T) : c.haze f r j n t (tx T x) =
      surface v (tx T x) + q x (T+innerPhase x) := by rw [haze,hs,add_comm]
  have hg x := hv.trig_surface x
  have he x := (hq x).shift (innerPhase x)
  have ht' x : Trig (max m l) (fun T ↦ c.haze f r j n t (tx T x)) :=
    (((hg x).mono (le_max_left ..)).add ((he x).mono (le_max_right ..))).congr
      fun _ ↦ (eq _ _).symm
  rw [Roll.ph_part]
  convert hw.mode ht' k i using 1
  funext x
  rw [Pi.add_apply, ← hv.helm_surface]
  unfold pitch
  simp only [eq, harmon_add (hg x).continuous (he x).continuous,
    harmon_shift (hq x).periodic]
  rfl

lemma band_pure (ht : |t| < d) (hw : Thin ε (c.haze f r j n t))
    (hs : ∀ x, column (c.loud f r) j n (stage t x) = 0)
    (k : ℤ) (i : SymIx) :
    ModeBand ε k (helm k (ph innerPhase k (vSec (r.part j n k i) t))) := by
  have b := h.band_mix ht hw (q:=fun _ _ ↦ 0) (l:=0) (fun _ ↦ .const _)
    (fun _ _ ↦ by simp [hs]) k i
  have : ph innerPhase k (fun _ ↦ harmon k (fun _ ↦ 0) i) = 0 := by
    funext; simp [ph,harmon_const]
  rwa [this,add_zero] at b

lemma reassemble (he : 0 ≤ ε)
    (hb : ∀ t, |t| < d → ∀ k ∈ Trig.freqs m, ∀ i,
      ModeBand ε k (ph innerPhase k (vSec (r.part j n k i) t))) (ht : |t| < d) :
    Thin ε (fun x ↦ jetCol n (r.asset t x) j) := by
  have song i : Choir d ε (fun y ↦ column r.U j n y i) := by
    refine (Choir.sum (s:=Trig.freqs m) he (fun k hk ↦ Choir.note (k:=k) (h.coast.drift_phase h.toFree)
      (h.part (j:=j) (n:=n) (k:=k) (i:=i)) (fun t ht ↦ ?_))).congr ?_
    · convert hb t ht k hk i using 1
      funext x; simp [ph,vSec,hum,chirp]
    · rintro ⟨z,T⟩ hz
      have eq k : hum k (r.part j n k i) z = r.pitchAt j n k z i :=
        congrFun (r.play z) i
      simp only [croon,eq]
      simpa [Finset.sum_apply,Roll.pitchAt] using
        congrFun ((h.U_trig_col (z:=z) (j:=j) (n:=n) hz).synth_harmon T) i
  intro T x
  have jet := choir_jet he (fun _ hy ↦ column_cd (h.Us hy _)) song (x:=(tx t x,T)) ht
  refine (((setup_thin j n t T x).mono he).prodMk jet).congr fun s ↦ ?_
  dsimp only
  rw [h.asset_col ht,stage_rail]

end Playing

/-! ## Bandwidth induction -/

def Keep (ε δ : ℝ) (k : ℤ) :=
  ∀ f : V 3 → ℂ, Laurent f → (k ≠ 0 → RapidOff δ f) →
    ModeBand δ k (helm k (ph innerPhase k f)) → ModeBand ε k (ph innerPhase k f)

omit [BandTheory] in
lemma keep [LeakagePlus] (m : ℕ) (he : ε ∈ Set.Ioc (0:ℝ) 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Set.Ioc (0:ℝ) 1, ∀ k ∈ Trig.freqs m, Keep (ε*w) (δ*w) k := by
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k ∈ Trig.freqs m, ∀ w ∈ Set.Ioc (0:ℝ) 1, Keep (ε*w) (δ*w) k := by
    refine (eventually_all_finset _).mpr fun k _ ↦ ?_
    obtain ⟨a,ha,h⟩ := LeakagePlus.retention k blend
    filter_upwards [Ioo_mem_nhdsGT (mul_pos ha.1 he.1)] with δ hd w hw f hf hr hb
    have le : δ*w ≤ a*(ε*w) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hd.2.le hw.1.le
    exact h _ (mul_pos he.1 hw.1) ((mul_le_of_le_one_left hw.1.le he.2).trans hw.2)
      f hf (fun hk ↦ (hr hk).mono le) (hb.mono le)
  obtain ⟨δ,hd,h⟩ := ((eventually_mem_nhdsWithin).and h).exists
  exact ⟨δ,hd,fun w hw k hk ↦ h k hk w hw⟩

def Early (c : Cove) (d : ℝ) (f : MeanFn) (r : Roll duo) (j : Bool) (n : ℕ) :=
  ∀ i < n, ∀ b ≤ j, ∀ t, |t| < d → ∀ x, column (c.loud f r) b i (stage t x) = 0

variable [Reduced.ReducedAPI]

lemma Playing.step (h : c.Playing d m f r) (he : 0 < ε)
    (ret : ∀ k ∈ Trig.freqs m, Keep ε δ k)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ ε) (small : n*a ≤ δ)
    (beyond : Beyond d δ r)
    (hs : c.Early d f r j (n+1)) (low : Tier d r a j n) :
    Tier d r ε j (n+1) := by
  intro i hi b hb t ht
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi' | rfl
  · exact (low i hi' b hb t ht).mono (by gcongr)
  by_cases iz : i = 0
  · subst i
    intro T x
    have nn : (0 : ℝ) ≤ ((0:ℕ):ℝ) * ε := by simp
    cases b
    · exact (Wire.const nn (c.start t)).congr fun s ↦ by
        simp [jetCol_zero,h.asset_start]
    · exact (Wire.const nn 0).congr fun _ ↦ (h.mild.asset_z h.toFree ht _).symm
  have le : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr iz
  refine (h.reassemble he.le ?_ ht).mono (le_mul_of_one_le_left he.le le)
  intro t ht k hk p
  have hazy := h.thin (j:=b) (n:=i) ha (fun l hl u hu ↦ low l hl u (hu.trans hb)) ht
  exact ret k hk _ (h.laurent ht) (h.rapid beyond ht)
    ((h.band_pure ht hazy (hs i hi b hb t ht) k p).mono small)

omit [BandTheory] [Reduced.ReducedAPI] in
private lemma budget (he : 0 < ε) (hd : 0 < δ) (n : ℕ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ ε ∧ n*a ≤ δ := by
  refine ⟨min ε (δ/(n+1)), by positivity, min_le_left .., ?_⟩
  apply le_trans _ ((le_div_iff₀' (show (0:ℝ) < n+1 by positivity)).mp
    (min_le_right ε (δ / (n + 1))))
  gcongr; simp

variable [LeakagePlus]

lemma tier (d : ℝ) (m : ℕ) (j : Bool) (n : ℕ) (he : ε ∈ Set.Ioc (0:ℝ) 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Set.Ioc (0:ℝ) 1, ∀ (c : Cove) f r, c.Playing d m f r →
      Beyond d (δ*w) r → c.Early d f r j n → Tier d r (ε*w) j n := by
  induction n generalizing ε with
  | zero =>
    exact ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨δ,hd,ret⟩ := keep m he
    obtain ⟨a,ha,ha',small⟩ := budget he.1 hd n
    obtain ⟨u,hu,low⟩ := ih ⟨ha,ha'.trans he.2⟩
    refine ⟨min δ u, lt_min hd hu, fun w hw c f r h b hs ↦ ?_⟩
    have sc := fun {i j : ℝ} ↦ (fun h : i ≤ j ↦ mul_le_mul_of_nonneg_right h hw.1.le)
    exact h.step (mul_pos he.1 hw.1) (ret w hw) (mul_pos ha hw.1).le (sc ha')
      (by rw [← mul_assoc]; exact sc small) (b.mono (sc (min_le_left ..))) hs
      (low w hw c f r h (b.mono (sc (min_le_right ..))) (fun i hi ↦ hs i (by omega)))

end Cove

namespace Cove

local notation "G" => Ten ℝ

/-! ## Transfer to the actual traces -/

variable {c : Cove} {d t δ : ℝ} {m n : ℕ} {j : Bool}

section

variable {f : MeanFn} {H D : Story} {K : ℕ} {r : Roll (Panel K)}

lemma Concert.playing (h : c.Concert d m f H D r) (L) :
    c.Playing d m f (r.slice L) :=
  ⟨h.slice L, h.room, h.oil, h.mild L, h.coast L⟩

lemma ShowTime.early [Reduced.ReducedAPI] (h : c.ShowTime d m f H D r)
    (a : ∀ b ≤ j, At d .int n (c.reaction f H D b)) (L) :
    c.Early d f (r.slice L) j n := by
  intro i hi b hb t ht x
  have tr := h.full_trace (stage_slab ht x) ((a b hb).down hi.le)
    (fun _ ↦ (a _ (Bool.false_le _)).down hi) (x 0)
  exact congrFun (tr.eq_zero_iff.mpr
    (((a b hb).down hi).wave _ _ (stage_slab ht x))) L

end

/-- Forcing normalized to be the Helmholtz RHS before inner-phase shift. -/
def strike (c : Cove) (S : Res) (z : V 4) (θ : ℝ) : G :=
  (c.factor (z 0))⁻¹ • S.2 (z,θ)

def overtone (c : Cove) (S : Res) (k : ℤ) (z : V 4) :=
  harmon k (c.strike S z)

end Cove

namespace Pier

open Cove hiding diamond
local notation "G" => Ten ℝ
variable {c : Pier} {d t δ : ℝ} {m n : ℕ} {j : Bool}

lemma Core.width_mem (g : c.Core) : Ev (c.width ∈ Set.Ioc 0 1) :=
  g.spread_mem.mono fun hw ↦ ⟨pow_pos hw.1 _, pow_le_one₀ hw.1.le hw.2⟩

lemma Reg.margin (g : c.Hall d) {H : Hy Story} (h : c.Reg d H) (hδ : 0 < δ) :
    Ev (Margin d (δ*c.width) H) := by
  refine ev_forall.mpr fun θ ↦ ?_
  exact (stray_rapid (r:=g) (f:=hem H θ) (h.wave θ) (h.silent θ) hδ).mono
    fun u n L z hz a b ↦ u z hz ⟨a,b⟩ n L

lemma InnerSource.overtone_shy {S : Hy Res} (h : c.InnerSource d n S) (hd : 0 < δ) :
    Ev (∀ k, k ≠ 0 → Shy d (δ*c.width) (c.c.overtone S k)) := by
  obtain ⟨m,ht⟩ := h.trig
  filter_upwards [ht, h.rapid δ hd] with a ht hr k hk
  have sh (θ) : Shy d (δ*c.width) (fun z ↦ c.c.strike S z θ - c.c.strike S z 0) := by
    intro z hz h₁ h₂
    exact FlatAlong.congr
      (FlatAlong.clm (hr z hz ⟨h₁,h₂⟩ θ 0)
        ((c.c.factor (z 0))⁻¹ • ContinuousLinearMap.id ℝ G))
      (.of_forall fun _ ↦ by simp [strike,smul_sub])
  have sh' : Shy d (δ*c.width)
      (fun z ↦ samples m (fun θ ↦ c.c.strike S z θ - c.c.strike S z 0)) :=
    Shy.pi fun _ ↦ sh _
  refine (sh'.clm (tuneMap m k)).congr fun z hz ↦ ?_
  have t : Trig m (c.c.strike S z) := (ht z hz).const_smul _
  rw [← harmon_eq (t.sub (.const _)), harmon_sub t.continuous continuous_const,
    harmon_const, ite_eq_right hk, sub_zero]
  rfl

/-- Eligibility for application of the Helmholtz solver at all nonzero harmonics. -/
def Eligible (c : Pier) (d : ℝ) (S : Hy Res) :=
  ∀ δ : ℝ, 0 < δ → Ev (∀ k, k ≠ 0 → ∀ i t, |t| < d →
    HelmReady innerPhase k (δ*c.width) (fun x ↦ c.c.overtone S k (tx t x) i))

/-- The actual inner source extracted from the defect has the required
Helmholtz eligibility, in both nonlinear and variational problems.
In the variational problem the background must be solved through this order. -/
theorem eligible [Reduced.ReducedAPI] [BandTheory] [LeakagePlus] (g : c.Hall d)
    {H D : Hy Story} {f : Hy MeanFn} {S : Hy (ℝ → Res)} {L : ℝ}
    (hH : c.Fit d 2 H) (hD : c.Fit d 0 D) (hf : Ev (c.c.Oil d f))
    (im : Ev (Image d .int n (c.c.reaction f H D j) S))
    (bg : Ev (j = true → At d .int (n+1) (c.c.reaction f H D false)))
    (src : c.InnerSource d n (S L)) :
    c.Eligible d (S L) := by
  intro ε he
  obtain ⟨m,hr⟩ := concert g hH hD hf
  obtain ⟨a,ha,ha',small⟩ := budget (ε:=1) one_pos he n
  obtain ⟨δ,hd,low⟩ := tier d m j n ⟨ha,ha'⟩
  obtain ⟨l,tr⟩ := src.trig
  filter_upwards [g.core.width_mem,hr,im,bg,tr,src.overtone_shy he,
    hH.reg.margin g (lt_min he hd), hD.reg.margin g (lt_min he hd)]
    with s hw hr im bg tr shy hH hD k hk i t ht
  obtain ⟨K,r,h⟩ := hr
  have act : At d .int n (c.c.reaction f H D j) :=
    ⟨fun _ _ hz ↦ (im.eik _ _ hz).weak, fun _ _ hz ↦ (im.wave _ _ hz).weak⟩
  have early := h.early (n:=n) (j:=j) (fun b hb ↦ by
    rcases lt_or_eq_of_le hb with h | rfl
    · obtain ⟨rfl,rfl⟩ : b = false ∧ j = true :=
        (show ∀ u v : Bool, u < v → u = false ∧ v = true from by decide) b j h
      exact (bg rfl).down (Nat.le_succ _)
    · exact act) L
  have played := h.playing L
  have b := h.beyond hH hD L
  have sc := fun {i j : ℝ} ↦ (fun h : i ≤ j ↦ mul_le_mul_of_nonneg_right h hw.1.le)
  have hazy := played.thin (mul_pos ha hw.1).le
    (low _ hw _ _ _ played (b.mono (sc (min_le_right ..))) early) ht
  refine ⟨((shy k hk).clm (.proj i)).rapid ht, _, played.laurent ht,
    played.rapid (b.mono (sc (min_le_left ..))) ht hk,
    played.band_mix ht (hazy.mono (by rw [← mul_assoc]; exact sc small)) (q:=fun x ↦ c.c.strike (S L) (tx t x))
      (fun x ↦ (tr (tx t x) ht).const_smul _) ?_ k i⟩
  intro T x
  have tr := h.full_trace (z:=tx t x) ht act bg T
  have eq := congrFun (tr.unique (im.wave _ _ ht)) L
  exact congrArg ((c.c.factor t)⁻¹ • ·) eq

end Pier

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef

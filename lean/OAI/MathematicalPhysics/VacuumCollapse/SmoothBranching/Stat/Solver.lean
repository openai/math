module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatEgAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.HardProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Localize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRay
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Duhamel solver, estimates and support propagation

V.D1.3. `make` builds the solution map using position Fourier
coefficients and **exact** finite evolution, then takes a temporal
cutoff and periodizes.

* `PathJet`: on the whole propagation interval, the trajectory
  has derivatives costing the scale to corresponding powers.
  This follows from the equation and the operator bounds on
  differentiated generators (after energy for order zero). Then
  periodization and the frequency gate give the joint packet.
* `estimate`: for ℓ² solution costs (including stability),
  use the evolution testing the transported solution and taking
  increments via a mean value theorem.
* For general tariffs the same tested path: subdivide into many
  tiny steps; each difference quotient is the transported source
  up to dust. Use tariff convexity. Handles even index families
  infinite internally.

`DuhamelAPI` follows. Also record exact slice formulae for use
in support propagation. The `Route` namespace then deduces
`TravelAPI` via Egorov.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

section
namespace Solver
open scoped Ultra.Grow

open Ultra Micro Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {n : ℕ} {I : Type}
local notation "T" => propInterval

/-! ## Sequence-valued jets -/

section
variable [Freq]

def PathJet (p : Hy ℝ) : ℕ → Hy ℝ → Hy (Traj I) → Prop
  | 0, _, _ => True
  | k+1, A, y =>
    (∀ t : Hy ℝ, Ev (t ∈ T) → OBall subpow 1 (y t) A) ∧
    ∃ z : Hy (Traj I), Ev (PathDerivOn T y z) ∧ PathJet p k (p * A) z

variable {p A B : Hy ℝ} {y w : Hy (Traj I)} {k : ℕ}

namespace PathJet

theorem mono (hy : PathJet p k A y) (h : A ≲ₛ B) : PathJet p k B y := by
  induction k generalizing y A B with
  | zero => trivial
  | succ k ih =>
    obtain ⟨hb,z,hd,hz⟩ := hy
    exact ⟨fun t ht => (hb t ht).trans h,z,hd,ih hz (by fgrow [h])⟩

theorem pred (hy : PathJet p (k+1) A y) : PathJet p k A y := by
  induction k generalizing y A with
  | zero => trivial
  | succ k ih =>
    obtain ⟨hb,z,hd,hz⟩ := hy
    exact ⟨hb,z,hd,ih hz⟩

theorem add (hy : PathJet p k A y) (hw : PathJet p k A w) :
    PathJet p k A (y + w) := by
  induction k generalizing y w A with
  | zero => trivial
  | succ k ih =>
    obtain ⟨hb,z,hd,hz⟩ := hy
    obtain ⟨hb',z',hd',hz'⟩ := hw
    exact ⟨fun t ht => (hb t ht).add (hb' t ht), z + z',
      (hd.and hd').mono (fun h => h.1.add h.2), ih hz hz'⟩

omit [Freq] in
theorem derivInterior {y z : Traj I} (h : PathDerivOn T y z) (i : I)
    {t : ℝ} (ht : t ∈ interior T) :
    HasDerivAt (fun u => y u i) (z t i) t :=
  (h i t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)

theorem cd (hy : PathJet p (k+1) A y) (i : Hy I) :
    Ev (ContDiffOn ℝ k (fun t => y t i) (interior T)) := by
  induction k generalizing y A with
  | zero =>
    obtain ⟨-,z,hd,-⟩ := hy
    exact hd.mono fun h => contDiffOn_zero.mpr
      (continuousOn_pi.mp (h.continuousOn.mono interior_subset) i)
  | succ k ih =>
    obtain ⟨-,z,hd,hz⟩ := hy
    filter_upwards [hd, ih hz] with _ hd cd
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_interior]
    exact ⟨fun _ ht => (derivInterior hd i ht).differentiableAt.differentiableWithinAt,
      by simp, cd.congr fun _ ht => (derivInterior hd i ht).deriv⟩

theorem iter (hy : PathJet p (k+1) A y) (i : Hy I) {t : Hy ℝ}
    (ht : Ev (t ∈ interior T)) :
    ‖iteratedDeriv k (fun u => y u i) t‖ ≲ₛ A * p^k := by
  induction k generalizing y A with
  | zero =>
    obtain ⟨hb,-⟩ := hy
    simpa using (hb t (ht.mono (fun h => interior_subset h))).coord i
  | succ k ih =>
    obtain ⟨-,z,hd,hz⟩ := hy
    have h : p * A * p^k ≲ₛ A * p^(k+1) := by simp only [pow_succ]; fgrow []
    refine .trans (.of_ev_eq ?_) ((ih hz).trans h)
    filter_upwards [hd,ht] with _ hd ht
    rw [iteratedDeriv_succ']
    exact congrArg norm (Filter.EventuallyEq.iteratedDeriv_eq k
      (Filter.eventually_of_mem (isOpen_interior.mem_nhds ht)
        fun _ hu => (derivInterior hd i hu).deriv))

theorem nice (hy : ∀ k, PathJet p k A y) (hp : Ev (p ≠ 0)) (i : Hy I) {t : Hy ℝ}
    (ht : Ev (t ∈ interior T)) :
    NiceAt subpow p A (fun u => y u i) t :=
  .of_iter hp (fun k => (((hy (k+1)).cd i).and ht).mono fun h =>
    h.1.contDiffAt (isOpen_interior.mem_nhds h.2))
    (fun k => by
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using (hy (k+1)).iter i ht)

end PathJet
end

/-! ### Action of generator on jets -/

section
variable [Fintype I]

-- Finite-sum differentiation, as in Micro.Linear.Mean

theorem box_deriv {S : Set (Λ n × I)} {F : ℝ → MSym n I I} {R : ℝ}
    {y z : Traj (Λ n × I)}
    (hd : ∀ t ∈ T, ∀ k l, HasDerivAt (fun u => mat (boxGen R S (F u)) k l)
      (mat (boxGen R S (hTime F t)) k l) t)
    (hy : PathDerivOn T y z) (hs : S.Finite) :
    PathDerivOn T (fun u => boxGen R S (F u) (y u))
      (fun u => boxGen R S (hTime F u) (y u) + boxGen R S (F u) (z u)) := by
  let := hs.fintype
  intro k t ht
  simp only [Pi.add_apply, (box_boxGen ..).inp.apply_eq_sum, ← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ => (hd t ht k i).hasDerivWithinAt.mul (hy i t ht)

theorem actJet [Freq] [PacketAPI] [SymbolAPI]
    {p A : Hy ℝ} {S : Hy (Set (Λ n × I))}
    {F : Hy (ℝ → MSym n I I)} {y : Hy (Traj (Λ n × I))} {k : ℕ}
    (hp : High p) (hs : RingGate p S)
    (hf : ∀ t : Hy ℝ, Ev (t ∈ T) → TBand p 1 p F t)
    (hy : PathJet p k A y) :
    PathJet p k (p * A) (fun t => boxGen capFreq S (F t) (y t)) := by
  induction k generalizing F y A with
  | zero => trivial
  | succ k ih =>
    have h₁ := ih (F := hTime F) (fun t ht => by
      simpa only [mul_one] using (hf t ht).hTime hp.scale .one) hy.pred
    obtain ⟨hb,z,hd,hz⟩ := hy
    refine ⟨fun t ht => ((hf t ht).slice.boxGen_bd hp.gap hp.tame hs).ap (hb t ht), _, ?_,
      PathJet.add (h₁.mono (by fgrow [hp.large])) (ih hf hz)⟩
    have h : Ev (∀ t ∈ T, ∀ j l, HasDerivAt (fun u => mat (boxGen capFreq S (F u)) j l)
        (mat (boxGen capFreq S (hTime F t)) j l) t) :=
      ev_forall.mpr fun t => ev_imp.mpr fun ht =>
        (hf t ht).reg.mat_boxGen_deriv .one S
    filter_upwards [h, hd, hs.sub_cap hp] with _ h hd hs
    exact box_deriv h hd ((portBox_finite _).subset hs)

end

/-! ## Temporal window -/

def bump : ContDiffBump (0 : ℝ) := ⟨0.115, 0.12, by norm_num, by norm_num⟩

def center (t : ℝ) := -(round t : ℝ) + t

def window : Traj I →ₗ[ℂ] Traj I :=
  LinearMap.pi fun t => bump (center t) • LinearMap.proj (center t)

section
variable {t : ℝ}

theorem zero_mem : (0 : ℝ) ∈ T := cap_sub zero_mem_propCap

theorem abs_time (ht : t ∈ T) : |t| ≤ 1/8 :=
  abs_le.mpr ⟨by simpa only [neg_div] using ht.1, ht.2⟩

theorem abs_cap (ht : t ∈ propCap) : |t| ≤ 1/9 :=
  abs_le.mpr ⟨by simpa only [neg_div] using ht.1, ht.2⟩

theorem int_time (ht : |t| ≤ 0.12) : t ∈ interior T := by
  rw [propInterval, interior_Icc]
  exact ⟨lt_of_lt_of_le (by norm_num) (abs_le.mp ht).1, lt_of_le_of_lt (abs_le.mp ht).2 (by norm_num)⟩

theorem bump_zero (ht : 0.12 < |t|) : bump t = 0 :=
  bump.zero_of_le_dist (by simpa [bump] using ht.le)

theorem bump_mem (ht : bump t ≠ 0) : t ∈ T :=
  interior_subset (int_time (not_lt.mp (mt bump_zero ht)))

theorem bump_bound {b : Budget} (s : Hy ℝ) : bump s ≲[b] 1 :=
  .of_le (.of_forall bump.nonneg) (.of_forall bump.le_one)

theorem window_eq (y : Traj I) (t : ℝ) :
    window y t = bump (center t) • y (center t) := rfl

theorem period (y : Traj I) (k : ℤ) (t : ℝ) :
    window y (k + t) = window y t := by
  rw [window_eq, window_eq, show center (k + t) = center t from by
    rw [add_comm, center, round_add_intCast, Int.cast_add, center]; abel]

theorem window_mid (y : Traj I) (ht : |t| < 2/3) :
    window y t = bump t • y t := by
  rw [window_eq]
  by_cases hr : round t = 0
  · rw [center, hr, Int.cast_zero, neg_zero, zero_add]
  have hi : (1:ℝ) ≤ |(round t : ℝ)| := by
    exact_mod_cast Int.add_one_le_iff.mpr (abs_pos.mpr hr)
  have ht' : 0.12 < |t| := by
    by_contra! h
    exact hr (round_eq_zero_iff.mpr
      ⟨le_trans (by norm_num) (abs_le.mp h).1, lt_of_le_of_lt (abs_le.mp h).2 (by norm_num)⟩)
  have hc : 0.12 < |center t| := by
    have h := abs_sub (center t) t
    rw [center, add_sub_cancel_right, abs_neg] at h
    change _ ≤ |center t| + _ at h
    linarith only [hi,h,ht]
  rw [bump_zero ht', bump_zero hc, zero_smul, zero_smul]

theorem window_time (y : Traj I) (ht : t ∈ T) : window y t = bump t • y t :=
  window_mid y (lt_of_le_of_lt (abs_time ht) (by norm_num))

theorem window_core (y : Traj I) (ht : t ∈ propCap) :
    window y =ᶠ[𝓝 t] y := by
  have h : |t| < 0.115 := lt_of_le_of_lt (abs_cap ht) (by norm_num)
  filter_upwards [(isOpen_lt continuous_id'.abs continuous_const).mem_nhds h] with u hu
  change |u| < 0.115 at hu
  rw [window_mid y (lt_trans hu (by norm_num)), bump.one_of_mem_closedBall, one_smul]
  simpa [bump] using hu.le

theorem window_off (y : Traj I) (ht : t ∈ Icc (-1/2) (1/2)) (hn : t ∉ T) :
    window y t = 0 := by
  rw [window_mid y (abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num) ht.1,
    lt_of_le_of_lt ht.2 (by norm_num)⟩), show bump t = 0 from by_contra fun h =>
      hn (bump_mem h), zero_smul]

end

section
variable [Freq] {p A : Hy ℝ} {y : Hy (Traj I)}

theorem nice_bump (hp : High p) (hy : ∀ k, PathJet p k A y) (i : Hy I) :
    Nice subpow p A (fun t => bump t • y t i) := by
  intro t
  by_cases ht : Ev (t ∈ interior T)
  · have h : NiceAt subpow 1 1 bump t :=
      NiceAt.one_iff.mpr (AllJetAt.of_compact isCompact_Icc
        (fun _ _ => bump.contDiff.contDiffAt) (ht.mono fun h => interior_subset h))
    simpa only [one_mul] using
      (h.mono_freq (.of_forall one_ne_zero) hp.large.bound).smul
        (PathJet.nice hy hp.tame.nz i ht)
  refine NiceAt.zero.congr ?_
  filter_upwards [ev_not.mpr ht] with _ ht
  have h : 0.12 < |t| := lt_of_not_ge (mt int_time ht)
  filter_upwards [(isOpen_lt continuous_const continuous_id'.abs).mem_nhds h] with u hu
  rw [bump_zero hu, zero_smul]

theorem nice_window (hp : High p) (hy : ∀ k, PathJet p k A y) (i : Hy I) :
    Nice subpow p A (fun t => window y t i) := by
  intro t
  let a : Hy ℝ := fun [_] => ((-round t : ℤ) : ℝ)
  refine ((nice_bump hp hy i _).comp_add_left a).congr (.of_forall ?_)
  intro
  have h : |((-round t : ℤ) : ℝ) + t| < 2/3 := by
    rw [Int.cast_neg, add_comm, ← sub_eq_add_neg]
    exact lt_of_le_of_lt (abs_sub_round _) (by norm_num)
  filter_upwards [((continuous_const.add continuous_id').abs.continuousAt).eventually
    (gt_mem_nhds h)] with u hu
  change |((-round t : ℤ) : ℝ) + u| < 2/3 at hu
  rw [← period y (-round t) u, window_mid y hu]
  rfl

end

/-! ## Building the exact linear solution map -/

def source (S : Set (Λ n × I)) :
    (V (n+1) → I → ℂ) →ₗ[ℂ] Traj (Λ n × I) :=
  LinearMap.pi fun t => projOp S ∘ₗ vanalyze ∘ₗ
    LinearMap.pi (fun x => LinearMap.proj (tx t x))

theorem source_eq (S : Set (Λ n × I)) (f : V (n+1) → I → ℂ) (t) :
    source S f t = projOp S (sliceHat f t) := rfl

-- raw solution in sequence space

def trajSol (S : Set (Λ n × I)) (G : ℝ → FOp n I I) :
    ((V n → I → ℂ) × (V (n+1) → I → ℂ)) →ₗ[ℂ] Traj (Λ n × I) :=
  (LinearMap.pi (fun t => prop G t 0 ∘ₗ projOp S ∘ₗ vanalyze)).coprod
    (Micro.respond G 0 ∘ₗ source S)

def field : Traj (Λ n × I) →ₗ[ℂ] (V (n+1) → I → ℂ) :=
  LinearMap.pi fun w => LinearMap.proj (sp w) ∘ₗ vsynth ∘ₗ LinearMap.proj (w 0)

-- payload for the instance

public def solve (S : Set (Λ n × I)) (G : ℝ → FOp n I I) :
    ((V n → I → ℂ) × (V (n+1) → I → ℂ)) →ₗ[ℂ] (V (n+1) → I → ℂ) :=
  field ∘ₗ window ∘ₗ trajSol S G

public section

@[instance_reducible, expose] def make : Duhamel where
  solve := solve

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Solver.make
end

theorem field_eq (y : Traj (Λ n × I)) (t x) :
    field y (tx t x) = vsynth (y t) x := by
  change vsynth (y (tx t x 0)) (sp (tx t x)) = _
  simp

section
variable {S : Set (Λ n × I)} {G : ℝ → FOp n I I} {u : V n → I → ℂ} {f : V (n+1) → I → ℂ}

theorem init :
    trajSol S G (u,f) 0 = projOp S (vanalyze u) := by
  change prop G 0 0 _ + Micro.respond G 0 _ 0 = _
  simp [prop_self, respond_self]

theorem equation (hg : FGenOn T S G) (hf : ContinuousOn (source S f) T) :
    PathDerivOn T (trajSol S G (u,f)) (instant G (trajSol S G (u,f)) + source S f) := by
  refine ((hg.prop_deriv zero_mem (projOp S (vanalyze u))).add
    (hg.respond_deriv zero_mem hf)).congr_deriv ?_
  intro t _
  change _ + (_ + _) = G t (_ + _) + _
  rw [map_add, add_assoc]
  rfl

end

/-! ## Energy bound via Duhamel -/

section
variable {G : ℝ → Op I I} {y g : Traj I}

theorem test_path {S : Set I} (hg : FGenOn T S G)
    (hd : PathDerivOn T y (instant G y + g)) {t : ℝ} (ht : t ∈ T) :
    PathDerivOn T (fun s => prop G t s (y s)) (fun s => prop G t s (g s)) := by
  refine (hg.transport_deriv ht hd).congr_deriv (fun s _ => ?_)
  change prop G t s ((G s (y s) + g s) - _) = _
  rw [add_sub_cancel_left]

end

theorem time_cost {t : Hy ℝ} {b : Budget} (ht : Ev (t ∈ T)) : t ≲[b] 1 := by
  have h : Ev (|t| ≤ 1/8) := ht.mono abs_time
  ugrow [h]

section
variable [Fintype I] [Freq] {p A : Hy ℝ} {S : Hy (Set (Λ n × I))}
    {F : Hy (ℝ → MSym n I I)} {G : Hy (ℝ → FOp n I I)}
    {u : Hy (V n → I → ℂ)} {f : Hy (V (n+1) → I → ℂ)}
    {t : Hy ℝ}

theorem estimate (H : RingEvolution p S F G)
    {y g : Hy (Traj (Λ n × I))} {b : Budget}
    {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]
    (hd : Ev (PathDerivOn T y (instant G y + g)))
    (hi : RBall R 1 (y 0) A)
    (hb : ∀ s : Hy ℝ, Ev (s ∈ T) → RBall R 1 (g s) A)
    (ht : Ev (t ∈ T)) :
    RBall R 1 (y t) A := by
  have ap {s : Hy ℝ} {x : Hy (FSeq n I)} (hs : Ev (s ∈ T)) (hx : RBall R 1 x A) :
      RBall R 1 (prop G t s x) A := by
    simpa only [one_mul] using (H.prop_bound b hs ht).ap_right hx
  have hd' := (H.fGenOn.and (hd.and ht)).mono (fun h => test_path h.1 h.2.1 h.2.2)
  have h := RBall.mean hd' (.of_forall isPreconnected_Icc) (.of_forall zero_mem) ht
    (fun s hs => ap hs (hb s hs))
  simp only [prop_self, LinearMap.id_apply, sub_zero] at h
  simpa only [sub_add_cancel] using
    (h.trans (by ugrow [time_cost (b := b) ht])).add (ap (.of_forall zero_mem) hi)

/-! ## Regularity -/

theorem source_deriv (S : Hy (Set (Λ n × I))) (hf : TReg f) :
    Ev (PathDerivOn T (source S f) (source S (pd 0 f))) := by
  classical
  filter_upwards [hf.sliceHat_deriv] with _ hd
  intro k t _
  simp only [source_eq, projOp_apply]
  split_ifs
  · exact (hd t k).hasDerivWithinAt
  · exact hasDerivWithinAt_const _ _ _

theorem traj_deriv (H : RingEvolution p S F G) (u : Hy (V n → I → ℂ)) (hf : TReg f) :
    Ev (PathDerivOn T (trajSol S G (u,f)) (instant G (trajSol S G (u,f)) + source S f)) :=
  (H.fGenOn.and (source_deriv S hf)).mono fun h => equation h.1 h.2.continuousOn

section
variable [PacketAPI]

theorem sourceJet (hp : High p) (S : Hy (Set (Λ n × I)))
    (hf : TReg f) (hn : Nice subpow p A f) (k : ℕ) :
    PathJet p k A (source S f) := by
  induction k generalizing f A with
  | zero => trivial
  | succ k ih =>
    refine ⟨fun t _ => ?_, _, source_deriv S hf,
      (ih (hf.pd 0) (hn.pd hp.tame.nz 0)).mono (by fgrow [])⟩
    refine ((oBd_projOp 1 S).ap (r := A) ((vanalyze_oball_iff (f := fun x => f (tx t x))).mpr
      (fun L => ?_))).trans (by fgrow [])
    obtain ⟨c,hc,-,he⟩ := uniform_norm (fun x => L (f (tx t x))) A
      (fun x => ((hn (tx t x)).map L).val)
    exact ⟨c, (he.and (hf.slice t).cont).mono
      (fun h => ball_analyze (L.continuous.comp h.2) h.1), hc⟩

variable [SymbolAPI]

theorem trajJet (H : RingEvolution p S F G) (hu : TReg u) (hf : Low p f) :
    ∃ A : Hy ℝ, Tame A ∧ ∀ k, PathJet p k A (trajSol S G (u,f)) := by
  obtain ⟨B,hB,hf'⟩ := hf.speed H.high.scale
  obtain ⟨c,hc,hc'⟩ := hu.vsoft.ball
  obtain ⟨A,hA,hBA,hcA⟩ := exists_pair_envelope hB.1 hc'
  have src := sourceJet H.high S hf.reg (hf'.mono hBA)
  have hd := traj_deriv H u hf.reg
  refine ⟨A,hA,fun k => ?_⟩
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ⟨fun _ => estimate H hd ?_ (src 1).1, _, ?_,
      (actJet H.high H.gate (fun t ht => (H.ring t ht).symbol) ih).add
        ((src k).mono (by fgrow [H.high.large]))⟩
    · simp only [init]
      exact ((oBd_projOp 1 S).ap ⟨c,hc,hcA⟩).trans (by fgrow [])
    · filter_upwards [hd, H.gen] with _ hd hg
      refine hd.congr_deriv (fun t ht => ?_)
      change G t _ + _ = _
      rw [hg t ht]; rfl

end

/-! ## The periodic solution -/

theorem traj_support (H : RingEvolution p S F G) (u : Hy (V n → I → ℂ)) (hf : TReg f) :
    Ev (∀ t ∈ T, Supported S (trajSol S G (u,f) t)) := by
  filter_upwards [H.fGenOn, traj_deriv H u hf] with _ hg hd
  intro t ht
  refine hg.solution_supported (f := source S f) hd (fun _ _ => supported_projOp _ _) zero_mem ?_ ht
  rw [init]
  exact supported_projOp _ _

theorem clip_support (H : RingEvolution p S F G) (u : Hy (V n → I → ℂ)) (hf : TReg f) :
    Ev (∀ t, Supported S (window (trajSol S G (u,f)) t)) := by
  filter_upwards [traj_support H u hf] with _ h
  intro t k hk
  rw [window_eq, Pi.smul_apply]
  by_cases hn : bump (center t) = 0
  · rw [hn, zero_smul]
  · rw [h _ (bump_mem hn) k hk, smul_zero]

theorem slice_eq (H : RingEvolution p S F G) (u : Hy (V n → I → ℂ)) (hf : TReg f) :
    Ev (sliceHat (solve S G (u,f)) = window (trajSol S G (u,f))) := by
  filter_upwards [H.fGenOn, clip_support H u hf] with _ hg h
  ext t : 1
  change vanalyze (fun x => field (window (trajSol S G (u,f))) (tx t x)) = _
  simp only [field_eq]
  exact vanalyze_vsynth' ((h t).finSupp hg.finite).summable

theorem solution [PacketAPI] [SymbolAPI]
    (H : RingEvolution p S F G) (hu : TReg u) (hf : Low p f) :
    RingSolution p S G u f (solve S G (u,f)) := by
  have he := slice_eq H u hf.reg
  have hs := clip_support H u hf.reg
  have hs' : Ev (∀ t, Supported S (sliceHat (solve S G (u,f)) t)) :=
    (hs.and he).mono fun h => by rw [h.2]; exact h.1
  have hl : Low p (solve S G (u,f)) := by
    obtain ⟨A,hA,hy⟩ := trajJet H hu hf
    refine HardProof.low_vsynth H.high.scale hA ?_
      ((hs.and H.sub_cap).mono (fun h t => (h.1 t).mono h.2)) (nice_window H.high hy) ?_
    · refine .of_forall (fun [_] t => ?_)
      simpa only [Int.cast_one, add_comm (1 : ℝ)] using period (trajSol S G (u,f)) 1 t
    · intro k t hv
      exact (H.gate k ((hs.and (visible_ne_zero hv)).mono fun h =>
        by_contra fun hn => h.2 (h.1 t k hn))).1
  refine ⟨hl.packet_of_slice (fun t => H.gate.packet_of_supported (hl.reg.slice t)
    (hs'.mono fun h => h t)), hs', ?_, ?_, ?_⟩
  · filter_upwards [he] with _ he
    rw [he, (window_core _ zero_mem_propCap).self_of_nhds, init]
  · filter_upwards [he, hl.reg.sliceHat_deriv, traj_deriv H u hf.reg] with _ he hs hd
    intro t ht
    have hi : t ∈ interior T := int_time ((abs_cap ht).trans (by norm_num))
    rw [he, (window_core _ ht).self_of_nhds]
    rw [he] at hs
    funext k
    exact (hs t k).unique ((PathJet.derivInterior hd k hi).congr_of_eventuallyEq
      ((window_core _ ht).mono fun _ h => congrFun h k))
  · refine .of_forall fun [_] t ht hn x => ?_
    change field (window (trajSol S G (u,f))) (tx t x) = _
    rw [field_eq, window_off _ ht hn, map_zero]
    rfl

/-- The Duhamel path of initial and incremental contributions.
Used for support propagation. -/
theorem walk (H : RingEvolution p S F G) (u : Hy (V n → I → ℂ)) (hf : TReg f)
    (ht : Ev (t ∈ T)) :
    ∃ (w : Hy (Traj (Λ n × I))) (c : Hy ℝ), (c ≲[poly] 1) ∧
      Ev ((sliceHat (solve S G (u,f)) t = c • w t) ∧
        (∀ s ∈ T, Supported S (w s)) ∧
        (w 0 = prop G t 0 (projOp S (vanalyze u))) ∧
        PathDerivOn T w (fun s => prop G t s (projOp S (sliceHat f s)))) := by
  refine ⟨fun s => prop G t s (trajSol S G (u,f) s), bump t, bump_bound _, ?_⟩
  filter_upwards [H.fGenOn, slice_eq H u hf, traj_support H u hf,
    traj_deriv H u hf, ht] with _ hg he hs hd ht
  exact ⟨by rw [prop_self, he, window_time _ ht]; rfl,
    fun s h => hg.prop_supported h ht (hs s h), by rw [init], test_path hg hd ht⟩

def snap (t : ℝ) : ℝ := if bump (center t) = 0 then 0 else center t

omit [Freq] in
theorem snap_mem (t : ℝ) : snap t ∈ T := by
  unfold snap
  split
  · exact zero_mem
  · exact bump_mem ‹_›

theorem slice_snap (H : RingEvolution p S F G) (u : Hy (V n → I → ℂ)) (hf : TReg f)
    (t : Hy ℝ) :
    Ev (sliceHat (solve S G (u,f)) t = bump (center t) • trajSol S G (u,f) (snap t)) := by
  filter_upwards [slice_eq H u hf] with _ h
  rw [h, window_eq, snap]
  split
  · simp [*]
  · rfl

/-! ## Stability -/

section
variable [PacketAPI] [SymbolAPI]

theorem fuzz {F' : Hy (ℝ → MSym n I I)} {G' : Hy (ℝ → FOp n I I)}
    {u' : Hy (V n → I → ℂ)} {f' : Hy (V (n+1) → I → ℂ)}
    (H : RingEvolution p S F G) (H' : RingEvolution p S F' G')
    (hu : TReg u) (hu' : TReg u') (hf : Low p f) (hf' : Low p f')
    (hd : ∀ t : Hy ℝ, Ev (t ∈ T) → DustOp (G t - G' t))
    (huu : u ≋ u') (hff : f ≋ f') :
    solve S G (u,f) ≋ solve S G' (u',f') := by
  let y : Hy (Traj (Λ n × I)) := trajSol S G (u,f)
  let z : Hy (Traj (Λ n × I)) := trajSol S G' (u',f')
  let g : Hy (Traj (Λ n × I)) := instant (G-G') z + (source S f - source S f')
  have e : Ev (PathDerivOn T (y-z) (instant G (y-z) + g)) := by
    filter_upwards [traj_deriv H u hf.reg, traj_deriv H' u' hf'.reg] with _ h h'
    have d : (instant G y + source S f) - (instant G' z + source S f') =
        instant G (y-z) + g := by
      simp only [g, map_sub, LinearMap.sub_apply]
      abel
    rw [← d]
    exact h.sub h'
  obtain ⟨A,hA,hj⟩ := trajJet H' hu' hf'
  have ap {x x' : Hy (FSeq n I)} (h : Dust (x - x')) : Dust (projOp S x - projOp S x') := by
    simpa only [one_mul, map_sub] using (oBd_projOp 1 S).ap_right h
  have hi : Dust ((y-z) 0) := by
    simp only [y,z, Pi.sub_apply, init]
    exact ap ((hu.fuzz_dist hu').mp huu)
  have hg (s : Hy ℝ) (hs : Ev (s ∈ T)) : Dust (g s) := by
    have hb : OBall poly 1 (z s) 1 := (((hj 1).1 s hs).mono subpow_le_poly).trans hA.1
    exact RBall.add ((hd s hs).ap_one hb)
      (ap (((hf.reg.slice s).fuzz_dist (hf'.reg.slice s)).mp fun x => hff _))
  intro w
  let t : Hy ℝ := w 0
  have h := estimate H e hi hg (.of_forall (snap_mem t))
  have hs : Dust (sliceHat (solve S G (u,f)) t - sliceHat (solve S G' (u',f')) t) := by
    have h' := h.rsmul (bump_bound (center t))
    simp only [Pi.sub_apply, mul_one, smul_sub] at h'
    exact h'.congr (((slice_snap H u hf.reg t).and (slice_snap H' u' hf'.reg t)).mono
      fun e => congrArg₂ (· - ·) e.1.symm e.2.symm)
  simpa only [t, tx_sp] using
    (((solution H hu hf).packet.reg.slice t).fuzz_dist
      ((solution H' hu' hf').packet.reg.slice t)).mpr hs (sp w)

end

end

/-! ## Integrating tariff costs -/

section
variable [Freq]

-- For a path with polynomial second derivative, over a tiny
-- interval, the difference quotient differs from the derivative
-- by only dust. Allow more generally scaling by r.

theorem linearize {w v z : Hy (Traj I)} {s t r : Hy ℝ}
    (h : Ev (PathDerivOn T w v)) (h' : Ev (PathDerivOn T v z))
    (hb : ∀ u : Hy ℝ, Ev (u ∈ T) → OBall poly 1 (z u) 1)
    (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T)) (hd : Tiny (t-s)) (hr : r * (t-s) ≲[poly] 1) :
    Dust (r • (w t - w s) - (r * (t-s)) • v s) := by
  have he : Ev (uIcc s t ⊆ T) :=
    (hs.and ht).mono fun h => isPreconnected_Icc.ordConnected.uIcc_subset h.1 h.2
  have de : Ev (PathDerivOn (uIcc s t) (fun u => w u - (u-s) • v s)
      (fun u => v u - v s)) := by
    filter_upwards [h,he] with _ h he
    refine (h.mono he).sub ?_
    intro i u _
    simpa using (((hasDerivAt_id' u).sub_const s).smul_const (v s i)).hasDerivWithinAt
  have hv (u : Hy ℝ) (hu : Ev (u ∈ uIcc s t)) : OBall poly 1 (v u - v s) |t-s| := by
    have h := RBall.mean h' (.of_forall isPreconnected_Icc) hs
      ((he.and hu).mono fun h => h.1 h.2) hb
    simp only [one_mul] at h
    exact h.trans (.of_le (.of_forall (abs_nonneg _)) (hu.mono fun h => by
      rcases mem_uIcc.mp h with ⟨hs,ht⟩|⟨ht,hs⟩
      · exact (abs_of_nonneg (sub_nonneg.mpr hs)).le.trans
          ((sub_le_sub_right ht s).trans (le_abs_self _))
      · rw [abs_sub_comm u, abs_sub_comm t]
        exact (abs_of_nonneg (sub_nonneg.mpr hs)).le.trans
          ((sub_le_sub_left ht s).trans (le_abs_self _))))
  have hq := RBall.mean de (.of_forall isPreconnected_uIcc)
    (.of_forall left_mem_uIcc) (.of_forall right_mem_uIcc) hv
  simp only [sub_self, zero_smul, sub_zero] at hq
  have hq' := hq.rsmul (a := r) (.refl _)
  have val : Dust (r • (w t - (t-s) • v s - w s)) := by
    obtain ⟨c,hc,hc'⟩ := hq'
    exact ⟨c,hc,tiny_iff_little.mp (by fgrow [hd, hr, hc'])⟩
  exact val.congr (.of_forall (by
    intro; simp only [smul_sub, smul_smul]; exact sub_right_comm ..))

theorem many_steps : ∃ m : Hy ℕ, Ev (0 < (m : ℝ)) ∧ Tiny ((m : ℝ)⁻¹) := by
  obtain ⟨d,h,hpos⟩ := poly.exists_eps
  obtain ⟨m,hm⟩ := ev_exists.mp (show Ev (∃ m : ℕ, d⁻¹ < (m : ℝ)) from
    .of_forall (exists_nat_gt _))
  have hh : Ev (|d⁻¹| ≤ |(m : ℝ)|) := by
    filter_upwards [hm,hpos] with _ hm hd
    rw [abs_of_pos (inv_pos.mpr hd), abs_of_nonneg (Nat.cast_nonneg _)]
    exact hm.le
  exact ⟨m,(hm.and hpos).mono (fun h => (inv_pos.mpr h.2).trans h.1), by fgrow [h,hpos,hh]⟩

def point (t : ℝ) (m j : ℕ) : ℝ := j * (t / m)

omit [Freq] in
theorem point_mem {t : ℝ} {m j : ℕ} (ht : t ∈ T) (hm : 0 < (m : ℝ)) (hj : j ≤ m) :
    point t m j ∈ T := by
  have h : |point t m j| ≤ |t| := by
    rw [point, abs_mul, abs_div, abs_of_pos hm, abs_of_nonneg (Nat.cast_nonneg _),
      ← mul_div_assoc, div_le_iff₀ hm, mul_comm |t|]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (abs_nonneg _)
  have ha := abs_le.mp (h.trans (abs_time ht))
  exact ⟨by simpa only [neg_div] using ha.1, ha.2⟩

variable {b : Budget} {X : Hy Type} {τ : Tariff b X} {t A : Hy ℝ}

theorem path_cost {w v : Family (ℝ → X → Arr I)}
    (h : ∀ i : Family X,
      Ev (PathDerivOn T (fun s => w s i) (fun s => v s i)) ∧
      ∃ z : Hy (Traj I), Ev (PathDerivOn T (fun s => v s i) z) ∧
        (∀ s : Hy ℝ, Ev (s ∈ T) → OBall poly 1 (z s) 1))
    (hi : τ.Cost (w 0) A) (hv : ∀ s : Hy ℝ, Ev (s ∈ T) → τ.Cost (v s) A)
    (hA : Tame A) (ht : Ev (t ∈ T)) :
    τ.Cost (w t) A := by
  obtain ⟨m,hm,hd⟩ := many_steps
  let f : Family (ℕ → X → Arr I) := fun j =>
    w (point t m (j+1)) - w (point t m j)
  have term (j : Hy ℕ) (hj : Ev (j ∈ Finset.range m)) :
      τ.Cost (f j) ((m : ℝ)⁻¹ * A) := by
    let s : Hy ℝ := point t m j
    let u : Hy ℝ := point t m (j+1)
    have hp : Ev (s ∈ T ∧ u ∈ T) := by
      filter_upwards [hj,hm,ht] with _ hj hm ht
      rw [Finset.mem_range] at hj
      exact ⟨point_mem ht hm hj.le, point_mem ht hm hj⟩
    have he : Ev ((m : ℝ) * (u-s) = t) := by
      filter_upwards [hm] with _ hm
      simp only [u,s,point,Nat.cast_add,Nat.cast_one, add_mul, one_mul, add_sub_cancel_left]
      exact mul_div_cancel₀ _ hm.ne'
    have cheap {c : Budget} : (m : ℝ) * (u-s) ≲[c] 1 :=
      .trans (.of_ev_eq he) (time_cost ht)
    have tiny : Tiny (u-s) := by fgrow [hd,cheap (c := poly),hm]
    have cost : τ.Cost ((m : ℝ) • f j) A := by
      refine ((hv s (hp.mono And.left)).rsmul₁ cheap).of_dust hA (fun i => ?_)
      obtain ⟨h₁,z,h₂,hb⟩ := h i
      exact (linearize h₁ h₂ hb (hp.mono And.left) (hp.mono And.right) tiny cheap).congr
        (.of_forall rfl)
    refine (cost.rsmul (r := (m : ℝ)⁻¹) (.refl _) (by fgrow [hm])).congr ?_
    exact hm.mono fun hm => inv_smul_smul₀ hm.ne' _
  have hs : τ.Cost (∑ j ∈ Finset.range m, f j) A := by
    refine Tariff.Cost.hsum (w := fun _ => (m : ℝ)⁻¹ * A) hA.nz ?_ term
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    fgrow []
  refine (hs.add hi).congr ?_
  filter_upwards [hm] with _ hm
  rw [Finset.sum_range_sub (fun j => w (point t m j))]
  simp [point, mul_div_cancel₀ _ hm.ne']

end

section
variable [PacketAPI] [SymbolAPI] [Freq] [Fintype I]
    {p t A : Hy ℝ} {S : Hy (Set (Λ n × I))}
    {F : Hy (ℝ → MSym n I I)} {G : Hy (ℝ → FOp n I I)}
    {b : Budget} {X : Hy Type} {τ : Tariff b X}

theorem transported (H : RingEvolution p S F G) {f : Hy (V (n+1) → I → ℂ)}
    (hf : TReg f) (ht : Ev (t ∈ T)) :
    ∃ z : Hy (Traj (Λ n × I)),
      Ev (PathDerivOn T (fun s => prop G t s (source S f s)) z) ∧
      (∀ s : Hy ℝ, Ev (s ∈ T) → OBall poly 1 (z s) 1) := by
  refine ⟨fun s => prop G t s (source S (pd 0 f) s - G s (source S f s)),
    ((H.fGenOn.and ht).and (source_deriv S hf)).mono
      (fun h => h.1.1.transport_deriv h.1.2 h.2), fun s hs => ?_⟩
  have bd {u : Hy (V (n+1) → I → ℂ)} (hu : TReg u) :
      OBall poly 1 (source S u s) 1 :=
    (oBd_projOp 1 S).ap_one (hu.slice s).vsoft.ball
  have g := (H.ring s hs).symbol.slice.boxGen_bd H.high.gap H.high.tame H.gate
  have gd : OBd poly 1 1 (G s) 1 := ((g.mono subpow_le_poly).trans H.high.tame.1).congr
    ((H.gen.and hs).mono fun h => (h.1 s h.2).symm)
  exact (H.prop_bound poly hs ht).ap_one ((bd (hf.pd 0)).sub (gd.ap_one (bd hf)))

theorem cost [Testable X] {u : Family (X → V n → I → ℂ)} {f : Family (X → V (n+1) → I → ℂ)}
    (H : RingEvolution p S F G) (hf : ∀ i : Family X, TReg (f i))
    (hA : Tame A) (hu' : τ.FieldCost u A) (hf' : τ.SliceCost f A) :
    τ.SliceCost (fun i => solve S G (u i,f i)) A := by
  have raw (t : Hy ℝ) (ht : Ev (t ∈ T)) :
      τ.Cost (fun i => trajSol S G (u i,f i) t) A := by
    let w : Family (ℝ → X → FSeq n I) := fun s i => prop G t s (trajSol S G (u i,f i) s)
    let v : Family (ℝ → X → FSeq n I) := fun s i => prop G t s (source S (f i) s)
    have hi : τ.Cost (w 0) A := by
      simp only [w,init]
      exact (hu'.cost.map₁ (oBd_projOp 1 S)).map₁ (H.prop_bound b (.of_forall zero_mem) ht)
    have hv (s : Hy ℝ) (hs : Ev (s ∈ T)) : τ.Cost (v s) A :=
      ((hf' s).cost.map₁ (oBd_projOp 1 S)).map₁ (H.prop_bound b hs ht)
    suffices τ.Cost (w t) A by simpa only [w, prop_self, LinearMap.id_apply]
    refine path_cost (w := w) (v := v) (fun i => ⟨?_, transported H (hf i) ht⟩) hi hv hA ht
    exact ((H.fGenOn.and ht).and (traj_deriv H (u i) (hf i))).mono fun h =>
      test_path h.1.1 h.2 h.1.2
  intro t
  refine Tariff.Cost.congr ((raw (snap t) (.of_forall (snap_mem t))).rsmul₁
    (bump_bound (center t))) ?_
  have he : Ev (∀ i, sliceHat (solve S G (u i, f i)) t =
      bump (center t) • trajSol S G (u i, f i) (snap t)) :=
    Testable.ev_all fun i => slice_snap H (u i) (hf i) t
  exact he.mono fun h => (funext h).symm
end

public section

attribute [local instance] make

theorem endorse [PacketAPI] [SymbolAPI] : @DuhamelAPI make where
  solution := solution
  solve_cost hr _ hf := cost hr (fun i => (hf i).reg)
  solve_fuzz := fuzz

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Solver.endorse
end

end Solver
end

/-!
# Support propagation

V.D1.3. We don't need to partition the initial state: for each
transported contribution we assume that all rays through the product
of position and frequency halos are good. Thus:

* The assumption (and avoidance of a target) still holds through
  support of a smooth symbol cutting off to these halos, by saturation.
* The Weyl cutoff and gate projection reproduce input. By Egorov the
  contribution can thus be written with a symbol supported in the
  transported set. Localization gives vanishing at the avoided target.
* This carries over to Duhamel by testing the exact finite dynamics.
-/

namespace Route
open scoped Ultra.Plateau.Tac

open Ultra Micro Set Localize
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

local notation "T" => propInterval
local notation "K" => capFreq

variable {n : ℕ} {I : Type} [Freq] [Fintype I]
    {p s t : Hy ℝ} {u : Hy (V n → I → ℂ)}
    {S : Hy (Set (Λ n × I))}
    {F : Hy (ℝ → MSym n I I)} {G : Hy (ℝ → FOp n I I)}
    {h : Hy (ℝ → PS n → ℝ)}

/-! ## Enlarging the corridor of rays -/

theorem step {x y z : Hy (V n)}
    (h : ‖z - x‖ ≺ₛ p) (g : ‖y - x‖ ≺ₛ p) :
    ‖z - y‖ ≺ₛ p := by
  refine norm_near_small h ?_
  simpa only [sub_sub_sub_cancel_left, norm_sub_rev] using g

variable [DecidableEq I]

theorem start {z : Hy (PS n)} (hr : GoodRay subpow 1 p h S F s z t) :
    (‖z.2‖ ≐ₛ p) ∧ ClearGate p S z.2 := by
  have hr' := And.intro (hr.freq s (.of_forall left_mem_uIcc))
    (hr.clear s (.of_forall left_mem_uIcc))
  simpa only [ray_self] using hr'

theorem corridor (hp : High p) (hu : TReg u)
    (P : Hy (PS n) → Prop) (hP : Plateau P)
    (hall : ∀ z : Hy (PS n), PhaseHalo p u z →
      GoodRay subpow 1 p h S F s z t ∧ P (ray h s z t)) :
    ∃ a : Hy (MSym n I I), CompactBand p 1 1 a ∧
      (∀ z : Hy (PS n), PhaseHalo p u z → Ev (a z = 1)) ∧
      ∀ z : Hy (PS n), Ev (z ∈ tsupport a) →
        GoodRay subpow 1 p h S F s z t ∧ P (ray h s z t) := by
  let Q (z : Hy (PS n)) := GoodRay subpow 1 p h S F s z t ∧ P (ray h s z t)
  let X (x : Hy (V n)) := ∃ y : Hy (V n), ¬ Tiny ‖u y‖ ∧ ‖y - x‖ ≺ₛ 1
  let Y (ξ : Hy (V n)) := ∃ k : Hy (Λ n), Spect u k ∧ ‖freq k - ξ‖ ≺ₛ p
  have hQ : Plateau Q := .and (by plateau [plat_jet, plat_bound]) (hP.pull fun z => ray h s z t)
  have hX : Plateau fun x => ¬ X x := by plateau [plat_tiny, plat_bound]
  have hY : Plateau fun ξ => ¬ Y ξ := by plateau [plat_spect, plat_bound]
  have per (x : Hy (V n)) (k : Hy (Λ n)) : X x → X (x + grid k) := by
    rintro ⟨y, hy, hd⟩
    exact ⟨y + grid k, fun h => hy (h.of_eq (hu.per.mono fun h => congrArg norm (h y k))),
      by simpa using hd⟩
  obtain ⟨b,hb,hper,hb1,hbs⟩ := period_cut
    (Q := fun x => ∀ ξ : Hy (V n), Y ξ → Q (x, ξ))
    hX (.all (.imp (hY.pull Prod.snd) hQ)) (.of_forall zero_lt_one)
    (fun _ ⟨y,hy,h⟩ x g ξ hξ => hall (x, ξ) ⟨⟨y,hy,step h g⟩,hξ⟩)
    ⟨⟨grid, grid_zero⟩, grid_add⟩ per
  simp only [inv_one] at hb
  obtain ⟨c,hc,hc1,hcs⟩ := halo_cut
    (Q := fun ξ => ∀ x : Hy (V n), Ev (x ∈ tsupport b) → Q (x, ξ))
    hY (.all (.imp (by plateau) (hQ.pull Prod.swap))) hp.scale.pos
    (fun _ ⟨k,hk,h⟩ ξ g x hx => hbs x hx ξ ⟨k,hk,step h g⟩)
  let a : Hy (MSym n I I) := fun z => b z.1 • c z.2 • 1
  have hs (z : Hy (PS n)) (hz : Ev (z ∈ tsupport a)) : Q z := by
    have h : Ev (z.1 ∈ tsupport b ∧ z.2 ∈ tsupport c) := by
      filter_upwards [hz] with _ hz
      refine closure_minimal ?_ ((isClosed_tsupport b).prod (isClosed_tsupport c)) hz
      exact fun w hw =>
        ⟨subset_tsupport b (show b w.1 ≠ 0 from fun e => hw (by simp only [a, e, zero_smul])),
         subset_tsupport c (show c w.2 ≠ 0 from fun e => hw (by simp only [a, e, zero_smul, smul_zero]))⟩
    exact hcs _ h.right _ h.left
  refine ⟨a, ⟨?_, fun x ξ => ?_, fun x ξ h =>
    (start (hs (x, ξ) (h.mono fun h => subset_tsupport _ h)).1).1⟩, fun z hz => ?_, hs⟩
  · exact hper.mono fun h ξ x k => congrArg (· • _) (h x k)
  · exact ((GoodAt.of_x (hb x)).smul
      ((GoodAt.of_ξ (hc ξ)).smul (.const (.const _)))).mono (by fgrow [])
  · exact ((hb1 _ hz.1).and (hc1 _ hz.2)).mono fun h => by simp [a,h]

theorem send [EgorovAPI] {a : Hy (MSym n I I)} (H : RingEvolution p S F G)
    (hh : HamSmooth h) (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T))
    (ha : CompactBand p 1 1 a)
    (hr : ∀ z : Hy (PS n), Ev (z ∈ tsupport a) →
      GoodRay subpow 1 p h S F s z t) :
    ∃ b : Hy (MSym n I I), CompactBand p 1 1 b ∧
      Ev (∀ z ∈ tsupport b, z.2 ≠ 0 ∧ ray h t z s ∈ tsupport a) ∧
      DustOp (op K (1/2) b - transmit G G t s (op K (1/2) a)) := by
  let D : Hy (MSym n I I → FOp n I I) :=
    fun b => op K (1/2) b - transmit G G t s (op K (1/2) a)
  let P (m : ℕ) (b : Hy (MSym n I I)) := CompactBand p 1 1 b ∧
    Ev (∀ z ∈ tsupport b, z.2 ≠ 0 ∧ ray h t z s ∈ tsupport a) ∧
    Ev (Maps 1 1 (D b)) ∧ bdNorm 1 1 (D b) ≲ₛ p⁻¹ ^ m
  have hp : p⁻¹ ≺ₛ 1 := by fgrow [H.high.large]
  have ex (j : ℕ) : ∃ b : Hy (MSym n I I), ∀ m ≤ j, P m b := by
    obtain ⟨b,hb,hb',hd⟩ := H.egorov hh hs ht ha hr j
    refine ⟨b, fun m hm => ⟨hb,hb',hd.maps,hd.norm.trans ?_⟩⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    simp only [pow_add]
    have hk : p⁻¹ ^ k ≲ₛ 1 := by simpa using hp.bound.pow k
    fgrow [hk]
  obtain ⟨b,hb⟩ := Plateau.diag (p := P) (fun _ => by plateau [plat_jet, plat_bound]) ex
  exact ⟨b,(hb 0).1,(hb 0).2.1,RBd.iff.mpr ⟨(hb 0).2.2.1,
    tiny_iff_little.mp (tiny_of_decay hp (.refl _) (fun k => by simpa only [mul_one] using (hb k).2.2.2))⟩⟩

/-! ## Reproducing the input -/

variable [PacketAPI]

theorem through (hp : High p) (hu : TReg u)
    (hr : ∀ z : Hy (PS n), PhaseHalo p u z →
      GoodRay subpow 1 p h S F s z t) :
    Packet p u ∧ Dust (projOp S (vanalyze u) - vanalyze u) := by
  have hk (k : Hy (Λ n)) (hv : Spect u k) :
      (‖freq k‖ ≐ₛ p) ∧ ClearGate p S (freq k) := by
    obtain ⟨x,hx⟩ := not_forall.mp (mt Fuzz.zero_iff.mpr (fun e => hu.fuzz_iff.mp e k hv))
    refine start (z := (x, freq k)) (hr (x,freq k) ⟨⟨x,hx,?_⟩,⟨k,hv,?_⟩⟩)
    all_goals simp only [sub_self,norm_zero]; fgrow [hp.large]
  exact ⟨⟨hu, fun k hv => (hk k hv).1⟩,
    hu.dust_proj fun k hv i => (hk k hv).2.mono fun g => g k (by simp) i⟩

variable [SymbolAPI]

theorem reproduce {a : Hy (MSym n I I)} (hp : High p) (hu : Packet p u)
    (ha : Band p 1 1 a) (he : ∀ z : Hy (PS n), PhaseHalo p u z → Ev (a z = 1)) :
    act K (1/2) a u ≋ u := by
  have h : Band p 1 1 (a - 1) := ha.sub (.const (.const _) .one)
  have h1 : act K (1/2) 1 u ≋ u := by
    simp only [act_eq, op_one]
    exact (hu.low.safe hp.scale).fuzz_hard
  refine Fuzz.trans (Fuzz.sub_zero_iff.mp ?_) h1
  simp only [← LinearMap.sub_apply, ← map_sub]
  refine Fuzz.zero_iff.mpr fun x => ?_
  by_cases hit : ∃ y : Hy (V n), ¬ Tiny ‖u y‖ ∧ ‖y-x‖ ≺ₛ 1
  · obtain ⟨y, hy, hxy⟩ := hit
    refine h.reg.act_point_tiny hp.gap .one (h.on_packet hu hp.scale) _ fun k hk w ξ hw hξ => ?_
    have he' := he (w,ξ) ⟨⟨y,hy,step hxy (by fgrow [hp.large, hw])⟩,
      k,hk,by simpa only [norm_sub_rev] using small_of_gap hξ hp.large le_rfl⟩
    exact .of_zero (he'.mono fun e => by simp [e])
  · exact h.reg.act_point_tiny_of_input hp.gap .one (h.on_packet hu hp.scale) _
      fun y hy => by_contra fun hn => hit ⟨y,hn,by fgrow [hp.large, hy]⟩

/-! ## A single contribution -/

omit [Freq] [PacketAPI] [SymbolAPI] in
theorem back {X : Type} {U : ℝ → Op X X} {L : Set X} {x : Arr X}
    {r v : ℝ} (hu : FGenOn T L U) (hr : r ∈ T) (hv : v ∈ T)
    (hx : Supported L x) :
    Supported L (adj (prop U r v) x) ∧
    adj (prop U v r) (adj (prop U r v) x) = x := by
  have e : adj (LinearMap.id : Op X X) = LinearMap.id := by
    refine LinearMap.ext fun y => funext fun i => ?_
    rw [adj_apply, LinearMap.id_apply, LinearMap.id_apply, pair_unit_left]
  constructor
  · have h := ((hu.prop_sub_box hv hr).adjoint.out.write x).add hx
    rwa [adj_sub, e, LinearMap.sub_apply, LinearMap.id_apply, sub_add_cancel] at h
  · rw [← LinearMap.comp_apply, ← adj_comp_of_finSupp, hu.comp hr hv hr,
      prop_self, e, LinearMap.id_apply]
    intro i
    have h := (((hu.prop_sub_box hr hv).out.write (unit i)).finSupp hu.finite).add (.unit i)
    rwa [LinearMap.sub_apply, LinearMap.id_apply, sub_add_cancel] at h

variable [HardAPI] [EgorovAPI]

/-- The contribution lies in the range of some cutoff at arrival
(up to dust). `P` specifies a target avoidance condition. -/
theorem arrive (H : RingEvolution p S F G)
    (hh : HamSmooth h) (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T))
    (hu : TReg u)
    (P : Hy (PS n) → Prop) (hP : Plateau P)
    (hall : ∀ z : Hy (PS n), PhaseHalo p u z →
      GoodRay subpow 1 p h S F s z t ∧ P (ray h s z t)) :
    ∃ (b : Hy (MSym n I I)) (v : Hy (V n → I → ℂ)),
      Band p 1 1 b ∧ Packet p v ∧
      (∀ z : Hy (PS n), Ev (z ∈ tsupport b) → P @z) ∧
      Dust (vanalyze (act K (1/2) b v) - prop G t s (projOp S (vanalyze u))) := by
  obtain ⟨a,ha,h1,hr⟩ := corridor H.high hu P hP hall
  obtain ⟨b,hb,hbs,hd⟩ := send H hh hs ht ha (fun z hz => (hr z hz).1)
  have ha := ha.band H.high.scale .one .one
  -- Back up using inverse adjoint.
  let x : Hy (FSeq n I) := projOp S (vanalyze u)
  let y : Hy (FSeq n I) := adj (prop G s t) x
  have he : Ev (Supported S y ∧ adj (prop G t s) y = x) := by
    filter_upwards [H.fGenOn,hs,ht] with _ hg hs ht
    exact back hg hs ht (supported_projOp _ _)
  have hi : OBd poly 1 1 (adj (prop G s t)) 1 := by
    simpa only [inv_one] using (H.prop_bound poly ht hs).adj
  have hy : OBall poly 1 y 1 := hi.ap_one ((oBd_projOp 1 S).ap_one hu.vsoft.ball)
  refine ⟨b, vsynth y, hb.band H.high.scale .one .one,
    H.gate.packet H.high he.left hy, ?_, ?_⟩
  · intro z hz
    have hv := (hbs.and hz).mono fun h => h.1 z h.2
    refine (hP.ev_congr ?_).mp (hr _ hv.right).2
    filter_upwards [hh 4, hv.left] with _ hh hz
    have hg : Hamilton univ 3 h := ⟨isOpen_univ, isPreconnected_univ, by decide, hh⟩
    rw [hg.ray_ray trivial hz trivial trivial, ray_self]
  · -- Reproduce at source and transport the error.
    obtain ⟨hpk,hproj⟩ := through H.high hu (fun z hz => (hall z hz).1)
    let u' : Hy (V n → I → ℂ) := realize (projOp S) u
    have hu' : TReg u' := hu.realize_proj S
    have hf : u' ≋ u := (hu'.fuzz_dist hu).mpr (hproj.congr
      ((hu.vanalyze_proj S).mono fun e => congrArg (· - _) e.symm))
    have hrp := ((ha.reg.act_reg .one (1/2) hu').fuzz_dist hu').mp
      ((ha.reg.act_fuzz .one _ hu' hu hf).trans
        ((reproduce H.high hpk ha h1).trans hf.symm))
    have herr := (H.prop_bound poly hs ht).ap_right hrp
    simp only [vanalyze_act,map_sub,mul_one] at herr
    refine ((hd.ap_one hy).add herr).congr ?_
    filter_upwards [(H.gate.soft H.high he.left hy).vanalyze_vsynth,
      hu.vanalyze_proj S, he.right] with _ ey ex e
    change vanalyze u' = x at ex
    rw [LinearMap.sub_apply, transmit, LinearMap.comp_apply, LinearMap.comp_apply,
      e, ex, sub_add_sub_cancel, vanalyze_act, ey]

/-! ## Solution path -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [Freq] [PacketAPI] [SymbolAPI] [HardAPI] [EgorovAPI] in
theorem test_path {X : Type} (L : Arr X →ₗ[ℂ] E)
    {U : Set X} (hf : U.Finite)
    {w v : Traj X} (hd : PathDerivOn T w v)
    (hw : ∀ r ∈ T, Supported U (w r)) (hv : ∀ r ∈ T, Supported U (v r))
    {r : ℝ} (hr : r ∈ T) :
    ∃ q ∈ uIcc 0 r, ‖L (w r)‖ ≤ ‖L (w 0)‖ + ‖L (v q)‖ := by
  let := hf.fintype
  have he {x} (hx : Supported U x) :
      L x = ∑ i : U, x i • L (unit i.val) := by
    simp only [← map_smul, ← map_sum, hx.sum_unit]
  have hs : uIcc 0 r ⊆ T := uIcc_subset_Icc (cap_sub zero_mem_propCap) hr
  have h (q) (hq : q ∈ uIcc 0 r) :
      HasDerivWithinAt (fun a => L (w a)) (L (v q)) (uIcc 0 r) q := by
    rw [he (hv q (hs hq))]
    refine (HasDerivWithinAt.fun_sum (fun (i : U) _ =>
      ((hd i q (hs hq)).mono hs).smul_const (L (unit i.val)))).congr_of_mem
      (fun a ha => he (hw a (hs ha))) hq
  by_contra! hn
  have hb (q) (hq : q ∈ uIcc 0 r) : ‖L (v q)‖ < ‖L (w r)‖ - ‖L (w 0)‖ :=
    lt_sub_iff_add_lt'.mpr (hn q hq)
  have hg := (convex_uIcc ..).norm_image_sub_le_of_norm_hasDerivWithin_le h
    (fun q hq => (hb q hq).le) left_mem_uIcc right_mem_uIcc
  have h1 : ‖r - 0‖ < 1 := by
    rw [sub_zero, Real.norm_eq_abs, abs_lt]
    exact ⟨lt_of_lt_of_le (by norm_num) hr.1, lt_of_le_of_lt hr.2 (by norm_num)⟩
  exact not_lt_of_ge (norm_sub_norm_le ..) (hg.trans_lt (mul_lt_of_lt_one_right
    ((norm_nonneg _).trans_lt (hb 0 left_mem_uIcc)) h1))

attribute [local instance] Solver.make Solver.endorse

variable {f : Hy (V (n+1) → I → ℂ)}

theorem avoid (H : RingEvolution p S F G) (hh : HamSmooth h)
    (hu : TReg u) (hf : Low p f) (ht : Ev (t ∈ T))
    (P : Hy (PS n) → Prop) (hP : Plateau P)
    (hall : ∀ (s : Hy ℝ) (z : Hy (PS n)), Departure p u f t s z →
      GoodRay subpow 1 p h S F s z t ∧ P (ray h s z t))
    (L : Hy (FSeq n I →ₗ[ℂ] E))
    (hd : ∀ x : Hy (FSeq n I), Dust x → Ev (Supported (portBox K) x) → Tiny ‖L x‖)
    (ha : ∀ (a : Hy (MSym n I I)) (v : Hy (V n → I → ℂ)),
      Band p 1 1 a → Packet p v →
      (∀ z : Hy (PS n), Ev (z ∈ tsupport a) → P @z) →
      Tiny ‖L (vanalyze (act K (1/2) a v))‖) :
    Tiny ‖L (sliceHat (Duhamel.solve S G (u,f)) t)‖ := by
  have leg {s : Hy ℝ} (hs : Ev (s ∈ T)) {g : Hy (V n → I → ℂ)} (hg : TReg g)
      (hdep : ∀ z : Hy (PS n), PhaseHalo p g z → Departure p u f t s z) :
      Tiny ‖L (prop G t s (projOp S (vanalyze g)))‖ := by
    obtain ⟨b,v,hb,hv,hbs,herr⟩ := arrive H hh hs ht hg P hP
      (fun z hz => hall s z (hdep z hz))
    have hd' := hd _ herr (by
      filter_upwards [H.fGenOn,H.sub_cap,hs,ht] with _ hgen hsub hs ht
      rw [vanalyze_act]
      exact ((box_op ..).out.write _).sub
        ((hgen.prop_supported hs ht (supported_projOp _ _)).mono hsub))
    simp only [map_sub] at hd'
    exact ((ha _ _ hb hv hbs).add hd').of_bound (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_le_norm_add_norm_sub ..)))
  obtain ⟨w,c,hc,h⟩ := Solver.walk H u hf.reg ht
  let v : Hy (Traj (Λ n × I)) := fun s => prop G t s (projOp S (sliceHat f s))
  have ex : Ev (∃ s ∈ uIcc 0 t, ‖L (w t)‖ ≤ ‖L (w 0)‖ + ‖L (v s)‖) := by
    filter_upwards [h,H.fGenOn,ht] with _ h hg ht
    exact test_path L hg.finite h.2.2.2 h.2.1
      (fun _ hs => hg.prop_supported hs ht (supported_projOp _ _)) ht
  obtain ⟨s,hs⟩ := ev_exists.mp ex
  have hz := cap_sub zero_mem_propCap
  have hv : Tiny ‖L (v s)‖ :=
    leg ((hs.and ht).mono fun h => uIcc_subset_Icc hz h.2 h.1.1) (hf.reg.slice s)
      (fun _ h => .inr ⟨hs.left,h⟩)
  have hi : Tiny ‖L (w 0)‖ := (leg (.of_forall hz) hu
    (fun _ h => .inl ⟨.of_forall rfl,h⟩)).of_eq
      (h.mono fun h => congrArg (fun a => ‖L a‖) h.2.2.1.symm)
  have ht' : Tiny ‖L (w t)‖ := (hi.add hv).of_bound
    (.of_le (.of_forall (norm_nonneg _)) hs.right)
  refine (ht'.mul_left (x := ‖c‖) (by fgrow [hc])).of_eq ?_
  filter_upwards [h] with _ h
  change _ = ‖L (sliceHat (Solver.solve S G (u,f)) t)‖
  rw [h.1, L.map_smul_of_tower, norm_smul]

theorem finish (H : RingEvolution p S F G) (hh : HamSmooth h)
    (hu : TReg u) (hf : Low p f) (ht : Ev (t ∈ T))
    (hray : ∀ (s : Hy ℝ) (z : Hy (PS n)), Departure p u f t s z →
      GoodRay subpow 1 p h S F s z t) :
    Travel p h u f t (fun x => Duhamel.solve S G (u,f) (tx t x)) := by
  constructor
  · intro x hx
    by_contra! hn
    refine hx (Tiny.of_eq (avoid H hh hu hf ht (fun z => ¬ ‖z.1 - x‖ ≺ₛ 1)
      (by plateau [plat_bound]) (fun s z h => ⟨hray s z h, hn s z h⟩)
      (LinearMap.proj x ∘ₗ vsynth)
      ?_ ?_) ?_)
    · intro _ hd hs
      simp only [LinearMap.comp_apply, LinearMap.proj_apply]
      exact Fuzz.zero_iff.mp (hd.vsynth_cap hs) x
    · intro b v hb hv hp
      simp only [LinearMap.comp_apply, LinearMap.proj_apply]
      refine (hb.reg.act_point_tiny H.high.gap .one (hb.on_packet hv H.high.scale)
        (1/2) (x := x) ?_).of_eq ?_
      · intro _ _ y ξ hy _
        exact by_contra fun hn => hp (y,ξ)
          ((visible_ne_zero hn).mono fun he => subset_tsupport b he)
          (by fgrow [hy,H.high.large])
      · exact (hb.reg.act_reg .one (1/2) hv.reg).vsynth_vanalyze.mono fun e =>
          congrArg (fun a => ‖a x‖) e.symm
    · simp only [LinearMap.comp_apply, LinearMap.proj_apply, sliceHat]
      exact ((H.solution hu hf).packet.reg.slice t).vsynth_vanalyze.mono fun e =>
        congrArg (fun a => ‖a x‖) e
  · intro k hk
    let P (z : Hy (PS n)) :=
      ¬ (‖z.2 - freq k‖ ≺ₛ p ∨ ‖z.2 + freq k‖ ≺ₛ p)
    by_contra hn
    have hentry (i : I) (j : Hy (Λ n))
        (hj : ∀ v : Hy (V n → I → ℂ), ¬ Tiny ‖vanalyze v (j,i)‖ → Spect v k) :
        Tiny ‖sliceHat (Duhamel.solve S G (u,f)) t (j,i)‖ := by
      refine avoid H hh hu hf ht P (by plateau [plat_bound])
        (fun s z h => ⟨hray s z h, fun hv => hn ⟨s,z,h,hv⟩⟩)
        (LinearMap.proj (j,i)) (fun _ hd _ => hd.point (j,i)) ?_
      intro b v hb hv hp
      by_contra hn
      obtain ⟨l,x,ξ,-,hvis,-,-,he⟩ := hb.reg.act_foot .one (1/2) hv.reg (hj _ hn)
      exact hp (x,ξ) ((visible_ne_zero hvis).mono fun he => subset_tsupport b he)
        (he.imp (fun h => small_of_gap h H.high.large le_rfl)
          (fun h => small_of_gap h H.high.large le_rfl))
    obtain ⟨i,hk|hk⟩ := spect_vector.mp hk
    · exact hk (hentry i k (fun _ h => spect_vector.mpr ⟨i,.inl h⟩))
    · exact hk (hentry i (-k) (fun _ h => spect_vector.mpr ⟨i,.inr h⟩))

public section

omit [Freq] in
theorem conclude : @TravelAPI Solver.make where
  travel := finish

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Route.conclude

end

end Route

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

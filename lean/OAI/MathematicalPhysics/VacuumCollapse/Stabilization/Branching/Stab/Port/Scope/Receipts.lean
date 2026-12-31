module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Intercept
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Wavefront
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

/-!
# Ports: response distributions

Hi1–2. We realize the response functionals by distributions, check
their tame parameter dependence and record their covariance. The
transposed acceleration equations use `Intercept`, so include sensor
terms (which are smoothing).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra SmoothBranching.Distr Branching.EAlg SmoothBranching.EAlg MeasureTheory
open scoped SmoothBranching.FastInstances

local notation "G" => Ten ℝ

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}
variable {h : V 4 → G} {f : Ground G} {z : Sky} {v : V n} {x : V 4}

lemma Bib.tame_halo (w : Bib) {H : Hy (V 4 → G)} (ht : HaloTest H x) :
    TameBrief .base (w.repeatTest H) := by
  obtain ⟨K, kc, kh⟩ := exists_compact_mem_nhds x
  have t := ht.support K kh
  exact w.tame kc t fun y k =>
    ⟨t.mono fun a => a.cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top),
      Budget.bound_base.mpr (ht.bound _ _)⟩

structure Audible (b : Scope e n) (M : Ground G →ₗ[ℝ] ℝ) : Prop where
  off {f : Ground G} : Brief f → EqOn f.uncurry 0 b.closedInside → M f = 0
  bound {f : Hy (Ground G)} : TameBrief .base f → ‖M f‖ ≲ 1

variable [Cal.SiteCore] {M : Ground G →ₗ[ℝ] ℝ}

lemma Hut.repeat_eq (p : b.Hut) (w : Bib) :
    EqOn (w.repeatTest h).uncurry h b.closedInside :=
  fun _ hx => (w.here h (p.ki hx)).self_of_nhds

lemma Hut.extend (p : b.Hut) (ht : Test h univ) :
    Brief (b.extend h) ∧ EqOn (b.extend h).uncurry h b.closedInside := by
  obtain ⟨w⟩ := Bib.exists_bib
  exact Classical.epsilon_spec
    (show ∃ f, Brief f ∧ EqOn f.uncurry h b.closedInside from ⟨_, w.brief ht, p.repeat_eq w⟩)

lemma Audible.matching (m : b.Audible M) (p : b.Hut) (ht : Test h univ)
    (hf : Brief f) (eq : EqOn f.uncurry h b.closedInside) :
    M (b.extend h) = M f := by
  rw [← sub_eq_zero, ← map_sub]
  exact m.off ((p.extend ht).1.sub hf) fun _ hx =>
    sub_eq_zero.mpr (((p.extend ht).2 hx).trans (eq hx).symm)

lemma Audible.cont (m : b.Audible M) (p : b.Hut) :
    ContinuousTest (fun h => M (b.extend h)) univ := by
  refine .of_halo isOpen_univ ?_ ?_ ?_
  · intro h a hh ha
    rw [← map_add]
    exact m.matching p (hh.add ha) ((p.extend hh).1.add (p.extend ha).1)
      (fun _ hx => congrArg₂ (· + ·) ((p.extend hh).2 hx) ((p.extend ha).2 hx))
  · intro h hh c
    rw [← map_smul]
    exact m.matching p (hh.const_smul c) ((p.extend hh).1.smul c)
      (fun _ hx => congrArg (c • ·) ((p.extend hh).2 hx))
  · intro x _ a ha
    obtain ⟨w⟩ := Bib.exists_bib
    refine Bound.trans (.of_ev_eq ?_) (m.bound (w.tame_halo ha))
    exact (ha.support _ univ_mem).mono fun h =>
      congrArg _ (m.matching p h (w.brief h) (p.repeat_eq w))

lemma Audible.rep [Calculus] (m : b.Audible M) (p : b.Hut) :
    b.Represents (b.tester M) M := by
  obtain ⟨wk, pair'⟩ := Calculus.dotRealizes (m.cont p) isOpen_univ
  have s x := Calculus.reg_same (wk x trivial)
  have weak x := (s x).weak (wk x trivial)
  have match' h f (ht : Test h univ) (hf : Brief f)
      (eq : EqOn f.uncurry h b.closedInside) : dotPair (b.tester M) h = M f :=
    (dotPair_congr (fun _ _ => s _) wk ht).trans
      ((pair' h ht).trans (m.matching p ht hf eq))
  refine ⟨weak, fun c => Calculus.reg_rf ((s _).symm.clean c), fun ht => match' _ _ ht, ?_⟩
  intro x hx
  apply Same.of_dotPair_eq_zero (p.closedInside_closed.isOpen_compl.mem_nhds hx) (weak x)
  intro h ht
  refine (match' _ _ (ht.mono (subset_univ _)) Brief.zero ?_).trans (map_zero M)
  exact fun _ hy => (image_eq_zero_of_notMem_tsupport (fun ha => ht.support ha hy)).symm

lemma Represents.repeat_pair {T L} (rep : b.Represents T L) (p : b.Hut)
    (w : Bib) (ht : Test h univ) :
    dotPair T h = L (w.repeatTest h) :=
  rep.pair ht (w.brief ht) (p.repeat_eq w)

variable [Cusp.Engine] [Tracks]

namespace Stand

variable (p : b.Stand)
include p

lemma remainder_force (hf : Brief f) :
    b.LG z f = b.LR z f - b.LB (b.C z) f := by
  change _ = _ - b.B f ⬝ᵥ b.C z
  rw [dotProduct_comm, b.C_dot, ← p.macros.ret_green hf, map_sub, Pi.sub_apply]
  exact (sub_sub_cancel ..).symm

lemma audible_B (v) : b.Audible (b.LB v) where
  off {f} hf off' := by
    change b.B f ⬝ᵥ v = _
    rw [p.support.B_zero hf off', zero_dotProduct]
  bound {f} hf := by
    refine Bound.trans (.of_le (Ev.of_forall (norm_nonneg _)) ?_)
      ((Budget.bound_base.mp (p.macros.B_bound hf)).const_mul ‖dotDual v‖)
    apply Ev.of_forall
    intro
    rw [show b.LB v f = dotDual v (b.B f) from dotProduct_comm (b.B f) v]
    exact (dotDual v).le_opNorm _

lemma audible_R (hz : z ∈ b.recv) : b.Audible (b.LR z) where
  off hf h := p.read_zero hf.ret hz fun _ hx _ => h hx
  bound hf := Budget.bound_base.mp ((p.macros.ret_bound hf.toTameRet).sky hz (.const _)).val

lemma audible_G (hz : z ∈ b.recv) : b.Audible (b.LG z) where
  off hf h := by
    rw [p.remainder_force hf, (p.audible_R hz).off hf h, (p.audible_B _).off hf h, sub_zero]
  bound hf := Budget.bound_base.mp ((p.macros.green_bound (hf.full _)).sky hz (.const _)).val

variable [Calculus]

lemma rep_B (v) : b.Represents (b.testerB v) (b.LB v) := (p.audible_B v).rep p.hut

lemma rep_R (hz : z ∈ b.recv) : b.Represents (b.testerR z) (b.LR z) :=
  (p.audible_R hz).rep p.hut

lemma rep_G (hz : z ∈ b.recv) : b.Represents (b.testerG z) (b.LG z) :=
  (p.audible_G hz).rep p.hut

lemma remainder (hz : z ∈ b.recv) (x) :
    b.testerG z =ᵈ[x] b.testerR z - b.testerB (b.C z) := by
  obtain ⟨w⟩ := Bib.exists_bib
  refine .of_dotPair univ_mem ((p.rep_G hz).weak x)
    (((p.rep_R hz).weak x).sub ((p.rep_B _).weak x)) ?_
  intro h ht
  rw [sub_dotPair (fun _ _ => (p.rep_R hz).weak _) (fun _ _ => (p.rep_B _).weak _) ht,
    (p.rep_G hz).repeat_pair p.hut w ht, (p.rep_R hz).repeat_pair p.hut w ht,
    (p.rep_B _).repeat_pair p.hut w ht, p.remainder_force (w.brief ht)]

lemma future (hz : z ∈ b.recv) (hx : z.t < x 0) : b.testerR z =ᵈ[x] 0 := by
  obtain ⟨w⟩ := Bib.exists_bib
  apply Same.of_dotPair_eq_zero ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hx)
    ((p.rep_R hz).weak x)
  intro h ht
  rw [(p.rep_R hz).repeat_pair p.hut w (ht.mono (subset_univ _))]
  apply p.read_zero (w.brief ht).ret hz
  intro y hy le
  rw [p.hut.repeat_eq w hy]
  exact image_eq_zero_of_notMem_tsupport (fun ha => le.not_gt (ht.support ha))

lemma R_test (hz : z ∈ b.recv) (ht : Test h univ) :
    Sm (fun y => dotPair (b.testerR y) h) z := by
  obtain ⟨w⟩ := Bib.exists_bib
  apply ((p.macros.ret (w.brief ht).ret).sky hz).congr
  filter_upwards [p.geom.recv.isOpen.mem_nhds hz] with y hy
  exact (p.rep_R hy).repeat_pair p.hut w ht

lemma R_param (hz : z ∈ b.recv) (x) : Param (fun y => b.testerR y) z x := by
  obtain ⟨w⟩ := Bib.exists_bib
  filter_upwards [continuous_fst.continuousAt (p.geom.recv.isOpen.mem_nhds hz)] with a ha
  intro y hy
  change a.1 ∈ b.recv at ha
  have mem := hy.mem (p.geom.recv.isOpen.mem_nhds ha)
  refine ⟨⟨_, univ_mem, mem.mono fun h _ _ => (p.rep_R h).weak _⟩, ?_⟩
  intro d hd
  apply ((p.macros.ret_bound (w.tame_halo hd.undual).toTameRet).sky ha hy).congr
  refine (mem.and (hd.undual.support _ univ_mem)).mono fun h => ?_
  filter_upwards [p.geom.recv.isOpen.mem_nhds h.1] with q hq
  rw [← dotPair_undual]
  exact (p.rep_R hq).repeat_pair p.hut w h.2

end Stand

section shifts
omit [Cusp.Engine] [Tracks]

omit [Cal.SiteCore] in
lemma dot_shift (a) (T : Sq (V 4 → G)) :
    dotPair (fun y => T (y+a)) h = dotPair T (fun y => h (y-a)) := by
  unfold dotPair
  congr 1
  funext
  simpa using integral_add_right_eq_self (μ := MeasureTheory.volume) (fun y => h (y-a) ⬝ᵥ T y) a

lemma Represents.shift [Calculus] {S T L N} (s : b.Represents S L) (t : b.Represents T N)
    (p : b.Hut) (k : ℤ)
    (cov : ∀ f, Brief f → L f = N (shiftForce (k*b.P) f)) :
    (fun y => S (y + tx (k*b.P) 0)) =ᵈ[x] T := by
  set a : V 4 := tx (k*b.P) 0
  refine Same.of_dotPair univ_mem (Calculus.pull_weak (f := (· + a)) ?_) (t.weak x) ?_
  · refine ⟨.of_forall (fun _ => contDiffAt_id.add contDiffAt_const), s.weak _, ?_⟩
    intro η hn he
    exact (hn (by simpa using he)).elim
  intro h ht
  have hq : Test (fun y => h (y-a)) univ :=
    ⟨ht.cd.comp (contDiff_id.sub contDiff_const),
      ht.compact.comp_homeomorph (.subRight a), subset_univ _⟩
  obtain ⟨w⟩ := Bib.exists_bib
  rw [dot_shift, s.repeat_pair p w hq, cov _ (w.brief hq)]
  refine (t.pair ht ((w.brief hq).shift _) ?_).symm
  intro y hy
  simp only [shiftForce_uncurry]
  rw [add_comm _ y, p.repeat_eq w ((p.shift_closed k y).mpr hy), add_sub_cancel_right]

end shifts

section scalars
omit [Cal.SiteCore] [Tracks] [Cusp.Engine]
variable {T : Sq (V 4 → G)} {U : Set (V 4)}

lemma weak_scale (w : Weak T x) (c : ℝ) : Weak (c • T) x :=
  w.clm (c • .id ℝ G)

lemma dot_scale (w : ∀ x ∈ U, Weak T x) (ht : Test h U) (c : ℝ) :
    dotPair (c • T) h = c • dotPair T h := by
  rw [dotPair_eq, dotPair_eq, ← pair_smul w ht.dual]
  unfold pair Distr.eval
  simp only [Pi.smul_apply, map_smul, smul_apply]

lemma dot_add {S : Sq (V 4 → G)} (w : ∀ x ∈ U, Weak T x) (g : ∀ x ∈ U, Weak S x) (ht : Test h U) :
    dotPair (T + S) h = dotPair T h + dotPair S h := by
  simp only [dotPair_eq]
  exact Distr.add_pair w g ht.dual

end scalars

namespace Stand

variable [Calculus] (p : b.Stand)
include p

lemma R_shift (hz : z ∈ b.recv) (k : ℤ) (x) :
    (fun y => b.testerR (z.shift (k * b.P)) (y + tx (k * b.P) 0)) =ᵈ[x] b.testerR z := by
  refine (p.rep_R (p.geom.recv.shift hz k)).shift (p.rep_R hz) p.hut k ?_
  intro f hf
  exact ((p.macros.ret hf.ret).read_shift hz k).trans
    (congrArg (fun a => b.read a z) (p.macros.ret_shift hf.ret k))

lemma B_shift {u v} (k : ℤ) (h : ∀ a, (b.A ^ k) a ⬝ᵥ u = a ⬝ᵥ v) (x) :
    (fun y => b.testerB v (y + tx (k*b.P) 0)) =ᵈ[x] b.testerB u := by
  refine (p.rep_B v).shift (p.rep_B u) p.hut k ?_
  intro f hf
  change b.B f ⬝ᵥ v = b.B _ ⬝ᵥ u
  rw [p.macros.B_shift hf, h]

lemma B_add (u v) (x) : b.testerB (u + v) =ᵈ[x] b.testerB u + b.testerB v := by
  obtain ⟨w⟩ := Bib.exists_bib
  refine .of_dotPair univ_mem ((p.rep_B _).weak x)
    (((p.rep_B _).weak x).add ((p.rep_B _).weak x)) ?_
  intro h ht
  rw [dot_add (fun _ _ => (p.rep_B _).weak _) (fun _ _ => (p.rep_B _).weak _) ht,
    (p.rep_B _).repeat_pair p.hut w ht, (p.rep_B _).repeat_pair p.hut w ht,
    (p.rep_B _).repeat_pair p.hut w ht]
  exact dotProduct_add (b.B _) u v

lemma B_smul (c : ℝ) (v) (x) : b.testerB (c • v) =ᵈ[x] c • b.testerB v := by
  obtain ⟨w⟩ := Bib.exists_bib
  refine .of_dotPair univ_mem ((p.rep_B _).weak x)
    (weak_scale ((p.rep_B _).weak x) c) ?_
  intro h ht
  rw [dot_scale (fun _ _ => (p.rep_B _).weak _) ht,
    (p.rep_B _).repeat_pair p.hut w ht, (p.rep_B _).repeat_pair p.hut w ht]
  exact dotProduct_smul c (b.B _) v

end Stand

section
open SmoothBranching.Extensions
open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

def transmit (b : Scope e n) (x) := (Reduced.normE (b.τ.u.uncurry x))⁻¹

def post (b : Scope e n) (x : V 4) : G →L[ℝ] G :=
  Real.exp (2 * x 0) • mulVecB (b.transmit x)ᵀ

lemma Pod.transmit_sm (p : b.Pod) (hx : x ∈ b.warm) : Sm b.transmit x := by
  filter_upwards [p.geom.warm_open.mem_nhds hx] with y hy
  have g := p.good (warm_ki hy)
  exact (Reduced.normE_cd (warm_sm hy).cd g).matrix_inv g.normE_det

lemma Pod.post_sm (p : b.Pod) (hx : x ∈ b.warm) : Sm b.post x := by
  filter_upwards [p.transmit_sm hx] with y hy
  unfold post
  exact (contDiffAt_const.mul (contDiff_apply ℝ ℝ 0).contDiffAt).exp.smul
    ((mulVecB (m := SymIx) (n := SymIx)).contDiff.comp_contDiffAt _ hy.matrix_transpose)

lemma Pod.per_uu (p : b.Pod) (k : ℤ) (x) :
    b.τ.u.uncurry (x + tx (k*b.P) 0) = b.τ.u.uncurry x := by
  unfold Ground.uncurry
  change b.s.u _ _ = _
  rw [Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero, p.per_u]

lemma Pod.per_transmit (p : b.Pod) (k : ℤ) (x) :
    b.transmit (x + tx (k*b.P) 0) = b.transmit x :=
  congrArg (fun t => (Reduced.normE t)⁻¹) (p.per_uu k x)

lemma Pod.shift_post (p : b.Pod) (k : ℤ) (x) :
    b.post (x + tx (k*b.P) 0) = Real.exp (2*(k*b.P)) • b.post x := by
  rw [post, post, Pi.add_apply, tx_zero, mul_add, add_comm, Real.exp_add, smul_smul, p.per_transmit]

end

namespace Stand

variable [Calculus] (p : b.Stand)
include p

lemma h_shift {u v} (k : ℤ) (h : ∀ a, (b.A ^ k) a ⬝ᵥ u = a ⬝ᵥ v)
    (hx : x ∈ b.warm) :
    (fun y => b.hSend v (y + tx (k*b.P) 0)) =ᵈ[x] Real.exp (2 * (k*b.P)) • b.hSend u := by
  set c := Real.exp (2 * (k*b.P))
  refine Same.trans ?_
    (((p.B_shift k h x).clm_apply (p.post_sm hx)).clm (c • .id ℝ G))
  apply Same.of_forall
  intro i y
  change b.post _ _ = _
  rw [p.shift_post]
  rfl

lemma testing : b.Testing where
  B := p.rep_B
  R := p.rep_R
  G_rep := p.rep_G
  R_future hz _ hx := p.future hz hx
  R_shift := p.R_shift
  remainder := p.remainder
  R_test hz _ ht := p.R_test hz ht
  R_param := p.R_param
  B_pulse v _ ht := (p.eq_B (p.rep_B v) (ht.mono sdiff_subset)).trans (p.no_correction _ ht)
  R_pulse hz _ ht := by
    rw [p.eq_R hz (p.rep_R hz) (ht.mono sdiff_subset), p.no_correction _ ht, add_zero]
  R_wave := ⟨fun z => b.intercept (b.LR z), fun _ hz =>
    ⟨fun x _ => p.intercept_sm p.macros hz x, fun _ => p.eq_R hz (p.rep_R hz)⟩⟩
  lc_sm := p.lc_sm
  h_weak hx v := ((p.rep_B v).weak _).clm_apply (p.post_sm hx)
  h_exterior hx hy v :=
    (((p.rep_B v).exterior hy).clm_apply (p.post_sm hx)).trans
      (.of_forall fun y => map_zero (b.post y))
  h_add hx u v :=
    ((p.B_add u v _).clm_apply (p.post_sm hx)).trans
      (.of_forall fun y => map_add (b.post y) (b.testerB u y) (b.testerB v y))
  h_smul hx r v :=
    ((p.B_smul r v _).clm_apply (p.post_sm hx)).trans
      (.of_forall fun y => map_smul (b.post y) r (b.testerB v y))
  h_shift {u v} h _ hx := by
    simpa only [Int.cast_one, one_mul] using
      p.h_shift (u := u) (v := v) 1 (by rwa [zpow_one]) hx

end Stand

theorem receipts [Stage] [Cal.SiteData] [StoryAPI] [LatchAPI] [PaletteAPI]
    [GeometryAPI] [HutAPI] [MacroAPI]
    [Sky.ReadAPI] [Life.LifeAPI] [LawAPI] [StateAPI] [Green.Cold]
    [Green.Dichotomy] [Cal.HeaderFace] [Geometry.Sheet.BasinAPI]
    [Calculus] : TesterAPI where
  testing h := h.stand.testing

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.Scope.receipts

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

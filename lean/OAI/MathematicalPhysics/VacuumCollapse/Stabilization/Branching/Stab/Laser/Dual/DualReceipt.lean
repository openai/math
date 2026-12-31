module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual.CoreBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Travel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Cond
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Slot
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual

open scoped Names

open_stabilization_methods

open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.Grow

/-!
# Slot receipts

Tools for Hm3 (cf. V.M) as well as domain of dependence arguments.
The slot derivative is given by a finite-dimensional matrix depending
smoothly on tip readings of the station. Get two consequences:
* exact and approximate uniqueness from tip data;
* no terminal payment from an unreadable wave (e.g. transverse crossing
  shard), if the tip readings are themselves smooth along the tip.

We use the cusp factory through a local matrix representation, `Register`.
-/

set_option autoImplicit false

/-! ## ODE tools -/

noncomputable section
open SmoothBranching.Ultra.Extensions
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open _root_.Filter Topology SmoothBranching.Ultra SmoothBranching.Stab.Laser.Cross MeasureTheory
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Approximate ODE -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Budget} {a b : Hy ℝ} {A : Hy (ℝ → E →L[ℝ] E)} {y : Hy (ℝ → E)}

public theorem odeBound {r : Hy ℝ} (ht : b - a ≲ 1)
    (hA : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → ‖A t‖ ≲ 1)
    (h : Ev (∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ y t ∧
        ‖deriv y t - A t (y t)‖ ≤ r)) :
    ‖y b‖ ≲ ‖y a‖ + |r| := by
  obtain ⟨C, hc, cp, cc⟩ := Budget.base.uniform (· ∈ Set.uIcc a b) (fun t => ‖A t‖)
    (fun _ => 1) fun t ht => Budget.bound_base.mpr (hA t ht)
  obtain ⟨D, hd⟩ := bound_one_iff.mp hc
  have pos : 0 < D := by
    obtain ⟨i, hp, hd⟩ := (cp.and hd).exists_point
    exact hp.trans_le ((le_abs_self _).trans hd)
  obtain ⟨T, ht⟩ := bound_one_iff.mp ht
  have hb : Ev (‖y b‖ ≤ gronwallBound ‖y a‖ D |r| T) := by
    simp only [abs_norm, abs_one, mul_one] at cc
    filter_upwards [cc, hd, h, ht] with i cc hd h ht
    refine le_trans ?_ (gronwallBound_mono (norm_nonneg _) (abs_nonneg r) pos.le ht)
    refine norm_le_gronwall (f := y) (f' := deriv y)
      (fun t h' => (h t h').1.hasDerivAt.hasDerivWithinAt) le_rfl ?_
    intro t h'
    have hD := (cc t h').trans ((le_abs_self _).trans hd)
    refine le_trans (norm_le_insert' _ (A t (y t))) ?_
    exact add_le_add ((A t).le_of_opNorm_le hD _)
      ((h t h').2.trans (le_abs_self _))
  simp only [gronwallBound_of_K_ne_0 pos.ne'] at hb
  ugrow [hb]

public theorem odeTiny (ht : b - a ≲ 1)
    (hA : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → ‖A t‖ ≲ 1)
    (hd : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → Ev (DifferentiableAt ℝ y t) ∧
        ‖deriv y t - A t (y t)‖ ≺[B] 1)
    (hi : ‖y a‖ ≺[B] 1) :
    ‖y b‖ ≺[B] 1 := by
  obtain ⟨r, hr, _, hd'⟩ := B.uniform_little (· ∈ Set.uIcc a b)
    (fun t => ‖deriv y t - A t (y t)‖) (fun _ => 1) fun t ht => (hd t ht).2.little
  simp only [abs_norm, abs_one, mul_one] at hd'
  have := odeBound ht hA (ev_forall.mpr fun t => ev_imp.mpr fun ht =>
    (hd t ht).1.and (ev_imp.mp (hd'.all t) ht))
  ugrow [this, hr, hi]

end

public theorem time_bound {a b : ℝ} {t : Hy ℝ} (ht : Ev (t ∈ Set.Icc a b)) : t ≲ 1 := by
  obtain ⟨_, _, n⟩ := isCompact_Icc.exists_near ht
  obtain ⟨_, _, h⟩ := n.bounded
  exact bound_one_iff.mpr ⟨_, h.mono (fun h => h.le)⟩

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℝ} {A : Hy (ℝ → E →L[ℝ] E)}

/-- Homogeneous solution with controlled jets. -/
theorem kernel [CompleteSpace E] (hab : a ≤ b)
    (hA : ∀ t : Hy ℝ, t ≲ 1 → AllJetAt .base 1 A t) (x : E) :
    ∃ y : Hy (ℝ → E), Ev (y b = x) ∧
      Ev (∀ t ∈ Set.Icc a b, HasDerivAt y (A t (y t)) t) ∧
      ∀ t : Hy ℝ, Ev (t ∈ Set.Icc a b) → AllJetAt .base 1 y t := by
  let I := Set.Ioo (a - 1) (b + 1)
  have sub : Set.Icc a b ⊆ I :=
    fun _ ht => ⟨(sub_one_lt _).trans_le ht.1, ht.2.trans_lt (lt_add_one _)⟩
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hc : Ev (ContinuousOn A I) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht =>
      ((hA t (time_bound (ht.mono fun h => Set.Ioo_subset_Icc_self h))) 0).cd.mono
        fun h => h.continuousAt.continuousWithinAt
  have ex : Ev (∃ y, y b = x ∧ ∀ t ∈ I, HasDerivAt y (A t (y t)) t) := by
    filter_upwards [hc] with i hc
    obtain ⟨y, e, h⟩ := exists_homogeneous_ode isPreconnected_Ioo hc (sub hb) x
    exact ⟨y, e, fun t ht => (h t ht).hasDerivAt (isOpen_Ioo.mem_nhds ht)⟩
  obtain ⟨y, hy⟩ := ev_exists.mp ex
  have hd : Ev (∀ t ∈ Set.Icc a b, HasDerivAt y (A t (y t)) t) :=
    hy.right.mono fun h t ht => h t (sub ht)
  refine ⟨y, hy.left, hd, fun t ht => ?_⟩
  have hbnd : t ≲ 1 := time_bound ht
  have hv : ‖y t‖ ≲[Budget.base] 1 := by
    apply Budget.bound_base.mpr
    refine (odeBound (A := A) (a := b) (r := 0) (by ugrow [hbnd]) ?_ ?_).trans ?_
    · intro s hs
      exact Budget.bound_base.mp (hA s (time_bound ((ht.and hs).mono fun h =>
        Set.uIcc_subset_Icc hb h.1 h.2))).val
    · filter_upwards [hd, ht] with i hd ht u hu
      have h := hd u (Set.uIcc_subset_Icc hb ht hu)
      exact ⟨h.differentiableAt, by rw [h.deriv, sub_self, norm_zero]⟩
    · vgrow [hy.left]
  intro k
  induction k with
  | zero =>
    refine JetAt.of_order_zero ?_ hv
    filter_upwards [hy.right, ht] with i hd ht
    exact contDiffAt_zero.mpr ⟨I, isOpen_Ioo.mem_nhds (sub ht),
      fun s hs => (hd s hs).continuousAt.continuousWithinAt⟩
  | succ k ih =>
    have hg := (hA t hbnd k).clm_apply ih (.const _)
    simp only [one_mul] at hg
    let l := ContinuousLinearMap.smulRightL ℝ ℝ E (.id ℝ ℝ)
    refine JetAt.of_hasFDerivAt (hg.map l) hv ?_
    filter_upwards [hy.right, ht] with i hd ht
    filter_upwards [isOpen_Ioo.mem_nhds (sub ht)] with s hs
    exact (hd s hs).hasFDerivAt

variable [CompleteSpace E]

theorem primitive (hab : a ≤ b) {f : ℝ → E} (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ g, g a = 0 ∧ g b = ∫ t in Set.Icc a b, f t ∧
      ∀ t ∈ Set.Icc a b, HasDerivAt g (f t) t := by
  let F := fun t => f (Set.projIcc a b hab t)
  have hc : Continuous F := hf.comp_continuous continuous_projIcc.subtype_val
    fun t => (Set.projIcc a b hab t).2
  have h : Set.EqOn F f (Set.Icc a b) := fun t ht => by unfold F; rw [Set.projIcc_of_mem _ ht]
  refine ⟨fun t => ∫ s in a..t, F s, intervalIntegral.integral_same, ?_, ?_⟩
  · dsimp only
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc h
  · intro t ht
    rw [← h ht]
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
      (hc.stronglyMeasurableAtFilter ..) hc.continuousAt

/-- A smooth ODE reads a negligible terminal slot from a drive with negligible
smooth probes. Allows negligible errors. -/
public theorem odeTest {B : Budget} (hab : a ≤ b)
    (hA : ∀ t : Hy ℝ, t ≲ 1 → AllJetAt .base 1 A t)
    {F y : Hy (ℝ → E)} (hf : Ev (ContinuousOn F (Set.Icc a b)))
    (hp : ∀ m : Hy (ℝ → E →L[ℝ] E),
      (∀ t : Hy ℝ, Ev (t ∈ Set.Icc a b) → AllJetAt .base 1 m t) →
      ‖∫ t in Set.Icc a b, m t (F t)‖ ≺[B] 1)
    (hy : ∀ t : Hy ℝ, Ev (t ∈ Set.Icc a b) →
      Ev (DifferentiableAt ℝ y t) ∧ ‖deriv y t - (A t (y t) + F t)‖ ≺[B] 1)
    (hi : ‖y a‖ ≺[B] 1) :
    ‖y b‖ ≺[B] 1 := by
  let L := -(ContinuousLinearMap.compL ℝ E E E).flip
  obtain ⟨m, mb, md, mj⟩ := kernel hab (fun t h => (hA t h).map L)
    (ContinuousLinearMap.id ℝ E)
  change Ev (∀ t ∈ Set.Icc a b, HasDerivAt m (-((m t).comp (A t))) t) at md
  have hc : Ev (ContinuousOn (fun t => m t (F t)) (Set.Icc a b)) := by
    filter_upwards [hf, md] with i hf hd t ht
    exact (hd t ht).continuousAt.continuousWithinAt.clm_apply (hf t ht)
  obtain ⟨g, hg⟩ := ev_exists.mp (hc.mono (primitive hab))
  have fin : ‖m b (y b) - g b‖ ≺[B] 1 := by
    refine odeTiny (a := a) (A := fun _ => 0) (y := fun t => m t (y t) - g t)
      (by ugrow []) (fun _ _ => by ugrow []) ?_ ?_
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      simp only [zero_apply, sub_zero]
      have d : Ev (HasDerivAt (fun t => m t (y t) - g t)
          (m t (deriv y t - (A t (y t) + F t))) t) := by
        filter_upwards [ht, (hy t ht).1, hg.right.right, md] with i ht dy dg dm
        convert! ((dm _ ht).clm_apply dy.hasDerivAt).sub (dg _ ht) using 1
        rw [map_sub, map_add, neg_apply, ContinuousLinearMap.comp_apply]
        abel
      refine ⟨d.mono HasDerivAt.differentiableAt, ?_⟩
      vgrow [d.mono HasDerivAt.deriv, (mj t ht).val, (hy t ht).2]
    · have e : Ev (m a (y a) - g a = m a (y a)) :=
        hg.left.mono fun h => by rw [h, sub_zero]
      vgrow [e, (mj a (.of_forall ⟨le_rfl, hab⟩)).val, hi]
  have e : Ev (y b = (m b (y b) - g b) + g b) := by
    filter_upwards [mb] with i h
    rw [sub_add_cancel, h, ContinuousLinearMap.id_apply]
  vgrow [e, fin, hg.right.left, hp m mj]

end

@[expose] public section

/-! ## Drives with negligible probes -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def KernelOn (a b : ℝ) (f : Hy (ℝ → E)) : Prop :=
  ∀ t : Hy ℝ, Ev (t ∈ Set.Icc a b) → AllJetAt .base 1 f t

structure Unread (B : Budget) (a b : ℝ) (f : Hy (ℝ → E)) : Prop where
  cont : Ev (ContinuousOn f (Set.Icc a b))
  test : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {m : Hy (ℝ → E →L[ℝ] F)}, KernelOn a b m →
    ‖∫ t in Set.Icc a b, m t (f t)‖ ≺[B] 1

variable {B : Budget} {a b : ℝ} {f g : Hy (ℝ → E)}

theorem KernelOn.cont (hf : KernelOn a b f) : Ev (ContinuousOn f (Set.Icc a b)) :=
  ev_forall.mpr fun t => ev_imp.mpr fun ht =>
    (hf t ht 0).cd.mono fun h => h.continuousAt.continuousWithinAt

namespace Unread

theorem zero : Unread B a b (fun _ => (0 : E)) := by
  refine ⟨.of_forall continuousOn_const, ?_⟩
  intro F _ _ _ m _
  simp only [map_zero, integral_zero, norm_zero]
  ugrow []

theorem add (hf : Unread B a b f) (hg : Unread B a b g) :
    Unread B a b (fun t => f t + g t) := by
  refine ⟨(hf.cont.and hg.cont).mono fun h => h.1.add h.2, ?_⟩
  intro F _ _ _ m hm
  simp only [map_add]
  have e : Ev (∫ t in Set.Icc a b, m t (f t) + m t (g t) =
      (∫ t in Set.Icc a b, m t (f t)) + ∫ t in Set.Icc a b, m t (g t)) := by
    filter_upwards [hf.cont, hg.cont, hm.cont] with i cf cg cm
    exact integral_add ((cm.clm_apply cf).integrableOn_compact isCompact_Icc)
      ((cm.clm_apply cg).integrableOn_compact isCompact_Icc)
  vgrow [e, hf.test hm, hg.test hm]

theorem apply {L : Hy (ℝ → E →L[ℝ] F)} (hL : KernelOn a b L) (hf : Unread B a b f) :
    Unread B a b (fun t => L t (f t)) := by
  refine ⟨(hL.cont.and hf.cont).mono fun h => h.1.clm_apply h.2, ?_⟩
  intro G _ _ _ m hm
  refine hf.test (m := fun t => (m t).comp (L t)) (fun t ht => ?_)
  let l := ContinuousLinearMap.compL ℝ E F G
  have h := ((hm t ht).map l).clm_apply (hL t ht)
  rw [one_mul] at h
  exact h

theorem map (L : E →L[ℝ] F) (hf : Unread B a b f) : Unread B a b (fun t => L (f t)) :=
  apply (L := fun _ => L) (fun _ _ => .const (.const _)) hf

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → ℝ → E)}
    (hf : ∀ i, Unread B a b (f i)) :
    Unread B a b (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s h ih => simp only [Finset.sum_insert h]; exact (hf i).add ih

theorem pi {ι : Type} [Fintype ι] {f : Hy (ℝ → ι → E)}
    (hf : ∀ i, Unread B a b (fun t => f t i)) : Unread B a b f := by
  classical
  have h : Unread B a b (fun t => ∑ i, Pi.single i (f t i)) :=
    sum (f := fun i t => Pi.single i (f t i)) fun i =>
      (hf i).map (ContinuousLinearMap.single ℝ (fun _ => E) i)
  simp only [Finset.univ_sum_single] at h
  exact h

theorem ode [FiniteDimensional ℝ E] {y : Hy (ℝ → E)} (hab : a ≤ b)
    (hf : Unread B a b f) {A : Hy (ℝ → E →L[ℝ] E)}
    (hA : ∀ t : Hy ℝ, t ≲ 1 → AllJetAt .base 1 A t)
    (hy : ∀ t : Hy ℝ, Ev (t ∈ Set.Icc a b) →
      Ev (DifferentiableAt ℝ y t) ∧ ‖deriv y t - (A t (y t) + f t)‖ ≺[B] 1)
    (hi : ‖y a‖ ≺[B] 1) :
    ‖y b‖ ≺[B] 1 :=
  odeTest hab hA hf.cont (fun _ => hf.test) hy hi

end Unread

/-! ## Crossing shards -/

variable {ι : Type} [Fintype ι] {ω : Scale} {P : Passage} {L : Set ℕ}
  {D : Hy (Set (V 4))} {e : Hy (Eqn ι)}
  {r : Hy ℝ} {ξ : Hy (V 4 → ℝ)} {c : Hy (Signal ι)}
  {w : Hy (Wavelet ι)} {n : ℕ}

/-- Shard jets at a transversally crossed ray are invisible against smooth probes. -/
theorem shard_unread [ProbeAPI] {τ : Bool} {y : Hy (ℝ → V 4)}
    (hw : Shard ω P τ L D e r ξ c w) (hP : P.Good) (hr : Mid ω r) (hn : n ∈ L)
    (hy : KernelOn a b y)
    (hg : ∀ t : Hy ℝ, Ev (t ∈ Set.Icc a b) →
      ∀ u : Hy ℝ, P.Halo (tx u (y t)) →
        Ev (t ∈ Set.Ioo a b) ∧
        1 ≲ P.p u ⬝ᵥ deriv y t ∧ Clean ω w (tx u (y t)))
    (l : List (Fin 4)) (hl : l.length ≤ n + 2) :
    Unread ω.poly a b (fun t => pds l (w.u P r) (y t)) := by
  refine ⟨ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_, ?_⟩
  · filter_upwards [(hy t ht 0).cd, (hw.jet_u n hn (y t)).cd] with i hy h
    have h' := h.pds (m := 0) l (by rw [zero_add]; exact_mod_cast hl)
    exact (h'.continuousAt.comp hy.continuousAt).continuousWithinAt
  · intro F _ _ _ m hm
    refine ProbeAPI.probe hw hP hr hn hl hy (.const 1)
      (fun t ht => (hm t ht).mono_budget (Budget.base_le _)) ?_
    intro t ht _ u hu
    obtain ⟨h, h', h''⟩ := hg t ht u hu
    exact ⟨h, h', .inl h''⟩

/-- The residual has a plus sign because we use the residual convention
`wave = -crossOp`. -/
theorem wave_add_start (hw : Shard ω P false L D e r ξ c w)
    (hP : P.Good) (hn : n ∈ L)
    (miss : ∀ x : Hy (V 4), ‖x - P.x P.H‖ ≺ 1 → Ev (x ∉ D))
    {x : Hy (V 4)} (hx : Ev (x ∈ D)) :
    ‖wave e (w.u P r) x + start r ξ c x‖ ≺[ω.poly] 1 := by
  have hz : Ev (tx P.H x ∉ tsupport w.r) := by
    refine ev_not.mpr fun hg => ?_
    have hh : P.Here (tx P.H x) := by
      simp only [Passage.Here, tx_zero]
      exact .of_forall ⟨hP.pos.le, le_rfl⟩
    have h := (hw.supp _ hh hg).2
    simp only [Passage.dist, sp_tx, tx_zero] at h
    exact ev_not.mp (miss x h) hx
  have he : Ev (wave e (w.u P r) x + start r ξ c x = -w.err P false e r x) := by
    filter_upwards [hz, hw.launch] with i h he
    have h' : w.q r (tx P.H x) = 0 := by
      unfold Wavelet.q
      rw [image_eq_zero_of_notMem_tsupport h, smul_zero]
    rw [Wavelet.err, crossOp, wave, h', add_zero, he]
    abel
  have h := hw.error n hn x hx
  vgrow [he, h.tiny, (tiny_view h).val]

end

end

noncomputable section
namespace Receipt
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open SmoothBranching.Ultra Branching.Cusp SmoothBranching.Cusp Branching.EAlg SmoothBranching.EAlg SmoothBranching.PDE.Ein
open _root_.Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed _root_.ContDiff
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

@[expose] public section

/-- How much of the tip jet we'll use. -/
def depth (θ : Turf) := 20 * N θ

/-- Jet indices. -/
abbrev Key (θ : Turf) : Type := Taylor.through (Fin 4) (depth θ)

/-- The rates and jets giving input to a slot equation. -/
abbrev Post (θ : Turf) :=
  Frame.Rates × (Key θ → Settings) × (Key θ → Ten ℝ)

abbrev Pile (θ : Turf) := Post θ × Slots θ

variable {θ : Turf}

/-- Read at the `i` tip even in a variation `v`. -/
def post (i v : Input θ) (t : ℝ) : Post θ :=
  (v.r, fun k => pds k.val.toList v.s.uncurry (i.tip t),
    fun k => pds k.val.toList v.u.uncurry (i.tip t))

def pile (i : Input θ) (t : ℝ) : Pile θ := (post i i t, i.q t)

def baseKey (θ : Turf) : Key θ := ⟨0, by simp⟩

def Good (p : Pile θ) : Prop :=
  Bright θ p.1.1 ∧ p.2.frame.OK ∧ Reduced.Good (p.1.2.2 (baseKey θ))

/-- The pile near this time stays in a regular compact (here phrased at a Hy time). -/
def Packed (i : Hy (Input θ)) (t : Hy ℝ) : Prop :=
  ∃ p, Good p ∧ Near (𝓝 p) (pile i t)

/-- Smooth tip readings. We need all orders in t, not all orders
in the transverse directions. -/
def Clear (i : Hy (Input θ)) : Prop :=
  ∀ t : Hy ℝ, t ≲ 1 → Packed i t ∧ AllJetAt .base 1 (pile i) t

/-- Basic regularity at a variation. -/
structure Ready (i v : Input θ) (T : Set ℝ) : Prop where
  fine : i.Fine T
  base : i.Class (buffer θ) T
  var : v.Class (buffer θ) T

abbrev Reader (θ : Turf) := Pile θ → (Pile θ →L[ℝ] Slots θ)

structure Recipe [Engine] (L : Reader θ) : Prop where
  smooth : ∀ p, Good p → ContDiffAt ℝ ∞ L p
  eqn : ∀ {i v : Input θ} {T}, Ready i v T → ∀ t ∈ T,
    i.dfield v t = L (pile i t) (post i v t, v.q t)

/-- Finite-dimensional matrix representation of the linearized slot ODE. -/
class Register [Engine] : Prop where
  factory {θ : Turf} (hθ : θ.Valid) : ∃ L : Reader θ, Recipe L

end

/-! ## Helpers for a matrix law -/

section

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Lin" => (P × E →L[ℝ] E)

def left : Lin →L[ℝ] (P →L[ℝ] E) :=
  (ContinuousLinearMap.compL ℝ P (P × E) E).flip (.inl ℝ P E)

def right : Lin →L[ℝ] (E →L[ℝ] E) :=
  (ContinuousLinearMap.compL ℝ E (P × E) E).flip (.inr ℝ P E)

theorem kernel_zero {a b : ℝ} (hab : a ≤ b) {M : ℝ → Lin} {y : ℝ → E}
    (hc : ContinuousOn M (Set.Icc a b))
    (h : ∀ t ∈ Set.Icc a b, HasDerivAt y (M t (0, y t)) t) (hi : y a = 0) :
    Set.EqOn y 0 (Set.Icc a b) := by
  refine unique_homogeneous_ode isPreconnected_Icc (right.continuous.comp_continuousOn hc)
    (fun t ht => (h t ht).hasDerivWithinAt) ?_ ⟨le_rfl, hab⟩ hi
  intro t _
  rw [Pi.zero_apply, map_zero]
  exact hasDerivWithinAt_const ..

variable {B : Budget}

theorem split (m : Lin) (p : P) (y : E) :
    m (p, y) = left m p + right m y := by
  change _ = m (p, 0) + m (0, y)
  rw [← map_add]
  simp

theorem kernel_approx {m : Hy Lin} (hm : ‖m‖ ≲ 1) {w y : Hy E} {p q : Hy P}
    (hp : ‖p - q‖ ≺[B] 1) (h : ‖w - m (p, y)‖ ≺[B] 1) :
    ‖w - (right m y + left m q)‖ ≺[B] 1 := by
  have hl : ‖left m (p - q)‖ ≺[B] 1 := by vgrow [hp, hm]
  have e : Ev (‖w - (right m y + left m q)‖ ≤ ‖w - m (p, y)‖ + ‖left m (p - q)‖) := by
    refine .of_forall ?_
    intro i
    refine le_trans (le_of_eq (congrArg norm ?_)) (norm_add_le _ _)
    rw [split, map_sub]
    abel
  ugrow [h, hl, e]

theorem kernel_tiny {M : Hy (ℝ → Lin)} {p : Hy (ℝ → P)} {y : Hy (ℝ → E)}
    {a b : Hy ℝ} (ht : b - a ≲ 1)
    (hm : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → ‖M t‖ ≲ 1)
    (hp : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → ‖p t‖ ≺[B] 1)
    (h : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → Ev (DifferentiableAt ℝ y t) ∧
        ‖deriv y t - M t (p t, y t)‖ ≺[B] 1)
    (hi : ‖y a‖ ≺[B] 1) :
    ‖y b‖ ≺[B] 1 := by
  refine odeTiny (A := fun t => right (M t)) ht (fun t ht => by vgrow [hm t ht]) ?_ hi
  intro t ht
  refine ⟨(h t ht).1, ?_⟩
  simpa only [map_zero, add_zero] using kernel_approx (q := 0) (hm t ht)
    (by simpa only [sub_zero] using hp t ht) (h t ht).2

theorem kernel_test [FiniteDimensional ℝ E]
    {M : Hy (ℝ → Lin)} {p q : Hy (ℝ → P)} {y : Hy (ℝ → E)}
    {a b : ℝ} (hab : a ≤ b)
    (hm : ∀ t : Hy ℝ, t ≲ 1 → AllJetAt .base 1 M t)
    (hq : Unread B a b q)
    (hp : ∀ t : Hy ℝ, Ev (t ∈ Set.Icc a b) → ‖p t - q t‖ ≺[B] 1)
    (h : ∀ t : Hy ℝ, Ev (t ∈ Set.Icc a b) → Ev (DifferentiableAt ℝ y t) ∧
        ‖deriv y t - M t (p t, y t)‖ ≺[B] 1)
    (hi : ‖y a‖ ≺[B] 1) :
    ‖y b‖ ≺[B] 1 := by
  refine (hq.apply (fun t ht => (hm t (time_bound ht)).map left)).ode hab
    (fun t ht => (hm t ht).map right) ?_ hi
  intro t ht
  exact ⟨(h t ht).1, kernel_approx (Budget.bound_base.mp (hm t (time_bound ht)).val)
    (hp t ht) (h t ht).2⟩

theorem kernel_bound {M : Hy (ℝ → Lin)} {p : Hy (ℝ → P)} {y : Hy (ℝ → E)}
    {a b H : Hy ℝ} (ht : b - a ≲ 1)
    (hm : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → ‖M t‖ ≲ 1)
    (hp : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → ‖p t‖ ≲[B] H)
    (h : Ev (∀ t ∈ Set.uIcc a b, HasDerivAt y (M t (p t, y t)) t))
    (hi : ‖y a‖ ≲[B] H) :
    ‖y b‖ ≲[B] H := by
  obtain ⟨C, hb, _, hc⟩ := B.uniform (· ∈ Set.uIcc a b) (fun t => ‖left (M t) (p t)‖)
    (fun _ => H) fun t ht => by vgrow [hm t ht, hp t ht]
  have hs := odeBound (A := fun t => right (M t)) (r := C * |H|) (y := y) ht
    (fun t ht => by vgrow [hm t ht]) (by
      filter_upwards [hc, h] with i hc h t ht
      refine ⟨(h t ht).differentiableAt, ?_⟩
      rw [(h t ht).deriv, split, add_sub_cancel_right]
      exact (le_abs_self _).trans (hc t ht))
  ugrow [hs, B.bound_one.mpr hb, hi]

theorem kernel_near {M N : Hy (ℝ → Lin)} {p q : Hy (ℝ → P)} {y z : Hy (ℝ → E)}
    {a b : Hy ℝ} (ht : b - a ≲ 1)
    (hm : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → ‖M t‖ ≲ 1)
    (hnear : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → ‖M t - N t‖ ≺ 1)
    (hp : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → ‖p t - q t‖ ≺ 1)
    (hb : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → ‖q t‖ ≲ 1 ∧ ‖z t‖ ≲ 1)
    (hy : Ev (∀ t ∈ Set.uIcc a b, HasDerivAt y (M t (p t, y t)) t))
    (hz : Ev (∀ t ∈ Set.uIcc a b, HasDerivAt z (N t (q t, z t)) t))
    (hi : ‖y a - z a‖ ≺ 1) :
    ‖y b - z b‖ ≺ 1 := by
  refine Budget.strict_base.mp (kernel_tiny (p := fun t => p t - q t) (y := fun t => y t - z t)
    ht hm (fun t ht => Budget.strict_base.mpr (hp t ht)) ?_ (Budget.strict_base.mpr hi))
  intro t ht
  have h : Ev (HasDerivAt (fun t => y t - z t) (M t (p t, y t) - N t (q t, z t)) t) := by
    filter_upwards [hy, hz, ht] with i hy hz ht
    exact (hy t ht).sub (hz t ht)
  refine ⟨h.mono HasDerivAt.differentiableAt, ?_⟩
  have e : Ev (deriv (fun t => y t - z t) t - M t (p t - q t, y t - z t)
      = (M t - N t) (q t, z t)) := by
    filter_upwards [h] with i h
    change _ - M t ((p t, y t) - (q t, z t)) = M t (q t, z t) - N t (q t, z t)
    rw [h.deriv, map_sub]
    abel
  vgrow [e, hnear t ht, (hb t ht).1, (hb t ht).2]

end

variable {θ : Turf}

public theorem key_length (k : Key θ) : k.val.toList.length ≤ depth θ := by
  simpa using Taylor.mem_through.mp k.property

section

variable {i v : Input θ} {T : Set ℝ} {t : ℝ}

public theorem good_of_fine (h : i.Fine T) (ht : t ∈ T) : Good (pile i t) := by
  refine ⟨h.bright, h.ok t ht, ?_⟩
  change Reduced.Good (pds (0 : Multiset (Fin 4)).toList i.u.uncurry (i.tip t))
  simpa using h.good t ht

theorem cont_tip (hq : ContinuousOn i.q T) : ContinuousOn i.tip T := by
  let L : Frame.Slot θ.a →ₗ[ℝ] V 3 := IsLinearMap.mk' _ (Frame.Slot.lin_X 0)
  exact continuousOn_id.tx (L.continuous_of_finiteDimensional.comp_continuousOn hq.fst)

theorem cont_reads {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ground E} (hf : f.Class (buffer θ) T) (hq : ContinuousOn i.q T) :
    ContinuousOn (fun t (k : Key θ) => pds k.val.toList f.uncurry (i.tip t)) T := by
  refine continuousOn_pi.mpr fun k t ht => ?_
  have h : ContDiffAt ℝ (buffer θ) f.uncurry (i.tip t) := hf t ht _
  have le := (key_length k).trans (show depth θ ≤ buffer θ by unfold depth buffer; omega)
  exact (h.pds (m := 0) _ (by rw [zero_add]; exact_mod_cast le)).continuousAt.comp_continuousWithinAt
    (cont_tip hq t ht)

public theorem Ready.mono (h : Ready i v T) {U} (hu : U ⊆ T) : Ready i v U :=
  ⟨h.fine.mono hu, h.base.mono hu, h.var.mono hu⟩

public theorem cont_post (hv : v.Class (buffer θ) T) (hq : ContinuousOn i.q T) :
    ContinuousOn (post i v) T :=
  continuousOn_const.prodMk ((cont_reads hv.s hq).prodMk (cont_reads hv.u hq))

public theorem cont_pile (hi : i.Class (buffer θ) T) (hq : ContinuousOn i.q T) :
    ContinuousOn (pile i) T :=
  (cont_post hi hq).prodMk hq

variable [Engine]

theorem Recipe.hasDerivative {L : Reader θ} (hL : Recipe L)
    (h : Ready i v T) (hd : i.DLaw v T) :
    ∀ t ∈ T, HasDerivAt v.q (L (pile i t) (post i v t, v.q t)) t :=
  fun t ht => (hL.eqn h t ht) ▸ hd t ht

/-- Ordinary uniqueness with no tip input. -/
public theorem zero [Register] (hθ : θ.Valid) {a b : ℝ} (hab : a ≤ b)
    (h : Ready i v (Set.Icc a b)) (hc : ContinuousOn i.q (Set.Icc a b))
    (hd : i.DLaw v (Set.Icc a b))
    (hp : ∀ t ∈ Set.Icc a b, post i v t = 0)
    (hi : v.q a = 0) :
    Set.EqOn v.q 0 (Set.Icc a b) := by
  obtain ⟨L, hL⟩ := Register.factory hθ
  refine kernel_zero (M := fun t => L (pile i t)) hab ?_ ?_ hi
  · intro t ht
    exact (hL.smooth _ (good_of_fine h.fine ht)).continuousAt.comp_continuousWithinAt
      (cont_pile h.base hc t ht)
  · intro t ht
    rw [← hp t ht]
    exact hL.hasDerivative h hd t ht

end

section

variable [Engine] {i v : Hy (Input θ)} {T : Hy (Set ℝ)} {B : Budget}

/-- Derivative residual negligible on a slab. -/
@[expose] public def Close (B : Budget) (i v : Hy (Input θ)) (T : Hy (Set ℝ)) : Prop :=
  ∀ t : Hy ℝ, Ev (t ∈ T) →
    Ev (DifferentiableAt ℝ v.q t) ∧ ‖deriv v.q t - i.dfield v t‖ ≺[B] 1

public theorem Close.of_exact (h : Ev (i.DLaw v T)) : Close B i v T := by
  intro t ht
  have d := ev_imp.mp (h.all t) ht
  refine ⟨d.mono HasDerivAt.differentiableAt, ?_⟩
  ugrow [show Ev (‖deriv v.q t - i.dfield v t‖ = 0) from
    d.mono fun h => by rw [h.deriv, sub_self, norm_zero]]

variable {L : Reader θ}

theorem Recipe.close (hL : Recipe L) (h : Ev (Ready i v T)) (hd : Close B i v T)
    (t : Hy ℝ) (ht : Ev (t ∈ T)) :
    Ev (DifferentiableAt ℝ v.q t) ∧
    ‖deriv v.q t - L (pile i t) (post i v t, v.q t)‖ ≺[B] 1 := by
  refine ⟨(hd t ht).1, ?_⟩
  ugrow [(hd t ht).2, show Ev (‖deriv v.q t - L (pile i t) (post i v t, v.q t)‖ =
      ‖deriv v.q t - i.dfield v t‖) from
    (h.and ht).mono fun e => by rw [hL.eqn e.1 t e.2]]

theorem Recipe.jet (hL : Recipe L) {t : Hy ℝ} (h : Packed i t) :
    AllJetAt .base 1 L (pile i t) := by
  obtain ⟨p, hp, n⟩ := h
  exact AllJetAt.of_near (hL.smooth p hp) n

theorem Recipe.bound (hL : Recipe L) {t : Hy ℝ} (h : Packed i t) :
    ‖L (pile i t)‖ ≲ 1 :=
  Budget.bound_base.mp (hL.jet h).val

omit [Engine] in theorem cont_map {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : E → F} {x : E} (hf : ContinuousAt f x) {y z : Hy E}
    (hy : Near (𝓝 x) y) (hz : ‖y - z‖ ≺ 1) :
    ‖f y - f z‖ ≺ 1 := by
  have h : Near (𝓝 0) (y - z) := near_nhds_iff.mpr (by simpa only [dist_zero_right])
  have n := hy.sub h
  simp only [sub_zero, sub_sub_cancel] at n
  have := (hy.map hf).sub (n.map hf)
  simpa only [sub_self, near_nhds_iff, dist_zero_right] using this

variable [Register]

/-- Approximate uniqueness with negligible tip inputs. -/
public theorem tiny (hθ : θ.Valid) {a b : Hy ℝ} (ht : b - a ≲ 1)
    (h : Ev (Ready i v (Set.uIcc a b))) (hd : Close B i v (Set.uIcc a b))
    (hc : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → Packed i t)
    (hp : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → ‖post i v t‖ ≺[B] 1)
    (hi : ‖v.q a‖ ≺[B] 1) :
    ‖v.q b‖ ≺[B] 1 := by
  obtain ⟨L, hL⟩ := Register.factory hθ
  exact kernel_tiny (M := fun t => L (pile i t)) (y := v.q) (p := post i v)
    ht (fun t ht => hL.bound (hc t ht)) hp (hL.close h hd) hi

/-- Cost bound from the initial slot and the inputs. -/
public theorem bound (hθ : θ.Valid) {a b H : Hy ℝ} (ht : b - a ≲ 1)
    (h : Ev (Ready i v (Set.uIcc a b))) (hd : Ev (i.DLaw v (Set.uIcc a b)))
    (hc : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → Packed i t)
    (hp : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → ‖post i v t‖ ≲[B] H)
    (hi : ‖v.q a‖ ≲[B] H) :
    ‖v.q b‖ ≲[B] H := by
  obtain ⟨L, hL⟩ := Register.factory hθ
  exact kernel_bound (M := fun t => L (pile i t)) (y := v.q) (p := post i v)
    ht (fun t ht => hL.bound (hc t ht)) hp
    ((h.and hd).mono fun e => hL.hasDerivative e.1 e.2) hi

/-- Transfer across a change in the base tip readings. -/
public theorem compare (hθ : θ.Valid) {j w : Hy (Input θ)} {a b : Hy ℝ} (ht : b - a ≲ 1)
    (h : Ev (Ready i v (Set.uIcc a b))) (hd : Ev (i.DLaw v (Set.uIcc a b)))
    (h' : Ev (Ready j w (Set.uIcc a b))) (hd' : Ev (j.DLaw w (Set.uIcc a b)))
    (hc : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → Packed i t)
    (hn : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → ‖pile i t - pile j t‖ ≺ 1)
    (hp : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → ‖post i v t - post j w t‖ ≺ 1)
    (hb : ∀ t : Hy ℝ, Ev (t ∈ Set.uIcc a b) → ‖post j w t‖ ≲ 1 ∧ ‖w.q t‖ ≲ 1)
    (hi : ‖v.q a - w.q a‖ ≺ 1) :
    ‖v.q b - w.q b‖ ≺ 1 := by
  obtain ⟨L, hL⟩ := Register.factory hθ
  refine kernel_near (M := fun t => L (pile i t)) (N := fun t => L (pile j t))
    (p := post i v) (q := post j w) (y := v.q) (z := w.q)
    ht (fun t ht => hL.bound (hc t ht)) ?_ hp hb
    ((h.and hd).mono fun e => hL.hasDerivative e.1 e.2)
    ((h'.and hd').mono fun e => hL.hasDerivative e.1 e.2) hi
  intro t ht
  obtain ⟨z, hz, h₀⟩ := hc t ht
  exact cont_map (hL.smooth z hz).continuousAt h₀ (hn t ht)

/-- No terminal payment from unreadable waves. -/
public theorem test (hθ : θ.Valid) {a b : ℝ} (hab : a ≤ b)
    (h : Ev (Ready i v (Set.Icc a b))) (hd : Close B i v (Set.Icc a b))
    (hc : Clear i)
    {p : Hy (ℝ → Post θ)} (hu : Unread B a b p)
    (hp : ∀ t : Hy ℝ, Ev (t ∈ Set.Icc a b) → ‖post i v t - p t‖ ≺[B] 1)
    (hi : ‖v.q a‖ ≺[B] 1) :
    ‖v.q b‖ ≺[B] 1 := by
  obtain ⟨L, hL⟩ := Register.factory hθ
  refine kernel_test (M := fun t => L (pile i t)) (p := post i v) (y := v.q)
    hab ?_ hu hp (hL.close h hd) hi
  intro t ht
  exact (hc t ht).2.comp_left (g := L) (hL.jet (hc t ht).1)

end

/-! ## Building tip-reading hypotheses -/

section

public theorem le_one_entry {E ι : Type*} [Fintype ι] [Nonempty ι] [SeminormedAddGroup E]
    (x : Hy (ι → E)) : ∃ i, Ev (‖x‖ ≤ ‖x i‖) := by
  by_contra h
  have h' : Ev (∀ i, ¬ ‖x‖ ≤ ‖x i‖) :=
    eventually_all.mpr fun i => ev_not.mpr fun hi => h ⟨i, hi⟩
  obtain ⟨k, hk⟩ := h'.exists_point
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j => ‖x j‖) Finset.univ_nonempty
  exact hk i ((pi_norm_le_iff_of_nonempty x).mpr fun j => hi j (Finset.mem_univ _))

variable {B : Budget}

theorem post_le_aux (p : Hy (Post θ)) :
    ∃ i j, Ev (‖p‖ ≤ ‖p.1‖ + (‖p.2.1 i‖ + ‖p.2.2 j‖)) := by
  have : Nonempty (Key θ) := ⟨baseKey θ⟩
  obtain ⟨i, hi⟩ := le_one_entry p.2.1
  obtain ⟨j, hj⟩ := le_one_entry p.2.2
  refine ⟨i, j, ?_⟩
  filter_upwards [hi, hj] with k hi hj
  apply max_le
  · exact le_add_of_nonneg_right (add_nonneg (norm_nonneg _) (norm_nonneg _))
  · refine le_add_of_nonneg_of_le (norm_nonneg _) (max_le ?_ ?_)
    · exact le_add_of_le_of_nonneg hi (norm_nonneg _)
    · exact le_add_of_nonneg_of_le (norm_nonneg _) hj

public theorem tiny_post {p : Hy (Post θ)}
    (hr : ‖p.1‖ ≺[B] 1) (hs : ∀ k, ‖p.2.1 k‖ ≺[B] 1) (hu : ∀ k, ‖p.2.2 k‖ ≺[B] 1) :
    ‖p‖ ≺[B] 1 := by
  obtain ⟨i, j, h⟩ := post_le_aux p
  ugrow [h, hr, hs i, hu j]

public theorem bound_post {p : Hy (Post θ)} {H : Hy ℝ}
    (hr : ‖p.1‖ ≲[B] H) (hs : ∀ k, ‖p.2.1 k‖ ≲[B] H) (hu : ∀ k, ‖p.2.2 k‖ ≲[B] H) :
    ‖p‖ ≲[B] H := by
  obtain ⟨i, j, h⟩ := post_le_aux p
  ugrow [h, hr, hs i, hu j]

public theorem near_post {p : Hy (Post θ)} {z : Post θ}
    (hr : Near (𝓝 z.1) p.1) (hs : ∀ k, Near (𝓝 (z.2.1 k)) (p.2.1 k))
    (hu : ∀ k, Near (𝓝 (z.2.2 k)) (p.2.2 k)) :
    Near (𝓝 z) p :=
  hr.prodMk ((near_pi.mpr hs).prodMk (near_pi.mpr hu))

end

/-! ## Receipt from a transverse crossing -/

open SmoothBranching.Stab.Laser.Cross

/-- Suppose the input wave reads like the given component of a crossing shard
up to negligible errors (only the tip jet is tested). The terminal slot is
then negligible. -/
public theorem shard
    [ProbeAPI] [Engine] [Register] {i v : Hy (Input θ)}
    {ι : Type} [Fintype ι] {W : Scale} {P : Passage} {L : Set ℕ}
    {D : Hy (Set (V 4))} {e : Hy (Eqn ι)}
    {r : Hy ℝ} {ξ : Hy (V 4 → ℝ)} {c : Hy (Signal ι)}
    {w : Hy (Wavelet ι)} {τ : Bool} {n : ℕ} {a b : ℝ}
    (hθ : θ.Valid) (hab : a ≤ b)
    (h : Ev (Ready i v (Set.Icc a b))) (hd : Close W.poly i v (Set.Icc a b))
    (hc : Clear i) (hy : KernelOn a b i.tip)
    (hw : Shard W P τ L D e r ξ c w) (hP : P.Good) (hr : Mid W r)
    (hn : n ∈ L) (hle : depth θ ≤ n+2)
    (hg : ∀ t : Hy ℝ, Ev (t ∈ Set.Icc a b) →
      ∀ u : Hy ℝ, P.Halo (tx u (i.tip t)) →
        Ev (t ∈ Set.Ioo a b) ∧
        1 ≲ P.p u ⬝ᵥ deriv i.tip t ∧ Clean W w (tx u (i.tip t)))
    (m : (ι → ℂ) →L[ℝ] Ten ℝ)
    (hu : ∀ l : List (Fin 4), l.length ≤ depth θ →
      ∀ t : Hy ℝ, Ev (t ∈ Set.Icc a b) →
        ‖pds l v.u.uncurry (i.tip t) - m (pds l (w.u P r) (i.tip t))‖ ≺[W.poly] 1)
    (hs : ∀ l : List (Fin 4), l.length ≤ depth θ →
      ∀ t : Hy ℝ, Ev (t ∈ Set.Icc a b) → ‖pds l v.s.uncurry (i.tip t)‖ ≺[W.poly] 1)
    (hsmall : ‖v.r‖ ≺[W.poly] 1)
    (hi : ‖v.q a‖ ≺[W.poly] 1) :
    ‖v.q b‖ ≺[W.poly] 1 := by
  let f : Hy (ℝ → Key θ → Ten ℝ) := fun t k => m (pds k.val.toList (w.u P r) (i.tip t))
  have uf : Unread W.poly a b f :=
    .pi fun k => (shard_unread hw hP hr hn hy hg _ ((key_length k).trans hle)).map m
  have hp : Unread W.poly a b (fun t => ((0, 0, f t) : Post θ)) :=
    (uf.map (ContinuousLinearMap.inr ℝ (Key θ → Settings) _)).map
      (ContinuousLinearMap.inr ℝ Frame.Rates _)
  refine test hθ hab h hd hc hp (fun t ht => tiny_post ?_ (fun k => ?_) (fun k => ?_)) hi
  · change ‖v.r - 0‖ ≺[W.poly] 1
    simpa only [sub_zero]
  · change ‖pds _ v.s.uncurry _ - 0‖ ≺[W.poly] 1
    simpa only [sub_zero] using hs _ (key_length k) t ht
  · exact hu _ (key_length k) t ht

end Receipt

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFState
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoTensorUpper
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fredholm
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Correcting approximate solutions of the constraints

Main argument, as in [V], P3:

* The potential preconditions the derivative to identity plus compact on
  the sources at base order 12.
* Assuming the derivative applied to smooth variations has full range in
  the sense of density, get bijective by finite-rank correction to the
  preconditioner. We call that choice a chart.
* Around a solution, correction through the preconditioner by
  contraction.
* The correction gains smoothness by bootstrapping; get smooth
  approximation with local improvement over the global weighted order
  (`Chart.approx`).

Here full range (annihilator version `FullRange`) is an input.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
set_option synthInstance.maxSize 512

open Set Filter Gauge AFWeight
open scoped Accelerate FastAdditive AF.FastFD Topology ContDiff

/-! ## Linear patching -/

namespace RawSpace

section

variable {A B : Type}
  [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  {S : RawSpace A} (T : RawSpace B)

private def toFunct (L : T.El →L[ℝ] ℝ) : B →ₗ[ℝ] ℝ :=
  L.toLinearMap.comp T.retract

private theorem toFunct_val (L : T.El →L[ℝ] ℝ) (y : T.El) :
    toFunct T L y.val = L y :=
  congrArg L (T.retract_val y)

private theorem toFunct_bounded (L : T.El →L[ℝ] ℝ) :
    T.Bounded (RawSpace.flat ℝ) (toFunct T L) := by
  refine ⟨‖L‖ + 1, by positivity, fun f hf => ⟨trivial, ?_⟩⟩
  let y : T.El := ⟨f, hf⟩
  change ‖toFunct T L y.val‖ ≤ _ * ‖y‖
  rw [toFunct_val]
  exact (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _))

private theorem column_dense {d : A → B} {c : A → Prop} (hd : S.BLinear T d)
    (hc : ∀ u, c u → S.Has u)
    (hr : ∀ L : B →ₗ[ℝ] ℝ, T.Bounded (flat ℝ) L →
      (∀ u, c u → L (d u) = 0) → ∀ f, T.Has f → L f = 0)
    (M : Submodule ℝ T.El)
    (hm : ∀ u : S.El, c u.val → hd.clm u ∈ M) :
    Dense (M : Set T.El) := by
  intro y
  let N := M.topologicalClosure
  have : IsClosed (N : Set T.El) := isClosed_closure
  obtain ⟨g, -, he⟩ := exists_dual_vector'' ℝ (N.mkQL y)
  let L := g.comp N.mkQL
  have h : ∀ u, c u → toFunct T L (d u) = 0 := by
    intro u hu
    let z := hd.clm ⟨u, hc u hu⟩
    have hz : N.mkQL z = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (M.le_topologicalClosure (hm _ hu))
    change toFunct T L z.val = _
    rw [toFunct_val]
    change g (N.mkQL z) = _
    rw [hz, map_zero]
  have hh := hr _ (toFunct_bounded T L) h y.val y.has
  rw [toFunct_val] at hh
  exact (Submodule.Quotient.mk_eq_zero N).mp
    (norm_eq_zero.mp (he.symm.trans hh))

private theorem compact_of_cur {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E)
    (h : ∀ x : ℋ E, ordinary.Dom x 1 → ∃ y, Cv (L x) y) :
    IsCompactOperator L := by
  apply (isCompactOperator_iff_isCompact_closure_image_ball L.toLinearMap zero_lt_one).mpr
  apply IsSeqCompact.isCompact
  intro z hz
  obtain ⟨r, hr, hp⟩ := exists_pos_cv_zero
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp (show Ev (∃ x, ‖x‖ ≤ 1 ∧ dist (L x) (z Cur.n) < r) by
    evt [hp]
    obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := Metric.mem_closure_iff.mp (hz Cur.n) r hp
    exact ⟨x, (by simpa using hx : ‖x‖ < 1).le, (dist_comm ..).trans_lt he⟩)
  obtain ⟨y, hy⟩ := h x (Dom.of_le (hx.mono fun [_] h => h.1.trans (le_abs_self _)))
  have hd : Cv (z Cur.n) y :=
    Tendsto.congr_dist hy (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (hx.mono fun [_] h => h.2.le) hr)
  refine ⟨y, hd.mem_closed isClosed_closure (Ev.all (hz _)), ?_⟩
  have hm := (tendsto_map'_iff.mpr hd).mapClusterPt.mono follows_n
  exact hm.tendsto_subseq

private def CompactError (f : B → B) :=
  ∀ y : ℋ B, RDom T y 1 → ∃ z, T.Has z ∧ RTiny T (f y - y - z)

private theorem fred [T.Sep] [T.Complete] {f : B → B}
    (L : T.El →L[ℝ] T.El) (hl : ∀ y, (L y).val = f y.val)
    (hc : CompactError T f) : Fredholm L 0 := by
  let I := ContinuousLinearMap.id ℝ T.El
  suffices h : IsCompactOperator (L - I) by
    simpa [I] using (Fredholm.id.add_compact h)
  apply compact_of_cur
  intro y hy
  obtain ⟨z, hz, h⟩ := hc y.val ((RDom.el_iff _ y).mpr hy)
  simp_rw [← hl] at h
  exact ⟨⟨z, hz⟩, cv_of_diff (RTiny.el_iff.mp h)⟩

/-- Preconditioned map d ◦ p has compact error from identity. If
columns c ensure full range in the dual sense, patch p through finitely
many of them and invert at the base order. The patch is as smooth
as the columns. -/
private theorem patch [T.Sep] [T.Complete]
    {d : A → B} {p : B →ₗ[ℝ] A} {c : A → Prop}
    (hd : S.BLinear T d) (hp : T.Bounded S p)
    (hf : CompactError T (fun f => d (p f)))
    (hc : ∀ u, c u → S.Has u)
    (hr : ∀ L : B →ₗ[ℝ] ℝ, T.Bounded (flat ℝ) L →
      (∀ u, c u → L (d u) = 0) → ∀ f, T.Has f → L f = 0) :
    ∃ (W : B →ₗ[ℝ] A) (back : B →ₗ[ℝ] B),
      (∀ F : Submodule ℝ A, (∀ u, c u → u ∈ F) → ∀ f, W f ∈ F) ∧
      (∀ F : RawSpace A, (∀ u, c u → F.Has u) → T.Bounded F W) ∧
      T.Bounded T back ∧ ∀ f, T.Has f → d ((p + W) (back f)) = f := by
  have hf := fred T (hd.clm.comp hp.linear.clm) (fun _ => rfl) hf
  let κ := {u : S.El // c u.val}
  obtain ⟨n, u, q, h⟩ := hf.correct (fun i : κ => hd.clm i.1) (fun L => L)
    (column_dense T hd hc hr _ (fun u hu => Submodule.mem_sup_right
      (Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩))) (by
        intro y _ hy
        obtain ⟨L, -, he⟩ := exists_dual_vector'' ℝ y
        exact norm_eq_zero.mp (he.symm.trans (hy L)))
  let L := hp.linear.clm + ∑ i, (q i).smulRight (u i).1
  have hL : Function.Bijective (hd.clm.comp L) := by
    convert h 1 one_ne_zero using 1
    ext1
    simp only [ContinuousLinearMap.comp_apply, L, add_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_sum, map_smul, one_smul]
  let e := ContinuousLinearEquiv.ofBijective (hd.clm.comp L)
    (LinearMap.ker_eq_bot.mpr hL.1) (LinearMap.range_eq_top.mpr hL.2)
  let W := ∑ i, (toFunct T (q i)).smulRight (u i).1.val
  have hw f : W f = ∑ i, toFunct T (q i) f • (u i).1.val := by
    simp only [LinearMap.coe_sum, LinearMap.coe_smulRight, Finset.sum_apply, W]
  refine ⟨W, T.lowerMap T e.symm.toContinuousLinearMap, ?_, ?_, T.bounded_lowerMap _ _, ?_⟩
  · intro F hF f
    rw [hw]
    exact F.sum_mem (fun i _ => F.smul_mem _ (hF _ (u i).2))
  · intro F hF
    refine bounded_of_dom _ _ fun a f hf => ?_
    simp_rw [hw]
    refine RDom.sum _ (f := fun i => toFunct T (q i) f • (u i).1.val) (fun i _ => ?_)
    have ht := (flat_dom _).mp ((toFunct_bounded T (q i)).dom hf)
    simpa using (RDom.const (hF _ (u i).2)).smul ht
  · intro f hf
    have hl (y : T.El) : (p + W) y.val = S.valLinear (L y) := by
      simp only [LinearMap.add_apply, hw, toFunct_val, add_apply, sum_apply,
        ContinuousLinearMap.smulRight_apply, map_add, map_sum, map_smul, L]
      rfl
    let z : T.El := ⟨f, hf⟩
    change d ((p + W) (T.lowerMap T e.symm.toContinuousLinearMap z.val)) = z.val
    rw [lowerMap_val, hl]
    exact congrArg El.val (e.apply_symm_apply z)

end
end RawSpace

open AF Global Global.HK
open AFData (g1 mass_profile_contDiff)

namespace AF
open scoped Dominance

variable {j k : ℕ} {δ : ℝ} {a b : ℋ ℝ} {f : ℋ Rhs} {x : X 3}

/-! ## The chart -/

def core : Rhs →ₗ[ℝ] State := (zpot .strong).prod 0

theorem inc_core (f) : inc (core f) = zpot .strong f := by
  rw [incAt_apply]
  change _ + ((4:ℝ) * 0) • _ = _
  rw [mul_zero, zero_smul, add_zero]
  rfl

theorem strong_source {f : ℋ Rhs} (hf : YDom j f a) :
    WDom .l2 j (Decay.strong.d - 2) f a := by rwa [strong_exp]

theorem core_dom (hj : 12 ≤ j) (hf : YDom j f a) : SDom j (core f) a :=
  (zpot_dom _ hj (strong_source hf)).prod RDom.zero

theorem core_err {f : ℋ Rhs} (hj : 12 ≤ j) (hf : YDom 12 f a) :
    WDom .sup j (-4) (lin (core f) - f) a := by
  have h := strong_source hf
  apply (lap_g1_column hj (Decay.strong.moment_dom h)).neg.congr
  evt [h.has] with hh
  rw [lin, inc_core, zpot_L _ hh]
  abel

theorem core_bound : Y0.Bounded S0 core :=
  RawSpace.bounded_of_dom _ _ fun _ _ => core_dom le_rfl

local instance : Y0.Complete := complete (by decide)

private theorem core_compact {s : State} (hs : OK 12 s) :
    RawSpace.CompactError Y0 (fun f => D s (core f)) := by
  intro y hd
  have h : WDom .sup 13 (-4) (D s (core y) - y) 1 := by
    have hl := hs.sLow (core_dom le_rfl hd)
    apply ((core_err (j := 13) (by decide) hd).add hl).congr
    apply Ev.all
    intro
    rw [D_eq]
    abel
  obtain ⟨z, hz, hc⟩ := h.wcompact (k := 12) (δ' := -7/2)
    (by decide) (by decide) (by norm_num)
  have hz0 : Y0.Has z :=
    ((RDom.const hz).gainY.yMono (by decide)).has_std
  exact ⟨z, hz0, hc⟩

/-- A smooth correction to the core parametrix and a choice of inverse
for the linearized correction problem. -/
structure Chart (s : State) where
  W : Rhs →ₗ[ℝ] State
  back : Rhs →ₗ[ℝ] Rhs
  symW (f : Rhs) : W f ∈ symState
  boundW (j : ℕ) : Y0.Bounded (states j) W
  back_bounded : Y0.Bounded Y0 back
  back_id {f : Rhs} : Y0.Has f → D s ((core + W) (back f)) = f

theorem chart {s : State} (hs : OK 12 s) (hr : FullRange s) : Nonempty (Chart s) := by
  obtain ⟨W, back, he, hw, hb, hi⟩ := RawSpace.patch Y0 (D_linear hs) core_bound (core_compact hs)
    (c := Column) (fun _ hu => hu.2 12) hr
  exact ⟨⟨W, back, he _ (fun _ hu => hu.1), fun j => hw _ (fun _ hu => hu.2 j), hb, hi _⟩⟩

namespace Chart

variable {s : State}

abbrev P (h : Chart s) := core + h.W

theorem sym (h : Chart s) {f} (hf : Y0.Has f) : h.P f ∈ symState :=
  symState.add_mem (show core f ∈ symState from (zpot_good _ (strong_source
    (RDom.const hf)).has_std).2) (h.symW _)

theorem dom (h : Chart s) (hj : 12 ≤ j) (hf : YDom j f a) :
    SDom j (h.P f) a :=
  (core_dom hj hf).add ((h.boundW _).dom (hf.yMono hj))

theorem bound (h : Chart s) : Y0.Bounded S0 h.P :=
  RawSpace.bounded_of_dom _ _ fun _ _ => h.dom le_rfl

theorem loc (h : Chart s) (hj : 12 ≤ j) (hf : YDom 12 f a)
    (hl : LDom j f x a) : DataLoc j (inc (h.P f)) x a := by
  have d := strong_source hf
  have hv := (Decay.strong.pot_local hj d hl).z hj
  apply (hv.add (((h.boundW _).dom hf).sInc.dataLoc x)).congr
  evt [d.has] with d
  rw [P, LinearMap.add_apply, map_add, inc_core, zpot_eq _ d]

/-- The principal equation error smooths even if the state around
which we're linearizing has finite regularity. -/
theorem err (h : Chart s) (hj : 12 ≤ j) (hf : YDom 12 f a) :
    YDom j (lin (h.P f) - f) a := by
  have hl := ((h.boundW j).dom hf).sLin hj
  apply ((core_err hj hf).gainY.add hl).congr
  evt [hf.has] with hf
  rw [P, LinearMap.add_apply, lin_add (core_bound.has hf) ((h.boundW 12).has hf)]
  abel

end Chart

/-! ## Implicit correction

Given a chart, the low-order correction exists near the chart center.
We implement the implicit step directly by contraction; all we
need is the strict derivative estimate. -/

private theorem small_ratio {A : Type} [AddCommGroup A] [Module ℝ A]
    {S : RawSpace A} {x : ℋ A} {r : ℋ ℝ}
    (h : RDom S x (r*b)) (hr : Ev (0 ≤ r)) (hb : Cv b 0) :
    Ev (S.Bd (r/2) x) := by
  obtain ⟨C, hC, h⟩ := h.exists_const
  have he : Ev (C * |b| < 1/2) :=
    (hb.post (show ContinuousAt (fun t => C * |t|) 0 by fun_prop)).ev
      (gt_mem_nhds (by norm_num))
  evt [h, hr, he]
  apply h.mono
  rw [abs_mul, abs_of_nonneg hr]
  nlinarith only [hr, he]

private theorem tiny_contract {A : Type} [AddCommGroup A] [Module ℝ A]
    {S : RawSpace A} [S.Sep] [S.Complete] (F : ℋ (A → A))
    (ha : Cv a 0) (hf : RDom S (F 0) a)
    (hc : ∀ x y : ℋ A, RTiny S x → RTiny S y → Ev (S.Bd (S.size (x-y)/2) (F x - F y))) :
    ∃ x : ℋ A, RDom S x a ∧ Ev (F x = x) := by
  let r : ℋ ℝ := 2 * S.size (F 0)
  have hr : ordinary.Dom r a := by unfold r; dominance only [hf.dom]
  have h : Ev (∀ x, S.Bd r x → ∀ y, S.Bd r y → S.Bd (S.size (x-y)/2) (F x - F y)) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    exact fun _ hx _ hy => hc _ _
      (((RDom.of_bd hx).trans hr).tiny ha) (((RDom.of_bd hy).trans hr).tiny ha)
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp (show Ev (∃ x, S.Bd r x ∧ F x = x) by
    evt [h, hf.has] with h hf
    exact S.contract _ ⟨hf, by unfold r; linarith only⟩ h)
  obtain ⟨hb, he⟩ := Ev.and_iff.mp hx
  exact ⟨x, (RDom.of_bd hb).trans hr, he⟩

variable {s : ℋ State}

namespace Chart

variable {t : State}

theorem solve (h : Chart t) (ht : Solution t 12)
    (ha : Cv a 0) (hs : SDom 12 (s-t) a) :
    ∃ y : ℋ Rhs, YDom 12 y a ∧ Ev (Φ (s + h.P y) = 0) := by
  let v : ℋ (Rhs → State) := fun x => s + h.P (h.back x)
  let F : ℋ (Rhs → Rhs) := fun x => x - Φ (v x)
  have ho := ht.ok le_rfl
  have hu := ho.stable (hs.tiny ha)
  have hv (x : ℋ Rhs) (hx : RTiny Y0 x) : RTiny S0 (v x-t) := by
    apply ((hs.tiny ha).add (h.bound.tiny (h.back_bounded.tiny hx))).congr
    exact Ev.all (fun [_] => by unfold v; abel)
  suffices ∃ x : ℋ Rhs, YDom 12 x a ∧ Ev (F x = x) by
    obtain ⟨x, hx, he⟩ := this
    exact ⟨_, h.back_bounded.dom hx, he.mono fun [_] h => sub_eq_self.mp h⟩
  refine tiny_contract F ha ?_ ?_
  · have hr := hu.sStrict ho ho hs hs (by simpa using (RDom.zero : SDom 12 0 a))
    refine ((hr.trans (by dominance only [ha.dom] : ordinary.Dom (a*a) a)).add
      (ho.sD hs)).neg.congr ?_
    exact Ev.all (fun [_] => by unfold F v; rw [sub_add_cancel, ht.solves]; simp)
  · intro x y hx hy
    have hd := RDom.self (hx.sub hy).has
    have he : Ev (h.P (h.back (x-y)) = v x-v y) :=
      Ev.all (fun [_] => by unfold v; rw [map_sub, map_sub, add_sub_add_left_eq_sub])
    obtain ⟨b, hb, hu, hv⟩ := (hv x hx).join (hv y hy)
    have hr := (ho.stable (hu.tiny hb)).sStrict (ho.stable (hv.tiny hb)) ho
      ((h.bound.dom (h.back_bounded.dom hd)).congr he) hu hv
    refine small_ratio (hr.neg.congr ?_) (hd.has.mono fun [_] h => Y0.nonneg h) hb
    evt [he, hd.has] with he hd
    rw [← he, h.back_id hd]
    unfold F
    abel

/-! ## Regularity bootstrap

Write the corrected solution as v = s + P y and subtract the
equation at a target solution t. Then

    -y = lin (s-t) + (lin (P y) - y) + nl v - nl t.

The middle term is controlled smoothly and the last difference
gains a derivative, giving a recurrence to lift regularity together
with convergence. We do it both in weighted spaces and locally.
-/

variable {o : State}
/-- About arbitrary t, not necessarily the center of the chart:
t = 0 will also give persistence of all-order regularity. -/
theorem bootstrap {y : ℋ Rhs} (h : Chart o)
    (hj : 12 ≤ j) (ht : Solution t j)
    (hs : SDom j (s-t) a) (hy : YDom 12 y a)
    (hv : OK 12 (s + h.P y)) (hΦ : Ev (Φ (s + h.P y) = 0)) (ha : ordinary.Dom a 1) :
    SDom j (s + h.P y - t) a ∧
    ∀ k, 12 ≤ k → ∀ x, DataLoc k (full t) x 1 → DataLoc k (inc (s-t)) x a →
      DataLoc k (inc (s + h.P y - t)) x a := by
  let v : ℋ State := s + h.P y
  have e : Ev ((s-t) + h.P y = v - t) := Ev.all (fun [_] => by unfold v; abel)
  have low := ((hs.sMono hj).add (h.dom le_rfl hy)).congr e
  have ht0 := (ht.lower hj).ok le_rfl
  have eq : Ev (-(lin (s-t) + (lin (h.P y)-y) + (nl v - nl t)) = y) := by
    evt [hv.reg, ht0.reg, hΦ, e, (hs.sMono hj).has, hy.has] with hv ht0 hΦ e hs hy
    rw [← add_sub_assoc _ _ y, ← lin_add hs (h.bound.has hy), e, lin_sub hv.1 ht0.1,
      sub_add_eq_add_sub, ← add_sub_add_comm, ← Φ_eq, ← Φ_eq, ht.solves, hΦ]
    simp
  constructor
  · have step (i) (hi : 12 ≤ i) (hij : i ≤ j) : SDom i (v - t) a := by
      induction i, hi using Nat.le_induction with
      | base => exact low
      | succ i hi ih =>
        have ht := (ht.lower (Nat.le_of_succ_le hij)).ok hi
        have hd := ih (Nat.le_of_succ_le hij)
        have hv : OK i v := ⟨hi, by simpa using (hd.trans ha).add ht.dom, hv.safe⟩
        have hn := (hv.sNlDiff ht hd).gainY
        have hs := hs.sMono hij
        have hi' := Nat.le_succ_of_le hi
        have hy := (((hs.sLin hi').add (h.err hi' hy)).add hn).neg.congr eq
        exact (hs.add (h.dom hi' hy)).congr e
    exact step j hj le_rfl
  · intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun x _ _ => low.sInc.dataLoc x
    | succ k hk ih =>
      intro x ht hs
      have ht := ht.lower (Nat.le_succ _)
      have hd := ih x ht (hs.lower (by omega))
      have hv' : DataLoc k (full v) x 1 := by
        simpa only [← fullAt_sub, sub_add_cancel] using (hd.trans ha).add ht
      have hn := hv.nlLoc ht0 hk hv' ht hd
      have hk' := Nat.le_succ_of_le hk
      have hy' := (((hs.L hk').add ((h.err hk' hy).wloc x)).add hn).neg.congr eq
      exact (hs.add (h.loc hk' hy hy')).congr (e.mono fun [_] e => by rw [← map_add, e])

private theorem flat : Solution 0 j := by
  have he : full 0 = flatData := by simp [full, fullAt]
  refine ⟨(states j).zero, ?_, ?_⟩
  · rw [he]
    exact fun _ => ⟨Mat.PosDef.one, Mat.Symm.zero⟩
  · have hz : jet flatData = 0 := by
      ext
      all_goals simp [jet, flatData]
    have hl : lin 0 = 0 := by
      simpa using lin_add S0.zero S0.zero
    rw [Φ_eq, hl, zero_add]
    ext
    all_goals simp [nl, he, hz, N]

private theorem smooth {s : State} {y} (h : Chart o)
    (hs : Column s) (hy : Y0.Has y) (hv : Solution (s + h.P y) 12)
    (j) : Solution (s + h.P y) j := by
  have hb := (h.bootstrap (j := j+12) (by omega) flat
    (by simpa using RDom.const (hs.2 _)) (RDom.const hy) (hv.ok le_rfl)
    (Ev.all hv.solves) (.refl)).1
  rw [sub_zero] at hb
  exact ⟨(hb.sMono (by omega)).has_std, hv.pos, hv.solves⟩

/-! ## Smooth approximation -/

variable {K U : Set (X 3)}

open Mat (mirror mirror_symm mirror_eq) in
private theorem approx_sym (hj : 12 ≤ j) {f : X 3 → M}
    (hf : (space .l2 j δ M).Has f) (hs : ∀ x, (f x).Symm) (hk : j ≤ k)
    (hu : IsOpen U) (hl : ∀ x ∈ U, LDom k f x 1)
    (hK : IsCompact K) (hsub : K ⊆ U) (ha : Ev (0 < a)) :
    ∃ g : ℋ (X 3 → M),
      Ev ((∀ n, (space .l2 n δ M).Has g) ∧ ∀ x, (g x).Symm) ∧
      WDom .l2 j δ (g - f) a ∧ ∀ x ∈ K, LDom k (g - f) x a := by
  obtain ⟨g, hg, hd, hl⟩ := approx_local hj hf hk hu
    (fun x hx => Ev.const_iff.mp (hl x hx).hasAt) hK hsub ha
  have he : Ev ((fun x => mirror ((g-f) x)) = (fun x => mirror (g x)) - f) :=
    Ev.all (funext fun x => by rw [Pi.sub_apply, map_sub, mirror_eq (hs x)]; rfl)
  refine ⟨_, ?_, (hd.wclm mirror).congr he,
    fun x hx => ((hl x hx).clm mirror).congr he⟩
  evt [hg]
  exact ⟨fun _ => smooth_has (hg.2.comp_left (map_zero mirror))
    (mirror.contDiff.comp hg.1), fun _ => mirror_symm _⟩

private theorem approx_state (hj : 12 ≤ j) (ht : Solution t j)
    (hk : j ≤ k) (hu : IsOpen U) (hl : ∀ x ∈ U, DataLoc k (full t) x 1)
    (hK : IsCompact K) (hsub : K ⊆ U) (ha : Ev (0 < a)) :
    ∃ s : ℋ State, Ev (Column s) ∧ SDom j (s-t) a ∧
      ∀ x ∈ K, DataLoc k (inc (s-t)) x a := by
  replace hl (x) (hx : x ∈ U) : DataLoc k t.1 x 1 := by
    have h := hl x hx
    rw [full, fullAt, incAt_apply] at h
    have hm := RDom.iso_mass (j := k) (r := 4 * t.2) (a := 1) (by dominance only)
    simpa using (h.sub (RDom.flatData_dom.dataLoc x)).sub (hm.dataLoc x)
  have hs : SymData t.1 := (sym_fullAt ..).mp ht.pos.sym
  obtain ⟨g, hg, gd, gl⟩ := approx_sym (by omega) ht.has.1.1
    (fun x => (hs x).1) (by omega) hu (fun x hx => (hl x hx).1) hK hsub ha
  obtain ⟨f, hf, fd, fl⟩ := approx_sym (by omega) ht.has.1.2
    (fun x => (hs x).2) (by omega) hu (fun x hx => (hl x hx).2) hK hsub ha
  have d : ordinary.Dom (t.2-t.2) a := by rw [sub_self]; exact Dom.zero
  refine ⟨((g, f), t.2), ?_, (gd.prod fd).sPair d, ?_⟩
  · evt [hg, hf]
    exact ⟨(show SymData _ from fun x => ⟨hg.2 x, hf.2 x⟩), fun _ => ⟨⟨hg.1 _, hf.1 _⟩, trivial⟩⟩
  · intro x hx
    simpa [inc, incAt_apply] using!
      (show DataLoc k ((g, f) - t.1) x a from ⟨gl x hx, fl x hx⟩)

theorem approx (h : Chart t)
    (hj : 12 ≤ j) (ht : Solution t j)
    (hk : j ≤ k) (hu : IsOpen U) (hl : ∀ x ∈ U, DataLoc k (full t) x 1)
    (hK : IsCompact K) (hsub : K ⊆ U) (ha : Cv a 0) (hp : Ev (0 < a)) :
    ∃ v : ℋ State, Ev (∀ i, Solution v i) ∧ SDom j (v-t) a ∧
      ∀ x ∈ K, DataLoc k (inc (v-t)) x a := by
  obtain ⟨s, hs, hd, hl'⟩ := approx_state hj ht hk hu hl hK hsub hp
  have ht0 := ht.lower hj
  have hd0 := hd.sMono hj
  obtain ⟨y, hy, hΦ⟩ := h.solve ht0 ha hd0
  have dv : SDom 12 (s + h.P y - t) a :=
    (hd0.add (h.dom le_rfl hy)).congr (Ev.all (fun [_] => by abel))
  have hv := (ht0.ok le_rfl).stable (dv.tiny ha)
  obtain ⟨hg, he⟩ := h.bootstrap hj ht hd hy hv hΦ ha.dom
  refine ⟨_, ?_, hg, fun x hx => he k (hj.trans hk) x (hl x (hsub hx)) (hl' x hx)⟩
  have hm : Ev (s + h.P y ∈ symState) := by
    evt [hs, hy.has] with hs hy
    exact symState.add_mem hs.1 (h.sym hy)
  evt [hs, hy.has, hΦ, hv.dom.has, pos_state hv.safe hm] with hs hy hΦ hv hp
  exact h.smooth hs hy ⟨hv, hp, hΦ⟩

end Chart
end AF

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

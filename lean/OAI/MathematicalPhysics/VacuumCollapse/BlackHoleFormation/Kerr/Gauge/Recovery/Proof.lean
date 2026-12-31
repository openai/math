module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.CtrlHigh
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.RecoveryAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.DetectBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.GaugeBeltTube
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Launched
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Recovery.Traverse
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.BillSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.CapUnit
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Hist.Valid
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Level.SlabWeight
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TubeStripProbes

/-!
# Gauge recovery after compact high curvature estimates

Proof of `RecoveryAPI`.

* Connection calculus.
* Single-slice primitive estimate for the launch.
* Through-order estimate on one beat (`Beat.recover`).
* Iterate using slab budgets.
* Pointwise curl cost at top order.
* Induction and absorption.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Kerr.Gauge.Recovery
open SmoothBranching

open Jet SmoothBranching.Ultra Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Commuting with the Schwarzschild connection

Connection, covariant derivative, curl; through-order bookkeeping for the
transport of a gauge field or a gauge-field-valued one-form.
-/

section Connection

open SmoothBranching.CEFE

variable {d : Drum}

abbrev Scalar (d : Drum) := Jet d.zone TAlg
abbrev Form (d : Drum) := Jet d.zone (Fin 4 → TAlg)

lemma cdK {z} (hz : x z ∈ Model.band) : ContDiffAt ℝ ∞ Model.K z :=
  have h : ‖(0 : V 4)‖ < 1/100 := by norm_num
  (cd_kconn (Model.det_raw h hz)).comp _ (Model.contDiffAt_raw h hz)

lemma stationaryK {z z' : V 4} (h : sp z = sp z') : Model.K z = Model.K z' :=
  congrArg kconn (Model.raw_eq_of_sp_eq 0 h)

/-- Schwarzschild connection matrices. -/
def K (d : Drum) : Jet d.zone (Fin 4 → (TAlg →L[ℝ] TAlg)) :=
  Jet.of _ Model.K (fun z => cdK (d.good.band z.property))

lemma K_run [UIdx] (z : d.zone.Loc) : K d z = Model.K z.val := by rw [K]; rfl

def nab (i : Fin 4) (f : Scalar d) : Scalar d := P i f + ((K d).get i).ap f

def grad (f : Scalar d) : Form d := Jet.pi (fun i => nab i f)

def curl (a : Form d) (i j : Fin 4) : Scalar d := nab i (a.get j) - nab j (a.get i)

def traceX (a : Form d) : Scalar d := ∑ i, d.thread.get i • a.get i

def negKX (d : Drum) : Jet d.zone (TAlg →L[ℝ] TAlg) := -∑ i, d.thread.get i • (K d).get i

lemma cap_K (z : ∀ [UIdx], d.zone.Loc) (m : ℕ) : PCap z m false (K d) 1 := by
  refine (base_pCap z m).local_post (g := Model.K) (d.near_baseLim z) ?_
    (.of_forall (.of_forall (fun y => stationaryK (sp_tx ..).symm)))
  have h : x (d.baseLim z) ∈ Model.band :=
    ⟨lt_of_lt_of_le (by norm_num) (d.x_baseLim_nonneg z),
      (d.x_baseLim_le z).trans_lt (by norm_num)⟩
  exact (continuous_x.continuousAt.eventually (isOpen_Ioo.mem_nhds h)).mono fun _ => cdK

lemma bounded_negKX {S m} : Bounded S m (negKX d) :=
  fun z _ => (Cap.sum (fun i _ => ((cap_thread z m).get i).smul_unit ((cap_K z m).get i))).neg

/-! ### Identities -/

variable (f g : Scalar d) (a b : Form d) (i j : Fin 4)

lemma nab_run {f : Scalar d} [UIdx] {F : V 4 → TAlg} (h : Zone.Represents f.run F)
    (z : d.zone.Loc) : nab i f z = connPd Model.K i F z.val := by
  rw [nab, run_add, ← (h.P _).eq, connPd, h.eq]
  rfl

lemma curl_run {a : Form d} [UIdx] {A : V 4 → Fin 4 → TAlg}
    (h : Zone.Represents a.run A) (z : d.zone.Loc) :
    curl a i j z = connCurl Model.K i j A z.val := by
  have h' (i) : Zone.Represents (a.get i).run (fun y => A y i) :=
    ⟨fun y => contDiffAt_pi.mp (h.cd y) _, fun y => congrFun (h.eq y) _⟩
  rw [curl, run_sub, nab_run _ (h' _), nab_run _ (h' _)]
  rfl

def apL (F : Jet d.zone (TAlg →L[ℝ] TAlg)) :
    Scalar d →ₗ[Jet d.zone ℝ] Scalar d where
  toFun := F.ap
  map_add' f g := Jet.ext fun z => map_add (F z) (f z) (g z)
  map_smul' s f := Jet.ext fun z => map_smul (F z) (s z) (f z)

def nabL (i : Fin 4) : Scalar d →+ Scalar d where
  toFun := nab i
  map_zero' := by
    change P _ 0 + apL _ 0 = 0
    rw [P, D_zero, map_zero, add_zero]
  map_add' f g := by
    change P _ _ + apL _ (f + g) = _
    rw [P, D_add, map_add, add_add_add_comm]
    rfl

lemma nab_add : nab i (f+g) = nab i f + nab i g := map_add (nabL i) f g

lemma nab_sub : nab i (f-g) = nab i f - nab i g := map_sub (nabL i) f g

lemma nab_smul (s : Jet d.zone ℝ) :
    nab i (s • f) = P i s • f + s • nab i f := by
  change P _ _ + apL _ (s • f) = _
  rw [P, D_smul, map_smul, add_assoc, ← smul_add]
  rfl

lemma curl_add : curl (a+b) i j = curl a i j + curl b i j := by
  change nab i (a.get j + b.get j) - nab j (a.get i + b.get i) = _
  rw [nab_add, nab_add, add_sub_add_comm]; rfl

lemma curl_sub : curl (a-b) i j = curl a i j - curl b i j := by
  change nab i (a.get j - b.get j) - nab j (a.get i - b.get i) = _
  rw [nab_sub, nab_sub, sub_sub_sub_comm]; rfl

lemma traceX_add : traceX (a+b) = traceX a + traceX b := by
  change ∑ i, d.thread.get i • (a.get i + b.get i) = _
  simp only [smul_add, Finset.sum_add_distrib, traceX]

lemma rhs_eq : rhs (negKX d) f = traceX (grad f) := by
  rw [rhs, D_eq_sum_P]
  change _ = ∑ i, d.thread.get i • nab i f
  simp only [nab, smul_add, Finset.sum_add_distrib, sub_eq_add_neg, add_right_inj]
  apply Jet.ext; intro _ z
  simp only [negKX, run_neg, run_ap, run_sum, neg_apply, sum_apply, neg_neg]
  rfl

lemma traceX_grad_smul (s : Jet d.zone ℝ) :
    traceX (grad (s • f)) = D d.thread s • f + s • traceX (grad f) := by
  rw [← rhs_eq, ← rhs_eq, rhs]
  change D _ _ - apL _ (s • f) = _
  rw [D_smul, map_smul, add_sub_assoc, ← smul_sub]; rfl

lemma form_eq (j : Fin 4) :
    (rhsForm (negKX d) a).get j =
      (∑ i, d.thread.get i • curl a i j) + nab j (traceX a) := by
  have he : nab j (traceX a) = ∑ i, nab j (d.thread.get i • a.get i) :=
    map_sum (nabL j) _ _
  rw [he]
  change rhs _ _ + ∑ i, (P j d.thread).get i • a.get i = _
  rw [rhs_eq]
  change (∑ i, d.thread.get i • nab i (a.get j)) + _ = _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nab_smul, curl, smul_sub, add_comm _ (_ • nab j _), ← add_assoc,
    sub_add_cancel, P, P, D_get]

lemma curl_grad :
    curl (grad f) i j =
      ((P i ((K d).get j)).ap f + ((K d).get i).ap (((K d).get j).ap f)) -
      ((P j ((K d).get i)).ap f + ((K d).get j).ap (((K d).get i).ap f)) := by
  have h (i j) : nab i (nab j f) =
      (P i (P j f) + (((K d).get j).ap (P i f) + ((K d).get i).ap (P j f))) +
      ((P i ((K d).get j)).ap f + ((K d).get i).ap (((K d).get j).ap f)) := by
    unfold nab P
    rw [D_add, D_ap, show ((K d).get i).ap = (apL ((K d).get i)) from rfl, map_add]
    abel
  change nab i (nab j f) - nab j (nab i f) = _
  rw [h, h, P_comm, add_comm (Jet.ap _ (P i f)), add_sub_add_left_eq_sub]

/-! ### Cost through order -/

variable {f a} {z : ∀ [UIdx], d.zone.Loc} {m : ℕ} {b : Bool} {r : Hy ℝ}

lemma cap_nab (h : PCap z (m+1) b f r) : PCap z m b (nab i f) r :=
  (h.P i).add (((cap_K z m).get i).ap_unit (h.mono (Nat.le_succ _)))

lemma ycap_nab (j : Fin 3) (h : YCap z (m+1) b f r) : YCap z m b (nab j.succ f) r :=
  (h.D j).add (((spatial (cap_K z m)).get _).ap_unit (h.mono (Nat.le_succ _)))

lemma cap_curl_grad (h : PCap z m b f r) : PCap z m b (curl (grad f) i j) r := by
  have k := cap_K z m
  have k' := cap_K z (m+1)
  rw [curl_grad]
  exact .sub
    ((((k'.get j).D i).ap_unit h).add ((k.get i).ap_unit ((k.get j).ap_unit h)))
    ((((k'.get i).D j).ap_unit h).add ((k.get j).ap_unit ((k.get i).ap_unit h)))

lemma cap_form_rhs (ht : Around z (traceX a) 0) (hc : ∀ i j, PCap z m b (curl a i j) r) :
    PCap z m b (rhsForm (negKX d) a) r := by
  change PCap _ _ _ (Jet.pi (fun i => (rhsForm (negKX d) a).get i)) _
  refine .pi (fun j => ?_)
  rw [form_eq]
  exact .add (.sum (fun i _ => ((cap_thread z m).get i).smul_unit (hc i j)))
    (cap_nab j (Cap.zero.congr ht.symm))

lemma ycap_form (ht : Around z (traceX a) 0)
    (h : ∀ j : Fin 3, YCap z m b (a.get j.succ) r) : YCap z m b a r := by
  refine Cap.pi (p := a.get) (Fin.cases ?_ h)
  have hz : YCap z m b (traceX a) r := Cap.zero.congr ht.symm
  rw [traceX, Fin.sum_univ_succ, show d.thread.get 0 = 1 from rfl, one_smul] at hz
  rw [← add_sub_cancel_right (a.get 0) _]
  exact hz.sub (.sum fun j _ => ((spatial (cap_thread z m)).get _).smul_unit (h j))

end Connection

/-!
## Single-slice primitive, cost estimate

Apply the primitive controller to a snapshot, supplying all hypotheses
(including the covariant curl, not a raw group of derivatives), via the
slice spatial jet-cost conversion. After cutoff, on the initial slice
the launch itself is cheap through full order, and its spatial covariant
derivative **minus the original spatial components** is cheap in the core,
or wherever the original error is cheap. (Cheap = little-oh relative to
the estimate scale.)
-/

section Primitive
open SmoothBranching.Extensions

open SmoothBranching.CEFE

variable {d : Drum}

def Band.Wide (S : Band) : Prop := Icc 0.24 0.26 ⊆ S.radii

lemma Band.Wide.core {S : Band} (w : S.Wide) : Band.core.radii ⊆ S.radii :=
  fun _ hx => w
    ⟨le_trans (by norm_num [Band.core]) hx.1, hx.2.trans (by norm_num [Band.core])⟩

lemma band_of_belt {S : Band} (w : S.Wide) {z : V 4}
    (hz : sp z ∈ belt 0.01) : z ∈ S.gate :=
  w (by simpa only [tx_sp] using x_mem_of_belt hz (z 0))

def Horizontal (a : Form d) : Prop :=
  ∀ [UIdx] (z : d.zone.Loc) (i), (a z i).act (Model.I z.val) = 0

structure PrimInput (t : d.Time) (S : Band) (m : ℕ) (r : Hy ℝ) (a : Form d) : Prop where
  wide : S.Wide
  horizontal : Horizontal a
  low (z : ∀ [UIdx], d.zone.Loc) (hz : Ev (z.val 0 = t.val)) (hs : Ev (z.val ∈ S.gate)) :
    PCap z 2 true a r
  mid : Ended t S (m-1) r a
  source (i j : Fin 4) : Ended t S m r (curl a i j)

/-! ### Slice representatives -/

variable (t : d.Time) (a : Form d)

def sample [UIdx] : Snapshot := snapshot a.rep t.val

lemma sample_cd [UIdx] (y : V 3) (hy : y ∈ belt 0.01) :
    ContDiffAt ℝ ∞ (sample t a) y :=
  cd_snapshot (a.cd ⟨_, d.good.belt_dom t.mem hy⟩)

def tail : Jet d.zone (Fin 3 → TAlg) := Jet.pi (fun i => a.get i.succ)

lemma y_sample : YRep t (tail a) (sample t a) where
  cd z hz := cd_snapshot (by rw [← hz, tx_sp]; exact a.cd z)
  eq z hz := by funext i; rw [sample, snapshot, ← hz, tx_sp, a.rep_val]; rfl

lemma y_sample_i (i : Fin 3) :
    YRep t (a.get i.succ) (fun y => sample t a y i) where
  cd z hz := contDiffAt_pi.mp ((y_sample t a).cd z hz) i
  eq z hz := congrFun ((y_sample t a).eq z hz) i

lemma y_nab {t : d.Time} {f : Scalar d} {g : Hy (V 3 → TAlg)}
    (h : YRep t f g) (i : Fin 3) :
    YRep t (nab i.succ f) (connPd spK i g) where
  cd z hz := by
    have hK := cdK (z := tx 0 (sp z.val))
      (by rw [x_tx]; exact d.good.band z.property)
    exact ((h.partial i).cd z hz).add
      ((contDiffAt_pi.mp (hK.comp _ (contDiffAt_const.tx contDiffAt_id)) i.succ).clm_apply
        (h.cd z hz))
  eq z hz := by
    rw [connPd, (h.partial i).eq z hz, h.eq z hz, nab, run_add, run_ap, run_get, K_run, spK,
      stationaryK (sp_tx ..)]

lemma y_curl (i j : Fin 3) :
    YRep t (curl a i.succ j.succ) (connCurl spK i j (sample t a)) :=
  (y_nab (y_sample_i t a j) i).sub (y_nab (y_sample_i t a i) j)

/-! ### Uncut primitive -/

variable [Ctrl] [CtrlLow]

def pot : Scalar d :=
  Jet.of _ (fun z => Ctrl.prim (sample t a) (sp z)) (fun _ =>
    ((CtrlLow.smooth_prim (sample_cd t a)).comp contDiff_sp).contDiffAt)

lemma y_pot : YRep t (pot t a) (Ctrl.prim (sample t a)) where
  cd _ _ := (CtrlLow.smooth_prim (sample_cd t a)).contDiffAt
  eq _ _ := rfl

variable {t a} {S : Band} {m : ℕ} {r : Hy ℝ}

omit [Ctrl] [CtrlLow] in
lemma hlo (h : PrimInput t S m r a)
    (y : Hy (V 3)) (hy : Ev (y ∈ belt 0.01)) :
    jnorm 2 (sample t a) y ≺₀ r := by
  let z : ∀ [UIdx], d.zone.Loc := d.zone.loc (tx t.val y)
  have hz : Ev (z.val = tx t.val y) :=
    hy.mono fun hy => congrArg Subtype.val (d.zone.loc_val ⟨_, d.good.belt_dom t.mem hy⟩)
  have ht : Ev (z.val 0 = t.val) := hz.mono fun he => by rw [he, tx_zero]
  have hsp : Ev (sp z.val = y) := hz.mono fun he => by rw [he, sp_tx]
  have hm : Ev (z.val ∈ S.gate) :=
    (hsp.and hy).mono fun hp => band_of_belt h.wide (hp.1.symm ▸ hp.2)
  refine Bound.trans_little (Bound.of_ev_eq ?_)
    (((y_sample t a).cap ht).mp (.pi (fun i => (spatial (h.low z ht hm)).get i.succ)))
  exact hsp.mono fun he => by rw [he]

omit [Ctrl] [CtrlLow] in
lemma hI (h : Horizontal a) [UIdx] (y : V 3) (hy : y ∈ belt 0.01) (i : Fin 3) :
    ((sample t a) y i).act (Model.I (tx 0 y)) = 0 := by
  let z : d.zone.Loc := ⟨_, d.good.belt_dom t.mem hy⟩
  rw [sample, snapshot, a.rep_val z, Model.I_eq_of_sp_eq
    ((sp_tx 0 y).trans (sp_tx t.val y).symm)]
  exact h z _

lemma estimate [CtrlHigh] (h : PrimInput t S m r a) :
    ∀ᶠ p in t.slice.probes, Ev (sp p.x.val ∈ belt 0.008) →
      YCap p.x m true (pot t a) (r * p.A) ∧
      ∀ i : Fin 3, YCap p.x m true (nab i.succ (pot t a) - a.get i.succ) (r * p.A) := by
  have sh [UIdx] : belt 0.01 ⊆ d.tube.shell t.val := fun _ => t.good.belt_shell
  have sh' [UIdx] : belt 0.008 ⊆ d.tube.shell t.val :=
    Set.Subset.trans (belt_mono (by norm_num)) sh
  have mu (r : ℝ) := (isCompact_belt r).measurableSet
  have est := CtrlHigh.prim_est (sample t a) r m
    (.of_forall (sample_cd t a)) (.of_forall (hI h.horizontal)) (hlo h)
    (((y_sample t a).l2 (mu _) @sh).mpr ?_)
    (fun i j => ((y_curl t a i j).l2 (mu _) @sh).mpr ?_)
  · have h₁ := ((y_pot t a).l2 (mu _) @sh').mp est.1
    have h₂ (i) := (((y_nab (y_pot t a) i).sub (y_sample_i t a i)).l2 (mu _) @sh').mp (est.2 i)
    filter_upwards [h₁, eventually_all.mpr h₂] with _ h₁ h₂ hm using ⟨h₁ hm, fun i => h₂ i hm⟩
  · filter_upwards [h.mid] with p hp hm
    exact .pi fun i => (spatial (hp (hm.mono fun hm => band_of_belt h.wide hm))).get _
  · filter_upwards [h.source i.succ j.succ] with p hp hm
    exact spatial (hp (hm.mono fun hm => band_of_belt h.wide hm))

/-! ### Cutoff and launch -/

variable (t a)

/-- Gauge section parallel along threads, launched from the snapshot at `t`. -/
def ray : Scalar d :=
  Jet.of _ (fun z => launched (z 0 - t.val) z (sample t a))
    fun z => cd_launched _ (d.good.x_lt z.property) (sample_cd t a)

omit [Ctrl] [CtrlLow] in
lemma trace_grad_run [UIdx] {f : Scalar d} {F : V 4 → TAlg}
    (h : Zone.Represents f.run F) (z : d.zone.Loc) :
    traceX (grad f) z = ∑ i, Thread.X z.val i • connPd Model.K i F z.val := by
  rw [traceX, run_sum]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun v => Thread.X z.val i • v) (nab_run i h z)

lemma ray_parallel [CtrlExact] : traceX (grad (ray t a)) = 0 := by
  apply Jet.ext; intro _ z
  have h : Zone.Represents (ray t a).run (fun y => launched (y 0 - t.val) y (sample t a)) :=
    represents_of _
  have hx : x z.val ∈ Icc (-0.05) 0.8 :=
    ⟨le_trans (by norm_num) (d.good.x_pos z.property).le,
      (z.property.2.2.trans d.good.inner.2).trans (by norm_num)⟩
  exact (trace_grad_run h z).trans (launched_parallel t.val hx (sample_cd t a))

lemma ray_feed [UIdx] {A : V 4 → Fin 4 → TAlg} (h : Zone.Represents a.run A)
    (z : d.zone.Loc) :
    feed (z.val 0 - t.val) z.val (snapshot A t.val) =
      -bump (z.val 0 - t.val) • ray t a z := by
  have he : EqOn (snapshot A t.val) (sample t a) (belt 0.01) := by
    intro y hy
    let v : d.zone.Loc := ⟨_, d.good.belt_dom t.mem hy⟩
    funext i; rw [sample, snapshot, snapshot, h.eq v, a.rep_val v]
  rw [feed_congr _ _ he, feed_apply]
  rfl

section
omit [Ctrl] [CtrlLow]

def chi (d : Drum) : Jet d.zone ℝ :=
  (base d.zone).post (fun z => cutoff (x z))
    (fun _ => (cd_cutoff_spatial.comp contDiff_sp).contDiffAt)

set_option backward.isDefEq.respectTransparency.types false in
lemma chi_run [UIdx] (z : d.zone.Loc) : chi d z = cutoff (x z.val) := by
  rw [chi, run_post, run_base, x_tx]; rfl

variable {z : ∀ [UIdx], d.zone.Loc}

lemma chi_bound : PCap z m false (chi d) 1 :=
  (base_pCap z m).smooth (cd_cutoff_spatial.comp contDiff_sp)

lemma chi_core (hz : Ev (z.val ∈ Band.core.gate)) : Around z (chi d) 1 := by
  filter_upwards [hz] with _ hz
  have h : |x z.val - 1/4| < 0.002 := by
    change x z.val ∈ Icc (1/4-1/1000) (1/4+1/1000) at hz
    rw [abs_lt]
    exact ⟨lt_sub_iff_add_lt.mpr (lt_of_lt_of_le (by norm_num) hz.1),
      sub_lt_iff_lt_add.mpr (hz.2.trans_lt (by norm_num))⟩
  filter_upwards
    [((continuous_x.comp continuous_subtype_val).sub continuous_const).abs.continuousAt.eventually
    (gt_mem_nhds h)] with y hy
  exact (chi_run y).trans (cutoff_one hy.le)

lemma chi_off (hz : ¬ Ev (sp z.val ∈ belt 0.008)) : Around z (chi d) 0 := by
  filter_upwards [ev_not.mpr hz] with _ hz
  have h : 0.004 < |x z.val - 1/4| :=
    lt_trans (by norm_num : (0.004:ℝ) < 0.008) (lt_of_not_ge hz)
  filter_upwards
    [((continuous_x.comp continuous_subtype_val).sub continuous_const).abs.continuousAt.eventually
    (lt_mem_nhds h)] with y hy
  exact (chi_run y).trans (cutoff_zero hy.le)

end

variable {t a} {z : ∀ [UIdx], d.zone.Loc}

lemma initial_ray (hz : Ev (z.val 0 = t.val)) :
    YCap z m true (ray t a - chi d • pot t a) r := by
  refine ycap_congr Cap.zero hz ?_
  intro _ y hy
  rw [run_sub, run_zero, eq_comm, sub_eq_zero, ray, run_of, hy, sub_self,
    launched_zero, target, run_smul, chi_run]
  rfl

lemma cut_est
    (h : Ev (sp z.val ∈ belt 0.008) →
      YCap z m true (pot t a) r ∧
      ∀ i : Fin 3, YCap z m true (nab i.succ (pot t a) - a.get i.succ) r) :
    YCap z m true (chi d • pot t a) r ∧
      ∀ i : Fin 3, YCap z m true (nab i.succ (chi d • pot t a) - chi d • a.get i.succ) r := by
  by_cases hz : Ev (sp z.val ∈ belt 0.008)
  · refine ⟨(spatial chi_bound).smul_unit (h hz).1, fun i => ?_⟩
    rw [nab_smul, add_sub_assoc, ← smul_sub]
    exact .add ((spatial (chi_bound.P _)).smul_unit (h hz).1)
      ((spatial chi_bound).smul_unit ((h hz).2 i))
  · have zero (m) (f : Scalar d) : YCap z m true (chi d • f) r :=
      Cap.zero.congr ((chi_off hz).mono (fun h => h.mono fun y hy => by simp [hy]))
    exact ⟨zero _ _, fun i => (ycap_nab i (zero _ _)).sub (zero _ _)⟩

/-- Slice estimate with core cancellation of the would-be top derivative. -/
lemma PrimInput.ray_est [CtrlHigh] (h : PrimInput t S m r a) :
    ∀ᶠ p in t.slice.probes,
      YCap p.x m true (ray t a) (r * p.A) ∧
      ((Ev (p.x.val ∈ Band.core.gate) ∨ YCap p.x m true a (r * p.A)) →
        ∀ i : Fin 3, YCap p.x m true (a.get i.succ - nab i.succ (ray t a)) (r * p.A)) := by
  filter_upwards [slice_clock t, estimate h] with p ht hp
  obtain ⟨h₁, h₂⟩ := cut_est hp
  refine ⟨?_, fun hor i => ?_⟩
  · simpa only [sub_add_cancel] using (initial_ray (a := a) ht).add h₁
  · have h₃ := (ycap_nab i (initial_ray (a := a) ht)).add (h₂ i)
    rw [nab_sub, sub_add_sub_cancel] at h₃
    have h₄ : YCap p.x m true (a.get i.succ - chi d • a.get i.succ) (r * p.A) := by
      rcases hor with hc | ha
      · exact Cap.zero.congr ((chi_core hc).mono fun h => h.mono fun y hy => by simp [hy])
      · exact (ha.get _).sub ((spatial chi_bound).smul_unit (ha.get _))
    simpa only [sub_sub_sub_cancel_right] using h₄.sub h₃

end Primitive

/-!
## The killing estimate

On one beat, `a` is a connection difference, `λ` the parallel gauge
section launched by measuring `a`, `B` the controller ramp. We transport

  γ = a + ∇((B−1) λ) .

At the beat start, γ is inexpensive in the core by primitive recovery.
After a full beat, γ = a and all threads in the band trace back to this
core. If instead `a` is inexpensive at start in the entire band, then γ
is likewise, and λ is inexpensive even *one order higher* so the estimate
on γ converts immediately to one on `a`, without waiting for B to flatten.
-/

section Beat

variable {d : Drum}

/-! ### The ramp -/

def clock (s : d.Time) : Jet d.zone ℝ :=
  (coord d.zone).get 0 - const d.zone s.val

/-- B−1. -/
def factor (s : d.Time) : Jet d.zone ℝ :=
  (clock s).post ramp (fun _ => ramp_cd.contDiffAt) - 1

variable {s t : d.Time} {z : ∀ [UIdx], d.zone.Loc} {m : ℕ}

lemma d_clock (Y : Jet d.zone (V 4)) : D Y (clock s) = Y.get 0 := by
  rw [clock, D_sub, D_get, D_coord, D_const, sub_zero]

lemma d_factor [UIdx] (z : d.zone.Loc) :
    D d.thread (factor s) z = bump (z.val 0 - s.val) := by
  rw [factor, D_sub, D_post, d_clock,
    show D d.thread (1 : Jet d.zone ℝ) = 0 from D_const _ 1, sub_zero]
  exact (ramp_hasDerivAt _).deriv

lemma cap_factor (hz : Ev (z.val 0 - s.val ∈ Icc 0 32)) :
    PCap z m false (factor s) 1 := by
  have h : ‖clock s z‖ ≲ 1 := by
    refine bound_one_iff.mpr ⟨32, ?_⟩
    filter_upwards [hz] with i hz
    rw [abs_norm, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ clock s z from hz.1)]
    exact hz.2
  have hc : PCap z m false (clock s) 1 := by
    cases m with
    | zero => exact cap_zero_iff.mpr h
    | succ _ =>
      refine .step h (fun i => ?_)
      rw [d_clock]
      apply Cap.const (c := (Pi.single i 1 : V 4) 0)
      exact Bound.const _
  exact (hc.smooth ramp_cd).sub (.const (Bound.const _))

lemma factor_start [UIdx] (y : d.zone.Loc) (hy : y.val 0 = s.val) :
    factor s y = -1 := by
  change ramp (y.val 0 - s.val) - 1 = _
  rw [hy, sub_self, ramp_zero zero_le_one, zero_sub]

lemma factor_end (f : Scalar d) (hz : Ev (z.val 0 - s.val = 32)) :
    Around z (factor s • f) 0 := by
  filter_upwards [hz] with i hz
  have h : 2 < z.val 0 - s.val := hz.symm ▸ (by norm_num : (2:ℝ) < 32)
  have hc : Continuous (fun y : d.zone.Loc => y.val 0 - s.val) :=
    ((continuous_apply 0).comp continuous_subtype_val).sub continuous_const
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy
  change (ramp (y.val 0 - s.val) - 1) • f y = 0
  rw [ramp_one hy.le, sub_self, zero_smul]

/-! ### Beat -/

variable [Ctrl] [CtrlLow] {S : Band} {r : Hy ℝ} {a : Form d}

structure Beat (s t : d.Time) (S : Band) (m : ℕ) (r : Hy ℝ) (a : Form d) : Prop where
  le : s ≤ t
  dur : Ev (t.val - s.val ≤ 32)
  input : PrimInput s S m r a
  curl (u) (hu : u ∈ Icc s t) (i j) : Ended u S m r (curl a i j)
  play (z : ∀ [UIdx], d.zone.Loc) (hz : Ev (z.val 0 - s.val ∈ Icc 0 32)) :
    Ev (∀ᶠ y in 𝓝 z, traceX a y = -bump (y.val 0 - s.val) • ray s a y)

def gamma (s : d.Time) (a : Form d) : Form d :=
  a + grad (factor s • ray s a)

variable (w : Beat s t S m r a)

include w

lemma probes_beat {u} (hu : u ∈ Icc s t) :
    ∀ᶠ p in u.slice.probes, Ev (p.x.val 0 - s.val ∈ Icc 0 32) := by
  filter_upwards [slice_clock u] with p hp
  filter_upwards [hp, w.dur, Drum.Time.le_iff.mp hu.1, Drum.Time.le_iff.mp hu.2]
    with _ hp hd hl hr
  rw [hp]
  exact ⟨sub_nonneg.mpr hl, (sub_le_sub hr (le_refl s.val)).trans hd⟩

variable [CtrlExact]

lemma gamma_trace (hz : Ev (z.val 0 - s.val ∈ Icc 0 32)) :
    Around z (traceX (gamma s a)) 0 := by
  rw [gamma, traceX_add, traceX_grad_smul, ray_parallel, smul_zero, add_zero]
  filter_upwards [w.play z hz] with _ h
  filter_upwards [h] with y hy
  rw [run_add, hy, run_smul, d_factor, neg_smul, neg_add_cancel, run_zero]

lemma ray_end {k} (ha : Start s S k r (ray s a)) {u} (hu : u ∈ Icc s t) :
    Ended u S k r (ray s a) := by
  let trip : Trip d :=
    { a := s, b := u, band := S, start := S, sub := Set.Subset.rfl
      le := hu.1
      dur := ((Drum.Time.le_iff.mp hu.2).and w.dur).mono fun h => (sub_le_sub h.1 le_rfl).trans h.2
      reaches := (Drum.Time.le_iff.mp hu.1).mono S.reaches_self }
  refine trip.pass bounded_negKX ha ?_
  rw [rhs_eq, ray_parallel]
  exact fun _ _ => .of_forall (fun _ _ => .zero)

variable [CtrlHigh]

lemma ray_high (ha : Start s S m r a) : Ended t S (m+1) r (ray s a) := by
  refine ray_end w ?_ (right_mem_Icc.mpr w.le)
  unfold Start at *
  filter_upwards [w.input.ray_est, ha] with p hp ha hm
  refine .step hp.1.val fun i => ?_
  have hn := (ha hm).get i.succ |>.sub (hp.2 (.inr (ha hm)) i)
  rw [sub_sub_cancel, nab] at hn
  simpa only [add_sub_cancel_right] using! hn.sub (((spatial (cap_K _ _)).get i.succ).ap_unit hp.1)

lemma gamma_start :
    ∀ᶠ p in s.slice.probes,
      (Ev (p.x.val ∈ Band.core.gate) ∨ YCap p.x m true a (r * p.A)) →
      YCap p.x m true (gamma s a) (r * p.A) := by
  filter_upwards [slice_clock s, probes_beat w (left_mem_Icc.mpr w.le), w.input.ray_est]
    with p ht hz hp hor
  have h : YCap p.x (m+1) true (ray s a + factor s • ray s a) (r * p.A) := by
    refine ycap_congr Cap.zero ht ?_
    intro _ y hy
    rw [run_zero, run_add, run_smul, factor_start y hy, neg_one_smul, add_neg_cancel]
  refine ycap_form (gamma_trace w hz) (fun i => ?_)
  have h' := (hp.2 hor i).add (ycap_nab i h)
  rw [nab_add, ← add_assoc, sub_add_cancel] at h'
  exact h'

lemma gamma_rhs {u} (hu : u ∈ Icc s t) :
    Ended u S m r (rhsForm (negKX d) (gamma s a)) := by
  have hr : Start s S m r (ray s a) := (w.input.ray_est).mono fun _ hp _ => hp.1
  unfold Ended
  filter_upwards [probes_beat w hu, ray_end w hr hu,
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => w.curl u hu i j))]
    with p hz h ha hm
  refine cap_form_rhs (gamma_trace w hz) (fun i j => ?_)
  rw [gamma, curl_add]
  exact (ha i j hm).add (cap_curl_grad i j ((cap_factor hz).smul_unit (h hm)))

lemma gamma_end
    (h : Ev (t.val - s.val = 32) ∨ Start s S m r a) :
    Ended t S m r (gamma s a) := by
  rcases h with h | h
  · let trip : Trip d :=
      { a := s, b := t, band := S, start := Band.core, sub := w.input.wide.core
        le := w.le, dur := w.dur, reaches := h.mono S.reaches_core }
    exact trip.pass_form bounded_negKX ((gamma_start w).mono fun _ hp hm => hp (.inl hm))
      (fun _ hu => gamma_rhs w hu)
  · let trip : Trip d :=
      { a := s, b := t, band := S, start := S, sub := Set.Subset.rfl
        le := w.le, dur := w.dur, reaches := (Drum.Time.le_iff.mp w.le).mono S.reaches_self }
    refine trip.pass_form bounded_negKX ?_ (fun _ hu => gamma_rhs w hu)
    unfold Start
    filter_upwards [gamma_start w, h] with _ hp ha hm using hp (.inr (ha hm))

/-- On any beat, if we reached the end of the period, or already have the
through-order start estimate for `a`, get the through-order end estimate. -/
lemma Beat.recover
    (h : Ev (t.val - s.val = 32) ∨ Start s S m r a) : Ended t S m r a := by
  have hf : Ended t S (m+1) r (factor s • ray s a) := by
    unfold Ended
    rcases h with h | h
    · filter_upwards [slice_clock t] with p hp _
      have hz : Ev (p.x.val 0 - s.val = 32) :=
        (hp.and h).mono fun he => by rw [he.1, he.2]
      exact Cap.zero.congr (factor_end _ hz).symm
    · filter_upwards [ray_high w h, probes_beat w (right_mem_Icc.mpr w.le)] with _ hr hz hm
      exact (cap_factor hz).smul_unit (hr hm)
  unfold Ended
  filter_upwards [gamma_end w h, hf] with p hp hf hm
  rw [← add_sub_cancel_right a (grad (factor s • ray s a))]
  exact (hp hm).sub (.pi (fun i => cap_nab i (hf hm)))

end Beat

/-!
## A tall budget

Energy cost, squared, sliced, through full order, supremized **on each slab**
and summed across the slabs. In the code this is expressed on two nested
generic probes; the outer one for the slab itself, the inner one testing on
a slice in that slab. This is the quantity used in the gauge recovery
induction (and for absorption at one step).
-/

section Tall

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev AtTest (l : Level) (S : Band) (m : ℕ) (b : Bool) (f : Jet d.zone E)
    (μ : Test d.zone) (r : Hy ℝ) :=
  ∀ᶠ p in μ.probes, Ev (p.x.val ∈ S.gate) →
    PCap p.x m b f (r * p.A / l.weight (p.x.val 0))

abbrev Tall (l : Level) (t : d.Time) (S : Band) (m : ℕ) (b : Bool) (f : Jet d.zone E)
    (r : Hy ℝ) :=
  Often fun k A => ∀ u : d.Time, Ev (u.val ∈ slab t.val k) →
    AtTest l S m b f u.slice (r * A)

variable {l : Level} {S : Band} {m : ℕ} {b : Bool} {f : Jet d.zone E} {t : d.Time} {r s : Hy ℝ}

lemma Band.far {z : Hy (V 4)} (h : Ev (z ∈ S.gate)) : 1 ≲ x z :=
  .of_at S.l⁻¹ (h.mono fun h => by
    rw [abs_one, ← div_eq_inv_mul, one_le_div S.pos]
    exact h.1.trans (le_abs_self _))

lemma AtTest.trans {μ} (h : AtTest l S m b f μ r) (hs : r ≲ s) :
    AtTest l S m b f μ s := by
  unfold AtTest at *
  simp only [div_eq_mul_inv] at *
  exact h.mono fun _ h hz => (h hz).trans ((hs.mul .rfl).mul .rfl)

lemma Tall.trans (h : Tall l t S m b f r) (hs : r ≲ s) :
    Tall l t S m b f s :=
  Major.mono h fun _ _ g u hu => (g u hu).trans (hs.mul .rfl)

lemma Tall.slice (h : Tall l t S m b f r) (u : d.Time) (hu : u ≤ t) :
    AtTest l S m b f u.slice r := by
  have hm : Ev (u.val ∈ slab t.val (current u.val)) :=
    (Drum.Time.le_iff.mp hu).mono fun hu => mem_slab_current ⟨u.mem.1, hu⟩
  simpa only [mul_one] using often_one h (current u.val) u hm

lemma Tall.bulk (h : Tall l t S m b f r) : AtTest l S m b f t.bulk r := by
  have ne (p : Probe d.zone) : Ev (l.weight (p.x.val 0) ≠ 0) :=
    .of_forall (l.weight_pos p.x.property.1.1).ne'
  have one (w : {w : List (Fin 4) // w.length ≤ m}) :
      ∀ᶠ p in t.bulk.probes, Ev (p.x.val ∈ S.gate) →
        l.weight (p.x.val 0) * ‖Ps w.val f p.x‖ ≲{b} r * p.A := by
    let g := Ps w.val f
    refine t.bulk_of_slicesOn (f := fun z => l.weight (z.val 0) * ‖g z‖) ?_
      (.of_forall S.measurableSet) ?_
    · intro _
      have hc : Continuous g.run := g.continuousOn.domRestrict.congr (fun z => g.out_val z)
      refine Continuous.mul (continuous_iff_continuousAt.mpr fun z => ?_) hc.norm
      exact (l.cd_weight z.property.1.1).continuousAt.comp
        (f := fun z : d.zone.Loc => z.val 0)
        ((continuous_apply 0).comp continuous_subtype_val).continuousAt
    · refine Major.mono h (fun _ _ g u hu => ?_)
      filter_upwards [g u hu] with p hp hz
      exact (Rel.mul_iff_div (ne p)).mpr (hp hz w.val w.property)
  exact (eventually_countable_forall.mpr one).mono fun p hp hz w hw =>
    (Rel.mul_iff_div (ne p)).mp (hp ⟨w, hw⟩ hz)

/-- It suffices to improve the bound to little-oh at any larger scale. -/
lemma tall_absorb
    (h : ∀ s : Hy ℝ, Ev (r ≤ s) → Tall l t S m false f s → Tall l t S m true f s) :
    Tall l t S m true f r :=
  ((((Readable.cap (cart d.zone) m f).weighted l).guard
    (show IsClosed S.radii from isClosed_Icc)).slabs_absorb r t) h

end Tall

/-!
## Iterate the beat estimate

From prescribed low estimates, initial estimates, estimates on `a` the
connection difference through order `m-1`, and estimates on its covariant
curl through order `m`, recover estimates through `m` on `a`.

We iterate across arbitrarily many beats without a length cost. Indeed the
end estimate on a full beat doesn't require estimates to propagate into
the start from preceding beats. Also we can look back one beat on slab
probes at unchanged amplitude.
-/

section Iterate

/-! ### Iteration with one beat of memory -/

variable {l : Level} {S : Band} {m : ℕ} {r : Hy ℝ}

section

variable {d : Drum} {T : d.Time} {a : Form d}

lemma has_start {k : Hy ℕ} (h : Ev (tick k ≤ T.val)) :
    ∃ s : d.Time, Ev (s.val = tick k) :=
  ⟨d.clip _, h.mono fun h => d.clip_eq _ ⟨tick_nonneg _, h.trans T.mem.2⟩⟩

lemma stitch
    (h₀ : AtTest l S m true a (0 : d.Time).slice r)
    (pass : Often fun k A => ∀ s t : d.Time,
        Ev (s.val = tick k) → Ev (t.val ∈ slab T.val k) →
        (Ev (t.val - s.val = 32) ∨ AtTest l S m true a s.slice (r * A)) →
        AtTest l S m true a t.slice (r * A)) :
    Tall l T S m true a r := by
  majorize [pass, often_prev pass, often_atom 0] with k A pass prev atom
  intro t ht
  by_cases hk : Ev (k = 0)
  · refine pass 0 t (hk.mono (fun hk => by rw [hk, tick_zero]; rfl)) ht
      (.inr (h₀.trans (by simpa only [mul_one] using (Bound.refl r).mul (atom hk))))
  have hk : Ev (0 < k) := (ev_not.mpr hk).mono Nat.pos_of_ne_zero
  have h : Ev (tick k ≤ T.val) := ht.mono fun ht => slab_nonempty.mp ⟨_, ht⟩
  obtain ⟨s, hs⟩ := has_start h
  obtain ⟨v, hv⟩ := has_start (h.mono fun h => (tick_mono (Nat.sub_le k 1)).trans h)
  refine pass s t hs ht (.inr (prev hk v s hv ?_ (.inl ?_)))
  · filter_upwards [hk, hs, h] with _ hk hs h
    rw [hs]
    exact ⟨tick_mono (Nat.sub_le _ _), le_min (by rw [Nat.sub_add_cancel hk]) h⟩
  · filter_upwards [hk, hs, hv] with _ hk hs hv
    rw [hs, hv, sub_eq_iff_eq_add', ← tick_succ, Nat.sub_add_cancel hk]

end

/-! ### Weights -/

lemma cmp {T s t : Hy ℝ} {k : Hy ℕ}
    (hs : Ev (s ∈ slab T k)) (ht : Ev (t ∈ slab T k)) :
    r / l.weight s ≲ r / l.weight t := by
  simp only [div_eq_mul_inv]
  have h {u : Hy ℝ} (hu : Ev (u ∈ slab T k)) : l.weight (tick k) ≐ l.weight u :=
    l.weight_tick (hu.mono fun hu => ⟨hu.1, (mem_slab.mp hu).2.1⟩)
  exact Bound.rfl.mul ((h hs).inv.2.trans (h ht).inv.1)

lemma at_iff {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Jet d.zone E} {s : d.Time} {T t : Hy ℝ} {k : Hy ℕ}
    (hs : Ev (s.val ∈ slab T k)) (ht : Ev (t ∈ slab T k)) :
    AtTest l S m true f s.slice r ↔ Ended s S m (r / l.weight t) f := by
  unfold Ended
  refine eventually_congr ?_
  filter_upwards [slice_clock s] with p hp
  have hs' : Ev (p.x.val 0 ∈ slab T k) := (hp.and hs).mono fun h => h.1.symm ▸ h.2
  simp only [div_mul_eq_mul_div]
  exact ⟨fun h hz => (h hz).trans (cmp hs' ht), fun h hz => (h hz).trans (cmp ht hs')⟩

variable {c : Ctx} {T : c.d.Time}

/-- Use any level in the low-order estimate. -/
lemma soft_for (soft : c.Soft T) (l : Level) :
    Often fun k A => ∀ z : ∀ [UIdx], c.d.zone.Loc, Ev (z.val 0 ∈ slab T.val k) →
      1 ≲ x z.val → c.Tame z (A / l.weight (z.val 0)) := by
  exact Major.mono soft (fun _ _ h z hz hx => Ctx.Soft.scale z l (h z hz hx) .rfl)

lemma soft_slice (soft : c.Soft T) (l : Level) (S : Band) :
    Often fun k A => ∀ u : c.d.Time, Ev (u.val ∈ slab T.val k) →
      ∀ᶠ p in u.slice.probes, Ev (p.x.val ∈ S.gate) →
        c.Tame p.x (A * p.A / l.weight (p.x.val 0)) := by
  refine Major.mono (soft_for soft l) (fun _ A h u hu => ?_)
  filter_upwards [slice_clock u, u.slice_unit] with p hp h1 hm
  refine (h p.x ((hp.and hu).mono (fun h => h.1.symm ▸ h.2)) (Band.far hm)).mono ?_
  simp only [div_eq_mul_inv]
  exact (show A ≲ A*p.A by simpa using (Bound.refl A).mul h1).mul .rfl

lemma at_zero (seed : c.err.Seed c.N c.ε) (hm : m ≤ c.N) :
    AtTest l S m true c.err.a (0 : c.d.Time).slice c.ε := by
  exact (seed.slice l _ le_rfl).mono fun _ g hm' => ((g (Band.far hm')).mono hm).a

lemma horizontal [CartanAPI] : Horizontal c.err.a := by
  intro _ z i
  have un := c.d.good.unique c.d.pos
  change (c.s.h.errA z.val i - c.s'.h.errA z.val i).act _ = _
  rw [Lin.tAct₁_sub, c.s.valid.stab_errA un z.property, c.s'.valid.stab_errA un z.property,
    sub_zero]

lemma rep [UIdx] : Zone.Represents c.err.a.run (c.s.h.errA - c.s'.h.errA) :=
  ⟨fun y => (c.s.represents_errA.cd y).sub (c.s'.represents_errA.cd y), fun _ => rfl⟩

variable [Ctrl] [CtrlLow]

lemma played (fb : c.Feedback)
    (k : Hy ℕ) (s : c.d.Time) (hs : Ev (s.val = tick k))
    (z : ∀ [UIdx], c.d.zone.Loc) (hz : Ev (z.val 0 - s.val ∈ Icc 0 32)) :
    Ev (∀ᶠ y in 𝓝 z, traceX c.err.a y =
      -bump (y.val 0 - s.val) • ray s c.err.a y) := by
  filter_upwards [hs, hz] with _ hs hz
  have ht : z.val 0 ∈ Icc (tick k) (tick k + 32) := by
    rw [← hs]
    exact ⟨sub_nonneg.mp hz.1, sub_le_iff_le_add'.mp hz.2⟩
  have h := fb.play k z ht
  rw [← hs] at h
  filter_upwards [continuous_subtype_val.continuousAt.eventually h] with y hy
  rw [traceX, run_sum, ← ray_feed s _ rep y]
  exact hy.2

lemma iterate [CartanAPI] [CtrlExact] [CtrlHigh] (soft : c.Soft T)
    (seed : c.err.Seed c.N c.ε) (fb : c.Feedback)
    (wide : S.Wide) (hm : m ≤ c.N) (hr : c.ε ≲ r)
    (mid : Tall l T S (m-1) true c.err.a r)
    (hc : ∀ i j, Tall l T S m true (curl c.err.a i j) r) :
    Tall l T S m true c.err.a r := by
  refine stitch ((at_zero seed hm).trans hr) ?_
  majorize [soft_for soft l, mid, Major.all (fun i => Major.all (hc i))]
    with k A htame mid hc
  intro s t hs ht h
  have hs' : Ev (s.val ∈ slab T.val k) := by
    filter_upwards [hs, ht] with _ hs ht
    rw [hs]
    exact tick_mem_slab.mpr (slab_nonempty.mp ⟨_, ht⟩)
  have wc (u : c.d.Time) (hu : Ev (u.val ∈ slab T.val k)) (i j) :=
    (at_iff hu hs').mp (hc i j u hu)
  have wi : PrimInput s S m (r * A / l.weight s.val) c.err.a := by
    refine ⟨wide, horizontal, ?_, (at_iff hs' hs').mp (mid s hs'), wc s hs'⟩
    intro z hz hg
    have hzl := (hz.and hs').mono (fun h => show z.val 0 ∈ slab T.val k from h.1.symm ▸ h.2)
    have h2 : 2 ≤ c.N - 25 := by have := c.large; omega
    refine ((htame z hzl (Band.far hg)).cost.a.mono h2).trans ?_
    simp only [mul_div_assoc]
    exact hr.mul (cmp hzl hs')
  have w : Beat s t S m (r * A / l.weight s.val) c.err.a := by
    refine ⟨Drum.Time.le_iff.mpr ((hs.and ht).mono fun p => p.1.trans_le p.2.1), ?_,
      wi, fun u hu => wc u ?_, played fb k s hs⟩
    · filter_upwards [hs, ht] with _ hs ht
      rw [hs]
      exact sub_le_iff_le_add'.mpr (mem_slab.mp ht).2.1
    · filter_upwards [hs, ht, Drum.Time.le_iff.mp hu.1, Drum.Time.le_iff.mp hu.2]
        with _ hs ht lo hi using ⟨hs.symm.trans_le lo, hi.trans ht.2⟩
  refine (at_iff ht hs').mpr (w.recover (h.imp_right (fun ha => ?_)))
  have he := (at_iff hs' hs').mp ha
  unfold Ended at he
  exact he.mono fun _ hp hg => spatial (hp hg)

end Iterate

/-!
## Through-order curl cost

At a single point. Suppose the difference of the connection errors costs
through order `m`, and the difference of the Weyl errors even has a little
gain there. Then the covariant curl of the former (in the Schwarzschild
Killing connection) **also** has the little gain through `m`.

Use the `Bill` calculus with high-order price `T`; stationarily composing
to get the coefficients, these can carry a high-order price `boost T`.
Smoothness holds on a standard neighborhood of the limiting input.
-/

section Curl
open scoped Extensions.Matrix

open SmoothBranching.CEFE
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {d : Drum}

/-! ### Factored curl -/

def rate (e : Err d) : Jet d.zone (V 4) := P 0 e.p

lemma rate_run (s : Sheet d) [UIdx] (z : d.zone.Loc) :
    rate s.err z = deriv s.h.p (z.val 0) := by
  rw [rate, s.err_p, P, D_sub, D_const, sub_zero]
  change P 0 s.p z = _
  rw [← (s.represents_p.P 0).eq]
  change pd 0 (s.h.p ∘ (fun y : V 4 => y 0)) z.val = _
  rw [pd_comp, pd_proj, ite_eq_left rfl]
  · rfl
  · exact (s.valid.cd_p z.property).differentiableAt (by simp)
  · exact differentiableAt_apply _ _

abbrev Pack := Curl.Pair × V 4
abbrev Small := V 4 × Frm TAlg
abbrev Data := V 4 × Small

def costs (e : Err d) (a : Form d) : Jet d.zone Pack :=
  (a.pair e.w).pair (rate e)

def entry (s : Sheet d) : Jet d.zone Small :=
  s.p.pair s.err.a

variable (i j : Fin 4)

def F (v : Data) : Pack →L[ℝ] TAlg := Model.curlCoeff v.1 v.2.1 v.2.2 i j

def Safe (v : Jet d.zone Small) :=
  ∀ [UIdx] (z : d.zone.Loc), ‖(v z).1‖ < 1/100

lemma safe_entry (s : Sheet d) : Safe (entry s) := s.small
lemma safe_zero : Safe (0 : Jet d.zone Small) := fun _ => Model.small_zero

def coeff {v : Jet d.zone Small} (hv : Safe v) : Jet d.zone (Pack →L[ℝ] TAlg) :=
  ((base d.zone).pair v).post (F i j) fun z =>
    Model.contDiffAt_curlCoeff (hv z)
      (by rw [run_base, x_tx]; exact d.good.band z.property) _ i j

lemma factored [CartanAPI] (s : Sheet d) :
    curl s.err.a i j =
      (coeff i j (safe_entry s)).ap (costs s.err s.err.a) := by
  apply Jet.ext; intro _ z
  rw [curl_run _ _ s.represents_errA, s.valid.curl_fixed z.property, costs, run_ap,
    run_pair, rate_run]
  change _ = Model.curlCoeff (tx 0 (sp z.val)) _ _ _ _ _
  rw [Model.curlCoeff_eq_of_sp_eq (sp_tx ..)]
  rfl

lemma zero_row (e : Err d) :
    (coeff i j safe_zero).ap (costs e e.a) = (coeff i j safe_zero).ap (costs e 0) := by
  apply Jet.ext; intro _ z
  change Model.curlCoeff _ 0 0 i j _ = Model.curlCoeff _ 0 0 i j _
  rw [Model.curlCoeff_zero, Model.curlCoeff_zero]; rfl

lemma costs_diff (c : Ctx) :
    costs c.s.err c.s.err.a - costs c.s'.err c.s'.err.a = costs c.err c.err.a := by
  have h : rate c.err = rate c.s.err - rate c.s'.err :=
    D_sub _ _ _
  unfold costs
  rw [h]
  rfl

/-! ### Coefficient bills -/

variable {m : ℕ} {T r : Hy ℝ}

section
variable {z : ∀ [UIdx], d.zone.Loc}

def ctr (z : ∀ [UIdx], d.zone.Loc) (m : ℕ) : Counter d.zone (Fin 4) :=
  ⟨cart _, z, m/2, m, by omega, by omega⟩

lemma F_cd :
    ∀ᶠ y in 𝓝 (d.baseLim z, 0), ContDiffAt ℝ ∞ (F i j) y := by
  have h : x (d.baseLim z) ∈ Model.band :=
    ⟨lt_of_lt_of_le (by norm_num) (d.x_baseLim_nonneg z),
      (d.x_baseLim_le z).trans_lt (by norm_num)⟩
  filter_upwards [
      (continuous_x.comp continuous_fst).continuousAt.eventually (isOpen_Ioo.mem_nhds h),
      continuous_snd.fst.norm.continuousAt.eventually (gt_mem_nhds Model.small_zero)]
    with y hy hp
  exact Model.contDiffAt_curlCoeff hp hy _ i j

lemma base_bill :
    Bill (ctr z m) (boost T) false (base d.zone) 1 :=
  ((base_pCap z m).bill (c := ctr z m)).grow one_boost

variable {v v' : Jet d.zone Small}

lemma near (h : Bill (ctr z m) (boost T) true v 1) :
    Near (𝓝 (d.baseLim z, 0)) (((base d.zone).pair v) (ctr z m).x) := by
  refine (d.near_baseLim z).prodMk (Metric.tendsto_nhds.mpr fun e he => ?_)
  have h' : ‖v z‖ ≺₀ 1 := h.lo.val
  change Ev (dist (v z) 0 < e)
  filter_upwards [h' (half_pos he)] with _ hx
  rw [dist_zero_right]; exact lt_of_le_of_lt (by simpa using hx) (half_lt_self he)

lemma coeff_zero :
    Bill (ctr z m) (boost T) false (coeff i j safe_zero) 1 :=
  (base_bill.pair (show Bill (ctr z m) (boost T) false (0 : Jet d.zone Small) 1 from .zero)).local_post
    one_boost ((d.near_baseLim z).prodMk (Near.const 0)) (F_cd i j) (.of_forall (.of_forall fun _ => rfl))

lemma coeff_sub {hv : Safe v} {hv' : Safe v'} {b}
    (h : Bill (ctr z m) (boost T) true v 1)
    (h' : Bill (ctr z m) (boost T) true v' 1)
    (hd : Bill (ctr z m) (boost T) b (v - v') r) :
    Bill (ctr z m) (boost T) b (coeff i j hv - coeff i j hv') r := by
  refine (base_bill.pair h.bound).local_post_sub (base_bill.pair h'.bound)
    ?_ one_boost (near h) (near h') (F_cd i j) (F_cd i j)
    (.of_forall (.of_forall fun _ => rfl)) (.of_forall (.of_forall fun _ => rfl))
  change Bill _ _ _ ((base d.zone - base d.zone).pair (v - v')) _
  rw [sub_self]; exact Bill.zero.pair hd

end

/-! ### Bill the curl -/

variable {c : Ctx} {z : ∀ [UIdx], c.d.zone.Loc}

lemma second (h : c.Tame z T) (hm : m ≤ c.N) :
    Bill (ctr z m) T true (costs c.s'.err c.s'.err.a) 1 ∧
    Bill (ctr z m) (boost T) true (entry c.s') 1 := by
  have hp : PCap z m true c.s'.p 1 := by
    refine Cap.mono (Cap.step h.p' (fun i => ?_)) m.le_succ
    have hi := h.unit'.pos i m
    rw [P, c.s'.err_p, D_sub, D_const, sub_zero] at hi
    exact hi
  have he : T ≲ 1 * T := by simp only [one_mul]; exact .rfl
  have hm' : m ≤ c.N + 5 := by omega
  have hm'' : m/2 ≤ c.N + 5 := by omega
  have ha : Bill (ctr z m) T true c.s'.err.a 1 :=
    ⟨h.unit'.a.mono hm'', (h.cost'.a.mono hm').trans he⟩
  have hw : Bill (ctr z m) T true c.s'.err.w 1 :=
    ⟨h.unit'.w.mono hm'', (h.cost'.w.mono hm').trans he⟩
  have hr : Bill (ctr z m) T true (rate c.s'.err) 1 :=
    ⟨h.unit'.pos _ _, (h.cost'.pos _ _).trans he⟩
  exact ⟨(ha.pair hw).pair hr,
    ((hp.bill (c := ctr z m)).grow one_boost).pair (ha.grow self_boost)⟩

lemma ap_sub (L L' : Jet d.zone (Pack →L[ℝ] TAlg)) (u : Jet d.zone Pack) :
    L.ap u = L'.ap u + (L - L').ap u :=
  Jet.ext (fun z => (add_sub_cancel (L' z (u z)) (L z (u z))).symm)

variable [CartanAPI]

lemma split :
    curl c.err.a i j =
      (coeff i j safe_zero).ap (costs c.err 0) +
      (coeff i j (safe_entry c.s) - coeff i j safe_zero).ap (costs c.err c.err.a) +
      (coeff i j (safe_entry c.s) - coeff i j (safe_entry c.s')).ap
        (costs c.s'.err c.s'.err.a) := by
  change curl (c.s.err.a - c.s'.err.a) i j = _
  rw [curl_sub, factored, factored, sub_ap, costs_diff, ap_sub _ (coeff i j safe_zero), zero_row]

lemma cap_curl (h : c.Tame z T) (hm : m ≤ c.N)
    (ha : PCap z m false c.err.a (c.ε * T))
    (hw : PCap z m true c.err.w (c.ε * T)) :
    PCap z m true (curl c.err.a i j) (c.ε * T) := by
  obtain ⟨hc₂, he₂⟩ := second h hm
  have low : m/2 ≤ c.N - 25 := by have := c.large; omega
  have hp : PCap z m true c.err.p c.ε :=
    Cap.mono (Cap.step h.delta (fun i => h.unit.pos i m)) m.le_succ
  have ba : Bill (ctr z m) T false c.err.a c.ε := ⟨(h.unit.a.mono low).bound, ha⟩
  have bw : Bill (ctr z m) T true c.err.w c.ε := ⟨h.unit.w.mono low, hw⟩
  have br : Bill (ctr z m) T true (rate c.err) c.ε := ⟨h.unit.pos _ _, h.cost.pos _ _⟩
  have hc : Bill (ctr z m) T false (costs c.err c.err.a) c.ε :=
    (ba.pair bw.bound).pair br.bound
  have hc₀ : Bill (ctr z m) T true (costs c.err 0) c.ε := (Bill.zero.pair bw).pair br
  have he : Bill (ctr z m) (boost T) false (entry c.s - entry c.s') c.ε := by
    rw [c.err_p] at hp
    exact ((hp.bound.bill (c := ctr z m)).grow one_boost).pair (ba.grow self_boost)
  have he₁ : Bill (ctr z m) (boost T) true (entry c.s) 1 := by
    rw [← sub_add_cancel (entry c.s) (entry c.s')]
    exact (he.gain c.tiny).add he₂
  suffices hb : Bill (ctr z m) T true (curl c.err.a i j) c.ε from hb.hi
  rw [split]
  refine Bill.add (.add ?_ ?_) ?_
  · exact ((coeff_zero i j).ap hc₀ .rfl).trans (by simp only [one_mul]; exact .rfl)
  · have he' : Bill (ctr z m) (boost T) true (entry c.s - 0) 1 := by rwa [sub_zero]
    exact ((coeff_sub i j he₁ .zero he').ap hc .rfl).trans (by simp only [one_mul]; exact .rfl)
  · exact ((coeff_sub i j he₁ he₂ he).ap hc₂ .rfl).trans (by simp only [mul_one]; exact .rfl)

end Curl

/-!
## Recovery induction
-/

section Proof

variable {l : Level} {c : Ctx} {t : c.d.Time} {S : Band} {m : ℕ}

lemma tall_w [C.ConversionAPI] (soft : c.Soft t) (high : c.Slabs l t m)
    (hm : m ≤ l.order c.N) (ht : m < l.order c.N ∨ S.r < 1/3)
    (ha : Tall l t S (m-1) true c.err.a c.ε) :
    Tall l t S m true c.err.w c.ε := by
  unfold Ctx.Slabs C.Slabs at high
  majorize [ha, high, soft_slice soft l S] with k A ha hf hs
  intro u hu
  unfold AtTest
  filter_upwards [ha u hu, Test.compact_iff.mp (hf u hu), hs u hu]
    with p ha hf hs hz
  specialize ha hz
  simp only [mul_assoc] at ha ⊢
  refine (C.ConversionAPI.convertF l (hs hz)
    (hm.trans ((l.order_le _).trans (Nat.le_add_right ..))) ha).mpr (fun j hj => ?_)
  apply hf (p.rad_pos.mpr (Band.far hz)) _ hj
  rcases ht with h | h
  · exact .inl (hj.trans_lt h)
  · have hle := p.near_rad.le (Near.const S.r) (hz.mono fun hz => hz.2)
    exact .inr (hle.trans_lt h).ne

lemma tall_zero (soft : c.Soft t) :
    Tall l t S 0 true c.err.a c.ε := by
  majorize [soft_slice soft l S] with k A h
  intro u hu
  unfold AtTest
  filter_upwards [h u hu] with p hp hz
  simpa only [← mul_div_assoc, ← mul_assoc] using (hp hz).cost.a.mono (Nat.zero_le _)

variable [CartanAPI]

lemma tall_curl (soft : c.Soft t) (hm : m ≤ c.N) {r : Hy ℝ} (hr : c.ε ≲ r)
    (ha : Tall l t S m false c.err.a r) (hw : Tall l t S m true c.err.w r)
    (i j : Fin 4) : Tall l t S m true (curl c.err.a i j) r := by
  majorize [ha, hw, soft_slice soft l S] with k A ha hw hs
  intro u hu
  unfold AtTest
  filter_upwards [ha u hu, hw u hu, hs u hu] with p ha hw hs hz
  specialize ha hz
  specialize hw hz
  simp only [mul_assoc, mul_div_assoc] at ha hw hs ⊢
  let v : Hy ℝ := A * (p.A / l.weight (p.x.val 0))
  have he : ∀ [UIdx], r * v = c.ε * ((r * v) / c.ε) :=
    (mul_div_cancel₀ _ c.pos.ne').symm
  have hs' : c.Tame p.x (r * v / c.ε) :=
    (hs hz).mono ((Rel.mul_iff_div (b := false) c.ne).mp (hr.mul .rfl))
  exact (cap_curl i j hs' hm
    (ha.trans (.of_ev_eq (.of_forall he))) (hw.trans (.of_ev_eq (.of_forall he)))).trans
      (.of_ev_eq (.of_forall he.symm))

variable [Ctrl] [CtrlLow] [CtrlExact] [CtrlHigh] [C.ConversionAPI]
variable (soft : c.Soft t) (seed : c.err.Seed c.N c.ε) (fb : c.Feedback)
  (high : c.Slabs l t m)
include soft seed fb high

lemma both (wide : S.Wide) (hm : m ≤ l.order c.N)
    (ht : m < l.order c.N ∨ S.r < 1/3) :
    Tall l t S m true c.err.a c.ε ∧ Tall l t S m true c.err.w c.ε := by
  induction m with
  | zero =>
    exact ⟨tall_zero soft, tall_w soft high hm ht (tall_zero soft)⟩
  | succ m ih =>
    have high' : c.Slabs l t m := by
      unfold Ctx.Slabs C.Slabs at high ⊢
      exact Major.mono high fun _ _ g u hu => (g u hu).mono fun _ hp _ hj => hp _ (Nat.le_succ_of_le hj)
    have ha := (ih high' (Nat.le_of_succ_le hm) (.inl hm)).1
    have hw := tall_w soft high hm ht ha
    have hm' := hm.trans (l.order_le _)
    refine ⟨tall_absorb ?_, hw⟩
    intro r hr boot
    have hc : c.ε ≲ r := .of_le (.of_forall c.pos.le) hr
    exact iterate soft seed fb wide hm' hc (ha.trans hc)
      (tall_curl soft hm' hc boot (hw.trans hc))

lemma export_test (hm : m ≤ l.order c.N) (μ : Test c.d.zone)
    (h : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : Jet c.d.zone E} {S : Band},
      Tall l t S m true f c.ε → AtTest l S m true f μ c.ε) :
    ∀ᶠ p in μ.probes, 1 ≲ x p.x.val →
      (m < l.order c.N ∨ Ev (x p.x.val ≤ 0.27)) →
      c.err.PCap p.x m true (c.ε * p.A / l.weight (p.x.val 0)) := by
  rw [μ.compact_iff_forall]
  intro r hr
  obtain ⟨R, hlo, hhi, hlt, hR⟩ :
      ∃ R : ℝ, 0.27 ≤ R ∧ R ≤ 1 ∧ (m < l.order c.N ∨ R < 1/3) ∧
        (m < l.order c.N → R = 1) := by
    by_cases h : m < l.order c.N
    · exact ⟨1, by norm_num, le_rfl, .inl h, fun _ => rfl⟩
    · exact ⟨0.27, le_rfl, by norm_num, .inr (by norm_num), fun g => (h g).elim⟩
  let S : Band := ⟨min r 0.24, R, lt_min hr (by norm_num),
    (min_le_right _ _).trans (by norm_num), le_trans (by norm_num) hlo, hhi⟩
  have hS : S.Wide := Set.Icc_subset_Icc (min_le_right _ _) (le_trans (by norm_num) hlo)
  have hs := both soft seed fb high hS hm hlt
  filter_upwards [h hs.1, h hs.2] with p ha hw hz hn
  have hR : Ev (x p.x.val ≤ R) := by
    rcases hn with hn | hn
    · rw [hR hn]
      exact .of_forall ((p.x.property.2.2.trans c.d.good.inner.2).trans (by norm_num))
    · exact hn.mono fun hn => hn.trans hlo
  have hs : Ev (p.x.val ∈ S.gate) :=
    (hz.and hR).mono fun hz => ⟨(min_le_left _ _).trans hz.1, hz.2⟩
  exact ⟨ha hs, hw hs⟩

omit soft seed fb high

public theorem api : RecoveryAPI where
  improve _ _ _ fb soft seed _ hm high :=
    ⟨export_test soft seed fb high hm _ (fun g => Tall.bulk g),
      fun u hu => export_test soft seed fb high hm _ (fun g => Tall.slice g u hu)⟩

end Proof

end Kerr.Gauge.Recovery
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Kerr.Gauge.Recovery.api
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

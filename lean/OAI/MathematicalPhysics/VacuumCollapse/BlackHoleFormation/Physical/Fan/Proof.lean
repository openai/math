module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalFanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.BridgeCore
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Fan.Model
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.RayAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso

/-!
# Proof of the cylinder fan contract
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section
section
namespace Physical.Fan
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology

open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open Aux
open Kerr Optics

/-! ## Cut and endpoints -/

structure Setup (c : Cyl) (S : Set (V 4)) (M : ℕ) : Prop where
  good : c.Good 6 M
  times : c.times = Ici 0
  source : c.Source S
  zero_src : ∀ p ∈ S, p 0 = 0
  full : c.Full S

def unit (β : Bool) (z : Ang) : sph 2 := (sph.stereo β).symm z

lemma unit_cont (β : Bool) : Continuous (unit β) :=
  continuous_iff_continuousAt.mpr fun _ => (sph.stereo β).symm.continuousAt trivial

lemma unit_surj (n : sph 2) : ∃ β z, unit β z = n :=
  ⟨sph.side n, _, ((sph 2).chart n).left_inv ((sph 2).mem n)⟩

lemma rad_unit (n : sph 2) : rad (sph.incl n) = 1 := rad_eq_one.mpr n.2

namespace Setup

variable {c : Cyl} {S : Set (V 4)} {M : ℕ} (H : Setup c S M)
  {β : Bool} {q : Event} {z : Ang} {p : V 4}

def cut (_ : Setup c S M) (n : sph 2) := c.cut S 0 (sph.incl n)
def last (n : sph 2) := c.face 0 (H.cut n) (sph.incl n)
def height (β : Bool) (z : Ang) := H.cut (unit β z)
def event (β : Bool) (z : Ang) : Event := (H.height β z, z)

lemma last_unit (β : Bool) (z : Ang) :
    H.last (unit β z) = c.faceChart β (H.event β z) := rfl

include H

lemma time_mem {t : ℝ} (ht : 0 ≤ t) : t ∈ c.times := H.times.symm ▸ ht
lemma zero : 0 ∈ c.times := H.time_mem le_rfl

lemma dom (β : Bool) (hq : 0 < q.1) : c.faceChart β q ∈ c.dom :=
  H.good.face_mem (H.time_mem hq.le) (rad_unit (unit β q.2))

lemma label (β : Bool) (hq : 0 < q.1) :
    c.label 0 (c.faceChart β q) = sph.param β q.2 :=
  H.good.label_face H.zero (H.time_mem hq.le) (rad_unit (unit β q.2))

omit H in
lemma xface (c : Cyl) (β : Bool) (q : Event) : x (c.faceChart β q) = 0 :=
  Cyl.x_face _ _ _ (rad_unit (unit β q.2))

lemma chart [RayAPI] (β : Bool) (hq : 0 < q.1) : c.ChartAt β q :=
  RayAPI.chart H.good H.zero _ _ hq

lemma reach (n : sph 2) : c.Reaches S 0 (sph.incl n) := H.full _ H.zero _ (rad_unit n)

variable [Cyl.API]

lemma cut_pos (n : sph 2) : 0 < H.cut n := by
  have h := (H.reach n).cut_interior H.good H.source H.zero (rad_unit n)
  rw [H.times, interior_Ici] at h
  exact h

lemma pos (β : Bool) (z : Ang) : 0 < (H.event β z).1 := H.cut_pos _

lemma front (n : sph 2) : c.Front S (H.last n) :=
  (H.reach n).front H.good H.source H.zero (rad_unit n)

lemma front_event (β : Bool) (z : Ang) : c.Front S (c.faceChart β (H.event β z)) :=
  H.front (unit β z)

lemma earlier (q : Event) (β : Bool) (h : q.1 < H.height β q.2) :
    c.faceChart β q ∉ c.future S :=
  fun h' => h.not_ge ((H.good.future_face H.source H.zero
    (rad_unit (unit β q.2))).mp h').2

lemma cut_cont : Continuous H.cut :=
  (H.full.cut_continuousOn H.good H.source H.zero).comp_continuous
    continuous_subtype_val rad_unit

lemma height_cont (β : Bool) : Continuous (H.height β) := H.cut_cont.comp (unit_cont β)

lemma event_cont (β : Bool) : Continuous (H.event β) :=
  (H.height_cont β).prodMk continuous_id

lemma cut_mem (n : sph 2) : H.cut n ∈ c.times := H.time_mem (H.cut_pos _).le

lemma last_cont : Continuous H.last :=
  continuous_iff_continuousAt.mpr fun n =>
    (Cyl.Tends.const H.good).face H.zero (H.cut_mem n) (rad_unit n) tendsto_const_nhds
      (H.cut_cont.tendsto n) continuous_subtype_val.continuousAt

lemma label_last (n : sph 2) : c.label 0 (H.last n) = sph.incl n :=
  H.good.label_face H.zero (H.cut_mem n) (rad_unit n)

lemma vis_chron (hp : 0 < x p) (hv : p ∈ c.vis S) :
    ∃ n, c.Chron p (H.last n) := by
  obtain ⟨Q, hx, hq, h⟩ := hv
  have dom := Lor.Causal.right_mem h
  let n : sph 2 := ⟨c.label 0 Q, rad_eq_one.mp (H.good.rad_label dom)⟩
  have e : c.face 0 (Q 0) (sph.incl n) = Q := H.good.face_label H.zero dom hx
  have ht : Q 0 < H.cut n := lt_of_not_ge fun le =>
    hq (e ▸ (H.good.future_face H.source H.zero (rad_unit n)).mpr ⟨H.reach n, le⟩)
  exact ⟨n, H.good.chron_after h hp hx
    (e ▸ H.good.causal_face H.zero (rad_unit n) dom.1 ht.le)
    (fun he => hq (he.symm ▸ (H.front n).reached))⟩

lemma closed_last {K : Set (sph 2)} (hk : IsClosed K) :
    IsClosed {p | ∃ n ∈ K, c.Causal p (H.last n)} := by
  let T := {z : V 4 × sph 2 | z.2 ∈ K ∧ c.Causal z.1 (H.last z.2)}
  have ht : IsClosed T := (hk.preimage continuous_snd).inter
    (H.good.isClosed_causal.preimage (continuous_fst.prodMk (H.last_cont.comp continuous_snd)))
  convert isClosedMap_fst_of_compactSpace _ ht using 1
  ext p
  constructor
  · rintro ⟨n, hn, h⟩
    exact ⟨(p, n), ⟨hn, h⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.2, hz⟩

lemma rim_last (hp : p ∈ c.rim S) : ∃ n, c.Causal p (H.last n) := by
  have ht : 0 < x p := hp.1.1.1.2.1
  let K := {p | ∃ n ∈ (@univ (sph 2)), c.Causal p (H.last n)}
  have hk : p ∈ K := by
    by_contra he
    obtain ⟨q, ⟨hq, he⟩, hv⟩ := mem_closure_iff_nhds.mp hp.1.2 _
      (inter_mem ((continuous_x.tendsto p) (lt_mem_nhds ht))
        ((H.closed_last isClosed_univ).isOpen_compl.mem_nhds he))
    obtain ⟨n, h⟩ := H.vis_chron hq hv
    exact he ⟨n, trivial, H.good.causal_of_chron h⟩
  obtain ⟨n, _, h⟩ := hk
  exact ⟨n, h⟩

/-- For an interior point close to the last cut, if it is visible then
it is chronological to a nearby point of the last cut. -/
lemma local_vis (β : Bool) (z : Ang) {U : Set Ang} (hu : U ∈ 𝓝 z) :
    ∀ᶠ p in 𝓝 (c.faceChart β (H.event β z)), 0 < x p → p ∈ c.vis S →
      ∃ z' ∈ U, c.Chron p (c.faceChart β (H.event β z')) := by
  have nbd : unit β z ∈ interior (unit β '' U) :=
    mem_interior_iff_mem_nhds.mpr ((sph.stereo β).symm.image_mem_nhds trivial hu)
  have hbase : ¬∃ n ∈ (interior (unit β '' U))ᶜ,
      c.Causal (H.last (unit β z)) (H.last n) := by
    rintro ⟨n, hn, h⟩
    have e := H.good.causal_label h (H.front _).x_eq H.zero
    rw [H.label_last, H.label_last] at e
    exact hn ((Subtype.ext e).symm ▸ nbd)
  filter_upwards [(H.closed_last isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds hbase]
    with p he hp hv
  obtain ⟨n, h⟩ := H.vis_chron hp hv
  have hn : n ∈ interior (unit β '' U) :=
    by_contra fun hn => he ⟨n, hn, H.good.causal_of_chron h⟩
  obtain ⟨z', hz, rfl⟩ := interior_subset hn
  exact ⟨z', hz, h⟩

variable [RayAPI]

/-- A chronological target on scri can be moved slightly down its generator. -/
lemma chron_earlier (hq : 0 < q.1) (h : c.Chron p (c.faceChart β q))
    {U} (hu : U ∈ 𝓝 q) :
    ∃ t < q.1, (t, q.2) ∈ U ∧ c.Causal p (c.faceChart β (t, q.2)) := by
  have tq : Tendsto (fun t => (t, q.2)) (𝓝[<] q.1) (𝓝 q) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have h' := (Cyl.Tends.const H.good).chron h tendsto_const_nhds
    ((H.chart β hq).cd.continuousAt.tendsto.comp tq)
    ((tq.fst_nhds.eventually_mem (lt_mem_nhds hq)).mono fun _ ht =>
      ⟨Lor.Chron.left_mem h, H.dom β ht⟩)
  obtain ⟨t, ht, mem, h⟩ := (eventually_mem_nhdsWithin.and
    ((tq.eventually_mem hu).and h')).exists
  exact ⟨t, ht, mem, H.good.causal_of_chron h⟩

lemma vis_of_chron (h : c.Chron p (c.faceChart β (H.event β z))) : p ∈ c.vis S := by
  obtain ⟨t, ht, _, h⟩ := H.chron_earlier (H.pos β z) h univ_mem
  exact ⟨_, xface .., H.earlier _ β ht, h⟩

lemma closure_src {r : Ray} (hr : c.Ends r) (hs : r.src ∈ c.ok S)
    (he : r.dst = c.faceChart β (H.event β z)) :
    r.src ∈ closure (c.vis S) := by
  have hd : ∀ᶠ p in 𝓝 r.src, p ∈ c.dom := by
    filter_upwards [((continuous_apply 0).tendsto r.src).eventually_mem (lt_mem_nhds hs.1.1),
      (continuous_x.tendsto r.src).eventually_mem
        (Ioo_mem_nhds hs.1.2.1 hs.1.2.2)] with p ht hx
    exact ⟨H.time_mem (le_of_lt ht), Ioo_subset_Icc_self hx⟩
  let v := (c.g r.src)⁻¹ 0
  have hv : c.wave r r.a ⬝ᵥ v < 0 :=
    (dotProduct_comm _ _).trans_lt (hr.wav H.good hr.left).neg
  have h := hr.vary_src H.good hr.lt
    (by rw [zero_smul, add_zero]) (line_deriv r.src v).hasDerivWithinAt hv
  apply mem_closure_of_tendsto (line_lim r.src v)
  filter_upwards [h, (line_lim r.src v).eventually hd] with t ht hd
  exact H.vis_of_chron (he ▸ ht hd)

end Setup

/-! ## Final slopes; absence of rim for unique-slope cuts -/

namespace Setup

variable {c : Cyl} {S : Set (V 4)} {M : ℕ} (H : Setup c S M)
  {β : Bool} {q : Event} {z : Ang} {p : V 4}

/-- A ray from p arriving with indicated slope (not required minimizing). -/
def Link (_ : Setup c S M) (β : Bool) (p : V 4) (q : Event) (a : Ang) : Prop :=
  ∃ r, c.Ends r ∧ r.src = p ∧ r.dst = c.faceChart β q ∧
    c.slope β q (c.endCov r) = a

def slopes (β : Bool) (z : Ang) : Set Ang :=
  {a | ∃ k, c.Active S (c.faceChart β (H.event β z)) k ∧
    c.slope β (H.event β z) k = a}

variable {H} {a : Ang}

lemma Link.lt (h : H.Link β p q a) : p 0 < q.1 := by
  obtain ⟨r, hr, rfl, he, _⟩ := h
  have e : r.b = q.1 := congrFun he 0
  exact hr.lt.trans_eq e

variable [Cyl.API]

lemma Link.causal (h : H.Link β p q a) : c.Causal p (c.faceChart β q) := by
  obtain ⟨r, hr, rfl, he, _⟩ := h
  exact he ▸ hr.causal H.good

lemma Link.active (h : H.Link β p (H.event β z) a)
    (hp : p ∈ c.future S) : a ∈ H.slopes β z := by
  obtain ⟨r, hr, rfl, he, ha⟩ := h
  exact ⟨_, he ▸ hr.active H.good H.source hp
    (he.symm ▸ (H.front_event β z).not_chron), ha⟩

variable (H)

lemma link_of_causal (h : c.Causal p (c.faceChart β q)) (hp : 0 < x p)
    (hn : ¬ c.Chron p (c.faceChart β q)) :
    ∃ a, H.Link β p q a := by
  obtain ⟨r, hr, rfl, he⟩ := H.good.lift_scri h hp (xface ..) hn
  exact ⟨_, r, hr, rfl, he, rfl⟩

lemma slopes_nonempty (β : Bool) (z : Ang) : (H.slopes β z).Nonempty := by
  obtain ⟨k, hk⟩ := (H.front_event β z).active H.good H.source
  exact ⟨_, k, hk, rfl⟩

variable {H} [RayAPI]

lemma Link.before {p' : V 4} (h : H.Link β p q a)
    (hq : 0 < q.1) (h' : H.Link β p' q a) (le : p 0 ≤ p' 0) :
    c.Causal p p' := by
  obtain ⟨r, hr, rfl, he, ha⟩ := h
  obtain ⟨s, hs, rfl, hf, hb⟩ := h'
  have k := (H.chart β hq).slope_inj
    (he ▸ RayAPI.tip H.good hr) (hf ▸ RayAPI.tip H.good hs) (ha.trans hb.symm)
  have ed := he.trans hf.symm
  have ht : s.a ≤ r.b := hs.le.trans_eq (congrFun ed.symm 0)
  have e : r.pos s.a = s.src :=
    RayAPI.backward H.good hr hs ed k s.a ⟨le, ht⟩ hs.left
  exact e ▸ (hr.toIsRay.sub le_rfl le ht).causal H.good

lemma Link.eq {p' : V 4} (h : H.Link β p q a)
    (hq : 0 < q.1) (h' : H.Link β p' q a) (ht : p 0 = p' 0) :
    p = p' :=
  by_contra fun ne => (H.good.causal_time_lt (h.before hq h' ht.le) ne).ne ht

lemma Link.closure (h : H.Link β p (H.event β z) a)
    (hp : p ∈ c.ok S) : p ∈ closure (c.vis S) := by
  obtain ⟨r, hr, rfl, he, _⟩ := h
  exact H.closure_src hr hp he

lemma Link.inactive (h : H.Link β p (H.event β z) a)
    (hp : p ∈ c.ok S) : a ∉ H.slopes β z := by
  rintro ⟨_, ⟨r, hr, he, rfl⟩, ha⟩
  have h' : H.Link β r.src (H.event β z) a := ⟨r, hr.toEnds, rfl, he, ha⟩
  exact hp.2 ⟨_, hr.src, h'.before (H.pos β z) h
    ((H.zero_src _ hr.src).trans_le hp.1.1.le)⟩

lemma Link.vary (h : H.Link β p q a) (hq : 0 < q.1)
    {v : Ang} {m : ℝ} (hm : a ⬝ᵥ v < m) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), c.Causal p (c.faceChart β (q + t • (m, v))) := by
  obtain ⟨r, hr, rfl, he, rfl⟩ := h
  have chart := H.chart β hq
  let γ (t : ℝ) := c.faceChart β (q + t • (m, v))
  let d := fderiv ℝ (c.faceChart β) q (m, v)
  have hd : HasDerivAt γ d 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => q + t • (m, v)) 0
      (show HasFDerivAt (c.faceChart β) (fderiv ℝ (c.faceChart β) q)
        (q + (0 : ℝ) • (m, v)) by
          rw [zero_smul, add_zero]
          exact (chart.cd.differentiableAt (by decide)).hasFDerivAt)
      (line_deriv _ _)
  have he' : γ 0 = r.dst := by simp only [γ, zero_smul, add_zero, he]
  have hk : 0 < c.endCov r ⬝ᵥ d :=
    (sub_pos.mpr hm).trans_eq (chart.pair (he ▸ RayAPI.tip H.good hr) (m, v)).symm
  rw [Cyl.endCov, smul_dotProduct, smul_eq_mul,
    mul_pos_iff_of_pos_left (inv_pos.mpr (hr.weight_pos H.good))] at hk
  filter_upwards [hr.vary_dst H.good hr.lt he' hd.hasDerivWithinAt hk,
    (line_lim q (m, v)).fst_nhds.eventually_mem (lt_mem_nhds hq)]
    with t ht hq
  exact H.good.causal_of_chron (ht (H.dom β hq))

variable (H)

/-- A ray from a rim point to the last cut cannot have active slope:
otherwise the point lies on a minimizing cap ray. But in the single
case a different slope cannot occur either: move the endpoint to first
order, later than that ray but earlier than the cut. -/
theorem empty (data : ∀ β, CutData (H.height β) (H.slopes β))
    (hs : c.Single S) : c.rim S = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨n, h⟩ := H.rim_last hp
  obtain ⟨β, z, rfl⟩ := unit_surj n
  rw [H.last_unit] at h
  obtain ⟨a, ha⟩ := H.link_of_causal h hp.1.1.1.2.1 (fun h => hp.2 (H.vis_of_chron h))
  obtain ⟨b, hb⟩ := H.slopes_nonempty β z
  obtain ⟨v, hv⟩ := exists_dot_lt (ne_of_mem_of_not_mem hb (ha.inactive hp.1.1)).symm
  obtain ⟨m, hm, hm'⟩ := exists_between hv
  have gain : ∀ b' ∈ H.slopes β z, m < b' ⬝ᵥ v := by
    obtain ⟨k, hk, rfl⟩ := hb
    rintro _ ⟨k', hk', rfl⟩
    exact hs _ _ _ hk hk' ▸ hm'
  obtain ⟨t, hc, ht⟩ := ((ha.vary (H.pos β z) hm).and ((data β).gain gain)).exists
  exact hp.2 ⟨_, xface .., H.earlier _ _ (lt_sub_iff_add_lt'.mp ht), hc⟩

end Setup

/-! ## Tracing rays locally from scri -/

lemma joint_inj {E H K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {x : E} {f : E → H} {D : E →L[ℝ] H} (h : HasStrictFDerivAt f D x)
    (L : E →L[ℝ] K) (inj : ∀ d, D d = 0 → L d = 0 → d = 0) :
    ∀ᶠ z in 𝓝 (x, x), f z.1 = f z.2 → L z.1 = L z.2 → z.1 = z.2 := by
  refine ev_ultra fun u hu => Ultrafilter.eventually_imp.mpr fun hf =>
    Ultrafilter.eventually_imp.mpr fun hl => ?_
  by_contra hn
  rw [← Ultrafilter.eventually_not] at hn
  have unit : ∀ᶠ z in u.toFilter, ‖‖z.1 - z.2‖⁻¹ • (z.1 - z.2)‖ = 1 := by
    filter_upwards [hn] with z hz
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
  obtain ⟨d, hd1, hd⟩ := unit_lim unit
  have td := tendsto_id.mono_left hu
  have d0 : d = 0 := by
    apply inj
    · apply tendsto_nhds_unique_of_eventuallyEq
        (sec_lim h td.fst_nhds td.snd_nhds hd) tendsto_const_nhds
      filter_upwards [hf] with z hz
      rw [id_eq, hz, sub_self, smul_zero]
    · apply tendsto_nhds_unique_of_eventuallyEq ((L.continuous.tendsto d).comp hd)
        tendsto_const_nhds
      filter_upwards [hl] with z hz
      rw [Function.comp_apply, map_smul, map_sub, hz, sub_self, smul_zero]
  rw [d0, norm_zero] at hd1
  exact zero_ne_one hd1

namespace Setup

variable {c : Cyl} {S : Set (V 4)} {M : ℕ} (H : Setup c S M)
  {β : Bool} {q : Event} {z : Ang} {p : V 4}

structure Trace (_ : Setup c S M) (β : Bool) where
  vel : Strip → V 4
  spec : ∀ l : Label, 0 < l.1.1 → c.Fan M β vel l

lemma trace [RayAPI] (β : Bool) : Nonempty (H.Trace β) := by
  obtain ⟨vel, spec⟩ := RayAPI.fan β H.good H.zero
  exact ⟨⟨vel, spec⟩⟩

namespace Trace
variable {H} (T : H.Trace β) {l : Label}

abbrev F := c.fan M β T.vel

abbrev model : Model :=
  ⟨Lor.ofSlice c.g, x, M, c.faceChart β, T.vel⟩

lemma base (l : Label) : T.F (0, l) = c.faceChart β l.1 := fan_zero T.model l H.good.pos

lemma tends (hl : 0 < l.1.1) : Tendsto T.F (𝓝 (0, l)) (𝓝 (c.faceChart β l.1)) :=
  T.base l ▸ (T.spec l hl).cd.continuousAt

def twist (k : ℝ) : Strip →L[ℝ] ℝ × Ang :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => (p.1, p.2.2 - k • p.2.1.2)
    map_add' := by
      intro p q
      refine Prod.ext rfl ?_
      change _ - k • (p.2.1.2 + q.2.1.2) = _
      rw [smul_add]
      exact add_sub_add_comm ..
    map_smul' := by
      intro r p
      refine Prod.ext rfl ?_
      change r • p.2.2 - k • (r • p.2.1.2) = r • (p.2.2 - k • p.2.1.2)
      rw [smul_comm, smul_sub]
  }

lemma link (hl : 0 < l.1.1) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), l), 0 < p.1 →
      x (T.F p) = p.1 ^ M ∧ H.Link β (T.F p) p.2.1 p.2.2 :=
  (T.spec l hl).leg.mono fun _ hp hy => ⟨(hp hy).1, (hp hy).2.1⟩

variable [RayAPI]

lemma twist_inj (hl : 0 < l.1.1) (k : ℝ) :
    ∀ᶠ z in 𝓝 (((0 : ℝ), l), ((0 : ℝ), l)), let p := z.1; let q := z.2
      T.F p = T.F q → p.1 = q.1 →
      p.2.2 = q.2.2 + k • (p.2.1.2 - q.2.1.2) → p = q := by
  have chart := H.chart β hl
  have spec := T.spec l hl
  have inj : ∀ d, fderiv ℝ T.F (0, l) d = 0 → twist k d = 0 → d = 0 := by
    rintro ⟨r, a, b⟩ hf hL
    have hr : r = 0 := congrArg Prod.fst hL
    subst r
    have ha : a = 0 := by
      change fderiv ℝ T.model.F _ _ = _ at hf
      rw [fan_deriv (m := T.model) (P := (0, l)) (chart.cd.differentiableAt (by decide))
          (spec.cd_v.differentiableAt one_ne_zero) (spec.cd.differentiableAt one_ne_zero),
        zero_pow (show 0 < T.model.M from H.good.pos).ne', zero_smul, add_zero] at hf
      exact chart.inj (hf.trans (map_zero _).symm)
    have hb : b = k • a.2 := sub_eq_zero.mp (congrArg Prod.snd hL)
    subst a
    subst b
    rw [Prod.snd_zero, smul_zero]
    rfl
  dsimp only
  filter_upwards [joint_inj (spec.cd.hasStrictFDerivAt one_ne_zero) _ inj]
    with z hz hf hr he
  refine hz hf (Prod.ext hr ?_)
  change z.1.2.2 - k • z.1.2.1.2 = z.2.2.2 - k • z.2.2.1.2
  rw [he, smul_sub]
  abel

variable [Cyl.API]

/-- If P links to m (near l) and is close to the scri endpoint at l,
then P lies on the trace for m, at the parameter given by its depth. -/
lemma matches_link (hl : 0 < l.1.1)
    {ι : Type*} {u : Filter ι} {P : ι → V 4} {m : ι → Label}
    (tp : Tendsto P u (𝓝 (c.faceChart β l.1))) (tm : Tendsto m u (𝓝 l)) :
    ∀ᶠ i in u, H.Link β (P i) (m i).1 (m i).2 →
      ∀ y > 0, x (P i) = y ^ M → T.F (y, m i) = P i := by
  obtain ⟨b, hb, U, hU, s⟩ := box ((near_one (T.spec l hl).cd).and (T.link hl))
  have hb' := s l (mem_of_mem_nhds hU) b (right_mem_Icc.mpr hb.le)
  have ht : T.F (b, l) 0 < c.faceChart β l.1 0 := (hb'.2 hb).2.lt
  have lt : ∀ᶠ i in u, T.F (b, m i) 0 < P i 0 :=
    (tendsto_pi_nhds.mp (hb'.1.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds tm))
      0).eventually_lt (tendsto_pi_nhds.mp tp 0) ht
  filter_upwards [lt, tm.eventually_mem hU, tm.fst_nhds.fst_nhds.eventually_mem (lt_mem_nhds hl)]
    with i lt hm hpos h y hy hx
  have cont : ContinuousOn (fun y => T.F (y, m i) 0) (Icc 0 b) := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    exact tendsto_pi_nhds.mp ((s _ hm y hy).1.continuousAt.tendsto.comp
      (tendsto_id.prodMk_nhds tendsto_const_nhds)) 0
  have hn : P i 0 < T.F (0, m i) 0 := by rw [T.base]; exact h.lt
  obtain ⟨z, hz, e⟩ := intermediate_value_Icc' hb.le cont ⟨lt.le, hn.le⟩
  have zpos : 0 < z := hz.1.lt_of_ne (fun e' => hn.ne (e'.symm ▸ e.symm))
  obtain ⟨hzx, hzl⟩ := (s _ hm z hz).2 zpos
  have eq := hzl.eq hpos h e
  rw [← (pow_left_inj₀ zpos.le hy.le H.good.pos.ne').mp (by rw [← hzx, eq, hx])]
  exact eq

end Trace
end Setup

/-!
## Local support barrier by minimization

Backtrack a short distance from scri on the ray with label l, reaching p.
In a fixed small compact target neighborhood on scri, consider minimizing
price among targets reachable from p. Price is time minus the supporting
paraboloid of l. We show (uniformly near given base data) that l's own
endpoint is the unique minimizer, with price zero, and only its slope can
occur there. The steps:

* Any minimizer is interior, by compactness as depth tends to zero;
  indeed from the base point itself one can only go up the same scri
  generator.
* At an interior minimizer q, any arriving ray has the slope given by
  recentering the paraboloid, by varying the endpoint.
* Recall that the short ray from p to q can also be matched by tracing
  from scri to the same depth. And the map (y, label) ↦ (y, recentered
  slope at angle 0, trace) is locally injective. So q is the original
  label's endpoint.

The argument here only uses the paraboloid itself; it is when applying it
that we ask that the paraboloid actually supports the cut.
-/

section

def price (C : ℝ) (l : Label) (q : Event) :=
  q.1 - l.1.1 - cost C l.2 (q.2 - l.1.2)

def recenter (C : ℝ) (l : Label) (q : Event) :=
  l.2 + (2 * C) • (q.2 - l.1.2)

variable {l : Label} {C : ℝ} {B : Set Event}

lemma price_self : price C l l.1 = 0 := by
  rw [price, sub_self, sub_self, cost_zero, sub_self]

lemma recenter_self : recenter C l l.1 = l.2 := by
  rw [recenter, sub_self, smul_zero, add_zero]

lemma price_cont (C : ℝ) : Continuous fun z : Label × Event => price C z.1 z.2 :=
  (continuous_snd.fst.sub continuous_fst.fst.fst).sub
    ((continuous_cost C).comp (continuous_fst.snd.prodMk
      (continuous_snd.snd.sub continuous_fst.fst.snd)))

lemma price_lower {q : Event} {m : ℝ} {v : Ang}
    (hm : m < recenter C l q ⬝ᵥ v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), price C l (q + t • (m, v)) < price C l q := by
  filter_upwards [eventually_lt_cost C hm] with t ht
  change q.1 + t * m - _ - cost C _ (q.2 + t • v - _) < _
  rw [add_sub_right_comm q.2, cost_recenter, price]
  exact lt_of_lt_of_eq
    (sub_lt_sub_right (sub_lt_sub_right (add_lt_add_right ht _) _) _)
    (by rw [recenter]; abel)

namespace Setup

variable {c : Cyl} {S : Set (V 4)} {M : ℕ} (H : Setup c S M)
  {β : Bool} {q : Event} {z : Ang} {p : V 4}

def targets (_ : Setup c S M) (β : Bool) (B : Set Event) (p : V 4) : Set Event :=
  {q ∈ B | c.Causal p (c.faceChart β q)}

structure Safe (β : Bool) (B : Set Event) (C : ℝ) (p : V 4) (l : Label) : Prop where
  link : H.Link β p l.1 l.2
  only : ∀ q ∈ H.targets β B p, price C l q ≤ 0 → q = l.1
  slope : ∀ a, H.Link β p l.1 a → a = l.2
  not_chron : ¬ c.Chron p (c.faceChart β l.1)

variable {H} [Cyl.API] [RayAPI]

lemma no_chron (hm : IsMinOn (price C l) (H.targets β B p) q)
    (hq : 0 < q.1) (hB : B ∈ 𝓝 q) :
    ¬ c.Chron p (c.faceChart β q) := by
  intro h
  obtain ⟨t, ht, hb, hc⟩ := H.chron_earlier hq h hB
  exact (hm (show (t, q.2) ∈ _ from ⟨hb, hc⟩)).not_gt
    (sub_lt_sub_right (sub_lt_sub_right ht _) _)

lemma normal (hm : IsMinOn (price C l) (H.targets β B p) q)
    (hq : 0 < q.1) (hB : B ∈ 𝓝 q) {a : Ang}
    (h : H.Link β p q a) : a = recenter C l q := by
  by_contra he
  obtain ⟨v, hv⟩ := exists_dot_lt he
  obtain ⟨m, ha, hb⟩ := exists_between hv
  obtain ⟨t, hc, hl, ht⟩ := ((h.vary hq ha).and ((price_lower hb).and
    ((line_lim q (m, v)).eventually_mem hB))).exists
  exact hl.not_ge (hm ⟨ht, hc⟩)

lemma safe_of_unique
    (link : H.Link β p l.1 l.2) (nbd : B ∈ 𝓝 l.1) (compact : IsCompact B)
    (pos : ∀ q ∈ B, 0 < q.1)
    (uniq : ∀ q ∈ H.targets β B p,
      IsMinOn (price C l) (H.targets β B p) q → q = l.1) :
    H.Safe β B C p l := by
  have cont : ContinuousOn (fun q => (p, c.faceChart β q)) B :=
    fun q hq => (continuousAt_const.prodMk_nhds
      (H.chart β (pos q hq)).cd.continuousAt).mono_left nhdsWithin_le_nhds
  have hc : IsCompact (H.targets β B p) :=
    compact.of_isClosed_subset (cont.preimage_isClosed_of_isClosed compact.isClosed
      H.good.isClosed_causal) (fun _ => And.left)
  have hb := mem_of_mem_nhds nbd
  have hm : IsMinOn (price C l) (H.targets β B p) l.1 := by
    have cp : Continuous (price C l) := (price_cont C).comp
      (continuous_const.prodMk continuous_id)
    obtain ⟨q, hq, hm⟩ := hc.exists_isMinOn ⟨l.1, hb, link.causal⟩ cp.continuousOn
    exact uniq _ hq hm ▸ hm
  refine ⟨link, ?_, fun _ h => (normal hm (pos _ hb) nbd h).trans recenter_self,
    no_chron hm (pos _ hb) nbd⟩
  intro q hq he
  exact uniq q hq fun _ ht => he.trans (price_self.symm.trans_le (hm ht))

omit [RayAPI] in
lemma at_face (H : Setup c S M)
    (hl : 0 < l.1.1) (hq : 0 < q.1)
    (h : c.Causal (c.faceChart β l.1) (c.faceChart β q))
    (he : price C l q ≤ 0) : q = l.1 := by
  have eq := H.good.causal_label h (xface ..) H.zero
  rw [H.label β hl, H.label β hq] at eq
  have hz : q.2 = l.1.2 := by
    rw [← sph.proj_param β q.2, eq, sph.proj_param]
  rw [price, hz, sub_self, cost_zero, sub_zero] at he
  exact Prod.ext (le_antisymm (sub_nonpos.mp he) (H.good.causal_time h)) hz

lemma cheap_limit (hl : 0 < l.1.1) (compact : IsCompact B)
    (pos : ∀ q ∈ B, 0 < q.1) {ι : Type*} {u : Ultrafilter ι}
    {m : ι → Label} {P : ι → V 4} {q : ι → Event}
    (tm : Tendsto m u (𝓝 l)) (tp : Tendsto P u (𝓝 (c.faceChart β l.1)))
    (h : ∀ᶠ i in u, q i ∈ H.targets β B (P i))
    (he : ∀ᶠ i in u, price C (m i) (q i) ≤ 0) :
    Tendsto q u (𝓝 l.1) := by
  obtain ⟨q₀, hq, tq⟩ := compact_lim compact (h.mono fun _ hi => hi.1)
  have tf := (H.chart β (pos _ hq)).cd.continuousAt.tendsto.comp tq
  have eq := H.at_face hl (pos _ hq)
    (H.good.isClosed_causal.mem_of_tendsto (tp.prodMk_nhds tf) (h.mono fun _ hi => hi.2))
    (le_of_tendsto (((price_cont C).tendsto _).comp (tm.prodMk_nhds tq)) he)
  exact eq ▸ tq

theorem Trace.safe (T : H.Trace β) (hl : 0 < l.1.1) (C : ℝ)
    (nbd : B ∈ 𝓝 l.1) (compact : IsCompact B)
    (pos : ∀ q ∈ B, 0 < q.1) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), l), 0 < z.1 → H.Safe β B C (T.F z) z.2 := by
  let z₀ := ((0 : ℝ), l)
  have nn : ∀ᶠ q in 𝓝 l.1, B ∈ 𝓝 q := eventually_eventually_nhds.mpr (eventually_mem_set.mpr nbd)
  have n : ∀ᶠ z in 𝓝 z₀, B ∈ 𝓝 z.2.1 :=
    (show Tendsto id (𝓝 z₀) _ from tendsto_id).snd_nhds.fst_nhds.eventually nn
  suffices uniq : ∀ᶠ z in 𝓝 z₀, ∀ q, 0 < z.1 → q ∈ H.targets β B (T.F z) →
      IsMinOn (price C z.2) (H.targets β B (T.F z)) q → q = z.2.1 from
    (n.and ((T.link hl).and uniq)).mono fun z h hy =>
      safe_of_unique (h.2.1 hy).2 h.1 compact pos (fun q => h.2.2 q hy)
  refine ev_all_ultra fun u hu q => Ultrafilter.eventually_imp.mpr fun hy =>
    Ultrafilter.eventually_imp.mpr fun hq => Ultrafilter.eventually_imp.mpr fun hm => ?_
  have tz := tendsto_id.mono_left hu
  have tp := (T.tends hl).mono_left hu
  have link := (T.link hl).filter_mono hu
  have tq : Tendsto q u (𝓝 l.1) := by
    apply cheap_limit (C := C) hl compact pos tz.snd_nhds tp hq
    filter_upwards [n.filter_mono hu, link, hy, hm] with z hn h hy hm
    exact (hm (show z.2.1 ∈ _ from ⟨mem_of_mem_nhds hn, (h hy).2.causal⟩)).trans_eq price_self
  let m (z : Strip) : Label := (q z, recenter C z.2 (q z))
  have tm : Tendsto m u (𝓝 l) := by
    have t : Tendsto m u (𝓝 (l.1, recenter C l l.1)) :=
      tq.prodMk_nhds (tz.snd_nhds.snd_nhds.add (tendsto_const_nhds.smul
        (tq.snd_nhds.sub tz.snd_nhds.fst_nhds.snd_nhds)))
    rwa [recenter_self] at t
  have pair := (tz.fst_nhds.prodMk_nhds tm).prodMk_nhds tz
  filter_upwards [hy, hq, hm, link, tq.eventually nn, T.matches_link hl tp tm,
    pair.eventually (T.twist_inj hl (2 * C))] with z hy hq hm link hb hmch inj
  have hx := (link hy).1
  obtain ⟨a, ha⟩ := H.link_of_causal hq.2 (hx.symm ▸ pow_pos hy M)
    (no_chron hm (pos _ hq.1) hb)
  obtain rfl := normal hm (pos _ hq.1) hb ha
  have eq : (z.1, m z) = z := inj (hmch ha _ hy hx) rfl rfl
  exact congrArg (fun p => p.2.1) eq

end Setup

end

/-! ## Making the fan -/

namespace Setup

variable {c : Cyl} {S : Set (V 4)} {M : ℕ} (H : Setup c S M)
  {β : Bool} {q : Event} {z : Ang} {p : V 4}

abbrev family (β : Bool) := labels (H.height β) (H.slopes β)

variable {H} {C : ℝ} {U : Set Ang} {l m : Label} {B : Set Event}

lemma event_eq (hl : l ∈ H.family β C U) :
    H.event β l.1.2 = l.1 :=
  Prod.ext hl.2.2.1.symm rfl

variable [Cyl.API]

lemma family_pos (hl : l ∈ H.family β C U) : 0 < l.1.1 :=
  (event_eq hl) ▸ H.pos β _

omit [Cyl.API] in
lemma Safe.only_event (s : H.Safe β B C p l)
    (hl : l ∈ H.family β C U) (hz : z ∈ U) (hb : H.event β z ∈ B)
    (hc : c.Causal p (c.faceChart β (H.event β z))) :
    H.event β z = l.1 :=
  s.only _ ⟨hb, hc⟩ (sub_nonpos.mpr (hl.2.2.2 _ hz))

lemma Safe.eq (s : H.Safe β B C p l)
    (hl : l ∈ H.family β C U) (hm : m ∈ H.family β C U) (hb : m.1 ∈ B)
    (link : H.Link β p m.1 m.2) : m = l := by
  have he : m.1 = l.1 := event_eq hm ▸ s.only_event hl (interior_subset hm.1)
    ((event_eq hm).symm ▸ hb) ((event_eq hm).symm ▸ link.causal)
  exact Prod.ext he (s.slope _ (he ▸ link))

variable [RayAPI]

/-- Near base, visibility localizes at B. Then safety and support give
blackness; inactive slope gives retention. -/
lemma rim_near (hl : l ∈ H.family β C U) (nbd : B ∈ 𝓝 l.1) :
    ∀ᶠ p in 𝓝 (c.faceChart β l.1), ∀ m ∈ H.family β C U,
      H.Safe β B C p m → p ∈ c.rim S := by
  have hu : U ∩ H.event β ⁻¹' B ∈ 𝓝 l.1.2 :=
    inter_mem (mem_interior_iff_mem_nhds.mp hl.1)
      ((H.event_cont β).tendsto _ ((event_eq hl).symm ▸ nbd))
  have h := H.local_vis β _ hu
  rw [event_eq hl] at h
  have hw : x (c.faceChart β l.1) < c.w := (xface ..).trans_lt H.good.w_pos
  filter_upwards [h, (continuous_x.tendsto _).eventually_mem (gt_mem_nhds hw),
    ((continuous_apply 0).tendsto (c.faceChart β l.1)).eventually_mem
      (lt_mem_nhds (family_pos hl))] with p h hw ht m hm s
  have hx : 0 < x p := by
    obtain ⟨r, hr, rfl, _⟩ := s.link
    exact hr.src_pos
  have link : H.Link β p (H.event β m.1.2) m.2 := (event_eq hm).symm ▸ s.link
  have ok : p ∈ c.ok S :=
    ⟨⟨ht, hx, hw⟩, fun h => hm.2.1 (link.active h)⟩
  refine ⟨⟨ok, link.closure ok⟩, fun hv => ?_⟩
  obtain ⟨z, ⟨hz, hb⟩, hc⟩ := h hx hv
  have e := s.only_event hm hz hb (H.good.causal_of_chron hc)
  exact s.not_chron (e ▸ hc)

namespace Trace

omit [Cyl.API] in
lemma optical (T : H.Trace β) (hq : 0 < q.1) : T.model.Optical q := by
  have dom := H.dom β hq
  have sliced := H.good.sliced_near _ dom
  refine ⟨H.good.pos, (H.good.smooth _ dom).base.continuousAt,
    sliced.mono (fun _ h => h.toLorentz),
    (H.chart β hq).cd.of_le (by decide),
    fun _ => (T.spec _ hq).cd_v,
    fun _ => (T.spec _ hq).tip.2.2, ?_⟩
  intro a
  filter_upwards [(T.spec (q, a) hq).leg, (T.tends hq).eventually sliced]
    with p h slic hp
  obtain ⟨depth, -, neg, ortho⟩ := h hp
  refine ⟨depth, ?_, fun e => neg.ne (congrFun e 0), ortho⟩
  exact slic.causal_iff.mpr ⟨by
      rw [bil_neg_left, bil_neg_right, neg_neg]
      exact (ortho _ (dotProduct_zero _).symm).le, neg_nonneg.mpr neg.le⟩

lemma into (T : H.Trace β) : T.model.Into (c.rim S) (H.family β C U) := by
  intro l hl
  have hp := family_pos hl
  obtain ⟨B, cpt, nbd, pos⟩ := exists_compact_subset
    (isOpen_lt continuous_const continuous_fst) (show l.1 ∈ {q | 0 < q.1} from hp)
  rw [mem_interior_iff_mem_nhds] at nbd
  refine ⟨_, (T.link hp).and ((T.safe hp C nbd cpt (fun _ h => pos h)).and
    (((T.tends hp).eventually (rim_near hl nbd)).and
      (tendsto_id.snd_nhds.fst_nhds.eventually_mem nbd))), ?_, ?_⟩
  · rintro p ⟨⟨lp, sp, -, mem⟩, dp, hp⟩ q ⟨⟨lq, sq, -⟩, dq, hq⟩ (e : T.F p = T.F q)
    exact Prod.ext
      ((pow_left_inj₀ (le_of_lt dp) (le_of_lt dq) H.good.pos.ne').mp
        ((lp dp).1.symm.trans ((congrArg x e).trans (lq dq).1)))
      ((sq dq).eq hq hp mem (e ▸ (sp dp).link))
  · rintro p ⟨⟨-, sp, rim, -⟩, dp, hp⟩
    exact rim _ hp (sp dp)

end Trace

def Growth (c : Cyl) (S : Set (V 4)) : Prop :=
  (c.rim S).Nonempty ∧
  ∀ {N : Mfd 4} {g : Lor N} {EH e} {R : ℝ}, 0 < R →
    ((unitPhysical c.g).scale (R ^ 2)).IsoEmb g 40 (c.ok S) univ e →
    MapsTo e (c.rim S) EH → Escape c S e → Expands g univ EH

variable (H)

theorem make [ModelAPI] (d : CutData (H.height β) (H.slopes β))
    {v : Ang} {r : ℝ} (hg : Gap (H.slopes β z) v r) :
    Growth c S := by
  obtain ⟨T⟩ := H.trace β
  have ready : T.model.Ready (H.height β) (H.slopes β) (c.rim S) :=
    ⟨d, ⟨z, v, r, hg⟩, fun _ => T.optical (H.pos β _), fun _ _ => T.into⟩
  refine ⟨ModelAPI.nonempty ready, ?_⟩
  intro N g EH e R hR iso maps esc
  apply ModelAPI.expands (e := e) ready
  intro z
  refine ⟨iso.injOn.mono (fun _ h => h.1.1), fun p hp => ⟨trivial, maps hp⟩,
    ⟨R, hR, .of_forall fun p hp (hx : 0 < x p) => ?_⟩,
    fun K _ hK => esc _ (H.dom β (H.pos β _)) (xface ..) K hK⟩
  refine ⟨iso.cdAt_one hp.1.1, R * (x p)⁻¹,
    le_of_eq (by change R = x p * _; rw [mul_left_comm, mul_inv_cancel₀ hx.ne', mul_one]),
    (iso.cone _ hp.1.1).trans ?_⟩
  change (Cone.ofSlice ((x p)⁻¹ ^ 2 • _)).scale _ = _
  rw [Cone.ofSlice_smul (pow_pos (inv_pos.mpr hx) _), Cone.scale_scale, mul_pow]
  rfl

end Setup

/-! ## Conclusion -/

namespace Setup

variable {c : Cyl} {S : Set (V 4)} {M : ℕ} (H : Setup c S M)
  {β : Bool} {q : Event} {z : Ang} {p : V 4}

variable [Cyl.API] [RayAPI]

lemma usc {ι : Type} {u : Ultrafilter ι} {zi : ι → Ang} {ai : ι → Ang}
    (tz : Tendsto zi u (𝓝 z))
    (ha : ∀ᶠ i in u, ai i ∈ H.slopes β (zi i)) :
    ∃ a ∈ H.slopes β z, Tendsto ai u (𝓝 a) := by
  have te := ((H.event_cont β).tendsto z).comp tz
  have chart := H.chart β (H.pos β z)
  have tf := chart.cd.continuousAt.tendsto.comp te
  let ki (i : ι) := Classical.epsilon fun k =>
    c.Active S (c.faceChart β (H.event β (zi i))) k ∧ c.slope β (H.event β (zi i)) k = ai i
  have hk : ∀ᶠ i in u, c.Active S (c.faceChart β (H.event β (zi i))) (ki i) ∧
      c.slope β (H.event β (zi i)) (ki i) = ai i :=
    ha.mono fun _ h => Classical.epsilon_spec h
  obtain ⟨k, hk₀, tk⟩ := (Cyl.Tends.const H.good).active_ultra (Cyl.SourceTends.const H.source)
    tf (hk.mono fun _ h => h.1)
  exact ⟨_, ⟨k, hk₀, rfl⟩, ((chart.slope_cd k).continuousAt.tendsto.comp
    (te.prodMk_nhds tk)).congr' (hk.mono fun _ h => h.2)⟩

end Setup

open Optics.Bridge Optics.Bridge.CoreAPI

variable [Cyl.API] [RayAPI] [Bridge.CoreAPI]
  {c : Cyl} {f : V 3 → ℝ} {M : ℕ}

lemma data (H : Setup c (c.cap f) M) (lens : c.HasLens f M) (β : Bool) :
    CutData (H.height β) (H.slopes β) := by
  refine ⟨H.height_cont β, H.slopes_nonempty β, H.usc, fun z => ?_⟩
  obtain ⟨C, hc⟩ := (sound lens).support β z
  obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.mp hc
  refine ⟨max C 0, U ∩ V, inter_mem hU hV, fun z hz z' hz' a ha => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (slopes lens β z a).mpr ha
  obtain ⟨y', hy'⟩ := (sound lens).exists_win (unit β z')
  have he := h (show (z, z') ∈ _ from ⟨hz.1, hz'.2⟩) y y' hy hy'
  rw [time lens hy, time lens hy', add_assoc] at he
  exact (sub_le_iff_le_add'.mpr he).trans
    ((add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (sq_nonneg _))).trans (cost_linear_le (le_max_right _ _)))

omit [RayAPI] [Bridge.CoreAPI] in
lemma inputs (b : Base c f) :
    ∃ M, Setup c (c.cap f) M ∧ c.HasLens f M := by
  obtain ⟨M, g⟩ := b.good
  exact ⟨M, ⟨g, b.times, b.edge.source g, fun _ h => h.2.1, b.full⟩, g, b.edge, b.full⟩

lemma create [ModelAPI] (b : Base c f) (hg : c.Gap (c.cap f)) :
    Setup.Growth c (c.cap f) := by
  obtain ⟨M, H, lens⟩ := inputs b
  obtain ⟨β, n, hn, v, lo, hi, lt, ⟨y, hy, hlo⟩, ⟨w, hw, hhi⟩, skip⟩ := (gap lens).mpr hg
  obtain ⟨z, rfl⟩ : ∃ z, unit β z = n := ⟨_, (sph.stereo β).left_inv hn⟩
  obtain ⟨r, hr, hr'⟩ := exists_between lt
  apply H.make (data H lens β) (z := z) (v := v) (r := r)
  refine ⟨⟨_, (slopes lens β z _).mp ⟨y, hy, rfl⟩, hlo.trans_lt hr⟩,
    ⟨_, (slopes lens β z _).mp ⟨w, hw, rfl⟩, hr'.trans_le hhi⟩, ?_⟩
  intro a ha e
  obtain ⟨y', hy', rfl⟩ := (slopes lens β z a).mpr ha
  exact skip _ hy' (e.symm ▸ (show r ∈ Ioo lo hi from ⟨hr, hr'⟩))

end Physical.Fan
end

public section

section
namespace Physical.Fan
open Optics

theorem provider [Cyl.API] [RayAPI] [Bridge.CoreAPI] [ModelAPI] [ExpandsAPI] :
    API where
  empty b hs := by
    obtain ⟨_, H, lens⟩ := inputs b
    exact H.empty (data H lens) hs
  made b hg := (create b hg).1
  large b hg hR iso maps esc good :=
    ExpandsAPI.large ((create b hg).2 hR iso maps esc) good isOpen_univ

end Physical.Fan
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Physical.Fan.provider
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

module

import Mathlib.Analysis.Calculus.ImplicitContDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Topology.MetricSpace.Contracting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.CutProof.Cross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismCutAPI

/-!
# Shooting for light cuts

To hit a given source from the target (the latter possibly on the
mirror), we shoot backwards. Use one three-vector as parameter: its
length gives the duration and its direction determines the terminal
momentum. This blows down the polar coordinates at zero duration. The
empty shooting map becomes a round exponential; to hit the given
source, the vector is then just a logarithm.

For a perturbation, correct the desired source position by subtracting
the shooting error of the leg and projecting back to the sphere. Taking
the log with corrected source gives a fixed point problem. Under
contraction hypotheses we get:

* short cuts with uniqueness;
* regularity by the implicit function theorem;
* exact derivatives by the tautological form (thus gaining one order of
  regularity on the arrival time over the leg).

The second part proves the contraction hypotheses and the estimates;
the third supplies the maximum principle and completes `CutTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.CutProof

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix RealArith

section

open Set Filter Ultra
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed

open Ray Matrix
open scoped Real Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

/-! ## Shooting domain -/

def src (z : CutArgs) := unit z.2.1
def dst (z : CutArgs) := unit z.2.2
def len (z : CutArgs) := arc (src z) (dst z)
def baseVec (z : CutArgs) := S3.log (dst z * (src z)⁻¹)

structure Room (z : CutArgs) : Prop where
  left : z.2.1 ≠ 0
  right : z.2.2 ≠ 0
  lt : len z < 2.4

structure Off (z : CutArgs) : Prop extends Room z where
  ne : src z ≠ dst z

lemma val_ne (u : S3) : u.1 ≠ 0 := incl_ne (0,u)

variable {z : CutArgs}

lemma room_iff (t : ℝ) (q y : S3) : Room (t,q.1,y.1) ↔ arc q y < 2.4 := by
  have e : len (t,q.1,y.1) = arc q y := by simp [len, src, dst]
  rw [← e]
  exact ⟨Room.lt, fun h => ⟨val_ne q, val_ne y, h⟩⟩

lemma continuous_unit {x : V 4} (hx : x ≠ 0) : ContinuousAt unit x :=
  Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
    (cd_unit (k := ∞) contDiffAt_id hx).continuousAt

lemma pi26 : 2.6 < π := by
  have h := Real.sin_lt (div_pos Real.pi_pos (by norm_num : (0:ℝ)<6))
  rw [Real.sin_pi_div_six] at h
  linarith

namespace Room

variable (hz : Room z)
include hz

lemma src_cd : ContDiffAt ℝ ∞ (fun y => (src y).1) z :=
  cd_unit contDiffAt_snd.fst hz.left

lemma dst_cd : ContDiffAt ℝ ∞ (fun y => (dst y).1) z :=
  cd_unit contDiffAt_snd.snd hz.right

lemma length : ContinuousAt len z := by
  have hq : ContinuousAt src z := by
    exact (continuous_unit hz.left).comp (x := z) (f := fun y : CutArgs => y.2.1) continuousAt_snd.fst
  have hy : ContinuousAt dst z := by
    exact (continuous_unit hz.right).comp (x := z) (f := fun y : CutArgs => y.2.2) continuousAt_snd.snd
  exact continuous_arc.continuousAt.comp (x := z) (f := fun y => (src y, dst y)) (hq.prodMk hy)

lemma near : ∀ᶠ y in 𝓝 z, Room y := by
  filter_upwards [continuousAt_snd.fst.eventually_ne hz.left,
    continuousAt_snd.snd.eventually_ne hz.right, hz.length.eventually (gt_mem_nhds hz.lt)]
    with y h1 h2 h3
  exact ⟨h1,h2,h3⟩

lemma len_pi : len z < π :=
  hz.lt.trans (lt_trans (by norm_num) pi26)

lemma vec : rad (baseVec z) = len z := S3.rad_log hz.len_pi

end Room

lemma Off.pos (hz : Off z) : 0 < len z := arc_pos hz.ne

lemma Off.base (hz : Off z) : baseVec z ≠ 0 := rad_pos_iff.mp (hz.vec.symm ▸ hz.pos)

lemma Off.near (hz : Off z) : ∀ᶠ y in 𝓝 z, Off y := by
  filter_upwards [hz.toRoom.near, hz.length.eventually_ne hz.pos.ne'] with y h1 h2
  exact ⟨h1, arc_zero_iff.not.mp h2⟩

/-! ## The corrected target -/

/-- Pair: adjusted source vector and unit destination. -/
abbrev Letter := V 4 × V 4

def address (x : Letter) : V 3 :=
  S3.log (unit x.2 * (unit x.1)⁻¹)

structure Clear (x : Letter) : Prop where
  left : x.1 ≠ 0
  right : x.2 ≠ 0
  lt : arc (unit x.1) (unit x.2) < 2.6

variable {x : Letter}

lemma Clear.near (h : Clear x) : ∀ᶠ y in 𝓝 x, Clear y := by
  have h1 := (continuous_unit h.left).comp (x := x) (f := Prod.fst) continuousAt_fst
  have h2 := (continuous_unit h.right).comp (x := x) (f := Prod.snd) continuousAt_snd
  have hc := continuous_arc.continuousAt.comp (x := x)
    (f := fun y : Letter => (unit y.1, unit y.2)) (h1.prodMk h2)
  filter_upwards [continuousAt_fst.eventually_ne h.left, continuousAt_snd.eventually_ne h.right,
    hc.eventually (gt_mem_nhds h.lt)] with y h1 h2 hy
  exact ⟨h1,h2,hy⟩

lemma log_unit (u : S3) (hu : S3.chi u < π) :
    ContDiffAt ℝ ∞ (S3.log ∘ unit) u.1 := by
  have hd : CdAt (flat 4) S3 ∞ unit u.1 :=
    sph.cdAt_iff_incl.mpr (cdAt_flat_iff.mpr (cd_unit contDiffAt_id (val_ne u)))
  have e : unit u.1 = u := by simp
  exact cdAt_flat_iff.mp (CdAt.comp _ (S3.cdAt_log (by rwa [e])) hd)

lemma Clear.cd (h : Clear x) : ContDiffAt ℝ ∞ address x := by
  let p := fun x : Letter => unit x.2 * (unit x.1)⁻¹
  have hx := cd_unit (k := ∞) contDiffAt_fst h.left
  have hy := cd_unit (k := ∞) contDiffAt_snd h.right
  have hq := conjQL.toContinuousLinearMap.contDiff.contDiffAt.comp x hx
  have hp := mulQ_bilin.contDiff.contDiffAt.comp x (hy.prodMk hq)
  have he : address = (S3.log ∘ unit) ∘ (fun x => (p x).1) := by
    funext x; simp [address, p]
  rw [he]
  exact (log_unit (p x) (h.lt.trans pi26)).comp (f := fun x => (p x).1) x hp

def letter (u v : S3) (e : V 4) : Letter := (u.1 - e, v.1)

lemma clear_zero {u v : S3} (h : arc u v < 2.6) : Clear (letter u v 0) := by
  rw [letter, sub_zero]
  exact ⟨val_ne _, val_ne _, by simpa⟩

lemma Room.clear (hz : Room z) : Clear (letter (src z) (dst z) 0) :=
  clear_zero (hz.lt.trans (by norm_num))

lemma address_zero (z : CutArgs) : address (letter (src z) (dst z) 0) = baseVec z := by
  simp [address, letter, baseVec]

lemma Clear.rad (h : Clear x) : rad (address x) < 2.6 :=
  (S3.rad_log (h.lt.trans pi26)).trans_lt h.lt

/-- Projection removes a radius; unit norms recover it. -/
private lemma recover {u p : S3} {e : V 4} {r : ℝ} (he : rad e < 1/2) (hr : 0 ≤ r)
    (hu : r • p.1 + e = u.1) (hp : rad (p.1 + e) = 1) :
    p.1 + e = u.1 := by
  have a := rad_eq_one.mp hp
  have b := u.2
  rw [← hu] at b
  have hc := abs_dotProduct_le p.1 e
  rw [rad_eq_one.mpr p.2, one_mul] at hc
  have ht : 0 < 1 + r + 2 * (p.1 ⬝ᵥ e) := by linarith only [(abs_le.mp hc).1, he, hr]
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    p.2, dotProduct_comm e p.1] at a b
  have hr' : r = 1 := by
    apply mul_right_cancel₀ ht.ne'
    linarith only [a, b]
  rwa [hr', one_smul] at hu

variable {w : V 3}

lemma address_iff {u v p : S3} {e : V 4}
    (hc : Clear (letter u v e)) (hw : rad w ≤ 2.6)
    (hp : p = (S3.exp w)⁻¹ * v) (he : rad e < 1/2)
    (hn : rad (p.1 + e) = 1) :
    address (letter u v e) = w ↔ p.1 + e = u.1 := by
  have ht : arc (unit (u.1 - e)) v < π := by
    simpa only [letter, show unit v.1 = v from by simp] using hc.lt.trans pi26
  simp only [letter, address, show unit v.1 = v from by simp]
  constructor
  · intro h
    have eq : p = unit (u.1 - e) := by
      rw [hp, ← h, S3.exp_log ht, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]
    apply recover he (rad_nonneg (u.1 - e)) _ hn
    rw [eq, unit_val (x := u.1-e) hc.left, rad_smul_dir, sub_add_cancel]
  · intro h
    rw [← h, add_sub_cancel_right, show unit p.1 = p from by simp, hp, _root_.mul_inv_rev,
      inv_inv, mul_inv_cancel_left, S3.log_exp (hw.trans_lt pi26)]

private lemma exp_neg (w : V 3) : S3.exp (-w) = (S3.exp w)⁻¹ := by
  apply S3.ext_xyz_z
  · have e (p : S3) : S3.xyz p⁻¹ = -S3.xyz p := by rw [S3.xyz, S3.val_inv, conjQ, imQ_packQ]; rfl
    rw [e, S3.xyz_exp, S3.xyz_exp, rad_neg, smul_neg]
  · have e (p : S3) : S3.z p⁻¹ = S3.z p := by rw [S3.z, S3.val_inv, conjQ, reQ_packQ]; rfl
    rw [e, S3.z_exp, S3.z_exp, rad_neg]

/-! ## Launch -/

open Classical in
/-- Momentum at target. At duration zero we can use any unit vector. -/
def spike (s : Sense) (w : V 3) : V 3 :=
  if w = 0 then (ofNonempty : S2).1 else s.val • dir w

abbrev Dart := CutArgs × V 3

def mark (s : Sense) (d : Dart) : ℝ := d.1.1 + s.val * rad d.2

def launch (s : Sense) (d : Dart) : Args :=
  (mark s d, d.1.1, (dst d.1).1, spike s d.2)

def slip (s : Sense) (F : Args → Space) (d : Dart) : V 4 :=
  (F (launch s d)).1 - (joint empty .pos (launch s d)).1

def box (s : Sense) (F : Args → Space) (d : Dart) : Letter :=
  letter (src d.1) (dst d.1) (slip s F d)

def aim (s : Sense) (F : Args → Space) : Dart → V 3 :=
  address ∘ box s F

abbrev path (g : Ray.Metric) (τ : ℝ) := leg g τ .pos

variable {g : Ray.Metric} {τ : ℝ} {s : Sense} {d : Dart}

lemma val_cancel (s : Sense) (x : ℝ) : s.val * (s.val * x) = x := by
  rw [← mul_assoc, ← sq, val_sq, one_mul]

lemma spike_rad (s : Sense) (w : V 3) : rad (spike s w) = 1 := by
  unfold spike
  split
  · exact rad_eq_one.mpr (Classical.ofNonempty : S2).2
  · rename_i h
    rw [rad_smul, Sense.abs_val, rad_dir h, one_mul]

lemma spike_ne (s : Sense) (w : V 3) : spike s w ≠ 0 :=
  rad_pos_iff.mp ((spike_rad s w).symm ▸ zero_lt_one)

lemma spike_scale (s : Sense) (w : V 3) : rad w • spike s w = s.val • w := by
  by_cases h : w = 0
  · simp [h]
  · rw [spike, ite_eq_right h, smul_comm, rad_smul_dir]

lemma spike_cd (s : Sense) (hw : w ≠ 0) : ContDiffAt ℝ ∞ (spike s) w :=
  ((contDiffAt_const (c := s.val)).smul (contDiffAt_dir hw)).congr_of_eventuallyEq
    ((eventually_ne_nhds hw).mono fun y hy => by rw [spike, ite_eq_right hy]; rfl)

lemma mark_cd (s : Sense) (h : d.2 ≠ 0) : ContDiffAt ℝ ∞ (mark s) d :=
  contDiffAt_fst.fst.add (contDiffAt_const.mul ((contDiffAt_rad h).comp d contDiffAt_snd))

lemma launch_ok (s : Sense) (d : Dart) : (launch s d).2.2 ∈ valid :=
  ⟨val_ne _, spike_ne _ _⟩

lemma launch_cd (s : Sense) (h : Room d.1) (hw : d.2 ≠ 0) :
    ContDiffAt ℝ ∞ (launch s) d :=
  (mark_cd s hw).prodMk (contDiffAt_fst.fst.prodMk
    ((h.dst_cd.comp d contDiffAt_fst).prodMk ((spike_cd s hw).comp d contDiffAt_snd)))

lemma flown (g : Ray.Metric) (τ : ℝ) (s : Sense) (d : Dart) :
    path g τ (launch s d) =
      pack (flow g .pos (τ+mark s d) (τ+d.1.1) (dst d.1, spike s d.2)) := by
  simp [path, leg, joint, shift, launch, liftFlow_eq, unpack]

section

variable [FlowTheory]

lemma predicted (s : Sense) (d : Dart) :
    joint empty .pos (launch s d) =
      pack ((S3.exp d.2)⁻¹ * dst d.1, spike s d.2) := by
  rw [← leg_empty 0 _ (launch_ok s d)]
  change path empty _ _ = _
  rw [flown, flow_empty _ _ _ (p := (dst d.1, spike s d.2)) (spike_ne _ _)]
  simp only [mark, show Sense.pos.val = 1 from rfl, zero_add, sub_add_cancel_left, one_smul]
  rw [dir_eq (spike_rad ..), neg_smul, mul_smul, spike_scale, smul_smul, ← sq, val_sq,
    one_smul, exp_neg]

lemma slip_zero (hg : Good g) (τ : ℝ) (s : Sense) (z : CutArgs) :
    slip s (path g τ) (z,0) = 0 := by
  rw [slip, predicted, flown]
  simp only [mark, rad_zero, mul_zero, add_zero, S3.exp_zero, inv_one, one_mul]
  rw [hg.flow_self _ _ (p := (dst z, spike s 0)) (spike_ne _ _), sub_self]

lemma aim_zero (hg : Good g) (τ : ℝ) (s : Sense) (z : CutArgs) :
    aim s (path g τ) (z,0) = baseVec z := by
  rw [aim, Function.comp_apply, box, slip_zero hg, address_zero]

end

/-! ## Contraction -/

def disk : Set (V 3) := {w | rad w ≤ 2.6}

lemma disk_zero : 0 ∈ disk := by change rad _ ≤ _; rw [rad_zero]; norm_num

lemma disk_near (h : rad w < 2.6) : disk ∈ 𝓝 w :=
  continuous_rad.continuousAt.eventually (ge_mem_nhds h)

/-- Shooting hypothesis. -/
structure Kit (g : Ray.Metric) (L : ℝ) : Prop where
  good : Good g
  low : 0 ≤ L
  high : L ≤ 1/2
  safe (τ : ℝ) (s : Sense) {z} : Room z → ∀ w ∈ disk,
    Clear (box s (path g τ) (z,w)) ∧ rad (slip s (path g τ) (z,w)) < 1/2
  lip (τ : ℝ) (s : Sense) {z} : Room z → ∀ w ∈ disk, ∀ v ∈ disk,
    ‖aim s (path g τ) (z,w) - aim s (path g τ) (z,v)‖ ≤ L * ‖w - v‖

open Classical in
def dart (g : Ray.Metric) (τ : ℝ) (s : Sense) (z : CutArgs) : V 3 :=
  epsilon fun w => w ∈ disk ∧ aim s (path g τ) (z,w) = w

variable {L : ℝ}

namespace Kit

variable (h : Kit g L) (τ : ℝ) (s : Sense) (hz : Room z)
include h hz

lemma solution :
    dart g τ s z ∈ disk ∧ aim s (path g τ) (z,dart g τ s z) = dart g τ s z := by
  let f (w) := aim s (path g τ) (z,w)
  have hc : IsComplete disk := (isClosed_le continuous_rad continuous_const).isComplete
  have hf : MapsTo f disk disk := fun w hw => (h.safe τ s hz w hw).1.rad.le
  have hl : ContractingWith ⟨L,h.low⟩ (hf.restrict f disk disk) := by
    refine ⟨show L < 1 from h.high.trans_lt (by norm_num), LipschitzWith.of_dist_le_mul ?_⟩
    intro w v
    simp only [Subtype.dist_eq, dist_eq_norm]
    exact h.lip τ s hz w w.2 v v.2
  obtain ⟨w,hw,e,-⟩ := ContractingWith.exists_fixedPoint' hc hf hl disk_zero (edist_ne_top _ _)
  exact Classical.epsilon_spec (p := fun x => x ∈ disk ∧ f x = x) ⟨w,hw,e⟩

lemma disk_lt : rad (dart g τ s z) < 2.6 := by
  obtain ⟨hw,e⟩ := h.solution τ s hz
  rw [← e]
  exact (h.safe τ s hz _ hw).1.rad

lemma unique (hw : w ∈ disk) (e : aim s (path g τ) (z,w) = w) : w = dart g τ s z := by
  obtain ⟨hd,ed⟩ := h.solution τ s hz
  have hl := h.lip τ s hz _ hw _ hd
  rw [e, ed] at hl
  by_contra he
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr he))
    (h.high.trans_lt (by norm_num))).not_ge hl

variable [FlowTheory]

lemma error : ‖dart g τ s z - baseVec z‖ ≤ L * ‖dart g τ s z‖ := by
  obtain ⟨hd,ed⟩ := h.solution τ s hz
  have hl := h.lip τ s hz _ hd _ disk_zero
  rwa [aim_zero h.good, ed, sub_zero] at hl

lemma bound : ‖dart g τ s z‖ ≤ 2 * len z := by
  rw [← hz.vec]
  rarith [h.error τ s hz, norm_le_rad (baseVec z), h.high * norm_nonneg (dart g τ s z),
    norm_le_norm_sub_add (dart g τ s z) (baseVec z)]

lemma nonzero (he : src z ≠ dst z) : dart g τ s z ≠ 0 := by
  intro e
  have hd := (h.solution τ s hz).2
  rw [e, aim_zero h.good] at hd
  exact Off.base ⟨hz, he⟩ hd

lemma hits (hw : w ∈ disk) :
    (path g τ (launch s (z,w))).1 = (src z).1 ↔ w = dart g τ s z := by
  let p := (S3.exp w)⁻¹ * dst z
  obtain ⟨hc, he⟩ := h.safe τ s hz _ hw
  have a : p.1 + slip s (path g τ) (z,w) = (path g τ (launch s (z,w))).1 := by
    rw [slip, predicted]
    exact add_sub_cancel _ _
  rw [← a, ← address_iff (u := src z) (v := dst z) hc hw rfl he]
  · exact ⟨h.unique τ s hz hw, fun e => e.symm ▸ (h.solution τ s hz).2⟩
  · rw [a, flown]
    exact rad_eq_one.mpr (flow _ _ _ _ _).1.2

end Kit

/-! ## Short chords -/

section

variable (g : Ray.Metric) (τ : ℝ) (s : Sense)

/-- Relative arrival time. -/
def when (z : CutArgs) := mark s (z,dart g τ s z)

def eta (z : CutArgs) := spike s (dart g τ s z)

def xi (z : CutArgs) := (path g τ (launch s (z,dart g τ s z))).2

lemma eta_ne (z : CutArgs) : eta g τ s z ≠ 0 := spike_ne _ _

end

namespace Kit

variable (h : Kit g L) (τ : ℝ) (s : Sense) (hz : Room z)
include h hz

lemma short : Short s (τ+z.1) (τ+when g τ s z) := by
  simp only [Short, when, mark, add_sub_add_left_eq_sub, add_sub_cancel_left, val_cancel]
  exact ⟨rad_nonneg _, (h.disk_lt τ s hz).le⟩

variable [FlowTheory]

lemma path_eq :
    path g τ (launch s (z,dart g τ s z)) = ((src z).1, xi g τ s z) :=
  Prod.ext ((h.hits τ s hz (h.solution τ s hz).1).mpr rfl) rfl

lemma join :
    Join g (τ+z.1) (src z) (dst z) (τ+when g τ s z) (xi g τ s z) (eta g τ s z) := by
  suffices Join g (τ+when g τ s z) (dst z) (src z) (τ+z.1) (eta g τ s z) (xi g τ s z) from
    this.symm h.good
  refine ⟨eta_ne _ _ _ _, ?_⟩
  have e := h.path_eq τ s hz
  rw [flown] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  exact Prod.ext (Subtype.ext e1) e2

variable {b : ℝ} {u v : V 3}

lemma classify (hj : Join g (τ+z.1) (src z) (dst z) b u v) (ht : Short s (τ+z.1) b) :
    b = τ + when g τ s z ∧
    (src z ≠ dst z → ∃ c : ℝ, 0 < c ∧ c • u = xi g τ s z ∧ c • v = eta g τ s z) := by
  by_cases eb : b = τ+z.1
  · subst b
    have he := hj.flow
    rw [h.good.flow_self _ _ (p := (src z, u)) hj.ne] at he
    have e : src z = dst z := congrArg Prod.fst he
    have hd : dart g τ s z = 0 := by
      have hb := h.bound τ s hz
      rwa [len, e, arc_self, mul_zero, norm_le_zero_iff] at hb
    exact ⟨by simp [when, mark, hd], fun hn => (hn e).elim⟩
  let c := (rad v)⁻¹
  have hc : 0 < c := inv_pos.mpr (rad_pos_iff.mpr (hj.end_ne h.good))
  let w := (b - (τ+z.1)) • dir v
  have hw : rad w = s.val * (b - (τ+z.1)) := by
    unfold w
    rw [rad_smul, rad_dir (hj.end_ne h.good), mul_one, ht.abs]
  have hb : b = τ + mark s (z,w) := by
    rw [mark, hw, val_cancel, ← add_assoc, add_sub_cancel]
  have hv : spike s w = c • v := by
    have hr : 0 < rad w := by rw [hw, ← ht.abs]; exact abs_pos.mpr (sub_ne_zero.mpr eb)
    change spike s w = dir v
    apply smul_right_injective _ hr.ne'
    dsimp only
    rw [spike_scale, hw, mul_smul]
  have ep : path g τ (launch s (z,w)) = pack (src z, c • u) := by
    rw [flown, ← hb, hv, ((hj.symm h.good).smul h.good hc).flow]
  have e1 := congrArg Prod.fst ep
  have ew := (h.hits τ s hz (hw.trans_le ht.2)).mp e1
  rw [ew] at ep hb hv
  have e2 := congrArg Prod.snd ep
  exact ⟨hb, fun _ => ⟨c,hc,e2.symm,hv.symm⟩⟩

lemma time : arrival g s (τ+z.1) (src z) (dst z) = τ + when g τ s z := by
  let P b := Short s (τ+z.1) b ∧ ∃ u v, Join g (τ+z.1) (src z) (dst z) b u v
  obtain ⟨ht,_,_,hj⟩ := Classical.epsilon_spec
    (show ∃ b, P b from ⟨_, h.short τ s hz, _, _, h.join τ s hz⟩)
  exact (h.classify τ s hz hj ht).1

end Kit

/-! ## Regularity via IFT -/

private lemma contract_ift
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E × F → F} {e : E → F} {x : E} {n : ℕ∞ω} (hn : n ≠ 0)
    (hf : ContDiffAt ℝ n f (x, e x)) (he : f (x, e x) = e x)
    (hl : ∀ᶠ y in 𝓝 (e x), ‖f (x, y) - f (x, e x)‖ ≤ (1/2:ℝ) * ‖y - e x‖)
    (hu : ∀ᶠ z in 𝓝 (x, e x), f z = z.2 → z.2 = e z.1) :
    ContDiffAt ℝ n e x := by
  let R (z : E × F) := z.2 - f z
  have hr : ContDiffAt ℝ n R (x, e x) := contDiffAt_snd.sub hf
  have hd : (fderiv ℝ R (x, e x) ∘L .inr ..).IsInvertible := by
    have hd : DifferentiableAt ℝ (fun y => f (x, y)) (e x) :=
      (hf.differentiableAt hn).comp (e x)
        ((differentiableAt_const x).prodMk differentiableAt_id)
    have h := hd.hasFDerivAt.le_of_lip' (by norm_num) hl
    rw [← fderiv_slice2 (hr.differentiableAt hn)]
    change (fderiv ℝ (fun y => id y - f (x,y)) (e x)).IsInvertible
    rw [fderiv_fun_sub differentiableAt_id hd, fderiv_id]
    exact ⟨.ofUnit (.oneSub _ (h.trans_lt (by norm_num))), rfl⟩
  have hi := hr.contDiffAt_implicitFunction hn hd
  apply hi.congr_of_eventuallyEq
  have ht : Tendsto (fun y => (y, hr.implicitFunction hn hd y)) (𝓝 x) (𝓝 (x,e x)) := by
    have ht := hi.continuousAt
    unfold ContinuousAt at ht
    rw [hr.implicitFunction_apply_self] at ht
    exact tendsto_id.prodMk_nhds ht
  filter_upwards [hr.eventually_apply_implicitFunction hn hd, ht.eventually hu]
    with y hy hu
  rw [show R (x,e x) = 0 from sub_eq_zero.mpr he.symm] at hy
  exact (hu (sub_eq_zero.mp hy).symm).symm

structure Ready (g : Ray.Metric) (τ : ℝ) (s : Sense) (z : CutArgs) (n : ℕ∞ω) : Prop where
  time : ContDiffAt ℝ n (when g τ s) z
  xi : ContDiffAt ℝ n (xi g τ s) z
  eta : ContDiffAt ℝ n (eta g τ s) z

namespace Kit

variable [FlowTheory] (h : Kit g L)
include h

lemma ready {n : ℕ∞ω} (hz : Off z) (hn : n ≠ 0) (le : n ≤ ∞)
    (hp : ContDiffAt ℝ n (path g τ) (launch s (z,dart g τ s z))) :
    Ready g τ s z n := by
  let d : Dart := (z,dart g τ s z)
  obtain ⟨hd,e⟩ := h.solution τ s hz.toRoom
  have hd' : d.2 ≠ 0 := h.nonzero τ s hz.toRoom hz.ne
  have hl := (launch_cd s (d := d) hz.toRoom hd').of_le le
  have hp' := hp.comp d hl
  have hs : ContDiffAt ℝ n (slip s (path g τ)) d :=
    hp'.fst.sub (((cd_empty .pos (launch_ok s d)).of_le le).comp d hl).fst
  have hb : ContDiffAt ℝ n (box s (path g τ)) d :=
    ((hz.src_cd.of_le le).comp d contDiffAt_fst |>.sub hs).prodMk
      ((hz.dst_cd.of_le le).comp d contDiffAt_fst)
  have ha : ContDiffAt ℝ n (aim s (path g τ)) d :=
    ((h.safe τ s hz.toRoom _ hd).1.cd.of_le le).comp d hb
  have hc : ContDiffAt ℝ n (dart g τ s) z := by
    have hn' := disk_near (h.disk_lt τ s hz.toRoom)
    refine contract_ift hn ha e ?_ ?_
    · filter_upwards [hn'] with w hw
      exact (h.lip τ s hz.toRoom _ hw _ hd).trans (mul_le_mul_of_nonneg_right h.high (norm_nonneg _))
    · filter_upwards [continuousAt_fst.eventually hz.near, continuousAt_snd.eventually hn']
        with v hv hw
      exact h.unique τ s hv.toRoom hw
  have hi : ContDiffAt ℝ n (fun y => (y,dart g τ s y)) z := contDiffAt_id.prodMk hc
  have h1 := ((mark_cd s hd').of_le le).comp z hi
  have h2 := (hp'.comp z hi).snd
  have h3 := ((spike_cd s hd').of_le le).comp z hc
  exact ⟨h1,h2,h3⟩

lemma ready_one (τ : ℝ) (s : Sense) (hz : Off z) : Ready g τ s z 1 :=
  h.ready hz one_ne_zero (by simp) (leg_cd h.good _ _ (launch_ok _ _))

lemma continuous (τ : ℝ) (s : Sense) (hz : Room z) : ContinuousAt (when g τ s) z := by
  by_cases he : src z ≠ dst z
  · exact (h.ready_one τ s ⟨hz,he⟩).time.continuousAt
  have ha := arc_zero_iff.mpr (not_not.mp he)
  have hb := h.bound τ s hz
  rw [len, ha, mul_zero, norm_le_zero_iff] at hb
  have hc : ContinuousAt (dart g τ s) z := by
    have ht := (continuousAt_const (y := (2:ℝ))).mul hz.length
    unfold ContinuousAt at ht ⊢
    rw [hb]
    change Tendsto (fun y => 2 * len y) _ (𝓝 (2 * len z)) at ht
    rw [show len z = 0 from ha, mul_zero] at ht
    exact squeeze_zero_norm' (hz.near.mono fun _ hy => h.bound τ s hy) ht
  exact continuousAt_fst.add (continuousAt_const.mul (continuous_rad.continuousAt.comp hc))

end Kit

/-! ## Tautological form and boundary derivatives -/

section

variable [FlowTheory] (hg : Good g) (τ a b : ℝ) {x : Space} (hx : x ∈ valid)
include hg hx

private lemma taut_space (v : Space) :
    tautL (path g τ (a,b,x)) (fderiv ℝ (path g τ) (a,b,x) (0,0,v)) = tautL x v := by
  have d : DifferentiableAt ℝ (path g τ) (a,b,x) :=
    (leg_cd hg τ _ hx).differentiableAt one_ne_zero
  have h := (HasTan.const x v a).prod ((HasTan.const _ _ b).prod (HasTan.id _ _))
  rw [← (h.comp (.of_diff d)).eq]
  exact hg.taut_liftFlow .pos (τ+a) (τ+b) hx v

private lemma taut_end :
    tautL (path g τ (a,b,x)) (fderiv ℝ (path g τ) (a,b,x) (0,1,0)) =
      symbol g .pos (τ+b) (path g τ (a,b,x)) := by
  have d : DifferentiableAt ℝ (path g τ) (a,b,x) :=
    (leg_cd hg τ _ hx).differentiableAt one_ne_zero
  have c := (hasDerivAt_const b a).prodMk ((hasDerivAt_id' b).prodMk (hasDerivAt_const b x))
  have e := (hg.liftFlow_deriv .pos (τ+a) (τ+b) hx.2).comp_const_add τ b
  have h := d.hasFDerivAt.comp_hasDerivAt (f := fun u => (a,u,x)) b c
  rw [h.unique e]
  exact hg.taut_field .pos (τ+b) (hg.liftFlow_valid .pos (τ+a) (τ+b) hx.2)

lemma taut_path (hx' : rad x.1 = 1) (A B : ℝ) (v : Space) :
    tautL (path g τ (a,b,x)) (fderiv ℝ (path g τ) (a,b,x) (A,B,v)) =
      tautL x v - A * symbol g .pos (τ+a) x + B * symbol g .pos (τ+b) (path g τ (a,b,x)) := by
  have en : Ray.normalize x = x := by
    have h := normpos x hx
    rw [hx', one_smul] at h
    exact Prod.ext h rfl
  let f := field g .pos (τ+a) x
  have e : (A,B,v) =
      (A • inlet g τ .pos (a,b,x) + (0,0,v - A • f)) + B • (0,1,(0:Space)) := by
    simp [inlet, tangent, en, hx', f]
  have et : fderiv ℝ (path g τ) (a,b,x) (inlet g τ .pos (a,b,x)) = 0 :=
    transported hg τ _ hx
  have ef : tautL x f = symbol g .pos (τ+a) x := hg.taut_field .pos (τ+a) hx
  rw [e]
  simp only [map_add, map_smul, et, smul_zero, zero_add, taut_space hg τ a b hx,
    taut_end hg τ a b hx, map_sub, ef, smul_eq_mul]

end

private lemma boundary [FlowTheory] (hg : Good g)
    {a b : CutArgs → ℝ} {x y : CutArgs → Space} {w : CutArgs}
    {A B : ℝ} {u v : Space}
    (ha : HasTan z w a A) (hb : HasTan z w b B)
    (hx : HasTan z w x u) (hy : HasTan z w y v)
    (hx₀ : x z ∈ valid) (hy₀ : (y z).1 ≠ 0)
    (he : ∀ᶠ z' in 𝓝 z, path g τ (a z',b z',Ray.normalize (x z')) = Ray.normalize (y z')) :
    symbol g .pos (τ+a z) (x z) * A =
      symbol g .pos (τ+b z) (y z) * B - taut (y z) v + taut (x z) u := by
  have hv : Ray.normalize (x z) ∈ valid := ⟨val_ne _, hx₀.2⟩
  have h' := ha.prod (hb.prod (hx.comp (.of_diff ((cd_normalize (k := 1) hx₀.1).differentiableAt
    one_ne_zero))))
  have dp : DifferentiableAt ℝ (path g τ) (a z,b z,Ray.normalize (x z)) :=
    (leg_cd hg τ .pos hv).differentiableAt one_ne_zero
  have eq := tan_eq (h'.comp (.of_diff dp))
    (hy.comp (.of_diff ((cd_normalize (k := 1) hy₀).differentiableAt one_ne_zero))) he
  have d := taut_path hg τ (a z) (b z) hv (rad_eq_one.mpr (unit _).2) A B
    (fderiv ℝ Ray.normalize (x z) u)
  rw [eq, he.self_of_nhds, tautL_apply, tautL_apply,
    taut_normalize hy₀, taut_normalize hx₀.1] at d
  rw [d]
  simp only [symbol, Ray.normalize, Function.comp_apply, unpack_pack]
  ring

lemma Kit.first [FlowTheory] (h : Kit g L) (τ : ℝ) (s : Sense) (hz : Off z) (w : CutArgs) :
    Ham g .pos (τ+when g τ s z) (dst z, eta g τ s z) * fderiv ℝ (when g τ s) z w =
      Ham g .pos (τ+z.1) (src z, xi g τ s z) * w.1 -
        xi g τ s z ⬝ᵥ coframe z.2.1 w.2.1 + eta g τ s z ⬝ᵥ coframe z.2.2 w.2.2 := by
  obtain ⟨ht,hx,he⟩ := h.ready_one τ s hz
  have i := HasTan.id z w
  have d' := boundary (τ := τ) h.good (.of_diff (ht.differentiableAt one_ne_zero)) i.fst
    (i.snd.snd.prod (.of_diff (he.differentiableAt one_ne_zero)))
    (i.snd.fst.prod (.of_diff (hx.differentiableAt one_ne_zero)))
    ⟨hz.right, eta_ne _ _ _ _⟩ hz.left
    (hz.toRoom.near.mono fun _ h' => h.path_eq τ s h')
  exact d'

/-- Data at an endpoint of a chord: metric, position (can be not unit),
momentum. The derivative formula is smooth in two sets of such data. -/
abbrev Tip := Mat 4 4 × Space

def Sound (p : Tip) : Prop := RootOpen p.1 ∧ p.2 ∈ valid

def energy (p : Tip) : ℝ := Sense.pos.val * hroot p.1 .pos p.2.2

variable {p : Tip}

lemma Sound.cd (h : Sound p) : ContDiffAt ℝ ∞ energy p :=
  contDiffAt_const.mul (h.1.cd_hroot .pos contDiffAt_fst contDiffAt_snd.snd h.2.2)

lemma Sound.pos (h : Sound p) : 0 < energy p := mul_pos zero_lt_one (h.1.hroot_pos _ h.2.2)

def toSource : CutArgs →L[ℝ] Space :=
  ((ContinuousLinearMap.fst ..).comp (.snd ..)).prod 0

def toTarget : CutArgs →L[ℝ] Space :=
  ((ContinuousLinearMap.snd ..).comp (.snd ..)).prod 0

def reading (p : Tip × Tip) : CutArgs →L[ℝ] ℝ :=
  (energy p.2)⁻¹ • (energy p.1 • ContinuousLinearMap.fst ℝ _ _ -
    (tautL p.1.2).comp toSource + (tautL p.2.2).comp toTarget)

def readings (p : Tip × Tip) :=
  (reading p, (energy p.2)⁻¹ • (-p.1.2.2), (energy p.2)⁻¹ • p.2.2.2)

lemma readings_cd {p : Tip × Tip} (hs : Sound p.1) (ht : Sound p.2) :
    ContDiffAt ℝ ∞ readings p := by
  have hb := (ht.cd.comp p contDiffAt_snd).inv ht.pos.ne'
  refine ContDiffAt.prodMk ?_ ((hb.smul contDiffAt_fst.snd.snd.neg).prodMk
    (hb.smul contDiffAt_snd.snd.snd))
  have hs' := (cd_taut (k := ∞) hs.2.1).comp p contDiffAt_fst.snd
  have ht' := (cd_taut (k := ∞) ht.2.1).comp p contDiffAt_snd.snd
  exact hb.smul ((((hs.cd.comp p contDiffAt_fst).smul contDiffAt_const).sub
    (hs'.clm_comp contDiffAt_const)).add (ht'.clm_comp contDiffAt_const))

def tips (g : Ray.Metric) (τ : ℝ) (s : Sense) (z : CutArgs) : Tip × Tip :=
  ((g (τ+z.1,src z), z.2.1, xi g τ s z),
    (g (τ+when g τ s z,dst z), z.2.2, eta g τ s z))

namespace Kit

variable [FlowTheory] (h : Kit g L) (τ : ℝ) (s : Sense)
include h

lemma sound_src (hz : Room z) : Sound (tips g τ s z).1 :=
  ⟨(h.good.reg _).base, hz.left, (h.join τ s hz).ne⟩

omit [FlowTheory] in
lemma sound_dst (hz : Room z) : Sound (tips g τ s z).2 :=
  ⟨(h.good.reg _).base, hz.right, eta_ne _ _ _ _⟩

lemma derivative (hz : Off z) : fderiv ℝ (when g τ s) z = reading (tips g τ s z) := by
  apply ContinuousLinearMap.ext
  intro w
  have he := h.first τ s hz w
  have hp := (h.sound_dst τ s hz.toRoom).pos
  exact (eq_inv_mul_iff_mul_eq₀ hp.ne').mpr he

lemma boost {n : ℕ} (hn : n ≤ 2) (hz : Off z) (hr : Ready g τ s z n) :
    ContDiffAt ℝ (n+1) (when g τ s) z := by
  have hg (x : ℝ × V 4) (hx : x.2 ≠ 0) : ContDiffAt ℝ n (lift g) x :=
    (h.good.cd x hx).of_le (by exact_mod_cast hn)
  have hc : ContDiffAt ℝ n (tips g τ s) z := by
    have ha := hg (τ+z.1,z.2.1) hz.left
    have hb := hg (τ+when g τ s z,z.2.2) hz.right
    exact ((ha.comp (f := fun y => (τ+y.1,y.2.1)) z
      ((contDiffAt_const.add contDiffAt_fst).prodMk contDiffAt_snd.fst)).prodMk
      (contDiffAt_snd.fst.prodMk hr.xi)).prodMk
      ((hb.comp (f := fun y => (τ+when g τ s y,y.2.2)) z
        ((contDiffAt_const.add hr.time).prodMk contDiffAt_snd.snd)).prodMk
        (contDiffAt_snd.snd.prodMk hr.eta))
  have hf := (readings_cd (h.sound_src τ s hz.toRoom) (h.sound_dst τ s hz.toRoom)).fst
  refine contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨fun y => reading (tips g τ s y), ⟨_, hz.near, fun y hy => ?_⟩,
     (hf.of_le (WithTop.coe_le_coe.mpr le_top)).comp z hc⟩
  dsimp only
  rw [← h.derivative τ s hy]
  exact ((h.ready_one τ s hy).time.differentiableAt one_ne_zero).hasFDerivAt

lemma cd_two (hz : Off z) : ContDiffAt ℝ 2 (when g τ s) z :=
  h.boost τ s (by decide : 1 ≤ 2) hz (h.ready_one τ s hz)

lemma moment {u v : V 3} (hz : Off z)
    (hj : Join g (τ+z.1) (src z) (dst z) (τ+when g τ s z) u v) (w : CutArgs) :
    Ham g .pos (τ+when g τ s z) (dst z, v) * fderiv ℝ (when g τ s) z w =
      Ham g .pos (τ+z.1) (src z, u) * w.1 -
        u ⬝ᵥ coframe z.2.1 w.2.1 + v ⬝ᵥ coframe z.2.2 w.2.2 := by
  obtain ⟨c,hc,hu,hv⟩ := (h.classify τ s hz.toRoom hj (h.short τ s hz.toRoom)).2 hz.ne
  have e := h.first τ s hz w
  rw [← hu, ← hv, Ham_smul _ _ _ (src z,u) hc.le, Ham_smul _ _ _ (dst z,v) hc.le,
    smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_assoc c, mul_assoc c,
    ← mul_sub, ← mul_add] at e
  exact mul_left_cancel₀ hc.ne' e

lemma germ (hz : Room z) :
    liftArrival g s =ᶠ[𝓝 z] when g 0 s := by
  filter_upwards [hz.near] with y hy
  simpa only [zero_add] using! h.time 0 s hy

omit [FlowTheory] h in
lemma radial {n : ℕ} (hn : n ≤ 4) (v : V n) : rad v ≤ 2 * ‖v‖ := by
  have hn' : (n:ℝ) ≤ 4 := by exact_mod_cast hn
  exact (rad_le v).trans (mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_sqrt hn').trans (by rw [Real.sqrt_le_iff]; norm_num)) (norm_nonneg _))

lemma duration (hz : Room z) :
    |when g τ s z - (z.1 + s.val * len z)| ≤ (4 * L) * len z := by
  simp only [when, mark, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, Sense.abs_val, one_mul,
    ← hz.vec]
  refine (abs_rad_sub_rad_le ..).trans ((radial (by decide) _).trans ?_)
  rw [hz.vec]
  rarith [h.error τ s hz, h.bound τ s hz * h.low]

end Kit

section

variable [FlowTheory] (τ : ℝ) (s : Sense)

lemma slip_empty (d : Dart) : slip s (path empty τ) d = 0 := by
  simp [slip, path, leg_empty τ .pos (launch_ok s d)]

lemma aim_empty (d : Dart) : aim s (path empty τ) d = baseVec d.1 := by
  simp only [aim, Function.comp_apply, box, slip_empty, address_zero]

lemma empty_kit : Kit empty 0 where
  good := empty_good
  low := le_rfl
  high := by norm_num
  safe τ s _ hz w _ := by
    rw [box, slip_empty]
    exact ⟨hz.clear, by rw [rad_zero]; norm_num⟩
  lip τ s _ _ w _ v _ := by simp [aim_empty]

lemma dart_empty (hz : Room z) : dart empty τ s z = baseVec z :=
  ((empty_kit.solution τ s hz).2).symm.trans (aim_empty ..)

lemma when_empty (hz : Room z) : when empty τ s z = z.1 + s.val * len z := by
  rw [when, mark, dart_empty τ s hz, hz.vec]

lemma xi_empty (z : CutArgs) : xi empty τ s z = eta empty τ s z := by
  rw [xi, path, leg_empty _ _ (launch_ok _ _), predicted]
  rfl

lemma eta_empty (hz : Off z) :
    eta empty τ s z = s.val • heading (src z) (dst z) := by
  rw [eta, dart_empty τ s hz.toRoom, spike, ite_eq_right hz.base]; rfl

lemma readings_empty (hz : Off z) :
    (readings (tips empty τ s z)).2 =
      (-(s.val • heading (src z) (dst z)), s.val • heading (src z) (dst z)) := by
  have he : energy (tips empty τ s z).2 = 1 := by
    change (1:ℝ) * hroot ESU.eta .pos (spike s _) = 1
    rw [hroot_eta, spike_rad, one_mul]
  simp only [readings, he, inv_one, one_smul]
  simp only [tips, xi_empty, eta_empty τ s hz]

lemma error_germ {g : Ray.Metric} {L : ℝ} (h : Kit g L) (hz : Room z) :
    liftError g s =ᶠ[𝓝 z] when g 0 s - when empty 0 s := by
  filter_upwards [h.germ s hz, hz.near] with y he hy
  rw [liftError, he, Pi.sub_apply, when_empty _ _ hy]; rfl

end

/-- Readouts in terms of the cut. -/
private def senses (g : Ray.Metric) (s : Sense) (t : ℝ) (q y : S3) :=
  (fderiv ℝ (liftArrival g s) (t,q.1,y.1), dSource g s t q y, dTarget g s t q y)

lemma reading_apply (p : Tip × Tip) (a : ℝ) (b c : V 4) :
    reading p (a,b,c) = (energy p.2)⁻¹ * (energy p.1 * a -
      p.1.2.2 ⬝ᵥ coframe p.1.2.1 b + p.2.2.2 ⬝ᵥ coframe p.2.2.1 c) := rfl

private lemma senses_eq {t : ℝ} {q y : S3} {p : Tip × Tip}
    (hd : DifferentiableAt ℝ (liftArrival g s) (t,q.1,y.1))
    (he : fderiv ℝ (liftArrival g s) (t,q.1,y.1) = reading p)
    (hq : p.1.2.1 = q.1) (hy : p.2.2.1 = y.1) :
    senses g s t q y = readings p := by
  unfold senses readings
  refine Prod.ext he (Prod.ext ?_ ?_)
  · change dSource g s t q y = (energy p.2)⁻¹ • _
    funext i
    let b := frame q.1 (Pi.single i 1)
    have h := (HasTan.const q.1 b t).prod ((HasTan.id _ _).prod (HasTan.const _ _ y.1))
    rw [dSource, frameGrad, liftArrival_source,
      (h.comp (g := liftArrival g s) ⟨hd,rfl⟩).eq, he, reading_apply, hq]
    simp [b, coframe_zero, coframe_frame (val_ne q)]
  · change dTarget g s t q y = (energy p.2)⁻¹ • _
    funext i
    let b := frame y.1 (Pi.single i 1)
    have h := (HasTan.const y.1 b t).prod ((HasTan.const _ _ q.1).prod (HasTan.id _ _))
    rw [dTarget, frameGrad, liftArrival_target,
      (h.comp (g := liftArrival g s) ⟨hd,rfl⟩).eq, he, reading_apply, hy]
    simp [b, coframe_zero, coframe_frame (val_ne y)]

namespace Kit

variable [FlowTheory] (h : Kit g L) (s : Sense) (t : ℝ) {q y : S3}
include h

lemma readings_error (hz : Off (t,q.1,y.1)) :
    readings (tips g 0 s (t,q.1,y.1)) - readings (tips empty 0 s (t,q.1,y.1)) =
      (fderiv ℝ (liftError g s) (t,q.1,y.1),
        dSource g s t q y + s.val • heading q y, dTarget g s t q y - s.val • heading q y) := by
  have dg := (h.ready_one 0 s hz).time.differentiableAt one_ne_zero
  apply Prod.ext
  · dsimp only [readings, Prod.fst_sub]
    rw [(error_germ s h hz.toRoom).fderiv_eq,
      fderiv_sub dg ((empty_kit.ready_one 0 s hz).time.differentiableAt one_ne_zero),
      h.derivative 0 s hz, empty_kit.derivative 0 s hz]
  · have e := h.germ s hz.toRoom
    rw [Prod.snd_sub, readings_empty 0 s hz,
      ← senses_eq (dg.congr_of_eventuallyEq e) (e.fderiv_eq.trans (h.derivative 0 s hz)) rfl rfl]
    simp [src, dst, senses, Prod.mk_sub_mk]

/-- Packaging. -/
lemma cut (hz : Room (t,q.1,y.1)) {E : ℝ} (he : 4 * L ≤ E)
    (hr : Off (t,q.1,y.1) →
      ‖readings (tips g 0 s (t,q.1,y.1)) - readings (tips empty 0 s (t,q.1,y.1))‖ ≤ E) :
    Cut g s t q y E := by
  have ne (hn : q ≠ y) : Off (t,q.1,y.1) := ⟨hz, by simpa [src,dst]⟩
  have a := h.time 0 s hz
  have sh := h.short 0 s hz
  have j := h.join 0 s hz
  simp [src, dst] at a sh j
  rw [← a] at sh j
  have b (hn : q ≠ y) :=
    (congrArg norm (h.readings_error s t (ne hn))).symm.trans_le (hr (ne hn))
  simp only [Prod.norm_def, max_le_iff] at b
  refine ⟨sh, ⟨_,_,j⟩, ?_,
    (h.continuous 0 s hz).congr (h.germ s hz).symm,
    fun hn => (h.cd_two 0 s (ne hn)).congr_of_eventuallyEq (h.germ s hz),
    ?_, ?_, fun hn => (b hn).2.1, fun hn => (b hn).2.2, fun hn => (b hn).1⟩
  · intro b u v hj ht
    have p := h.classify 0 s hz (b := b) (u := u) (v := v)
    simp [src, dst, ← a] at p
    exact (p hj ht).1
  · intro ξ η hn hj u v w
    rw [(h.germ s hz).fderiv_eq]
    have p := h.moment 0 s (ne hn) (u := ξ) (v := η)
    simp [src, dst, ← a] at p
    exact p hj u v w
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right he (arc_nonneg ..))
    simpa [len, src, dst, ← a] using h.duration 0 s hz

end Kit

lemma cut_empty [FlowTheory] (s : Sense) (t : ℝ) {q y : S3} (h : arc q y < 2.4) :
    Cut empty s t q y 0 :=
  empty_kit.cut s t ((room_iff ..).mpr h) (by simp) (by simp)

end

/-!
# Estimates and higher jets

We justify the shooting hypothesis and prove the cut estimates.
Uniformity as the chord becomes short uses duration-weighted Lipschitz
control on varying the direction, and the exact covector formulas.

Away from short chords, we have C² estimates (still requiring only
two derivatives of the metric) and in the transverse case (source away
from the mirror, smooth mirror halves) we get all the higher regularity
of `CutGerm`. The side germs come from solving for the dart with a
side continuation of the leg flow.

Here we use ultrafilter arguments to obtain uniform constants.
-/

section
open scoped Ultra.Auction

open Set Filter Ultra
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed

open Ray Matrix
open scoped Real Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

/-! ## Short-chord control -/

lemma spike_lip (s : Sense) (w v : V 3) :
    rad w * ‖spike s w - spike s v‖ ≤ 3 * ‖w - v‖ := by
  have e : rad w • (spike s w - spike s v) =
      s.val • (w - v) - (rad w - rad v) • spike s v := by
    rw [smul_sub, sub_smul, spike_scale, spike_scale, smul_sub]; abel
  have hb := (norm_le_rad _).trans (spike_rad s v).le
  have h := norm_sub_le (s.val • (w - v)) ((rad w - rad v) • spike s v)
  rw [← e, norm_smul, Real.norm_of_nonneg (rad_nonneg _),
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Sense.abs_val] at h
  have ha := mul_le_mul ((abs_rad_sub_rad_le w v).trans (Kit.radial (by decide) _))
    hb (norm_nonneg _) (by positivity)
  rarith [ha, h]

def miss (g : Ray.Metric) (τ : ℝ) (s : Sense) (d : Dart) : Space :=
  path g τ (launch s d) - joint empty .pos (launch s d)

section

variable {g : Ray.Metric} (τ : ℝ) (s : Sense) (z : CutArgs)

private def headTime (τ : ℝ) (s : Sense) (z : CutArgs) (w : V 3) := τ + mark s (z,w)

private def headPoint (s : Sense) (z : CutArgs) (w : V 3) := ((dst z).1, spike s w)

private lemma gap (w : V 3) :
    |τ+z.1 - headTime τ s z w| = rad w := by
  simp only [headTime, mark, add_sub_add_left_eq_sub, sub_add_cancel_left, abs_neg,
    abs_mul, Sense.abs_val, one_mul, abs_of_nonneg (rad_nonneg _)]

private lemma band_head (w : V 3) : band 1 1 (headPoint s z w) :=
  band_pack (p := (dst z, spike s w)) (spike_rad ..)

private lemma legs_head {w : V 3} (hw : w ∈ disk) (v : V 3) :
    (headTime τ s z w, τ+z.1, headPoint s z v) ∈ legs 2.6 1 1 :=
  ⟨(gap τ s z w).trans_le hw, band_head ..⟩

variable [FlowTheory]

private lemma miss_eq (w : V 3) :
    miss g τ s (z,w) = (joint g .pos - joint empty .pos)
      (headTime τ s z w, τ+z.1, headPoint s z w) := by
  rw [miss, ← leg_empty τ .pos (launch_ok _ _)]
  rfl

variable {C δ : ℝ} (h : Estimates g 1 2.6 1 1 C δ)
include h

lemma miss_bound {w : V 3} (hw : w ∈ disk) : ‖miss g τ s (z,w)‖ ≤ δ := by
  rw [miss_eq]
  exact (h.flow_err .pos).norm (legs_head τ s z hw _)

lemma miss_lip (hg : Good g) {w v : V 3} (hw : w ∈ disk) (hv : v ∈ disk) :
    ‖miss g τ s (z,w) - miss g τ s (z,v)‖ ≤ 5 * δ * ‖w - v‖ := by
  let f := joint g .pos - joint empty .pos
  have hδ := (norm_nonneg _).trans (miss_bound τ s z h hw)
  rw [miss_eq, miss_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (f (headTime τ s z w, τ+z.1, headPoint s z v)) _).trans ?_
  refine (add_le_add (h.chord_lip hg zero_lt_one .pos ((gap τ s z w).trans_le hw)
    (band_head s z w) (band_head s z v))
    ((h.flow_err .pos).lip (legs_head τ s z hw v) (legs_head τ s z hv v))).trans ?_
  have ep : ‖headPoint s z w - headPoint s z v‖ = ‖spike s w - spike s v‖ := by
    rw [Prod.norm_def]
    simp [headPoint]
  have et (p : ℝ × Space) :
      ‖(headTime τ s z w, p) - (headTime τ s z v, p)‖ = |rad w - rad v| := by
    rw [Prod.norm_def]
    change max |headTime .. - headTime ..| ‖p-p‖ = _
    simp only [headTime, mark, sub_self, norm_zero, max_eq_left (abs_nonneg (_:ℝ)),
      add_sub_add_left_eq_sub, ← mul_sub, abs_mul, Sense.abs_val, one_mul]
  rw [ep, gap, et]
  rarith [hδ * spike_lip s w v, hδ * (abs_rad_sub_rad_le w v).trans (Kit.radial (by decide) _)]

end

section

variable [FlowTheory] {g : Ray.Metric} {L ε C δ : ℝ}
    (k : Kit g L) (τ : ℝ) (s : Sense) {z : CutArgs} (hz : Room z)
include k hz

lemma eta_close :
    ‖eta g τ s z - eta empty τ s z‖ ≤ 3 * L := by
  rw [eta, eta, dart_empty τ s hz]
  let w := dart g τ s z
  have he : ‖w - baseVec z‖ ≤ L * rad w :=
    (k.error τ s hz).trans (mul_le_mul_of_nonneg_left (norm_le_rad _) k.low)
  rcases (rad_nonneg w).eq_or_lt with h|h
  · rw [← h, mul_zero, norm_le_zero_iff, sub_eq_zero] at he
    rw [← he, sub_self, norm_zero]
    exact mul_nonneg (by norm_num) k.low
  · apply le_of_mul_le_mul_left _ h
    exact (spike_lip s w _).trans (by linarith only [he])

lemma tips_close (h : Estimates g 1 2.6 1 1 C δ) (hg : Small g 2 ε) :
    ‖tips g τ s z - tips empty τ s z‖ ≤ ε + (δ + 3 * L) := by
  let w := dart g τ s z
  have he := eta_close k τ s hz
  have hb : ‖miss g τ s (z,w)‖ ≤ δ := miss_bound τ s z h (k.solution τ s hz).1
  have hn : 0 ≤ δ := (norm_nonneg _).trans hb
  have hx : ‖xi g τ s z - xi empty τ s z‖ ≤ δ + 3 * L := by
    rw [xi_empty]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (eta g τ s z) _).trans (add_le_add ?_ he)
    rw [miss, predicted] at hb
    exact (norm_snd_le _).trans hb
  have tip (p : ESU) (x : V 4) (a b : V 3) (ha : ‖a-b‖ ≤ δ + 3 * L) :
      ‖((g p,x,a) : Tip) - (ESU.eta,x,b)‖ ≤ ε + (δ + 3 * L) := by
    have ha' := (norm_nonneg _).trans ha
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_le_iff, sub_self, norm_zero]
    exact ⟨(small_value hg p).trans (le_add_of_nonneg_right ha'),
      add_nonneg (small_nonneg hg) ha', ha.trans (le_add_of_nonneg_left (small_nonneg hg))⟩
  rw [Prod.norm_def]
  exact max_le (tip _ _ _ _ hx) (tip _ _ _ _ (he.trans (le_add_of_nonneg_left hn)))

end

/-! ## Uniformity -/

lemma absorb {x y C : Hy ℝ} (h : x ≲[Budget.base] y) (hy : Ev (0 ≤ y)) (hc : Near atTop C) :
    Ev (x ≤ C * y) := by
  obtain ⟨D, -, he⟩ := Budget.bound_base.mp h
  filter_upwards [he, hy, hc.mem (eventually_ge_atTop D)] with i he hy hc
  rw [abs_of_nonneg hy] at he
  exact (le_abs_self _).trans (he.trans (mul_le_mul_of_nonneg_right hc hy))

lemma local_lip {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} {u v : Hy E} (hf : ContDiffAt ℝ 1 f x)
    (hu : Near (𝓝 x) u) (hv : Near (𝓝 x) v) :
    ‖f u - f v‖ ≲[Budget.base] ‖u - v‖ := by
  obtain ⟨K, _, hs, h⟩ := hf.exists_lipschitzOnWith
  have he := ((hu.mem hs).and (hv.mem hs)).mono fun h' => h.norm_sub_le h'.1 h'.2
  aprice [he]

lemma near_val {u : S3} {v : Hy S3} (h : Near (𝓝 u) v) : Near (𝓝 u.1) v.1 :=
  h.map_nhds continuous_subtype_val.continuousAt

lemma near_arc {u v : S3} {x y : Hy S3} (hx : Near (𝓝 u) x) (hy : Near (𝓝 v) y) :
    Near (𝓝 (arc u v)) (arc x y) :=
  (hx.prodMk hy).map_nhds continuous_arc.continuousAt

variable {r : Rate} {g : Hy Ray.Metric}

section

variable [FlowTheory] [ShortTheory]

namespace Media

variable (h : Media r 1 1 g) (τ : Hy ℝ) (s : Sense)
include h

lemma slip_small (z : Hy CutArgs) (w : Hy (V 3)) (hw : Ev (w ∈ disk)) :
    Near (𝓝 0) (slip s (path g τ) (z,w)) := by
  obtain ⟨C, -, he⟩ := h.estimates 2.6 1 1 zero_lt_one
  have ht : Ev (‖slip s (path g τ) (z,w)‖ ≤ C*r.ε) := by
    filter_upwards [he, hw] with i he hw
    exact (norm_fst_le (miss g τ s (z,w))).trans (miss_bound τ s z he hw)
  apply near_of_tiny (b := Budget.base) (.const _)
  simp only [sub_zero]
  aprice [ht, r.small]

lemma box_near {z : Hy CutArgs} {u v : S3} (hu : Near (𝓝 u) (src z))
    (hv : Near (𝓝 v) (dst z)) (w : Hy (V 3)) (hw : Ev (w ∈ disk)) :
    Near (𝓝 (letter u v 0)) (box s (path g τ) (z,w)) :=
  ((near_val hu).sub (h.slip_small τ s z w hw)).prodMk (near_val hv)

omit [FlowTheory] [ShortTheory] h in
private lemma src_dst {z : Hy CutArgs} (hz : Ev (Room z)) :
    ∃ u v, Near (𝓝 u) (src z) ∧ Near (𝓝 v) (dst z) ∧ Clear (letter u v 0) := by
  obtain ⟨u,hu⟩ := exists_near_of_compactSpace (src z)
  obtain ⟨v,hv⟩ := exists_near_of_compactSpace (dst z)
  have ht : arc u v ≤ 2.4 :=
    (near_arc hu hv).le (.const _) (hz.mono fun h => h.lt.le)
  exact ⟨u,v,hu,hv, clear_zero (ht.trans_lt (by norm_num))⟩

lemma safe {z : Hy CutArgs} (hz : Ev (Room z)) (w : Hy (V 3)) (hw : Ev (w ∈ disk)) :
    Ev (Clear (box s (path g τ) (z,w)) ∧ rad (slip s (path g τ) (z,w)) < 1/2) := by
  obtain ⟨_,_,hu,hv,hc⟩ := src_dst hz
  exact ((h.box_near τ s hu hv w hw).mem hc.near).and
    (((h.slip_small τ s z w hw).map_nhds continuous_rad.continuousAt).mem
      (gt_mem_nhds (by rw [rad_zero]; norm_num)))

lemma lip {z : Hy CutArgs} (hz : Ev (Room z))
    {w v : Hy (V 3)} (hw : Ev (w ∈ disk)) (hv : Ev (v ∈ disk)) :
    ‖aim s (path g τ) (z,w) - aim s (path g τ) (z,v)‖ ≲[Budget.base] r.ε * ‖w - v‖ := by
  obtain ⟨_,_,ha,hb,hc⟩ := src_dst hz
  refine (local_lip (hc.cd.of_le (by simp)) (h.box_near τ s ha hb w hw)
    (h.box_near τ s ha hb v hv)).trans ?_
  obtain ⟨C, -, he⟩ := h.estimates 2.6 1 1 zero_lt_one
  have hl : Ev (‖box s (path g τ) (z,w) - box s (path g τ) (z,v)‖ ≤
      5 * (C * r.ε) * ‖w - v‖) := by
    filter_upwards [hw, hv, he, h.good] with i hw hv he hg
    have e := (norm_fst_le _).trans (miss_lip τ s z he hg hw hv)
    simp only [box, letter, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
      max_eq_left (norm_nonneg _), sub_sub_sub_cancel_left]
    rw [norm_sub_rev]
    exact e
  aprice [hl]

lemma kit : ∃ C : ℝ, 0 < C ∧ Ev (Kit g (C*r.ε)) := by
  have hs : Ev (∀ τ s z, Room z → ∀ w ∈ disk,
      Clear (box s (path g τ) (z,w)) ∧ rad (slip s (path g τ) (z,w)) < 1/2) :=
    ev_forall.mpr fun τ => ev_sense fun s => ev_forall.mpr fun _ => ev_imp.mpr fun hz =>
      ev_forall.mpr fun w => ev_imp.mpr fun hw => h.safe τ s hz w hw
  let P : Hy (ℝ → Prop) := fun C => ∀ τ s z, Room z → ∀ w ∈ disk, ∀ v ∈ disk,
      ‖aim s (path g τ) (z,w) - aim s (path g τ) (z,v)‖ ≤ (C*r.ε) * ‖w-v‖
  have hp (C : Hy ℝ) (hc : Near atTop C) : Ev (P C) := by
    refine ev_forall.mpr fun τ => ev_sense fun s => ev_forall.mpr fun _ => ev_imp.mpr fun hz =>
      ev_forall.mpr fun _ => ev_imp.mpr fun hw => ev_forall.mpr fun _ => ev_imp.mpr fun hv => ?_
    simp only [mul_assoc]
    exact absorb (h.lip τ s hz hw hv) (r.nn.mono fun h => mul_nonneg h (norm_nonneg _)) hc
  obtain ⟨C,hc,hp⟩ := large P hp
  refine ⟨C,hc,?_⟩
  have ht : Ev (C*r.ε ≤ 1/2) := by aprice [r.small]
  filter_upwards [h.good, r.nn, ht, hs, hp] with i hg hn ht hs hp
  exact ⟨hg, mul_nonneg hc.le hn, ht, fun _ _ => hs _ _ _, fun _ _ => hp _ _ _⟩

omit [ShortTheory] h in
private lemma tip_limit (t : Hy ℝ) (q y : Hy S3) :
    ∃ p : Tip × Tip, Sound p.1 ∧ Sound p.2 ∧
      Near (𝓝 p) (tips empty τ s (t,q.1,y.1)) := by
  obtain ⟨u,hu⟩ := exists_near_of_compactSpace q
  obtain ⟨v,hv⟩ := exists_near_of_compactSpace y
  have he : Ev (rad (eta empty τ s (t,q.1,y.1)) = 1) := .of_forall (spike_rad ..)
  obtain ⟨w,hw⟩ := exists_near_of_norm_le
    (he.mono fun h => (norm_le_rad _).trans h.le)
  have hne : w ≠ 0 := rad_pos_iff.mp ((hw.map_nhds continuous_rad.continuousAt).eq_of_const he
    |>.symm ▸ zero_lt_one)
  have good : RootOpen ESU.eta := (empty_good.reg (0,u)).base
  refine ⟨((ESU.eta,u.1,w), (ESU.eta,v.1,w)),
    ⟨good,val_ne _,hne⟩, ⟨good,val_ne _,hne⟩, ?_⟩
  simp only [tips, xi_empty, empty]
  exact ((Near.const _).prodMk ((near_val hu).prodMk hw)).prodMk
    ((Near.const _).prodMk ((near_val hv).prodMk hw))

lemma readings_close {q y : Hy S3} {t : Hy ℝ} (hz : Ev (Room (t,q.1,y.1))) :
    ‖readings (tips g τ s (t,q.1,y.1)) - readings (tips empty τ s (t,q.1,y.1))‖ ≲[Budget.base] r.ε := by
  obtain ⟨D,-,hk⟩ := h.kit
  obtain ⟨C,-,he⟩ := h.estimates 2.6 1 1 zero_lt_one
  have ha : ‖tips g τ s (t,q.1,y.1) - tips empty τ s (t,q.1,y.1)‖ ≲[Budget.base] r.ε := by
    refine Budget.Bound.trans (y := r.ε + (C*r.ε + 3*(D*r.ε)))
      (.of_le (.of_forall (norm_nonneg _)) ?_) (by aprice [])
    filter_upwards [hk, hz, he, h.small] with i hk hz he hs
    exact tips_close hk τ s hz he hs
  obtain ⟨p,hp,hp',ht⟩ := tip_limit τ s t q y
  exact (local_lip ((readings_cd hp hp').of_le (by simp))
    (near_of_tiny ht (ha.trans_strict r.small)) ht).trans ha

lemma cut {q y : Hy S3} (t : Hy ℝ) (ht : Ev (arc q y ≤ 2.3)) {C : Hy ℝ} (hc : Near atTop C) :
    Ev (Cut g s t q y (C*r.ε)) := by
  obtain ⟨D,-,hk⟩ := h.kit
  have hz := ht.mono fun h => (room_iff t q y).mpr (h.trans_lt (by norm_num))
  filter_upwards [hk, hz, absorb (h.readings_close 0 s hz) r.nn hc,
    hc.mem (eventually_ge_atTop (4*D)), r.nn] with i hk hz he hc hn
  refine hk.cut s t hz ?_ (fun _ => he)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc hn

end Media

end

/-- Testing estimates at sufficiently small radius. -/
lemma test (P : Ray.Metric → ℝ → ℝ → Prop)
    (h : ∀ (r : Rate) (g : Hy Ray.Metric), Media r 1 1 g →
      ∀ C : Hy ℝ, Near atTop C → Ev (P g r.ε C)) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ {g ε}, Mild g ε → ε ≤ ρ → P g ε C := by
  obtain ⟨r₀,hρ⟩ := rate_exists (· > 0) fun _ hp => .of_forall hp
  obtain ⟨C,hc⟩ := exists_near (atTop : Filter ℝ)
  have e : Ev (∀ g ε, Mild g ε → ε ≤ r₀.ε → P g ε C) := by
    refine ev_forall.mpr fun g => ev_forall.mpr fun ε =>
      ev_imp.mpr fun hm => ev_imp.mpr fun le => ?_
    have hn : Ev (0 ≤ ε) := hm.mono fun m => small_nonneg m.small
    let r : Rate := ⟨ε, hn, (Budget.Bound.of_le hn le).trans_strict r₀.small⟩
    exact h r g (.mild (hm.mono fun m => m.good) (hm.mono fun m => m.small)) C hc
  obtain ⟨i,hρ,hc,e⟩ := (hρ.and ((hc.mem (eventually_gt_atTop 0)).and e)).exists_point
  exact ⟨_,_,hρ,hc,e _ _⟩

lemma precise [FlowTheory] [ShortTheory] :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ {g ε}, Mild g ε → ε ≤ ρ →
      ∀ s t q y, arc q y ≤ 2.3 → Cut g s t q y (C*ε) :=
  test (fun g ε C => ∀ s t q y, arc q y ≤ 2.3 → Cut g s t q y (C*ε)) fun _ _ h _ hc =>
    ev_sense fun s => ev_forall.mpr fun t => ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
      ev_imp.mpr fun ha => h.cut s t ha hc

/-! ## Estimates away from the pole -/

lemma path_zero : path empty 0 = joint empty .pos := by
  funext x
  simp [path, leg, shift]

def center (s : Sense) (z : CutArgs) : Dart := (z,dart empty 0 s z)

variable {k : ℕ} {n : ℕ∞} {s : Sense} {z : CutArgs}

section

variable [FlowTheory]

lemma center_ne (s : Sense) (hz : Off z) : (center s z).2 ≠ 0 :=
  empty_kit.nonzero 0 s hz.toRoom hz.ne

lemma center_near (s : Sense) (hz : Off z) :
    ∀ᶠ d in 𝓝 (center s z), Room d.1 ∧ d.2 ≠ 0 :=
  (continuousAt_fst.eventually hz.toRoom.near).and
    (continuousAt_snd.eventually_ne (center_ne s hz))

lemma launch_near (s : Sense) (hz : Off z) :
    ∀ᶠ d in 𝓝 (center s z), ContDiffAt ℝ ∞ (launch s) d :=
  (center_near s hz).mono fun _ h => launch_cd s h.1 h.2

private lemma aim_tune (hz : Off z) {F : Hy (Args → Space)}
    (hf : Tune r k n (launch s (center s z)) (path empty 0) F) :
    Tune r k n (center s z) (aim s (path empty 0)) (aim s F) := by
  have hl : Tune r k n (center s z) (launch s) (launch s) :=
    .standard_at (launch_near s hz)
  have hs : Tune r k n (center s z) (slip s (path empty 0)) (slip s F) := by
    have ht := hl.post (joint empty .pos)
      ((continuousAt_snd.snd.eventually (valid_near (launch_ok _ _))).mono
        fun _ h => cd_empty _ h)
    exact ((hl.thenDo hf).map _ contDiff_fst).sub (ht.map _ contDiff_fst)
  have hq : ∀ᶠ d in 𝓝 (center s z), ContDiffAt ℝ ∞ (fun d => (src d.1).1) d :=
    (center_near s hz).mono fun d h => h.1.src_cd.comp d contDiffAt_fst
  have hy : ∀ᶠ d in 𝓝 (center s z), ContDiffAt ℝ ∞ (fun d => (dst d.1).1) d :=
    (center_near s hz).mono fun d h => h.1.dst_cd.comp d contDiffAt_fst
  have hb : Tune r k n (center s z) (box s (path empty 0)) (box s F) :=
    ((Tune.standard_at hq).sub hs).prodMk (.standard_at hy)
  have hc := (empty_kit.safe 0 s hz.toRoom _ (empty_kit.solution 0 s hz.toRoom).1).1
  exact hb.post address (hc.near.mono fun _ h => h.cd)

private lemma root_tune (hk : 1 ≤ k) (hn : 1 ≤ n) (hz : Off z)
    {F : Hy (Args → Space)}
    (hf : Tune r k n (launch s (center s z)) (path empty 0) F) :
    ∃ w : Hy (CutArgs → V 3), Tune r k n z (dart empty 0 s) w ∧
      ∀ y : Hy CutArgs, Near (𝓝 z) y → Ev (aim s F (y,w y) = w y) := by
  have h := (Tune.standard contDiff_snd).sub (aim_tune hz hf)
  have hd : (fderiv ℝ (fun x => x - aim s (path empty 0) (z,x))
      (dart empty 0 s z)).IsInvertible := by
    simp only [aim_empty, fderiv_sub_const, fderiv_fun_id]
    exact ⟨.refl .., rfl⟩
  obtain ⟨w₀,w,hw,-,he₀,he⟩ := h.implicit hk hn
    (sub_eq_zero.mpr (empty_kit.solution 0 s hz.toRoom).2.symm) hd
  refine ⟨w,hw.change ?_,fun _ hy => (he _ hy).mono fun e => (sub_eq_zero.mp e).symm⟩
  simp only [aim_empty, sub_eq_zero] at he₀
  filter_upwards [he₀,hz.toRoom.near] with y he hy using (dart_empty 0 s hy).trans he.symm

lemma mark_tune (hz : Off z) {w : Hy (CutArgs → V 3)}
    (hw : Tune r k n z (dart empty 0 s) w) :
    Tune r k n z (when empty 0 s) (fun y => mark s (y,w y)) :=
  (Tune.id.prodMk hw).post (mark s) ((center_near s hz).mono fun _ h => mark_cd s h.2)

end

section

variable [FlowTheory] [ShortTheory]

namespace Media

variable (h : Media r 1 1 g) (τ : Hy ℝ) (s : Sense) (hz : Off z)
include h hz

omit hz in
lemma path_tune :
    Tune r 1 1 (launch s (center s z)) (path empty 0) (path g τ) := by
  rw [path_zero]
  exact h.tune τ .pos (launch_ok _ _)

lemma dart_tune :
    Tune r 1 1 z (dart empty 0 s) (dart g τ s) := by
  obtain ⟨w,hw,he⟩ := root_tune le_rfl le_rfl hz (h.path_tune τ s)
  obtain ⟨_,_,hk⟩ := h.kit
  refine hw.as fun y hy => ?_
  have hd := (hw.near hy).mem (disk_near (empty_kit.disk_lt 0 s hz.toRoom))
  filter_upwards [hk, hy.mem hz.toRoom.near, he y hy, hd] with i hk hy he hd
  exact (hk.unique τ s hy hd he).symm

lemma when_tune : Tune r 1 1 z (when empty 0 s) (when g τ s) :=
  mark_tune hz (h.dart_tune τ s hz)

omit [FlowTheory] [ShortTheory] hz in
private lemma sample {p : ℝ × V 4} (hp : rad p.2 = 1) :
    Tune r 1 1 p (lift empty) (fun x => lift g (τ + x.1,x.2)) := by
  refine Tune.of_jet contDiffAt_const fun y hy => ?_
  have hj : JetAt Budget.base 2 r.ε (lift g - lift empty) (τ+y.1,y.2) := by
    have hr := hy.snd.map_nhds continuous_rad.continuousAt
    rw [hp] at hr
    have hs : Icc (1/2) 2 ∈ 𝓝 (1:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    refine JetAt.of_bound (B := r.ε) (by aprice []) ?_
    filter_upwards [h.good, h.small, hr.mem hs] with i hg hs hy
    have hn : y.2 ≠ 0 := rad_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le hy.1)
    exact ⟨(hg.cd (τ+y.1,y.2) hn).sub contDiffAt_const, hs _ hy.1 hy.2⟩
  have es (t : ℝ) (x : ℝ × V 4) : (t,0) + x = (t+x.1,x.2) :=
    Prod.ext rfl (zero_add _)
  simp only [← es] at hj
  have hl := hj.comp_add_left (τ,0)
  simp only [Pi.sub_apply, es] at hl
  exact hl.of_le (.of_forall (by intro; decide))

private lemma tips_tune (hq : rad z.2.1 = 1) (hy : rad z.2.2 = 1) :
    Tune r 1 1 z (tips empty 0 s) (tips g τ s) := by
  have hw := h.dart_tune τ s hz
  have hl := (Tune.id.prodMk hw).post (launch s) (launch_near s hz)
  have hx := (hl.thenDo (h.path_tune τ s)).map Prod.snd contDiff_snd
  have he := hl.map (fun p => p.2.2.2) contDiff_snd.snd.snd
  have i : Tune r 1 1 z id id := .id
  have p := i.map (fun z => z.2.1) contDiff_snd.fst
  have q := i.map (fun z => z.2.2) contDiff_snd.snd
  have ha := ((i.map Prod.fst contDiff_fst).prodMk p).thenDo (h.sample τ hq)
  have hb := ((h.when_tune τ s hz).prodMk q).thenDo (h.sample τ hy)
  have ht := (ha.prodMk (p.prodMk hx)).prodMk (hb.prodMk (q.prodMk he))
  exact ht

lemma when_jet (hq : rad z.2.1 = 1) (hy : rad z.2.2 = 1)
    {u : Hy CutArgs} (hu : Near (𝓝 z) u) :
    JetAt Budget.base 2 r.ε (when g τ s - when empty 0 s) u := by
  have hd : ContDiffAt ℝ ∞ reading (tips empty 0 s z) :=
    (readings_cd (empty_kit.sound_src 0 s hz.toRoom)
      (empty_kit.sound_dst 0 s hz.toRoom)).fst
  have ht := h.tips_tune τ s hz hq hy
  have p := ht.pair hu
  have hj := (p.comp_left (.of_near (hd.of_le (WithTop.coe_le_coe.mpr le_top))
    (ht.near hu) (hu.map_nhds ht.model.continuousAt) p.val)).sub_jet
  refine hj.of_hasFDerivAt ((h.when_tune τ s hz).pair hu).val ?_
  obtain ⟨_,_,hk⟩ := h.kit
  filter_upwards [hk, hu.mem hz.near] with i hk hu'
  filter_upwards [hu'.near] with x hx
  rw [← hk.derivative τ s hx, ← empty_kit.derivative 0 s hx]
  exact ((hk.ready_one τ s hx).time.differentiableAt one_ne_zero).hasFDerivAt.sub
    ((empty_kit.ready_one 0 s hx).time.differentiableAt one_ne_zero).hasFDerivAt

end Media

end

/-! ## Piecewise smooth case off grazing -/

lemma leg_side (s v : Sense) (hz : Room z)
    (hs : 0 ≤ v.val * reQ z.2.2) (w : V 3) :
    0 ≤ v.val * door (launch s (z,w)) := by
  change 0 ≤ v.val * reQ (unit z.2.2).1
  rw [unit_val hz.right, dir, reQ_smul, mul_left_comm]
  exact mul_nonneg (inv_nonneg.mpr (rad_nonneg _)) hs

lemma leg_height [FlowTheory] (s : Sense) (hz : Off z) :
    height (joint empty .pos (launch s (center s z))) = S3.z (src z) := by
  rw [← path_zero, center, empty_kit.path_eq 0 s hz.toRoom]; rfl

namespace Weft

variable [FlowTheory] [ShortTheory] (h : Weft r k g) (τ : Hy ℝ) (s : Sense)
    (hz : Off z) (ha : S3.z (src z) ≠ 0)
include h hz ha

lemma three {y : Hy CutArgs} (hy : Near (𝓝 z) y) :
    Ev (ContDiffAt ℝ 3 (when g τ s) y) := by
  have hn := hy.prodMk ((h.basic.dart_tune τ s hz).near hy)
  have hl := hn.map_nhds ((launch_near s hz).self_of_nhds.continuousAt)
  have hc := h.two τ (launch_ok s (center s z)) ((leg_height s hz).trans_ne ha) hl
  obtain ⟨_,_,hk⟩ := h.basic.kit
  filter_upwards [hc, hk, hy.mem hz.near] with i hc hk hy
  exact hk.boost τ s le_rfl hy (hk.ready hy (by decide) (WithTop.coe_le_coe.mpr le_top) hc)

lemma extend (v : Sense) :
    ∃ f : Hy (CutArgs → ℝ), Tune r k ⊤ z (when empty 0 s) f ∧
      ∀ y : Hy CutArgs, Near (𝓝 z) y →
        Ev (0 ≤ v.val * reQ y.2.2 → when g τ s y = f y) := by
  obtain ⟨F,hf,hh⟩ := h.port τ (launch_ok s (center s z)) ((leg_height s hz).trans_ne ha) v
  have hk : 1 ≤ k := by obtain ⟨_, hm, -⟩ := h.side v; exact hm.one
  rw [← path_zero] at hf
  obtain ⟨w,hw,he⟩ := root_tune hk le_top hz hf
  refine ⟨_, mark_tune hz hw, fun y hy => ?_⟩
  have hd := hw.near hy
  have hl := (hy.prodMk hd).map_nhds ((launch_near s hz).self_of_nhds.continuousAt)
  obtain ⟨_,_,ht⟩ := h.basic.kit
  filter_upwards [hh _ hl, he y hy, hy.mem hz.toRoom.near, ht,
    hd.mem (disk_near (empty_kit.disk_lt 0 s hz.toRoom))] with i hh he hy ht hd hs
  have e : path g τ (launch s (y,w y)) = _ := hh (leg_side s v hy hs _)
  have he' : aim s (path g τ) (y,w y) = w y := by
    simpa only [aim, Function.comp_apply, box, slip, e] using he
  rw [when, ← ht.unique τ s hy hd he']

end Weft

private lemma pack_germ {f : CutArgs → ℝ} {E : ℝ}
    (hc : ContDiffAt ℝ 3 f z)
    (hs : ∀ s : Sense, ∃ F : CutArgs → ℝ, jnorm k F z ≤ E ∧
      ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ F y ∧ (0 ≤ s.val * reQ y.2.2 → f y = F y)) :
    CutGerm f z k E where
  cd := hc
  off h := by
    obtain ⟨s,h⟩ := pick h
    obtain ⟨F,hb,he⟩ := hs s
    have hc : ContinuousAt (fun y => s.val * reQ y.2.2) z :=
      continuousAt_const.mul ((continuous_apply 3).continuousAt.comp continuousAt_snd.snd)
    have e : f =ᶠ[𝓝 z] F := by
      filter_upwards [he, hc.eventually (le_mem_nhds h)] with y h using h.2
    exact ⟨he.self_of_nhds.1.congr_of_eventuallyEq e, (jnorm_congr e).trans_le hb⟩
  extension := hs

lemma Weft.germ [FlowTheory] [ShortTheory] (h : Weft r k g) (τ : Hy ℝ) (s : Sense)
    (hz : Off z) (ha : S3.z (src z) ≠ 0) {y : Hy CutArgs} (hy : Near (𝓝 z) y)
    {l : ℕ} (hl : l ≤ k) {C : Hy ℝ} (hc : Near atTop C) :
    Ev (CutGerm (when g τ s - when empty 0 s) y l (C*r.ε)) := by
  have hm (z') (hz' : Off z') := (h.basic.when_tune τ s hz').model
  have hs : Ev (∀ v : Sense, ∃ F : CutArgs → ℝ, jnorm l F y ≤ C*r.ε ∧
      ∀ᶠ x in 𝓝 y, ContDiffAt ℝ ∞ F x ∧
        (0 ≤ v.val * reQ x.2.2 → (when g τ s - when empty 0 s) x = F x)) := by
    refine ev_sense fun v => ?_
    obtain ⟨f,hf,he⟩ := h.extend τ s hz ha v
    have hj : Ev (jnorm l (f - when empty 0 s) y ≤ C*r.ε) :=
      absorb ((hf.pair hy).of_le hl).sub_jet.bound r.nn hc
    refine (hj.and (near_germ (P := fun x =>
      ContDiffAt ℝ ∞ (f - when empty 0 s) x ∧
        (0 ≤ v.val * reQ x.2.2 → (when g τ s - when empty 0 s) x =
          (f - when empty 0 s) x)) hy ?_)).mono fun h => ⟨_, h⟩
    intro x hx
    filter_upwards [hx.mem hz.near, hf.cd hx, he x hx] with i hx hc he
    exact ⟨hc.sub (hm x hx), fun h => congrArg (· - _) (he h)⟩
  filter_upwards [hs, hy.mem hz.near, h.three τ s hz ha hy] with i hs hy ht
  exact pack_germ (ht.sub ((hm y hy).of_le (WithTop.coe_le_coe.mpr le_top))) hs

/-! ## Uniform claims -/

private def offset (τ : ℝ) : CutArgs := (τ,0,0)

private lemma kit_shift [FlowTheory] {g' : Ray.Metric} {L : ℝ} (h : Kit g' L) (hz : Room z)
    (τ : ℝ) (s : Sense) :
    (fun x => liftError g' s (offset τ + x)) =ᶠ[𝓝 z] when g' τ s - when empty 0 s := by
  filter_upwards [hz.near] with x hx
  have e : offset τ + x = (τ+x.1, x.2) := Prod.ext rfl (zero_add _)
  rw [e, Pi.sub_apply, when_empty 0 s hx]
  change arrival g' s (τ+x.1) (src x) (dst x) - ((τ+x.1) + s.val * len x) = _
  rw [h.time τ s hx, add_assoc, add_sub_add_left_eq_sub]

private lemma shift_germ {τ : ℝ} {f p : CutArgs → ℝ} {E : ℝ}
    (e : (fun x => p (offset τ + x)) =ᶠ[𝓝 z] f)
    (h : CutGerm f z k E) : CutGerm p (offset τ + z) k E := by
  let i := fun x => -offset τ + x
  have hi : i (offset τ + z) = z := neg_add_cancel_left _ _
  have ht : Tendsto i (𝓝 (offset τ + z)) (𝓝 z) := by
    simpa only [ContinuousAt, hi] using
      (show ContinuousAt i (offset τ + z) from continuousAt_const.add continuousAt_id)
  have e' : p =ᶠ[𝓝 (offset τ + z)] f ∘ i := by
    filter_upwards [ht.eventually e] with x hx
    simpa [Function.comp_apply, i] using hx
  apply pack_germ
  · exact (ContDiffAt.comp _ (show ContDiffAt ℝ 3 f (i (offset τ + z)) by rw [hi]; exact h.cd)
      (contDiffAt_const.add contDiffAt_id)).congr_of_eventuallyEq e'
  · intro s
    obtain ⟨F,hj,hf⟩ := h.extension s
    refine ⟨F ∘ i, ?_, ?_⟩
    · unfold Function.comp i
      rwa [jnorm_comp_add_left, neg_add_cancel_left]
    · filter_upwards [ht.eventually hf, e'] with x hx he
      have r : (i x).2.2 = x.2.2 := by simp [i, offset]
      exact ⟨hx.1.comp (f := i) _ (contDiffAt_const.add contDiffAt_id), fun h =>
        he.trans (hx.2 (by rw [r]; exact h))⟩

private lemma compact_off {q y : Hy S3} {d : ℝ} (hd : 0 < d)
    (ha : Ev (arc q y ∈ Icc d 2.3)) :
    ∃ u v, Near (𝓝 u) q ∧ Near (𝓝 v) y ∧ Off (0,u.1,v.1) := by
  obtain ⟨u,hu⟩ := exists_near_of_compactSpace q
  obtain ⟨v,hv⟩ := exists_near_of_compactSpace y
  have hn := near_arc hu hv
  have hp := hd.trans_le ((Near.const d).le hn (ha.mono fun h => h.1))
  have hl := hn.le (.const 2.3) (ha.mono fun h => h.2)
  exact ⟨u,v,hu,hv,(room_iff ..).mpr (hl.trans_lt (by norm_num)),
    by simpa [src, dst] using arc_zero_iff.not.mp hp.ne'⟩

private lemma offset_zero (τ : ℝ) (u v : V 4) :
    offset τ + (0,u,v) = (τ,u,v) := by simp [offset]

lemma Media.jets [FlowTheory] [ShortTheory] (h : Media r 1 1 g)
    {q y : Hy S3} {d : ℝ} (hd : 0 < d) (ha : Ev (arc q y ∈ Icc d 2.3))
    (τ : Hy ℝ) (s : Sense) {C : Hy ℝ} (hc : Near atTop C) :
    Ev (jnorm 2 (liftError g s) (τ,q.1,y.1) ≤ C*r.ε) := by
  obtain ⟨u,v,hu,hv,hz⟩ := compact_off hd ha
  have hn := (Near.const (0:ℝ)).prodMk ((near_val hu).prodMk (near_val hv))
  have hj := h.when_jet τ s hz (rad_eq_one.mpr u.2) (rad_eq_one.mpr v.2) hn
  obtain ⟨_,_,hk⟩ := h.kit
  filter_upwards [absorb hj.bound r.nn hc, hk, hn.mem hz.toRoom.near] with i hj hk hz
  rwa [← offset_zero, ← jnorm_comp_add_left, jnorm_congr (kit_shift hk hz τ s)]

lemma Weft.full [FlowTheory] [ShortTheory] (h : Weft r k g)
    {q y : Hy S3} {d : ℝ} (hd : 0 < d) (ha : Ev (arc q y ∈ Icc d 2.3))
    (hb : Ev (d ≤ |S3.z q|))
    (τ : Hy ℝ) (s : Sense) {l : ℕ} (hl : l ≤ k) {C : Hy ℝ} (hc : Near atTop C) :
    Ev (CutGerm (liftError g s) (τ,q.1,y.1) l (C*r.ε)) := by
  obtain ⟨u,v,hu,hv,hz⟩ := compact_off hd ha
  have hn := (Near.const (0:ℝ)).prodMk ((near_val hu).prodMk (near_val hv))
  have he : Near (𝓝 (S3.z u)) (S3.z q) :=
    (near_val hu).map_nhds (continuous_apply 3).continuousAt
  have hb' := abs_pos.mp (hd.trans_le ((Near.const d).le he.norm hb))
  have hg := h.germ τ s hz (by simpa [src]) hn hl hc
  obtain ⟨_,_,hk⟩ := h.basic.kit
  filter_upwards [hg, hk, hn.mem hz.toRoom.near] with i hg hk hz
  rw [← offset_zero]
  exact shift_germ (kit_shift hk hz τ s) hg

lemma cover_weft (h : Media r 1 1 g) (hc : Ev (Cover (g - empty) (k+4) r.ε)) :
    Weft r (k+3) g := by
  have hs : Ray.Metric.Smooth empty := ⟨fun x => (empty_good.reg x).symm, fun _ _ => contDiffAt_const⟩
  apply weft (by omega) h
  filter_upwards [hc] with i hc w
  obtain ⟨f,hf,hb,he⟩ := hc w
  refine ⟨_, hf.add hs, ?_, fun x hx => (sub_eq_iff_eq_add.mp (he x hx)).symm⟩
  intro x hx hx'
  have e : lift (f + empty) - lift empty = lift f := add_sub_cancel_right (lift f) (lift empty)
  rw [e]
  exact hb x hx hx'

theorem make [FlowTheory] [ShortTheory] (hr : ∃ ρ C, CutRadius ρ C) : CutTheory where
  radius := hr
  jets d hd :=
    test (fun g ε C => ∀ s t {q y : S3}, arc q y ∈ Icc d 2.3 →
      jnorm 2 (liftError g s) (t,q.1,y.1) ≤ C*ε) fun _ _ h _ hc =>
      ev_sense fun s => ev_forall.mpr fun t => ev_forall.mpr fun _ =>
        ev_forall.mpr fun _ => ev_imp.mpr fun ha => h.jets hd ha t s hc
  germ d hd k :=
    test (fun g ε C => Cover (g - empty) (k+4) ε →
      ∀ s t {q y : S3}, arc q y ∈ Icc d 2.3 → d ≤ |S3.z q| →
        CutGerm (liftError g s) (t,q.1,y.1) k (C*ε)) fun _ _ h _ hc =>
      ev_imp.mpr fun hp => ev_sense fun s => ev_forall.mpr fun t => ev_forall.mpr fun _ =>
        ev_forall.mpr fun _ => ev_imp.mpr fun ha => ev_imp.mpr fun hb =>
          (cover_weft h hp).full hd ha hb t s (by omega) hc

end

/-!
# Comparing cuts

An approximate eikonal maximum principle, stability of the cut under perturbations.
-/

section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter Ultra
open scoped Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed

open Ray Matrix
open scoped Real Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

/-! ## Pointwise transport direction

Compare two approximate null graphs (gradient close to predicted).
Their difference satisfies a linear transport equation with a radial
component of definite sign. No symmetry necessary.
-/

def form (G : Mat 4 4) (a b : V 4) : ℝ := a ⬝ᵥ G⁻¹ *ᵥ b

structure Control (R L : ℝ) : Prop where
  nn : 0 ≤ L
  lip {G H : Mat 4 4} {a b : V 4} : ‖G - ESU.eta‖ ≤ R → ‖H - ESU.eta‖ ≤ R →
    ‖a‖ ≤ 2 → ‖b‖ ≤ 2 → |form G a b - form H a b| ≤ L * ‖G - H‖

lemma control : ∃ R L, 0 < R ∧ Control R L := by
  obtain ⟨R,hR,hi⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((contDiffAt_matrix_inv (A := ESU.eta) (k := 1)
      (by rw [eta_det]; norm_num)).eventually (by decide))
  let f (x : Mat 4 4 × V 4 × V 4) := form x.1 x.2.1 x.2.2
  have cd : ContDiffOn ℝ 1 f
      (Metric.closedBall ESU.eta R ×ˢ Metric.closedBall 0 2) :=
    fun x hx => (contDiffAt_snd.fst.dotProduct
      (((hi hx.1).comp x contDiffAt_fst).matrix_mulVec contDiffAt_snd.snd)).contDiffWithinAt
  obtain ⟨L,hL⟩ := cd.exists_lipschitzOnWith (by decide)
    ((convex_closedBall ..).prod (convex_closedBall ..))
    ((isCompact_closedBall ..).prod (isCompact_closedBall ..))
  refine ⟨R,L,hR,L.coe_nonneg,?_⟩
  intro G H a b hG hH ha hb
  have hz : (a,b) ∈ Metric.closedBall 0 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_mk]
    exact max_le ha hb
  have hh := hL.dist_le_mul (x := (G,a,b)) (y := (H,a,b))
    ⟨by rwa [Metric.mem_closedBall, dist_eq_norm],hz⟩
    ⟨by rwa [Metric.mem_closedBall, dist_eq_norm],hz⟩
  rwa [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm] at hh

variable {e x z : V 3} {G H : Mat 4 4} {R L : ℝ}

def wind (G : Mat 4 4) (x z : V 3) : V 3 :=
  space (G⁻¹ *ᵥ vecT (-1) x + vecT (-1) z ᵥ* G⁻¹)

lemma dot_wind :
    e ⬝ᵥ wind G x z =
    form G (vecT 0 e) (vecT (-1) x) + form G (vecT (-1) z) (vecT 0 e) := by
  unfold wind form
  rw [dotProduct_mulVec (vecT (-1) z), dotProduct_comm _ (vecT 0 e),
    ← dotProduct_add, dot_vecT, zero_mul, zero_add]

lemma polarize :
    (x - z) ⬝ᵥ wind G x z =
    form G (vecT (-1) x) (vecT (-1) x) - form G (vecT (-1) z) (vecT (-1) z) := by
  have sub : vecT 0 (x - z) = vecT (-1) x - vecT (-1) z := by
    funext i
    cases i using Fin.cases <;> simp only [Pi.sub_apply, vecT_zero, vecT_succ, sub_self]
  rw [dot_wind, sub]
  unfold form
  rw [sub_dotProduct, mulVec_sub, dotProduct_sub, ← add_sub_assoc, sub_add_cancel]

lemma points_forward (he : rad e = 1) (hx : ‖x - e‖ ≤ 0.01) : 9/10 ≤ e ⬝ᵥ x := by
  have h : |e ⬝ᵥ (x-e)| ≤ 1/10 := by
    apply (abs_dotProduct_le ..).trans
    rw [he, one_mul]
    exact (rad_le _).trans ((mul_le_mul
      (show √(↑(3:ℕ)) ≤ 2 by rw [Real.sqrt_le_iff]; norm_num)
      hx (norm_nonneg _) (by norm_num)).trans (by norm_num))
  rw [dotProduct_sub, rad_eq_one.mp he] at h
  rarith [(abs_le.mp h).1]

lemma pack_norm (he : rad e = 1) (hx : ‖x - e‖ ≤ 0.01) {c : ℝ} (hc : ‖c‖ ≤ 2) :
    ‖vecT c x‖ ≤ 2 := by
  have hb := (norm_le_rad e).trans he.le
  have hn : ‖x‖ ≤ 2 := by
    rw [← sub_add_cancel x e]
    exact (norm_add_le ..).trans ((add_le_add hx hb).trans (by norm_num))
  rw [pi_norm_le_iff_of_nonneg (by norm_num)] at hn ⊢
  intro j
  cases j using Fin.cases with
  | zero => simpa only [vecT_zero] using hc
  | succ j => simpa only [vecT_succ] using hn j

lemma form_eta (x e : V 3) :
    form ESU.eta (vecT 0 e) (vecT (-1) x) = e ⬝ᵥ x ∧
    form ESU.eta (vecT (-1) x) (vecT 0 e) = x ⬝ᵥ e := by
  simp [form, eta_inv, eta_vecT, dot_vecT]

variable {ρ δ d : ℝ}

structure Safe (ρ L : ℝ) : Prop extends Control ρ L where
  pos : 0 < ρ
  tiny : (2+L) * ρ ≤ 1/10

lemma Safe.angle (hs : Safe ρ L)
    (he : rad e = 1) (hx : ‖x - e‖ ≤ 0.01) (hz : ‖z - e‖ ≤ 0.01)
    (hG : ‖G - ESU.eta‖ ≤ ρ) :
    1 ≤ e ⬝ᵥ wind G x z := by
  have near {a b : V 4} (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2) :
      -(1/10) ≤ form G a b - form ESU.eta a b := by
    apply (abs_le.mp _).1
    exact (hs.lip hG (by rw [sub_self, norm_zero]; exact hs.pos.le) ha hb).trans
      ((mul_le_mul_of_nonneg_left hG hs.nn).trans (by rarith [hs.tiny, hs.pos]))
  have hn : ‖vecT 0 e‖ ≤ 2 :=
    pack_norm he (by rw [sub_self, norm_zero]; norm_num) (by norm_num)
  have hc : ‖(-1:ℝ)‖ ≤ 2 := by norm_num
  have hx' := near hn (pack_norm he hx hc)
  have hz' := near (pack_norm he hz hc) hn
  rw [(form_eta ..).1] at hx'
  rw [(form_eta ..).2, dotProduct_comm] at hz'
  rw [dot_wind]
  rarith [hx',hz',points_forward he hx,points_forward he hz]

lemma Safe.speed (hs : Safe ρ L)
    (he : rad e = 1) (hz : ‖z - e‖ ≤ 0.01)
    (hG : ‖G - ESU.eta‖ ≤ ρ) (hH : ‖H - ESU.eta‖ ≤ ρ)
    (hD : ‖G - H‖ ≤ δ + ρ * |d|)
    (hx : |form G (vecT (-1) x) (vecT (-1) x)| ≤ δ)
    (hz' : |form H (vecT (-1) z) (vecT (-1) z)| ≤ δ) :
    |(x - z) ⬝ᵥ wind G x z| ≤ (2+L) * δ + |d| / 10 := by
  rw [polarize]
  have hh := pack_norm he hz (show ‖(-1:ℝ)‖ ≤ 2 by norm_num)
  have he := (hs.lip hG hH hh hh).trans (mul_le_mul_of_nonneg_left hD hs.nn)
  have hr : L*ρ ≤ 1/10 := by rarith [hs.tiny,hs.pos]
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz'
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  have hm := mul_le_mul_of_nonneg_right hr (abs_nonneg d)
  exact abs_le.mpr ⟨by rarith [hx₁,hz₂,he₂,hm], by rarith [hx₂,hz₁,he₁,hm]⟩

/-! ## Maximum principle

Maximize error divided by (1 + radial distance to boundary).
Move a little towards that boundary using transport.
-/

lemma peak {m : ℝ} (hm : 0 ≤ m) {f p : ℝ → ℝ} {f' p' : ℝ} (hp : 0 < p 0)
    (df : HasDerivAt f f' 0) (dp : HasDerivAt p p' 0) (hp' : p' ≤ -1)
    (he : |f 0| = m * (1 + p 0)) (hb : ∀ t, p t ∈ Icc 0 (p 0) → |f t| ≤ m * (1 + p t)) :
    m ≤ |f'| := by
  have hf := df.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)
  have hg := dp.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)
  calc
    m ≤ m * -p' := le_mul_of_one_le_right hm (by rarith [hp'])
    _ ≤ |f'| := by
      apply le_of_tendsto_of_tendsto (hg.neg.const_mul _) hf.abs
      have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ p t :=
        (dp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (le_mem_nhds hp)
      filter_upwards [hg.eventually (ge_mem_nhds (show p' < 0 by rarith [hp'])),
        ht, self_mem_nhdsWithin] with t h1 h2 (ht : 0 < t)
      rw [slope_def_field, sub_zero, div_le_iff₀ ht, zero_mul, sub_nonpos] at h1
      rw [slope_def_field, slope_def_field, sub_zero, ← neg_div, ← mul_div_assoc, abs_div,
        abs_of_pos ht, div_le_div_iff_of_pos_right ht]
      rw [abs_sub_comm]
      rarith [he, hb t ⟨h2,h1⟩, abs_sub_abs_le_abs_sub (f 0) (f t)]

def Step {X : Type*} (D p : X → ℝ) (K : ℝ) (y : X) : Prop :=
  ∃ (γ : ℝ → X) (d' p' : ℝ), γ 0 = y ∧
    HasDerivAt (fun t => D (γ t)) d' 0 ∧ HasDerivAt (fun t => p (γ t)) p' 0 ∧
    |d'| ≤ K + |D y| / 10 ∧ p' ≤ -1

lemma climb {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {D p : X → ℝ} {K : ℝ} {x : X}
    (hK : 0 ≤ K) (hx : p x ∈ Icc 0 3)
    (hp : Continuous p) (hc : ContinuousOn D (p ⁻¹' Icc 0 (p x)))
    (hb : ∀ y, p y = 0 → |D y| ≤ K)
    (hs : ∀ y, p y ∈ Ioc 0 (p x) → Step D p K y) :
    |D x| ≤ 8 * K := by
  have mx : x ∈ p ⁻¹' Icc 0 (p x) := ⟨hx.1,le_rfl⟩
  have pos {y} (hy : p y ∈ Icc 0 (p x)) : 0 < 1 + p y :=
    add_pos_of_pos_of_nonneg zero_lt_one hy.1
  obtain ⟨y,hy,h⟩ := (isClosed_Icc.preimage hp).isCompact.exists_isMaxOn ⟨_,mx⟩
    (hc.abs.div (continuousOn_const.add hp.continuousOn) fun _ hy => (pos hy).ne')
  let m := |D y| / (1 + p y)
  have hm : 0 ≤ m := div_nonneg (abs_nonneg _) (pos hy).le
  have he : |D y| = m * (1 + p y) := (div_mul_cancel₀ _ (pos hy).ne').symm
  have bound {z} (hz : p z ∈ Icc 0 (p x)) : |D z| ≤ m * (1 + p z) :=
    (div_le_iff₀ (pos hz)).mp (h hz)
  have four {z} (hz : p z ∈ Icc 0 (p x)) : |D z| ≤ m * 4 :=
    (bound hz).trans (mul_le_mul_of_nonneg_left (by rarith [hz.2,hx.2]) hm)
  suffices m ≤ 2*K by rarith [this, four mx]
  rcases hy.1.eq_or_lt with e|e
  · rw [← e, add_zero, mul_one] at he
    rarith [he, hb y e.symm, hK]
  · obtain ⟨γ,_,_,rfl,df,dp,hd,hp'⟩ := hs y ⟨e,hy.2⟩
    have hp := peak hm e df dp hp' he (fun _ ht => bound ⟨ht.1,ht.2.trans hy.2⟩)
    rarith [hp,hd,four hy,hK]

variable {A B : S3 → ℝ} {q y : S3} {l r u w : ℝ} {s : Sense} {g h : Ray.Metric}

def stroll (y : S3) (v : V 3) (t : ℝ) := unit (y.1 + t • frame y.1 v)

lemma stroll_zero (y : S3) (v : V 3) : stroll y v 0 = y := by simp [stroll]

lemma stroll_cont (y : S3) (v : V 3) : ContinuousAt (stroll y v) 0 :=
  (continuous_unit (by simpa using val_ne y)).comp (f := fun t => y.1 + t • frame y.1 v)
    (continuousAt_const.add (continuousAt_id.smul continuousAt_const))

lemma dot_frameGrad (v : V 3) :
    frameGrad A y ⬝ᵥ v = fderiv ℝ (A ∘ unit) y.1 (frame y.1 v) := by
  let f : V 3 →ₗ[ℝ] V 4 := ⟨⟨frame y.1, frame_add _⟩, frame_smul _⟩
  change _ = fderiv ℝ (A ∘ unit) y.1 (f v)
  rw [dotProduct_comm]
  conv_rhs =>
    rw [← (Pi.basisFun ℝ (Fin 3)).sum_repr v, map_sum, map_sum]
    simp only [map_smul, Pi.basisFun_apply, Pi.basisFun_repr]
  rfl

lemma step_d (v : V 3) (ha : DifferentiableAt ℝ (A ∘ unit) y.1) :
    HasDerivAt (fun t => A (stroll y v t)) (frameGrad A y ⬝ᵥ v) 0 := by
  rw [dot_frameGrad]
  exact HasFDerivAt.comp_hasDerivAt (l := A ∘ unit) (f := fun t => y.1 + t • frame y.1 v) 0
    (by simpa using ha.hasFDerivAt)
    (by simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (frame y.1 v)).const_add y.1)

lemma step_arc [FlowTheory] (v : V 3) (ha : arc q y ≤ 2.3) (hn : q ≠ y) :
    HasDerivAt (fun t => arc q (stroll y v t)) (heading q y ⬝ᵥ v) 0 := by
  have hl : arc q y < 2.4 := ha.trans_lt (by norm_num)
  have h := cut_empty .pos 0 hl
  have he : frameGrad (arrival empty .pos 0 q) y = heading q y := by
    have ht := h.target_err hn
    rwa [norm_le_zero_iff, sub_eq_zero, Sense.val, one_smul] at ht
  rw [← he]
  refine (step_d (A := arrival empty .pos 0 q) v (h.diff_target hn)).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun t => arc q (stroll y v t)) 0 :=
    continuous_arc.continuousAt.comp (f := fun t => (q, stroll y v t))
      (continuousAt_const.prodMk (stroll_cont ..))
  filter_upwards [hc.eventually (gt_mem_nhds
    (show arc q (stroll y v 0) < 2.4 by rwa [stroll_zero]))] with t ht
  change arc q (stroll y v t) < 2.4 at ht
  have herr := (cut_empty .pos 0 ht).error
  symm
  rwa [zero_mul, abs_nonpos_iff, sub_eq_zero, Sense.val, one_mul, zero_add] at herr

structure Contest (ρ δ u : ℝ) (g h : Ray.Metric) (s : Sense) (q : S3)
    (l r w : ℝ) (A B : S3 → ℝ) : Prop where
  nn : 0 ≤ δ
  lo : 0 ≤ l
  hi : r ≤ 2.3
  edge : w ∈ ({l,r} : Set ℝ)
  left : Graph g s q l r A δ
  right : Graph h s q l r B δ
  start : ∀ y, arc q y = w → |A y + u - B y| ≤ δ
  met : ∀ y ∈ annulus q l r, q ≠ y →
    ‖g (A y,y) - ESU.eta‖ ≤ ρ ∧ ‖h (B y,y) - ESU.eta‖ ≤ ρ ∧
    ‖g (A y,y) - h (B y,y)‖ ≤ δ + ρ * |A y + u - B y|

namespace Contest

variable (c : Contest ρ δ u g h s q l r w A B)
include c

lemma step [FlowTheory] (hs : Safe ρ L) (j : Sense) (hy : y ∈ annulus q l r) (hn : q ≠ y) :
    Step (fun y => A y + u - B y) (fun y => j.val * (arc q y - w)) ((2+L)*δ) y := by
  have ha := hy.2.trans c.hi
  have he : rad (s.val • heading q y) = 1 := by
    rw [rad_smul, Sense.abs_val, one_mul]
    exact rad_heading hn (ha.trans_lt (lt_trans (by norm_num) pi26))
  let v := wind (g (A y,y)) (frameGrad A y) (frameGrad B y)
  obtain ⟨hg,hh,hd⟩ := c.met y hy hn
  have vg := c.right.grad hy hn
  let v' := (j.val * -s.val) • v
  refine ⟨stroll y v', _, _, stroll_zero ..,
    ((step_d v' (c.left.diff hy hn)).add_const _).sub (step_d v' (c.right.diff hy hn)),
    ((step_arc v' ha hn).sub_const _).const_mul _, ?_, ?_⟩
  · rw [← sub_dotProduct]
    unfold v'
    rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_mul, Sense.abs_val, abs_neg, Sense.abs_val,
      one_mul, one_mul]
    exact hs.speed he vg hg hh hd (c.left.residual hy hn) (c.right.residual hy hn)
  · have hp := hs.angle he (c.left.grad hy hn) vg hg
    change 1 ≤ (s.val • heading q y) ⬝ᵥ v at hp
    unfold v'
    rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← sq, val_sq, one_mul,
      neg_mul, neg_le_neg_iff]
    rwa [smul_dotProduct] at hp

omit c in
private lemma orientation (hl : 0 ≤ l) (hr : r ≤ 3) (hw : w ∈ ({l,r} : Set ℝ))
    {t : ℝ} (ht : t ∈ Icc l r) (hn : 0 < t) :
    ∃ j : Sense, (j.val * (t - w)) ∈ Icc 0 3 ∧
    ∀ b, (j.val * (b - w)) ∈ Icc 0 (j.val * (t - w)) →
      b ∈ Icc l r ∧ (0 < j.val * (b - w) → 0 < b) := by
  rw [mem_insert_iff, mem_singleton_iff] at hw
  obtain rfl|rfl := hw
  · use .pos
    simp only [Sense.val, one_mul]
    exact ⟨⟨sub_nonneg.mpr ht.1, by rarith [ht.2,hr,hl]⟩, fun b hb =>
      ⟨⟨sub_nonneg.mp hb.1, by rarith [ht.2,hb.2]⟩, fun h => hl.trans_lt (sub_pos.mp h)⟩⟩
  · use .neg
    simp only [Sense.val, neg_one_mul, neg_sub]
    exact ⟨⟨sub_nonneg.mpr ht.2, by rarith [hr,hn]⟩, fun b hb =>
      ⟨⟨by rarith [ht.1,hb.2], sub_nonneg.mp hb.1⟩, fun _ => by rarith [hn,hb.2]⟩⟩

lemma cont : ContinuousOn (fun y => A y + u - B y) (annulus q l r) :=
  (c.left.cont.add continuousOn_const).sub c.right.cont

lemma off [FlowTheory] (hs : Safe ρ L) (hy : y ∈ annulus q l r) (hn : q ≠ y) :
    |A y + u - B y| ≤ 8 * ((2+L)*δ) := by
  obtain ⟨j,ht,hj⟩ := orientation c.lo (c.hi.trans (by norm_num)) c.edge hy (arc_pos hn)
  have hK : δ ≤ (2+L)*δ := le_mul_of_one_le_left c.nn (by rarith [hs.nn])
  refine climb (p := fun z => j.val * (arc q z - w)) (D := fun z => A z + u - B z)
    (c.nn.trans hK) ht ?_ (c.cont.mono fun _ hm => (hj _ hm).1) ?_ ?_
  · exact continuous_const.mul ((continuous_arc.comp (continuous_const.prodMk continuous_id)).sub
      continuous_const)
  · intro z he
    have hp : j.val ≠ 0 := abs_pos.mp (by rw [Sense.abs_val]; exact zero_lt_one)
    exact (c.start z (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp))).trans hK
  · intro z hz
    obtain ⟨hm,hp⟩ := hj _ ⟨hz.1.le,hz.2⟩
    exact c.step hs j hm (arc_zero_iff.not.mp (hp hz.1).ne')

omit c in
private lemma punctured (x : S3) : (𝓝[≠] x).NeBot := by
  let φ := S3.chart x
  have hm := S3.mem x
  suffices Tendsto φ.symm (𝓝[≠] (φ x)) (𝓝[≠] x) from this.neBot
  refine tendsto_nhdsWithin_iff.mpr ⟨(φ.tendsto_symm hm).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (φ.open_target.mem_nhds (φ.map_source hm)),
    self_mem_nhdsWithin] with y hy hn e
  exact hn ((φ.right_inv hy).symm.trans (congrArg φ e))

lemma bound [FlowTheory] (hs : Safe ρ L) (hy : y ∈ annulus q l r) :
    |A y + u - B y| ≤ 8 * (2+L) * δ := by
  obtain hh | hh := eq_or_ne q y
  · subst y
    obtain ⟨hl,hr⟩ := hy
    by_cases he : arc q q = w
    · exact (c.start q he).trans (le_mul_of_one_le_left c.nn (by rarith [hs.nn]))
    rw [arc_self] at hl hr he
    have ht : 0 < r := by
      rcases mem_insert_iff.mp c.edge with rfl|h
      · exact (he ((le_antisymm hl c.lo).symm)).elim
      · exact lt_of_le_of_ne hr (mem_singleton_iff.mp h ▸ he)
    rw [mul_assoc]
    have hn : annulus q l r ∈ 𝓝 q := by
      have hf : Continuous (arc q) :=
        continuous_arc.comp (f := fun y => (q,y)) (continuous_const.prodMk continuous_id)
      filter_upwards [hf.continuousAt.eventually
        (ge_mem_nhds (show arc q q < r by rwa [arc_self]))] with z hz
      exact ⟨hl.trans (arc_nonneg ..),hz⟩
    have := punctured q
    apply le_of_tendsto ((c.cont.abs.continuousAt hn).tendsto.mono_left
      (show 𝓝[≠] q ≤ 𝓝 q from nhdsWithin_le_nhds))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with z hz he
    exact c.off hs hz (Ne.symm he)
  · rw [mul_assoc]
    exact c.off hs hy hh

end Contest

/-! ## Comparing solutions -/

def Comp (ρ C : ℝ) : Prop :=
  ∀ {g h s q l r A B δ w u}, Contest ρ δ u g h s q l r w A B →
    ∀ y ∈ annulus q l r, |A y + u - B y| ≤ C * δ

variable {C t : ℝ}

lemma Comp.localize (hC : Comp ρ C)
    (hl : 0 ≤ l) (hr : r ≤ 2.3) (hd : 0 ≤ δ) (hw : w ∈ ({l,r} : Set ℝ))
    (ha : Graph g s q l r A δ) (hb : Graph h s q l r B δ)
    (bd : ∀ y, arc q y = w → |A y - B y| ≤ δ)
    (hm : ∀ y ∈ annulus q l r, q ≠ y →
      ‖g (A y,y) - ESU.eta‖ ≤ ρ ∧ ‖h (B y,y) - ESU.eta‖ ≤ ρ ∧
      ‖g (A y,y) - h (B y,y)‖ ≤ δ + ρ * |A y - B y|) :
    ∀ y ∈ annulus q l r, |A y - B y| ≤ C * δ := by
  have hc : Contest ρ δ 0 g h s q l r w A B :=
    ⟨hd,hl,hr,hw,ha,hb,by simpa only [add_zero],by simpa only [add_zero]⟩
  simpa only [add_zero] using hC hc

lemma slim (hg : Mild g ρ) (x : ESU) :
    jnorm 2 (lift g - lift empty) (incl x) ≤ ρ := by
  have e : rad (incl x).2 = 1 := rad_eq_one.mpr x.2.2
  exact hg.small _ (by rw [e]; norm_num) (by rw [e]; norm_num)

lemma value_le (hg : Mild g ρ) (x : ESU) : ‖g x - ESU.eta‖ ≤ ρ := by
  have h := (norm_le_jnorm ..).trans (slim hg x)
  rwa [Pi.sub_apply, lift_incl, lift_incl] at h

lemma time_le (hg : Mild g ρ) (a b : ℝ) (x : S3) :
    ‖g (a,x) - g (b,x)‖ ≤ ρ * |a-b| := by
  let f := lift g - lift empty
  have e (t) : f (incl (t,x)) = g (t,x) - ESU.eta := by
    unfold f; rw [Pi.sub_apply, lift_incl]; rfl
  rw [← sub_sub_sub_cancel_right (g (a,x)) (g (b,x)) ESU.eta, ← e, ← e]
  refine norm_of_deriv (f := fun t => f (incl (t,x)) - _)
    (fun t => fderiv ℝ f (incl (t,x)) (1,0)) ?_ ?_ (sub_self _)
  · intro t _
    have hn := incl_ne (t,x)
    have cd := (hg.good.cd _ hn).sub (empty_good.cd _ hn)
    have hd : HasDerivAt (fun s : ℝ => incl (s,x)) (1,0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x.1)
    exact ((cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ => incl (s,x)) t hd).sub_const _
  · intro t _
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [Prod.norm_mk, norm_one, norm_zero, max_eq_left zero_le_one, mul_one]
    exact (fderiv_le_jnorm (by decide)).trans (slim hg _)

def Sharp (ρ C : ℝ) : Prop :=
  ∀ {g ε}, Mild g ε → ε ≤ ρ → ∀ (s : Sense) t {q y : S3}, arc q y ≤ 2.3 → Cut g s t q y (C*ε)

lemma assemble [FlowTheory] (hC : Comp ρ C) (hp : Sharp ρ C)
    (hr : 0 < ρ) (hc : 0 < C) (hf : C * ρ ≤ 0.01) :
    CutRadius ρ C where
  pos := hr
  cpos := hc
  fine := hf
  precise := hp
  compare_local := hC.localize
  compare hg hl hr hd hw ha hb bd :=
    hC.localize hl hr hd hw ha hb bd (fun _ _ _ =>
      ⟨value_le hg _, value_le hg _, (time_le hg _ _ _).trans (le_add_of_nonneg_left hd)⟩)
  stable {g h t δ} u hg hh he s q y hy := by
    have hd : 0 ≤ δ := (norm_nonneg _).trans (he t (by rw [sub_self, abs_zero]; norm_num) y)
    have ca z := hp hg le_rfl s t (q := q) (y := z)
    have cb z := hp hh le_rfl s (t+u) (q := q) (y := z)
    suffices Contest ρ δ u g h s q 0 2.3 0 (arrival g s t q) (arrival h s (t+u) q) from
      hC this y ⟨arc_nonneg ..,hy⟩
    refine ⟨hd, le_rfl, le_rfl, mem_insert _ _,
      (graph_of_cuts hf hg.good (fun z hz => ca z hz.2)).mono hd,
      (graph_of_cuts hf hh.good (fun z hz => cb z hz.2)).mono hd, ?_, ?_⟩
    · intro z hz
      have hl : arc q z ≤ 2.3 := by rw [hz]; norm_num
      have e := arc_zero_iff.mp hz
      rwa [(ca z hl).self e, (cb z hl).self e, sub_self, abs_zero]
    · intro z hz _
      have ht := (ca z hz.2).short
      refine ⟨value_le hg _, value_le hh _, ?_⟩
      exact (norm_sub_le_norm_sub_add_norm_sub ..).trans
        (add_le_add (he _ (ht.abs.trans_le ht.2) z) (time_le hh ..))

lemma relax {E F : ℝ} (h : Cut g s t q y E) (hle : E ≤ F) : Cut g s t q y F :=
  { h with
    error := h.error.trans (mul_le_mul_of_nonneg_right hle (arc_nonneg ..))
    source_err := fun e => (h.source_err e).trans hle
    target_err := fun e => (h.target_err e).trans hle
    d_error := fun e => (h.d_error e).trans hle }

lemma radius [FlowTheory] [ShortTheory] : ∃ ρ C, CutRadius ρ C := by
  obtain ⟨R,L,hR,k⟩ := control
  obtain ⟨r,M,hr,hM,h⟩ := precise
  let C := max M (8 * (2+L))
  have big : 8 * (2+L) ≤ C := le_max_right ..
  have cp := hM.trans_le (show M ≤ C from le_max_left ..)
  let ρ := min (0.01 / C) (min r R)
  have rp : 0 < ρ := lt_min (div_pos (by norm_num) cp) (lt_min hr hR)
  have rr : ρ ≤ r := (min_le_right ..).trans (min_le_left ..)
  have rR : ρ ≤ R := (min_le_right ..).trans (min_le_right ..)
  have fine : C*ρ ≤ 0.01 := (le_div_iff₀' cp).mp (min_le_left ..)
  have safe : Safe ρ L := by
    refine ⟨⟨k.nn, fun hg hh => k.lip (hg.trans rR) (hh.trans rR)⟩, rp, ?_⟩
    exact (mul_le_mul_of_nonneg_right (show 2+L ≤ C by rarith [big,k.nn]) rp.le).trans
      (fine.trans (by norm_num))
  refine ⟨ρ, C, assemble ?_ ?_ rp cp fine⟩
  · exact fun c _ hy => (c.bound safe hy).trans (mul_le_mul_of_nonneg_right big c.nn)
  · intro g ε hg he s t q y hy
    exact relax (h hg (he.trans rr) _ _ _ _ hy) (mul_le_mul_of_nonneg_right (le_max_left ..)
      ((norm_nonneg _).trans (value_le hg (t,q))))

theorem cuts [FlowTheory] [ShortTheory] : CutTheory :=
  make radius

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.CutProof.cuts

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.CutProof

module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RJoined
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Stitch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RBand -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityShore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Far.OK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticsFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalREarlyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalRTrimAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRFoldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra

-- internal

/-!
# Joining the AF construction pieces (V Q0, Q6)

Prove `Pieces.Sound.join` by applying `Stitch` at the gate and
at the fold. See `Joined` for the output.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

set_option autoImplicit false
open scoped Accelerate FastAdditive -- internal

noncomputable section

open Set Filter Topology

-- begin internal

namespace Stitch

/-!
## Setup

We use the colored gluing method and seam criterion of `Stitch`.
For each of two bands (wide and through-edge) we glue at the gate.
Then we glue at the fold.

Tags:
* in wide: foot label = spatial coordinate at start of middle.
* in through-edge: edge for the null boundary; foot label for
  points on the initial slice, including those where the fold
  is tangent to it. Earlier-fold part which will be glued later
  need not meet its promises yet.
-/

open Q
open Cyl (rad)

inductive Band
  | wide
  | pre

def band (P : Pieces) : Band → Set (X 3)
  | .wide => P.band
  | .pre => preBand

def margin : Band → X 4 → ℝ
  | .wide => fun _ => 1
  | .pre => fun y => rad y - 1

variable (P : Pieces)

def label := Fold.launch ∘ P.mid.label

def midTag : Band → X 4 → Color
  | .wide, y => if y 0 = 0 then .foot y.tail else .blank
  | .pre, y =>
    if rad y = 1 then .edge
    else if y 0 = 0 ∧ Fold.width ≤ Fold.s (P.mid.label y.tail)
    then .foot (label P y.tail)
    else .blank

def farTag (B : Band) (y : X 4) := hue (margin B y)

def earlyTag (y : X 4) : Color :=
  if y 0 = 0 then .foot y.tail else hue (P.early.gap y)

def belt : Set (X 4) := interior {y | P.mid.GoodAt y}

def collar (B : Band) : Set (X 4) :=
  {y | y.tail ∈ band P B ∧ y ∈ belt P}

abbrev mid (B : Band) := box (Middle.region (band P B)) P.mid.g (midTag P B)

abbrev far (B : Band) := box (P.far.region (band P B)) P.far.g (farTag B)

abbrev extra (B : Band) := box (collar P B) P.mid.g (midTag P B)

abbrev early := box P.early.trimSet P.early.g (earlyTag P) EarlySlab.orient

abbrev through := box P.early.throughSet P.early.g (earlyTag P) EarlySlab.orient

def gate (B : Band) : Cut where
  s := Middle.region (band P B)
  c := collar P B
  g := P.mid.g
  τ := fun _ => dtCov
  l := midTag P B
  σ := fun y => y 0 - 1
  d := margin B
  r := P.far.region (band P B)
  h := P.far.g
  k := farTag B
  t := -P.far.gate
  e := margin B
  u := band P B
  a := X.cons 1
  b := X.cons (-P.far.gate)
  Γ := fun y => y + X.cons (1 + P.far.gate) 0

def flatChange (y : X 4) : X 4 := X.cons (y 0) (P.mid.label y.tail)

def fold : Cut where
  s := P.early.trimSet
  c := P.early.throughSet
  g := P.early.g
  τ := EarlySlab.orient
  l := earlyTag P
  σ := EarlySlab.μ
  d := P.early.gap
  r := Middle.region preBand
  h := P.mid.g
  k := midTag P .pre
  t := 0
  e := margin .pre
  u := P.early.seam
  a := Fold.early
  b := P.mid.start
  Γ := EarlySlab.unfoldCoord ∘ flatChange P

structure GateJoin (B : Band) where
  W : Part
  i : X 4 → W
  j : X 4 → W
  weld : Weld (mid P B) (far P B) (extra P B) id (band P B)
    (X.cons 1) (X.cons (-P.far.gate)) W i j

def emptyGoal : Goal := ⟨fun _ => False, fun _ => False⟩

def goal (M : GateJoin P .wide) (v : CData (X 3)) : Goal :=
  ⟨fun W => W = P.early.aux ∨ W = M.W.toST, (· = v)⟩

variable {P} {J : ℕ} {x z : X 3} {y : X 4}

open Loc

section general

lemma time_cont : Continuous (fun y : X 4 => y 0) := continuous_apply _

lemma wide_eventually {t : ℝ} (hx : x ∈ P.band) :
    ∀ᶠ y in 𝓝 (X.cons t x), y.tail ∈ P.band :=
  tail_tendsto ((isOpen_wideBand _).mem_nhds hx)
lemma time_eventually (t : ℝ) (x : X 3) :
    Tendsto (· 0) (𝓝 (X.cons t x)) (𝓝 t) := by
  simpa only [ContinuousAt, X.cons_zero] using time_cont.continuousAt (x := X.cons t x)

lemma rad_cons (t : ℝ) (x : X 3) : rad (X.cons t x) = len x := by
  rw [Cyl.rad, X.tail_cons]

lemma rad_reg {k} (hy : 0 < rad y) : CAt k rad y :=
  (contDiffAt_len (len_pos.mp hy)).comp _ X.contDiff_tail.contDiffAt

lemma rad_cont : Continuous rad := continuous_len.comp X.continuous_tail

lemma margin_reg (B : Band) {k} (hy : 0 < rad y) : CAt k (margin B) y := by
  cases B
  · exact contDiffAt_const
  · exact (rad_reg hy).sub contDiffAt_const

lemma margin_null (B : Band) (he : margin B y = 0) {g : Field4}
    (h : rad y = 1 →
      Lightlike (g y) dtCov ((g y).inv.mv (fun i => pd i rad y))) :
    NullDeriv g dtCov (margin B) y := by
  cases B
  · exact (one_ne_zero he).elim
  have r := sub_eq_zero.mp he
  have e : (fun i => pd i (margin .pre) y) = (fun i => pd i rad y) := by
    funext i
    rw [margin, pd, fderiv_sub_const]; rfl
  rw [NullDeriv, e]
  exact h r

lemma scope (B : Band) (hy : y.tail ∈ P.band) :
    y.tail ∈ band P B ↔ 0 ≤ margin B y := by
  cases B
  · exact iff_of_true hy zero_le_one
  · exact (sub_nonneg (a := rad y) (b := 1)).symm

lemma mid_hue (P : Pieces) (B : Band) (hy : y 0 ≠ 0) :
    midTag P B y = hue (margin B y) := by
  cases B <;> simp [midTag, hy, hue, margin, sub_eq_zero]

lemma slice_emb {t : ℝ} {I : Set ℝ} (ht : t ∈ I) (U : Set (X 3)) :
    RelClosedEmbedding U {y | y 0 ∈ I ∧ y.tail ∈ U} (X.cons t) := by
  let s : Set (X 4) := {y | y 0 ∈ I ∧ y.tail ∈ U}
  have m : MapsTo (X.cons t) U s := fun x hx =>
    ⟨by rwa [X.cons_zero], by rwa [X.tail_cons]⟩
  have e : X.cons t '' U = s ∩ {y | y 0 = t} := by
    ext y
    constructor
    · rintro ⟨_, hx, rfl⟩; exact ⟨m hx, X.cons_zero ..⟩
    · rintro ⟨hy, e⟩
      exact ⟨y.tail, hy.2, cons_tail_of e⟩
  refine ⟨.of_leftInv m (smooth_cons (n := 1) t).continuous.continuousOn
    X.continuous_tail.continuousOn (fun _ _ => X.tail_cons ..), ?_⟩
  rw [e]
  exact relClosed_inter (isClosed_eq time_cont continuous_const)

lemma mid_zero {s : Set (X 3)} (hx : x ∈ s) : X.cons 0 x ∈ Middle.region s :=
  ⟨by rw [X.cons_zero]; exact ⟨le_rfl, zero_le_one⟩, by rwa [X.tail_cons]⟩

end general

/-! ## The gate -/

section gate

variable (h : P.Sound J) (B : Band)
include h

lemma nice : NiceBand P.d (band P B) := by
  cases B
  · exact niceBand_wide _
  · exact niceBand_pre h.far.d_pos

lemma inside : band P B ⊆ P.band := by
  cases B
  · exact Subset.rfl
  · exact preBand_subset h.far.d_pos

lemma radius (hy : y.tail ∈ P.band) : 0 < rad y :=
  (sub_pos.mpr h.far.d_lt).trans hy

lemma mid_basic : Basic (mid P B) :=
  basic (h.mid.regular (nice h B)) (P.mid.lc (nice h B))

lemma far_basic : Basic (far P B) :=
  basic (h.far.regular (nice h B)) (P.far.lc (nice h B))

lemma mid_good (hy : y ∈ Middle.region P.band) : P.mid.GoodAt y :=
  h.mid.good _ ((nice h .wide).mid_domain hy)

omit h in
lemma mid_temporal (g : P.mid.GoodAt y) :
    TemporalAt 80 P.mid.g y :=
  .of_metricAt (g.reg.lower (by decide)) g.temporal

lemma belt_center (hx : x ∈ P.band) : X.cons 1 x ∈ belt P :=
  mem_interior_iff_mem_nhds.mpr (h.mid.collar x hx)

lemma extra_reg : (extra P B).Regular 40 := by
  have th : Thick {y : X 4 | y.tail ∈ band P B} := by
    simpa only [mem_univ, true_and] using thick_univ.band (nice h B).thick
  refine ST.regular_coord_temporal (th.relOpen ?_) fun y hy =>
    (mid_temporal (interior_subset hy.2)).of_le (by decide)
  exact ⟨inter_subset_left, fun _ m => inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds m.2))⟩

lemma gate_first (hx : x ∈ P.band) :
    ∀ᶠ y in 𝓝 (X.cons 1 x), (gate P B).First y := by
  filter_upwards [(time_eventually 1 x).eventually (lt_mem_nhds zero_lt_one),
    wide_eventually hx,
    (show IsOpen (belt P) from isOpen_interior).mem_nhds (belt_center h hx)]
    with y (pos : 0 < y 0) hy belt
  have g : P.mid.GoodAt y := interior_subset belt
  refine ⟨?_, ?_, ?_, (contDiff_apply ℝ ℝ _).contDiffAt.sub contDiffAt_const,
    margin_reg B (radius h hy), g.reg.lower (by decide), fun _ => g.temporal, ?_,
    fun _ _ => g.vac, fun _ e => margin_null B e g.null,
    fun _ _ => mid_hue P B pos.ne'⟩
  · intro m
    exact ⟨⟨m.2, belt⟩, sub_nonpos.mpr m.1.2, fun e =>
      ⟨y.tail, m.2, cons_tail_of (sub_eq_zero.mp e)⟩⟩
  · exact fun c lt => ⟨⟨pos.le, (sub_neg.mp lt).le⟩, c.1⟩
  · exact fun _ => ⟨fun c => (scope B hy).mp c.1, fun e => ⟨(scope B hy).mpr e, belt⟩⟩
  · intro _
    change IsTime _ _ (fun i => pd i (fun v : X 4 => v 0 - 1) y)
    rw [Cut.pd_time]
    exact g.temporal.isTime

lemma neg_gate : -P.far.gate < 0 := neg_neg_of_pos h.far.gate_pos

lemma far_temporal (hy : y ∈ P.far.region P.band) : TemporalAt 80 P.far.g y :=
  let m := (nice h .wide).far_domain hy
  .of_metricAt ((h.far.metric m hy.1.2).lower (by decide)) (h.far.temporal m hy.1.2)

lemma far_null (hy : y ∈ P.far.region P.band) (e : margin B y = 0) :
    NullDeriv P.far.g dtCov (margin B) y := by
  refine margin_null B e (fun _ => ?_)
  have o := h.far.optical_g ((nice h .wide).far_domain hy) hy.1.2
  have t := o.dt_isTime (div_pos_of_neg_of_neg hy.1.2 o.ret_neg)
  apply (o.oriented.lightlike_iff t).mp
  have d : (fun i => pd i rad y) = -Opt.du y := by
    have eq : rad = fun y => -ret y := funext fun _ => (neg_neg _).symm
    funext i
    rw [eq, pd_neg]; rfl
  rw [d, Mat.mv_neg, o.raise_du, neg_smul, neg_neg]
  exact o.lightlike_L.smul (inv_pos.mpr o.f_pos)

lemma gate_second (hx : x ∈ P.band) :
    ∀ᶠ y in 𝓝 (X.cons (-P.far.gate) x), (gate P B).Second y := by
  have m : X.cons (-P.far.gate) x ∈ P.far.region P.band := by
    exact ⟨by rw [X.cons_zero]; exact ⟨le_rfl, neg_gate h⟩, by rwa [X.tail_cons]⟩
  filter_upwards [(far_temporal h m).eventually (by decide),
    wide_eventually hx,
    time_eventually _ x (gt_mem_nhds (neg_gate h))]
    with y g hy lt
  have m (le : -P.far.gate ≤ y 0) : y ∈ P.far.region P.band := ⟨⟨le, lt⟩, hy⟩
  refine ⟨?_, margin_reg B (radius h hy), g,
    fun le => h.far.vac_g ((nice h .wide).far_domain (m le)) lt,
    fun le => far_null h B (m le), fun _ _ => rfl⟩
  exact ⟨fun r => ⟨r.1.1, (scope B hy).mp r.2⟩,
    fun r => ⟨⟨r.1, lt⟩, (scope B hy).mpr r.2⟩⟩

omit h in
lemma gate_eq (x : X 3) :
    (gate P B).Γ (X.cons (-P.far.gate) x) = X.cons 1 x := by
  change X.cons _ _ + X.cons _ _ = _
  rw [← X.cons_add, add_zero]
  congr 1; ring

lemma gate_slice (hx : x ∈ P.band) : (gate P B).Slice x := by
  have e : (gate P B).d ((gate P B).Γ (X.cons (-P.far.gate) x)) =
      (gate P B).e (X.cons (-P.far.gate) x) := by
    rw [gate_eq]
    change margin B _ = margin B _
    cases B
    · rfl
    · simp only [margin, rad_cons]
  refine ⟨congrArg _ e, fun _ => ?_, fun _ => ?_⟩
  · exact (mid_hue P B (y := (gate P B).Γ (X.cons (-P.far.gate) x))
      (by rw [gate_eq, X.cons_zero]; exact one_ne_zero)).trans (congrArg hue e)
  · rw [show (gate P B).Γ ∘ X.cons (gate P B).t = X.cons 1 from funext (gate_eq B)]
    exact h.gate x hx

lemma gate_ready (hx : x ∈ P.band) : (gate P B).Ready x := by
  refine ⟨X.cons_zero (-P.far.gate) x, gate_eq B x, contDiffAt_id.add contDiffAt_const,
    ?_, ?_, gate_first h B hx, gate_second h B hx, ?_⟩
  · refine Mat.det_ne_iff.mpr ?_
    intro v w e
    rw [jac_mv, jac_mv] at e
    unfold gate at e
    simpa using e
  · refine Eventually.of_forall fun y => ?_
    change (y + X.cons (1 + P.far.gate) (0 : X 3)) 0 - 1 = y 0 - -P.far.gate
    rw [Pi.add_apply, X.cons_zero]; ring
  · change ∀ᶠ y in 𝓝 (X.cons (-P.far.gate) x).tail, _
    rw [X.tail_cons]
    exact mem_of_superset ((isOpen_wideBand _).mem_nhds hx) fun _ => gate_slice h B

theorem build_gate : Nonempty (GateJoin P B) := by
  have s : (gate P B).Sound :=
    ⟨mid_basic h B, far_basic h B, extra_reg h B,
      slice_emb (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) _,
      slice_emb (show -P.far.gate ∈ Ico (-P.far.gate) 0 from ⟨le_rfl, neg_gate h⟩) _,
      fun _ hx => gate_ready h B (inside h B hx)⟩
  obtain ⟨_, _, _, w⟩ := s.joint.weld
  exact ⟨⟨_, _, _, w⟩⟩

end gate

/-! ## The fold -/

open EarlySlab
open SignType (sign)

section fold
open Extensions
variable (h : P.Sound J)
include h

lemma fold_first (hz : z ∈ P.early.seam) :
    ∀ᶠ y in 𝓝 (Fold.early z), (fold P).First y := by
  have hz0 := h.early.seam_pos hz
  have r : 0.45 < rad (Fold.early z) := by
    rw [Fold.rad_early hz0]; exact lt_of_lt_of_le (by norm_num [Fold.r0]) (Fold.r_ge z)
  have hy := (h.early.trim_sub (h.early.seam_maps hz)).1
  have m := (h.early.useAt hy).metric
  have g := h.early.gap_reg hy.2.1.le (lt_trans (by norm_num) r)
  filter_upwards [zone_above hy, rad_cont.continuousAt.eventually (lt_mem_nhds r),
    m.ev (by decide), g.ev (by decide)] with y za (ry : 0.45 < rad y) met gap
  refine ⟨?_, fun c => trim_of_neg c, ?_,
    (μ_reg (lt_trans (by norm_num) ry)).lower le_top,
    gap.lower (by decide), met.lower (by decide), fun c => (h.early.useAt c.1).oriented,
    fun c => h.early.μ_time c.1 ry.le,
    fun _ c => (h.early.ric c).trans (zero_smul ..),
    fun le e => (h.early.gap_null (za le) e).2.2.2, ?_⟩
  · intro s
    exact ⟨h.early.trim_sub s, s.2.1, fun e => h.early.mem_seam_iff.mpr ⟨s, e⟩⟩
  · exact fun le => ⟨fun c => c.2, fun g => ⟨za le, g⟩⟩
  · intro lt _
    have ne : 0 < y 0 := lt.trans_le (Fold.height_le_right _ _)
    exact ite_eq_right ne.ne'

lemma fold_second (hx : x ∈ P.band) :
    ∀ᶠ y in 𝓝 (X.cons 0 x), (fold P).Second y := by
  have m := mid_zero hx
  filter_upwards [(mid_temporal (mid_good h m)).eventually (by decide),
    wide_eventually hx,
    time_eventually 0 x (gt_mem_nhds zero_lt_one)] with y g hy (lt : y 0 < 1)
  have k (le : 0 ≤ y 0) := mid_good h (y := y) ⟨⟨le, lt.le⟩, hy⟩
  refine ⟨?_, margin_reg .pre (radius h hy), g, fun le => (k le).vac,
    fun le e => margin_null .pre e (k le).null, fun l _ => mid_hue P .pre l.ne'⟩
  exact ⟨fun r => ⟨r.1.1, (scope .pre hy).mp r.2⟩,
    fun r => ⟨⟨r.1, lt.le⟩, (scope .pre hy).mpr r.2⟩⟩

lemma mid_data (hx : x ∈ P.band) :
    (induced (X.cons 0) P.mid.g).eval x = (P.mid.foldData.pull P.mid.label).eval x := by
  have hz := P.mid.mem_labels hx
  have ex := h.mid.loc_label hx
  have g := mid_temporal (mid_good h (y := X.cons 0 (P.mid.loc (P.mid.label x)))
    (mid_zero (by rwa [ex])))
  have i : P.mid.foldData.eval (P.mid.label x) =
      ((induced (X.cons 0) P.mid.g).pull P.mid.loc).eval (P.mid.label x) :=
    induced_precomp ((h.mid.loc_reg _ hz).lower (by decide)) (h.mid.det_loc hz)
      (smooth_cons 0).contDiffAt (g.metricAt.lower (by decide)) g.temporal
      (pullMetric_cons_pos g.temporal)
  rw [CData.pull_congr i,
    ← CData.pull_comp _ ((h.mid.label_reg _ hx).diff (by decide))
      ((h.mid.loc_reg _ hz).diff (by decide)),
    pull_eq (h.mid.loc_label_eventually hx), CData.pull_id]

lemma label_face (hx : x ∈ P.band) : P.mid.label x ∈ P.early.face ↔ x ∈ preBand := by
  rw [h.face]
  refine ⟨?_, fun a => mem_image_of_mem _ a⟩
  rintro ⟨q, hq, e⟩
  rwa [← h.mid.loc_label hx, ← e, h.mid.loc_label (inside h .pre hq)]

lemma loc_face (hz : z ∈ P.early.face) :
    P.mid.loc z ∈ preBand ∧ P.mid.label (P.mid.loc z) = z := by
  rw [h.face] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [h.mid.loc_label (inside h .pre hx)]
  exact ⟨hx, rfl⟩

lemma len_edge (hx : x ∈ P.band) (hs : Fold.width ≤ Fold.s (P.mid.label x)) :
    1 < len x := by
  have ge : -0.77 ≤ Fold.s (P.mid.label x) :=
    (show -0.77 ≤ Fold.width by norm_num [Fold.width]).trans hs
  have f := h.early.mem_face ge
  have e := h.edge _ f
  rw [h.mid.loc_label hx] at e
  exact lt_of_le_of_ne ((label_face h hx).mp f) (fun he =>
    (lt_of_lt_of_le (h.early.sEdge_bound _).2 ge).ne (e.mp he.symm))

omit h in
lemma flat_cons (P : Pieces) (x : X 3) :
    flatChange P (X.cons 0 x) = X.cons 0 (P.mid.label x) := by
  rw [flatChange, X.cons_zero, X.tail_cons]

omit h in
lemma fold_eq (P : Pieces) :
    (fold P).Γ ∘ X.cons 0 = Fold.early ∘ P.mid.label := by
  funext x
  change unfoldCoord (flatChange P (X.cons 0 x)) = _
  rw [flat_cons, unfoldCoord_cons]; rfl

lemma fold_slice (hx : x ∈ P.band) (sz : Fold.s (P.mid.label x) ∈ Ioo (-0.95) 0.01) :
    (fold P).Slice x := by
  let z := P.mid.label x
  have range : Fold.s z ∈ Ioo (-0.95) 0.02 := ⟨sz.1, sz.2.trans (by norm_num)⟩
  let d := P.early.gap (Fold.early z)
  have lo : 0 ≤ d ↔ 1 ≤ len x :=
    (h.early.face_gap range).symm.trans (label_face h hx)
  have zero (ge : 1 ≤ len x) : d = 0 ↔ len x = 1 := by
    have e := h.edge _ ((label_face h hx).mpr ge)
    rw [h.mid.loc_label hx] at e
    exact (h.early.edge_gap range).symm.trans e.symm
  have eq : (fold P).Γ (X.cons (fold P).t x) = Fold.early z :=
    congrFun (fold_eq P) x
  have mar : (fold P).e (X.cons (fold P).t x) = len x - 1 := by
    change rad (X.cons 0 x) - 1 = _
    rw [rad_cons]
  constructor
  -- Gap signs by edge identification.
  · rw [mar, eq]
    change sign d = _
    rcases lt_trichotomy 1 (len x) with l | e | l
    · have pos : 0 < d := (lo.mpr l.le).lt_of_ne' (mt (zero l.le).mp l.ne')
      rw [sign_eq_one_iff.mpr pos, sign_eq_one_iff.mpr (sub_pos.mpr l)]
    · rw [(zero e.le).mpr e.symm, ← e, sub_self]
    · have neg := not_le.mp (mt lo.mp l.not_ge)
      rw [sign_eq_neg_one_iff.mpr neg, sign_eq_neg_one_iff.mpr (sub_neg.mpr l)]
  -- Tags: foot labeling starts at the same Fold.width on both sides.
  · rw [mar, eq, sub_nonneg]
    intro ge
    change earlyTag P (Fold.early z) = midTag P .pre (X.cons 0 x)
    simp only [earlyTag, Fold.early_zero, Fold.tau_eq_zero,
      midTag, rad_cons, X.cons_zero, true_and, X.tail_cons]
    by_cases s : Fold.width ≤ Fold.s z
    · rw [ite_eq_left s, ite_eq_right (len_edge h hx s).ne', ite_eq_left s,
        Fold.early_eq s, X.tail_cons]
      rfl
    · rw [ite_eq_right s, ite_eq_right s]
      change hue d = _
      simp only [hue, zero ge]
  -- Data: pull label-coordinate agreement along x ↦ z.
  · rw [mar, sub_nonneg]
    intro ge
    have f := (label_face h hx).mpr ge
    have u := h.early.useAt (early_zone range)
    change (induced ((fold P).Γ ∘ X.cons 0) P.early.g orient).eval x =
      (induced (X.cons 0) P.mid.g).eval x
    rw [fold_eq, induced_precomp ((h.mid.label_reg _ hx).lower (by decide))
      (h.mid.det_label hx) ((Fold.early_reg (h.early.face_pos f)).lower le_top)
      (u.metric.lower (by decide)) u.oriented (h.early.foldData_pos range), mid_data h hx]
    exact CData.pull_congr (h.fold _ f sz.2.le)

omit h in
lemma spatial_reg {f : X 3 → X 3} (hf : CAt 100 f y.tail) :
    CAt 100 (fun p : X 4 => X.cons (p 0) (f p.tail)) y :=
  (contDiff_apply ℝ ℝ _).contDiffAt.xcons (hf.comp _ X.contDiff_tail.contDiffAt)

lemma fold_ready (hz : z ∈ P.early.seam) : (fold P).Ready z := by
  let x := P.mid.loc z
  let p := X.cons 0 x
  have f := loc_face h hz.1
  have hx := inside h .pre f.1
  have pos := h.early.face_pos hz.1
  have l : CAt 100 P.mid.label x := h.mid.label_reg _ hx

  have eq : flatChange P p = X.cons 0 z := by rw [flat_cons, f.2]
  have cf : CAt 100 (flatChange P) p := spatial_reg (by rw [X.tail_cons]; exact l)
  have eq2 : unfoldCoord (flatChange P p) = Fold.early z := by rw [eq, unfoldCoord_cons]
  have cu := unfoldCoord_reg (hy := show 0 < rad (flatChange P p) by rwa [eq, rad_cons])
  have cu' := foldCoord_reg (hy := show 0 < rad (unfoldCoord (flatChange P p)) by
    rw [eq2, Fold.rad_early pos]; exact Fold.r_pos z)
  have e : foldCoord ∘ unfoldCoord =ᶠ[𝓝 (flatChange P p)] id := by
    rw [eq]; exact right_fold pos
  have du := jac_left_det (cu'.diff le_top) (cu.diff le_top) e

  have df : (jac (flatChange P) p).det ≠ 0 := by
    let b (v : X 4) := X.cons (v 0) (P.mid.loc v.tail)
    have cb : CAt 100 b (flatChange P p) := by
      apply spatial_reg
      rw [flat_cons, X.tail_cons]
      exact h.mid.loc_reg _ (P.mid.mem_labels hx)
    have en : b ∘ flatChange P =ᶠ[𝓝 p] id := by
      filter_upwards [wide_eventually hx] with v hv
      simp only [b, flatChange, Function.comp_apply, X.cons_zero, X.tail_cons,
        h.mid.loc_label hv, X.cons_tail, id_eq]
    exact jac_left_det (cb.diff (by decide)) (cf.diff (by decide)) en

  refine ⟨X.cons_zero 0 x, eq2, ((cu.lower le_top).comp _ (cf.lower (by decide))), ?_, ?_,
    fold_first h hz, fold_second h hx, ?_⟩
  · change (jac (unfoldCoord ∘ flatChange P) p).det ≠ 0
    rw [jac_comp (cu.diff le_top) (cf.diff (by decide)), Mat.det_mm]
    exact mul_ne_zero du df
  · filter_upwards [cf.continuousAt.eventually e] with v hv
    change μ (unfoldCoord (flatChange P v)) = v 0 - 0
    simpa only [sub_zero, Function.comp_apply, id_eq, foldCoord, flatChange, X.cons_zero] using
      congrFun hv 0
  · have r : Fold.s (P.mid.label x) ∈ Ioo (-0.95) 0.01 := by
      rw [f.2]
      exact ⟨lt_trans (by norm_num) (h.early.face_bound hz.1),
        lt_of_le_of_lt hz.2 (by norm_num [Fold.width])⟩
    change ∀ᶠ _ in 𝓝 p.tail, _
    rw [X.tail_cons]
    filter_upwards [(isOpen_wideBand _).mem_nhds hx,
      l.continuousAt (Fold.continuous_s.continuousAt (isOpen_Ioo.mem_nhds r))]
      with w hw sw using fold_slice h hw sw

lemma start_emb : RelClosedEmbedding P.early.seam (Middle.region preBand) P.mid.start := by
  refine .of_compact h.early.compact_seam ?_ ?_ ?_
  · intro z hz
    exact mid_zero (loc_face h hz.1).1
  · intro z hz
    obtain ⟨m, e⟩ := loc_face h hz.1
    have l := P.mid.mem_labels (inside h .pre m)
    rw [e] at l
    exact (cons_cont.comp (h.mid.loc_reg _ l).continuousAt).continuousWithinAt
  · intro z hz w hw e
    have i := congrArg X.tail e
    simp only [Middle.start, X.tail_cons] at i
    exact (loc_face h hz.1).2.symm.trans ((congrArg _ i).trans (loc_face h hw.1).2)

lemma fold_sound : (fold P).Sound :=
  ⟨basic h.early.trim_regular h.early.trim_lc, mid_basic h .pre, h.early.through_regular,
    h.early.seam_emb, start_emb h, fun _ => fold_ready h⟩

end fold

/-! ## Keeping track of boundaries and data -/

open StableAttractors.ST

section sides

variable (h : P.Sound J) {B : Band} (M : GateJoin P .wide) {G : Goal}
  (ext : B = .pre → G.ext M.W.toST)
include h M ext

/-- Common case away from the start/fold interface. For the pre-band,
internal/staged points at the edge have access to the completed wide
gate join, using the piece map in the wide band, or at the seam,
the seam model in the wide band. -/
lemma ok_band {s s' : Set (X 4)} {g : Field4} {k : X 4 → Color}
    (hs : (coord s g).Regular 40) (hs' : (coord s' g).Regular 40)
    (hy : y.tail ∈ band P B)
    (acc : ∃ f, (coord s' g).PieceAt M.W.toST 40 f y)
    (near : ∀ᶠ p in 𝓝 y, p.tail ∈ P.band →
      (p ∈ s ↔ p.tail ∈ band P B) ∧ p ∈ s' ∧ k p = hue (margin B p) ∧
        (margin B p = 0 → NullDeriv g dtCov (margin B) p)) :
    Ok G (box s g k) y := by
  have hx := inside h B hy
  have ev := X.continuous_tail.continuousAt ((isOpen_wideBand _).mem_nhds hx)
  have m := (near.self_of_nhds hx).1.mpr hy
  have n : s' ∈ 𝓝 y :=
    (near.and ev).mono fun _ hp => (hp.1 hp.2).2.1
  refine ok_hue hs m (margin_reg B (radius h hx)) ?_ ?_
  · filter_upwards [near, ev] with p r t
    obtain ⟨e, _, k, n⟩ := r t
    exact ⟨e.trans (scope B t), fun _ => k, n⟩
  · intro d
    have e : B = .pre := by
      cases B
      · exact (one_ne_zero d).elim
      · rfl
    obtain ⟨f, hf⟩ := acc
    exact ⟨_, ext e, M.weld.basic.reg, f ∘ id,
      hf.comp (S := coord s g) (T := coord s' g) (f := id) (p := y)
        (piece_id hs.thick m (mem_nhdsWithin_of_mem_nhds n))
        hs hs' M.weld.basic.reg (by decide) m,
      hf.interior hs' M.weld.basic.reg
        (Atlas.interior_euclid.mpr (mem_interior_iff_mem_nhds.mpr n))⟩

lemma ok_far (hy : y ∈ P.far.region (band P B))
    (ho : y ∉ X.cons (-P.far.gate) '' band P B) : Ok G (far P B) y := by
  have lt : -P.far.gate < y 0 :=
    lt_of_le_of_ne hy.1.1 fun e => ho ⟨_, hy.2, cons_tail_of e.symm⟩
  refine ok_band h M ext (far_basic h B).reg (far_basic h .wide).reg hy.2
    ⟨_, M.weld.right.pieceAt ⟨hy.1, inside h B hy.2⟩⟩ ?_
  filter_upwards [time_cont.continuousAt (Ico_mem_nhds lt hy.1.2)] with p t
  exact fun x => ⟨⟨fun r => r.2, fun a => ⟨t, a⟩⟩, ⟨t, x⟩, rfl, far_null h B ⟨t, x⟩⟩

lemma ok_middle (hy : y ∈ Middle.region (band P B))
    (ho : y ∉ X.cons 1 '' band P B)
    (foot : ∀ x ∈ band P B, X.cons 0 x = y → Ok G (mid P B) (X.cons 0 x)) :
    Ok G (mid P B) y := by
  have lt : y 0 < 1 := lt_of_le_of_ne hy.1.2
    fun e => ho ⟨_, hy.2, cons_tail_of e⟩
  rcases hy.1.1.eq_or_lt with e | pos
  · have eq := cons_tail_of e.symm
    exact eq ▸ foot y.tail hy.2 eq
  refine ok_band h M ext (mid_basic h B).reg (mid_basic h .wide).reg hy.2
    ⟨_, M.weld.left.pieceAt ⟨hy.1, inside h B hy.2⟩⟩ ?_
  filter_upwards [time_cont.continuousAt (Ioo_mem_nhds pos lt)] with p t
  have tp : p 0 ∈ Icc (0 : ℝ) 1 := ⟨t.1.le, t.2.le⟩
  exact fun x => ⟨⟨fun r => r.2, fun a => ⟨tp, a⟩⟩, ⟨tp, x⟩, mid_hue P B t.1.ne',
    fun e => margin_null B e (mid_good h ⟨tp, x⟩).null⟩

lemma ok_extra (hx : x ∈ band P B) : Ok G (extra P B) (X.cons 1 x) := by
  have xw := inside h B hx
  refine ok_band h M ext (extra_reg h B) (extra_reg h .wide)
    (by rwa [X.tail_cons]) ?_ ?_
  · obtain ⟨f, m, e⟩ := M.weld.realize x xw
    change f _ = X.cons 1 x at e
    have mw := M.weld.left.reg.maps (M.weld.emb_a.maps xw)
    obtain ⟨_, b, _⟩ := m.inverse mw M.weld.basic.reg (extra_reg h .wide)
    rw [← e]
    exact ⟨_, b.openAt.toPieceAt⟩
  · filter_upwards [(show IsOpen (belt P) from isOpen_interior).mem_nhds
      (belt_center h xw), time_eventually 1 x (lt_mem_nhds zero_lt_one)]
      with p inbelt (pos : 0 < p 0)
    have m : P.mid.GoodAt p := interior_subset inbelt
    exact fun y => ⟨⟨fun r => r.1, fun a => ⟨a, inbelt⟩⟩, ⟨y, inbelt⟩, mid_hue P B pos.ne',
      fun e => margin_null B e m.null⟩

end sides

namespace GateJoin
variable (M : GateJoin P .wide)

def mf : MF P := ⟨M.W.toST, M.i, M.j⟩

lemma complete (h : P.Sound J) : Complete emptyGoal M.W := by
  have ext : Band.wide = .pre → emptyGoal.ext M.W.toST := by rintro ⟨⟩
  refine M.weld.complete ?_ (fun _ => ok_far h M ext) (fun _ => ok_extra h M ext)
  intro y hy ho
  refine ok_middle h M ext hy ho ?_
  intro x hx _
  have good := mid_good h (mid_zero hx)
  refine ok_foot (mid_basic h .wide).reg x id contDiffAt_id
    (by rw [jac_id, Mat.det_one]; exact one_ne_zero)
    (good.reg.lower (by decide)) good.temporal.isTime ?_ (fun _ v => v.elim)
  filter_upwards [time_eventually 0 x (gt_mem_nhds zero_lt_one),
    wide_eventually hx]
    with p (lt : p 0 < 1) b
  exact ⟨⟨fun r => r.1.1, fun le => ⟨⟨le, lt.le⟩, b⟩⟩, fun _ => rfl⟩

lemma foot : M.mf.foot = M.W.foot := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have m := mid_zero hx
    refine ⟨M.weld.left.reg.maps m, x, (M.weld.tag_i _ m).trans ?_⟩
    change midTag P .wide _ = _
    rw [midTag, X.cons_zero, ite_eq_left rfl, X.tail_cons]
  · rintro p ⟨m, z, e⟩
    rw [← M.weld.cover] at m
    rcases m with (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · rw [M.weld.tag_i _ hy] at e
      change midTag P .wide y = _ at e
      rw [midTag] at e
      split at e
      next t => exact ⟨y.tail, hy.2, congrArg M.i (cons_tail_of t)⟩
      next => cases e
    · rw [M.weld.tag_j _ hy] at e
      exact (hue_not_foot 1 _ e).elim

lemma sound (h : P.Sound J) : M.mf.Sound := by
  refine ⟨M.weld.basic.reg, M.weld.basic.sc,
    ⟨M.weld.left, M.weld.right, M.weld.overlap⟩, M.weld.cover, ?_⟩
  rw [M.foot]
  exact (M.complete h).base (fun _ => id)

end GateJoin

variable {v : CData (X 3)}

section initial

variable (h : P.Sound J)
include h

lemma early_len (hy : y ∈ P.early.trimSet) (e : y 0 = 0) :
    len y.tail ≤ Fold.r0 + Fold.width :=
  h.early.trim_initial.mp (by rw [cons_tail_of e]; exact hy)

variable (m : P.FitsInitial v) (M : GateJoin P .wide)
include m M

lemma ok_through (hy : y ∈ P.early.trimSet) :
    Ok (goal P M v) (through P) y := by
  rcases hy.1.eq_or_lt with e | pos
  · obtain ⟨x, rfl⟩ : ∃ x, X.cons 0 x = y := ⟨y.tail, cons_tail_of e.symm⟩
    have le : len x ≤ 0.48 :=
      (h.early.trim_initial.mp hy).trans (by norm_num [Fold.r0, Fold.width])
    have z := (h.early.trim_sub hy).1
    have le' : rad (X.cons 0 x) ≤ 0.75 := by rw [rad_cons]; exact le.trans (by norm_num)
    have lt := lt_of_le_of_lt le' (by norm_num : (0.75 : ℝ) < 1)
    have g := h.early.useAt z
    refine ok_foot h.early.through_regular x id contDiffAt_id
      (by rw [jac_id, Mat.det_one]; exact one_ne_zero)
      (g.metric.lower (by decide)) (g.time_inner lt.le) ?_ ?_
    · have d := h.early.gap_pos z.2.1.le (le'.trans (by norm_num))
      filter_upwards [zone_iff z, h.early.eventually_gap_pos z.2.1 d] with p iff dp
      refine ⟨⟨fun a => a.1.1, fun a => ⟨iff.mpr a, dp.le⟩⟩, fun _ => ?_⟩
      rw [earlyTag, hue, ite_eq_right dp.ne']; rfl
    · rintro _ rfl
      rw [CData.pull_id, m.early x le]
      exact (StableAttractors.induced_congr .rfl (g.eq_inner lt) (orient_inner le')).symm
  have t := h.early.trim_sub hy
  have z : zone ∈ 𝓝 y := by
    filter_upwards [zone_iff t.1, time_cont.continuousAt (lt_mem_nhds pos)]
      with p iff (lt : 0 < p 0) using iff.mpr lt.le
  rcases t.2.eq_or_lt with e | d
  · refine ok_hue h.early.through_regular t
      ((h.early.gap_null t.1 e.symm).2.2.1.lower (by decide)) ?_ ?_
    · filter_upwards [z, time_cont.continuousAt (lt_mem_nhds pos)]
        with p zp (lt : 0 < p 0)
      exact ⟨and_iff_right zp, fun _ => ite_eq_right lt.ne',
        fun e => (h.early.gap_null zp e).2.2.2⟩
    · exact fun _ => ⟨_, Or.inl rfl, h.early.aux_regular, id,
        piece_id h.early.through_thick t (mem_nhdsWithin_of_mem_nhds z),
        Atlas.interior_euclid.mpr (mem_interior_iff_mem_nhds.mpr z)⟩
  · apply ok_blank
    filter_upwards [z, time_cont.continuousAt (lt_mem_nhds pos),
      h.early.eventually_gap_pos t.1.2.1 d] with p zp (lt : 0 < p 0) dp
    exact ⟨⟨zp, dp.le⟩, by rw [earlyTag, ite_eq_right lt.ne', hue, ite_eq_right dp.ne']⟩

lemma ok_early (hy : y ∈ P.early.trimSet)
    (ho : y ∉ Fold.early '' P.early.seam) :
    Ok (goal P M v) (early P) y := by
  have lt : μ y < 0 := lt_of_le_of_ne hy.2.1 fun e =>
    ho (h.early.mem_seam_iff.mpr ⟨hy, e⟩)
  have mf : Match (early P) (through P) id y := by
    apply match_id h.early.trim_thick hy
    filter_upwards [continuous_μ.continuousAt (gt_mem_nhds lt)]
      with p l using ⟨fun m => h.early.trim_sub m, fun m => trim_of_neg m l⟩
  exact mf.ok_back hy h.early.trim_regular h.early.through_regular (ok_through h m M hy)

lemma ok_start (hx : x ∈ preBand)
    (ho : X.cons 0 x ∉ P.mid.start '' P.early.seam) :
    Ok (goal P M v) (mid P .pre) (X.cons 0 x) := by
  have b := inside h .pre hx
  have f := (label_face h b).mpr hx
  have lt : Fold.width < Fold.s (P.mid.label x) := lt_of_not_ge fun ge =>
    ho ⟨_, ⟨f, ge⟩, congrArg _ (h.mid.loc_label b)⟩
  have r := len_edge h b lt.le
  have w : -Fold.r0 < Fold.s (P.mid.label x) :=
    lt_trans (by norm_num [Fold.r0, Fold.width]) lt
  have a := h.mid.label_reg _ b
  have c := Fold.launch_reg (h.early.face_pos f)
  have g := mid_good h (mid_zero b)

  refine ok_foot (mid_basic h .pre).reg x (label P)
    ((c.lower le_top).comp _ (a.lower (by decide))) ?_
    (g.reg.lower (by decide)) g.temporal.isTime ?_ ?_
  · rw [label, jac_comp (c.diff le_top) (a.diff (by decide)), Mat.det_mm]
    exact mul_ne_zero (Fold.det_launch w) (h.mid.det_label b)
  · filter_upwards [time_eventually 0 x (gt_mem_nhds zero_lt_one),
      tail_tendsto (continuous_len.continuousAt (lt_mem_nhds r)),
      tail_tendsto (a.continuousAt (Fold.continuous_s.continuousAt (lt_mem_nhds lt)))]
      with p (t : p 0 < 1) (r : 1 < rad p) (l : Fold.width < Fold.s (P.mid.label p.tail))
    refine ⟨⟨fun m => m.1.1, fun le => ⟨⟨le, t.le⟩, r.le⟩⟩, fun _ => ?_⟩
    simp only [midTag, ite_eq_right r.ne', l.le, and_true]
  · rintro _ rfl
    rw [mid_data h b, label, CData.pull_comp _ (a.diff (by decide)) (c.diff le_top)]
    exact CData.pull_congr (m.late _ lt.le)

end initial

/-! ## Final assembly -/

/-- Two gate joins followed by gluing `early` with the second of these. -/
structure Plan (P : Pieces) where
  M : GateJoin P .wide
  N : GateJoin P .pre
  W : Part
  i : X 4 → W
  j : N.W → W
  w : Weld (early P) N.W (through P) id P.early.seam Fold.early
    (N.i ∘ P.mid.start) W i j

lemma off_gate (P : Pieces) (z : X 3) :
    P.mid.start z ∉ X.cons 1 '' preBand := by
  rintro ⟨_, _, e⟩
  have q := congrFun e 0
  rw [Middle.start, X.cons_zero, X.cons_zero] at q
  exact one_ne_zero q

lemma build_plan (h : P.Sound J) : Nonempty (Plan P) := by
  obtain ⟨M⟩ := build_gate h .wide
  obtain ⟨N⟩ := build_gate h .pre
  have r := (fold_sound h).joint.enlarge N.weld.basic N.weld.left.relClosedEmbedding
    (fun z hz => N.weld.match_i _ ((start_emb h).maps hz) (off_gate P z))
  obtain ⟨_, _, _, w⟩ := r.weld
  exact ⟨⟨M, N, _, _, _, w⟩⟩

namespace Plan
variable (p : Plan P) (h : P.Sound J)

include h in
/-- Verify promises: off the fold via the piece models (including at
the gate), on it via the through-model for the fold. -/
lemma complete (m : P.FitsInitial v) : Complete (goal P p.M v) p.W := by
  refine p.w.complete (fun _ => ok_early h m p.M) ?_
    (fun _ hz => ok_through h m p.M (h.early.seam_maps hz))
  have ext : Band.pre = .pre → (goal P p.M v).ext p.M.W.toST := fun _ => Or.inr rfl
  refine p.N.weld.all ?_ ?_ ?_
  · intro y hy o k
    apply p.N.weld.ok_i hy o
    refine ok_middle h p.M ext hy o ?_
    rintro x hx rfl
    exact ok_start h m p.M hx (fun ⟨z, hz, e⟩ => k ⟨z, hz, congrArg p.N.i e⟩)
  · exact fun y hy o _ => p.N.weld.ok_j hy o (ok_far h p.M ext hy o)
  · exact fun _ hx _ => p.N.weld.ok_at hx (ok_extra h p.M ext hx)

def left := p.j ∘ p.N.i

def right := p.j ∘ p.N.j

lemma gate : AtGate P preBand p.W.toST p.left p.right := by
  refine ⟨?_, ?_, ?_⟩
  · exact p.w.right.comp p.N.weld.left p.N.weld.bs.reg p.w.bt.reg p.w.basic.reg (by decide)
  · exact p.w.right.comp p.N.weld.right p.N.weld.bt.reg p.w.bt.reg p.w.basic.reg (by decide)
  · intro y hy z hz
    have inj := p.w.right.relClosedEmbedding.inj
    exact (show p.left y = p.right z ↔ p.N.i y = p.N.j z from
      ⟨inj (p.N.weld.left.reg.maps hy) (p.N.weld.right.reg.maps hz), congrArg p.j⟩).trans
      (p.N.weld.overlap y hy z hz)

lemma tag_left (hy : y ∈ Middle.region preBand) :
    p.W.tag (p.left y) = midTag P .pre y :=
  (p.w.tag_j _ (p.N.weld.left.reg.maps hy)).trans (p.N.weld.tag_i _ hy)

lemma tag_right (hy : y ∈ P.far.region preBand) :
    p.W.tag (p.right y) = hue (rad y - 1) :=
  (p.w.tag_j _ (p.N.weld.right.reg.maps hy)).trans (p.N.weld.tag_j _ hy)

lemma tag_early (hy : y ∈ P.early.trimSet) :
    p.W.tag (p.i y) = earlyTag P y :=
  p.w.tag_i _ hy

lemma cover :
    p.i '' P.early.trimSet ∪
      (p.left '' Middle.region preBand ∪ p.right '' P.far.region preBand) = p.W.pts := by
  rw [← p.w.cover, ← p.N.weld.cover, image_union, image_image, image_image]
  rfl

include h in
lemma fold_id (hy : y ∈ P.early.trimSet) {q} (hq : q ∈ Middle.region preBand) :
    p.i y = p.left q ↔ ∃ z ∈ P.early.seam, Fold.early z = y ∧ P.mid.start z = q := by
  rw [left, Function.comp_apply, p.w.overlap _ hy _ (p.N.weld.left.reg.maps hq)]
  exact exists_congr fun z => and_congr_right fun hz =>
    and_congr_right fun _ =>
      ⟨p.N.weld.left.relClosedEmbedding.inj ((start_emb h).maps hz) hq, congrArg p.N.i⟩

include h in
lemma disjoint : Disjoint (p.i '' P.early.trimSet) (p.right '' P.far.region preBand) := by
  apply disjoint_left.mpr
  rintro _ ⟨y, hy, rfl⟩ ⟨q, hq, e⟩
  obtain ⟨z, hz, _, a⟩ := (p.w.overlap _ hy _ (p.N.weld.right.reg.maps hq)).mp e.symm
  obtain ⟨_, b, c, _⟩ := (p.N.weld.overlap _ ((start_emb h).maps hz) _ hq).mp a
  exact off_gate P z ⟨_, b, c⟩

lemma early_foot (hy : y ∈ P.early.trimSet) :
    p.W.tag (p.i y) = .foot x ↔ y 0 = 0 ∧ y.tail = x := by
  rw [p.tag_early hy, earlyTag]
  by_cases e : y 0 = 0 <;> simp [e, hue_not_foot]

lemma read_mid (hy : y ∈ Middle.region preBand) (tag : p.W.tag (p.left y) = .foot x) :
    y 0 = 0 ∧ Fold.width ≤ Fold.s (P.mid.label y.tail) ∧ label P y.tail = x := by
  rw [p.tag_left hy, midTag] at tag
  split at tag
  · cases tag
  · split at tag
    next e => exact ⟨e.1, e.2, Color.foot.inj tag⟩
    next => cases tag

/-- The marking; next we verify uniqueness of points with given label. -/
def place (x : X 3) : p.W :=
  if len x ≤ Fold.r0 + Fold.width then p.i (X.cons 0 x)
  else p.left (P.mid.start (Fold.fold x))

lemma not_foot_right (hy : y ∈ P.far.region preBand) (x : X 3) :
    p.W.tag (p.right y) ≠ .foot x := by
  rw [p.tag_right hy]
  exact hue_not_foot _ _

include h

lemma place_mem (x : X 3) :
    p.place x ∈ p.W.pts ∧ p.W.tag (p.place x) = .foot x := by
  unfold place
  split
  next le =>
    have t := h.early.trim_initial.mpr le
    exact ⟨p.w.left.reg.maps t, (p.early_foot t).mpr ⟨X.cons_zero .., X.tail_cons ..⟩⟩
  next gt =>
    have pos : 0 < len x := lt_trans (by norm_num [Fold.r0, Fold.width]) (not_le.mp gt)
    have ge : Fold.width ≤ Fold.s (Fold.fold x) := by
      rw [Fold.s_fold pos]
      linarith only [not_le.mp gt]
    have f := h.early.mem_face (le_trans (by norm_num [Fold.width]) ge)
    obtain ⟨b, e⟩ := loc_face h f
    have r := mid_zero b
    have lt := len_edge h (inside h .pre b) (by rwa [e])
    refine ⟨p.gate.left.reg.maps r, ?_⟩
    rw [Middle.start, p.tag_left r, midTag, rad_cons, ite_eq_right lt.ne', X.cons_zero, X.tail_cons, e,
      ite_eq_left ⟨rfl, ge⟩, label, Function.comp_apply, e, Fold.launch_fold pos]

lemma place_eq {q} (hq : q ∈ p.W.pts) (tag : p.W.tag q = .foot x) : p.place x = q := by
  rw [← p.cover] at hq
  rcases hq with (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
  · obtain ⟨e, rfl⟩ := (p.early_foot hy).mp tag
    rw [place, ite_eq_left (early_len h hy e), cons_tail_of e]
  · let z := P.mid.label y.tail
    obtain ⟨e, (s : Fold.width ≤ Fold.s z), (hx : Fold.launch z = x)⟩ := p.read_mid hy tag
    have b := inside h .pre hy.2
    have f := (label_face h b).mpr hy.2
    have w := lt_of_lt_of_le (by norm_num [Fold.width, Fold.r0] : -Fold.r0 < _) s
    have eq : P.mid.start z = y := by rw [Middle.start, h.mid.loc_label b, cons_tail_of e]
    rw [place, ← hx, Fold.len_launch w.le, Fold.fold_launch w, eq]
    split
    next le =>
      have hz : z ∈ P.early.seam := ⟨f, le_of_add_le_add_left le⟩
      rw [← Fold.early_eq s]
      exact (p.fold_id h (h.early.seam_maps hz) hy).mpr ⟨z, hz, rfl, eq⟩
    next => rfl
  · exact (p.not_foot_right hy x tag).elim

end Plan

end Stitch
open Stitch

-- end internal

/-- Glue the pieces, retaining control at the horizon. -/
public theorem Pieces.Sound.join {P : Pieces} {J : ℕ} (h : P.Sound J)
    {v : CData (X 3)} (hf : P.FitsInitial v) :
    ∃ G : Joined P, G.Sound v := /-impl-/ by
  obtain ⟨p⟩ := build_plan h
  have c := p.complete h hf
  obtain ⟨r, e⟩ := c.realizes (v := v) rfl p.place (p.place_mem h) (fun _ _ => p.place_eq h)
  let G : Joined P := ⟨p.M.mf, p.W.toST, p.i, p.left, p.right, p.W.edge, p.place⟩
  change G.foot = p.W.foot at e
  refine ⟨G, p.M.sound h, p.w.basic.reg, p.w.basic.sc, p.w.left,
    fun _ hy _ => p.fold_id h hy, p.gate, p.disjoint h, p.cover, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]
    exact c.panel
  · rw [e]
    intro y hy
    exact ⟨fun ⟨_, _, t⟩ => ((p.early_foot hy).mp t).1,
      fun t => ⟨p.w.left.reg.maps hy, _, (p.early_foot hy).mpr ⟨t, rfl⟩⟩⟩
  · rw [e]
    exact disjoint_left.mpr (by rintro _ ⟨_, hy, rfl⟩ ⟨_, x, t⟩; exact p.not_foot_right hy x t)
  · intro y hy
    change (p.i y ∈ p.W.pts ∧ p.W.tag (p.i y) = .edge) ↔ _
    rw [and_iff_right (p.w.left.reg.maps hy), p.tag_early hy, earlyTag]
    split
    next ey =>
      exact iff_of_false (by intro t; cases t)
        (fun d => (h.early.gap_null (h.early.trim_sub hy).1 d).1.ne' ey)
    next => exact hue_edge _
  · intro y hy
    change (p.left y ∈ p.W.pts ∧ p.W.tag (p.left y) = .edge) ↔ _
    rw [and_iff_right (p.gate.left.reg.maps hy), p.tag_left hy, midTag]
    split
    · exact iff_of_true rfl ‹_›
    · exact iff_of_false (by split <;> intro eq <;> cases eq) ‹_›
  · intro y hy
    change (p.right y ∈ p.W.pts ∧ p.W.tag (p.right y) = .edge) ↔ _
    rw [and_iff_right (p.gate.right.reg.maps hy), p.tag_right hy, hue_edge, sub_eq_zero]
  · rintro q ⟨m, t⟩
    obtain ⟨_, (rfl | rfl), _, acc⟩ := ((c q m).at_edge t).2
    · exact .inl acc
    · exact .inr acc

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

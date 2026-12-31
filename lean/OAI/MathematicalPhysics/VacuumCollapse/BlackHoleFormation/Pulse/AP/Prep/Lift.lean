module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.Face
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.BoxDensity
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveBoxLemmas
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Problem
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveResidual

/-! # Boundary compatibility and lift specifications -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Margins for construction

The preparation will use normal jets calculated also slightly
beyond the actual faces, e.g. as coefficients in Taylor polynomials.
There we only need regularity and the open guard, *not* equations.

`Band` specifies precisely the regions of regularity and the guards,
at the order sufficient to build normal jets through degree n.
`Data` also asks admissibility on the box itself. -/

@[expose] public section

def baseW (B : Box) := B.bot B.lo
def topW (B : Box) := B.top B.lo

def vI (B : Box) (r : ℝ) := Icc (B.lo - r) (B.hi + r)
def wI (B : Box) (r : ℝ) := Icc (baseW B - r) (topW B + r)
def strip (B : Box) (r : ℝ) : Set Pt :=
  {p | p.v ∈ vI B r ∧ p.u ≠ 0}
def leftPad (B : Box) (r : ℝ) :=
  axisPart B.lo (baseW B - r) (topW B + r) angles
def scriPad (B : Box) (r : ℝ) :=
  scriPart (B.lo - r) (B.hi + r) angles

abbrev leftTrace (B : Box) (P : Problem) := Axis.tr (baseW B) P
abbrev leftJet (B : Box) := Side.axis.jet B.lo (baseW B)
abbrev bottomJet (B : Box) := Side.scri.jet B.lo (baseW B)

structure Frame (B : Box) (r : ℝ) : Prop where
  box : B.Good
  pos : 0 < r
  sep : ∀ v ∈ vI B r, B.bot v ≤ B.top v
  geom (v) : v ∈ vI B r → ContDiffAt ℝ ∞ B.bot v

variable {B : Box} {r : ℝ} {p : Pt}

lemma baseW_zero (hb : B.bot = 0) : baseW B = 0 := congrFun hb _

lemma axis_w (hp : p ∈ B.axis) : p.w ∈ Icc (baseW B) (topW B) := by
  rw [baseW, topW, ← hp.2]
  exact hp.1.2.1

lemma base_mem (hp : p ∈ B.axis) (hw : p.w = baseW B) : p ∈ B.base :=
  ⟨hp.1, by rw [hp.2]; exact hw⟩

lemma base_zero (hb : B.bot = 0) (hp : p ∈ B.base) : p.w = 0 :=
  hp.2.trans (congrFun hb _)

lemma baseW_corner (hp : p ∈ B.corner) : p.w = baseW B := by rw [hp.2.2, hp.1.2]; rfl

namespace Frame
variable (h : Frame B r)
include h

lemma v_pad : Icc B.lo B.hi ⊆ vI B r :=
  Icc_subset_Icc (sub_le_self _ h.pos.le) (le_add_of_nonneg_right h.pos.le)
lemma w_pad : Icc (baseW B) (topW B) ⊆ wI B r :=
  Icc_subset_Icc (sub_le_self _ h.pos.le) (le_add_of_nonneg_right h.pos.le)

lemma lo_mem : B.lo ∈ vI B r := h.v_pad (left_mem_Icc.mpr h.box.time.le)
lemma w_mem : baseW B ∈ wI B r := h.w_pad (left_mem_Icc.mpr (depth h.box).le)

lemma strip_mem (hp : p ∈ B.set) : p ∈ strip B r :=
  ⟨h.v_pad hp.1, hp.2.2⟩

lemma pad_axis (hp : p ∈ B.axis) : p ∈ leftPad B r :=
  ⟨hp.2, h.w_pad (axis_w hp), hp.1.2.2⟩
lemma pad_scri (hb : B.bot = 0) (hp : p ∈ B.base) : p ∈ scriPad B r :=
  ⟨base_zero hb hp, h.strip_mem hp.1⟩

lemma left_slab : cv.Slab cw B.lo (baseW B) (leftPad B r) :=
  slab_axisPart B.lo h.w_mem _
lemma scri_slab : cw.Slab cv 0 B.lo (scriPad B r) :=
  slab_scriPart h.lo_mem _

lemma base_tube (hp : p ∈ B.base) : p ∈ (B.baseBox.fatten r).set :=
  B.baseBox.subset_fatten h.pos.le ((h.box.baseBox_set).symm ▸ hp)

lemma pad_corner (hp : p ∈ leftPad B r) (hw : p.w = baseW B) : p ∈ B.corner := by
  have hh : p ∈ B.axis := by
    rw [axis_eq h.box]
    refine ⟨hp.1, ?_, hp.2.2⟩
    rw [hw]
    exact left_mem_Icc.mpr (depth h.box).le
  exact ⟨hh, base_mem hh hw⟩

lemma scri_left (hb : B.bot = 0) (hp : p ∈ scriPad B r) (hv : p.v = B.lo) :
    p ∈ leftPad B r :=
  ⟨hv, by rw [hp.1, ← baseW_zero hb]; exact h.w_mem, hp.2.2⟩

lemma scri_tube (hb : B.bot = 0) (hp : p ∈ scriPad B r) :
    p ∈ (B.baseBox.fatten r).set := by
  refine ⟨hp.2.1, ?_, hp.2.2⟩
  change p.w ∈ Icc (B.bot p.v - r) (B.bot p.v + r)
  rw [hp.1, congrFun hb, Pi.zero_apply]
  exact ⟨sub_le_self _ h.pos.le, le_add_of_nonneg_right h.pos.le⟩

lemma fat_left (hp : p ∈ leftPad B r) : p ∈ (B.fatten r).set := by
  refine ⟨by rw [hp.1]; exact h.lo_mem, ?_, hp.2.2⟩
  rw [hp.1]; exact hp.2.1

lemma fat_scri (hb : B.bot = 0) (hp : p ∈ scriPad B r) :
    p ∈ (B.fatten r).set :=
  let t := h.scri_tube hb hp
  ⟨t.1, ⟨t.2.1.1, t.2.1.2.trans (add_le_add (h.sep _ t.1) le_rfl)⟩, t.2.2⟩

end Frame

/-- Target regularity for the axis trace. We budget
`n+n+2` derivatives for the jet coefficients themselves at the two faces,
so we have ample room to differentiate a degree `n` lift from one face
to correct it at the other. -/
def traceOrder (n : ℕ) := n+n+2 + Normal.need n
/-- Sufficient input regularity. -/
def price (n : ℕ) := traceOrder n + 5

variable {n k : ℕ}

private lemma tracePos (n) : 1 ≤ traceOrder n := by unfold traceOrder; omega
lemma need_le (n) : Normal.need n ≤ traceOrder n := Nat.le_add_left ..
lemma traceOrder_le (n) : traceOrder n ≤ price n := Nat.le_add_right ..

private lemma need_price (n) : Normal.need n ≤ price n :=
  (need_le n).trans (traceOrder_le n)

lemma le_price (n) : n+n+2 ≤ price n := by unfold price traceOrder; omega

lemma price_mono : Monotone price := by
  intro n k h
  unfold price traceOrder
  have := Normal.need_mono h
  omega

/-- Regularity on the margins, tested also for families of problems.
Includes a guard (first three fields) to stay in the region of regular
coefficients. -/
structure Band (B : Box) (r : ℝ) (T : Test Problem) (n : ℕ) : Prop
    extends Frame B r where
  lapse (p : Pt) : p ∈ leftPad B r → 0 < T.base.l p
  jac (p : Pt) : p ∈ leftPad B r → 0 < Axis.jac (baseW B) T.base p
  scriGood : B.bot = 0 → ∀ p ∈ scriPad B r, (T.base.bot p).Good p.w (T.base.l p)
  e (p : Pt) : T.At (price n) (fun P _ => P.e) p
  l (p : Pt) : p ∈ (B.fatten r).set → T.At (price n) Problem.l p
  left (p : Pt) : p ∈ leftPad B r → T.At (price n) Problem.left p
  bot (p : Pt) : p ∈ (B.baseBox.fatten r).set → T.At (price n) Problem.bot p

/-- Single admissible problem plus guard + regularity on the margins. -/
structure Data (B : Box) (r : ℝ) (P : Problem) (n : ℕ) : Prop
    extends Band B r (Test.single P) n where
  works : P.Works (price n) B r

variable {P : Problem}

lemma Data.lower (d : Data B r P n) (hk : k ≤ n) : Data B r P k :=
  { d with
    e := fun p => (d.e p).lower (price_mono hk)
    l := fun p hp => (d.l p hp).lower (price_mono hk)
    left := fun p hp => (d.left p hp).lower (price_mono hk)
    bot := fun p hp => (d.bot p hp).lower (price_mono hk)
    works := d.works.of_le (Nat.cast_le.mpr (price_mono hk)) }

namespace Band

variable {T : Test Problem}
variable (d : Band B r T n)
include d

private lemma ini (p) (hp : p ∈ leftPad B r) (hw : p.w = baseW B) :
    T.At (price n) Problem.bot p :=
  d.bot p (d.base_tube (d.pad_corner hp hw).2)

private lemma ready :
    Axis.ReadyAt T (leftPad B r) (baseW B) (price n) :=
  ⟨fun p _ => d.e p, fun p hp => d.l p (d.fat_left hp), d.left, d.ini⟩

lemma trace (p) (hp : p ∈ leftPad B r) :
    T.At (traceOrder n) (leftTrace B) p :=
  (d.ready.tr_spec d.left_slab d.jac (tracePos n) le_rfl hp).1

private lemma axisReady :
    Side.axis.ReadyAt B.lo (baseW B) T (leftPad B r) (traceOrder n) where
  slab := d.left_slab
  good p hp := ⟨d.lapse p hp, (d.jac p hp).trans_eq (Axis.det_tr ..).symm⟩
  e p _ := (d.e p).lower (traceOrder_le n)
  l p hp := (d.ready.l p hp).lower (traceOrder_le n)
  tr := d.trace
  ic p hp hw := (d.ini p hp hw).lower (traceOrder_le n)

private lemma scriReady (hb : B.bot = 0) :
    Side.scri.ReadyAt B.lo (baseW B) T (scriPad B r) (traceOrder n) where
  slab := d.scri_slab
  good := d.scriGood hb
  e p _ := (d.e p).lower (traceOrder_le n)
  l p hp := (d.l p (d.fat_scri hb hp)).lower (traceOrder_le n)
  tr p hp := (d.bot p (d.scri_tube hb hp)).lower (traceOrder_le n)
  ic p hp hv := d.trace p (d.scri_left hb hp hv)

lemma leftJet_at (hk : k ≤ n) (hp : p ∈ leftPad B r) :
    T.At (n+n+2) (fun P => leftJet B P k) p :=
  d.axisReady.jet (Nat.add_le_add_left (Normal.need_mono hk) _) hp

lemma bottomJet_at (hb : B.bot = 0) (hk : k ≤ n) (hp : p ∈ scriPad B r) :
    T.At (n+n+2) (fun P => bottomJet B P k) p :=
  (d.scriReady hb).jet (Nat.add_le_add_left (Normal.need_mono hk) _) hp

end Band

namespace Data

variable (d : Data B r P n)
include d

lemma trace_cd (hp : p ∈ leftPad B r) :
    CD (traceOrder n) (leftTrace B P) p := (d.trace _ hp).cd

lemma leftJet_cd (hk : k ≤ n) (hp : p ∈ leftPad B r) :
    CD (n+n+2) (leftJet B P k) p := (d.leftJet_at hk hp).cd

lemma bottomJet_cd (hb : B.bot = 0) (hk : k ≤ n) (hp : p ∈ scriPad B r) :
    CD (n+n+2) (bottomJet B P k) p := (d.bottomJet_at hb hk hp).cd

lemma l_cd (hp : p ∈ B.set) : CD (price n) P.l p :=
  (d.l p (B.subset_fatten d.pos.le hp)).cd
lemma bot_cd (hp : p ∈ (B.baseBox.fatten r).set) : CD (price n) P.bot p :=
  (d.bot p hp).cd
lemma base_cd (hp : p ∈ B.base) : CD (price n) P.bot p :=
  d.bot_cd (d.base_tube hp)

lemma axis (hp : p ∈ B.axis) : AxisAt P.e P.l (leftTrace B P) p :=
  (d.ready.tr_spec d.left_slab d.jac (tracePos n) le_rfl (d.pad_axis hp)).2
    (det_axisPart _ ((sub_lt_self _ d.pos).trans ((depth d.box).trans
      (lt_add_of_pos_right _ d.pos))) angles_open)
    (d.lapse p (d.pad_axis hp)) (d.works.lapse p hp.1)

lemma axisValid : Side.axis.Valid B.lo (baseW B) P B.axis n where
  slab := slab_axis
  det := det_axis d.box
  l _ hp := (d.l_cd hp.1).lower (need_price n)
  tr _ hp := (d.trace_cd (d.pad_axis hp)).lower (need_le n)
  ic _ hp hw := (d.base_cd (base_mem hp hw)).lower (need_price n)
  face _ hp := d.axis hp

lemma scriValid (hb : B.bot = 0) : Side.scri.Valid B.lo (baseW B) P B.base n where
  slab := slab_base d.box hb
  det := det_base d.box hb
  l _ hp := (d.l_cd hp.1).lower (need_price n)
  tr _ hp := (d.base_cd hp).lower (need_price n)
  ic _ hp hv := (d.trace_cd (d.pad_axis ⟨hp.1, hv⟩)).lower (need_le n)
  face := d.works.scri hb

lemma corner (hp : p ∈ B.corner) : leftTrace B P p = P.bot p := by
  apply Axis.ini (baseW_corner hp)
  rcases eq_or_ne B.bot 0 with hb | hb
  · obtain ⟨_, h⟩ := d.works.corner hb
    have g := (h p hp).self_of_nhds.2 (B.set_subset_quadrant hp.1.1)
    rw [← g.bot hp.2.2, g.left hp.1.2]
  · exact (d.works.thick hb p hp.1.1 (by rw [hp.2.2, sub_self]; exact d.pos.le)).left hp.1.2

end Data

/-! ## Lift specification on both incoming faces

We distinguish matching boundary values, and matching normal jets.
Given high regularity of the function itself, a lift in the latter
sense solves the reduced equation to high order on both faces.
Conversely sufficiently many vanishing residual jets determine the
lift jets uniquely. -/

/-- In the spacelike case we lift exactly near the bottom. -/
def Thick (B : Box) (P : Problem) (f : Pt → State) : Prop :=
  B.bot ≠ 0 → ∀ p ∈ B.base, f =ᶠ[𝓝 p] P.bot

structure Trace (B : Box) (P : Problem) (f : Pt → State) : Prop where
  left : EqOn f (leftTrace B P) B.axis
  bot : EqOn f P.bot B.base
  thick : Thick B P f

structure Lift (B : Box) (P : Problem) (n : ℕ) (f : Pt → State) : Prop where
  left : Side.axis.Matches B.lo (baseW B) P B.axis n f
  bottom : B.bot = 0 → Side.scri.Matches B.lo (baseW B) P B.base n f
  thick : Thick B P f

/-- Finite jet vanishing of the reduced residual at both faces. -/
def Clean (B : Box) (P : Problem) (n : ℕ) (f : Pt → State) : Prop :=
  ∀ p ∈ B.axis ∪ B.base, Flat n (apRes P.e P.l f) p

variable {f : Pt → State}

lemma Lift.trace (h : Lift B P n f) : Trace B P f where
  left := h.left.trace
  bot p hp := by
    rcases eq_or_ne B.bot 0 with hb | hb
    · exact (h.bottom hb).trace hp
    · exact (h.thick hb p hp).self_of_nhds
  thick := h.thick

/-- A genuine solution germ of high order for checking compatibility. -/
structure Genuine (B : Box) (P : Problem) (n : ℕ) (f : Pt → State) (p : Pt) : Prop where
  here : P.SolvesAt B f p
  cd : CD (n+n+2) f p
  near : ∀ᶠ q in 𝓝 p, q ∈ B.set → FullAt P.e P.l f q

private lemma Genuine.small (h : Genuine B P n f p) : CD (n+1) f p :=
  h.cd.lower (by omega)

namespace Data

variable (d : Data B r P n)
include d

lemma l_two (hp : p ∈ B.set) : CD 2 P.l p :=
  (d.l_cd hp).lower (by have := le_price n; omega)

lemma left_two (hp : p ∈ B.axis) : CD 2 (leftTrace B P) p :=
  (d.axisValid.tr p hp).lower (by have := Normal.le_need n; omega)

private lemma flat_of_full (hp : p ∈ B.set) (hf : CD (n+1) f p)
    (h : ∀ᶠ q in 𝓝 p, q ∈ B.set → FullAt P.e P.l f q) :
    Flat n (apRes P.e P.l f) p := by
  have cl : CD n P.l p := (d.l_cd hp).lower (by have := le_price n; omega)
  refine d.box.eqJet_box hp
    (cd_apRes _ (h.self_of_nhds hp).good cl hf) contDiffAt_const ?_
  filter_upwards [hf.near, h] with q hq h hmem
  exact ((h hmem).reduced hq.diff).res

private lemma thick_gen (hb : B.bot ≠ 0) (hp : p ∈ B.set)
    (hw : p.w - B.bot p.v < r) :
    Genuine B P n P.bot p where
  here := d.works.thick hb p hp hw.le
  cd := by
    refine (d.bot_cd ?_).lower (le_price n)
    exact ⟨d.v_pad hp.1, ⟨(sub_le_self _ d.pos.le).trans hp.2.1.1,
      (sub_lt_iff_lt_add'.mp hw).le⟩, hp.2.2⟩
  near := by
    have hc : ContinuousAt (fun q : Pt => q.w - B.bot q.v) p :=
      continuousAt_fst.snd.sub ((d.box.tidy.cont_bot hp.1).comp continuousAt_fst.fst)
    exact (hc.eventually (gt_mem_nhds hw)).mono
      fun q h hq => (d.works.thick hb q hq h.le).full

lemma thick_base (hb : B.bot ≠ 0) (hp : p ∈ B.base) :
    Genuine B P n P.bot p :=
  d.thick_gen hb hp.1 (by rw [hp.2, sub_self]; exact d.pos)

lemma good (h : Trace B P f) (hp : p ∈ B.axis ∪ B.base) :
    (f p).Good p.w (P.l p) := by
  rcases hp with hp | hp
  · exact d.axisValid.good_match h.left hp
  rw [h.bot hp]
  rcases eq_or_ne B.bot 0 with hb | hb
  · exact (d.scriValid hb).good hp
  · exact (d.thick_base hb hp).here.full.good

/-- A lift through n gives clean residual through any order k < n. -/
lemma clean (hf : ∀ p ∈ B.set, CD (n+1) f p) (h : Lift B P n f) (hk : k < n) :
    Clean B P k f := by
  rintro p (hp | hp)
  · exact d.axisValid.flat (fun _ hq => hf _ hq.1) h.left hk hp
  rcases eq_or_ne B.bot 0 with hb | hb
  · exact (d.scriValid hb).flat (fun _ hq => hf _ hq.1) (h.bottom hb) hk hp
  · have g := d.thick_base hb hp
    refine ((d.flat_of_full hp.1 g.small g.near).lower hk.le).congr_left ?_
    filter_upwards [(h.thick hb p hp).eventually_nhds] with q hq
    have he : f =ᶠ[𝓝 q] P.bot := hq
    simp only [apRes, Law.resid, he.self_of_nhds, he.fderiv_eq]

end Data

namespace Side

variable {s : Side} {S T : Set Pt} {a b : ℝ}

/-- Data for applying jet uniqueness to a candidate function. -/
private structure TestFlat (s : Side) (a b : ℝ) (P : Problem) (n : ℕ) (f : Pt → State)
    (S : Set Pt) : Prop where
  valid : s.Valid a b P S n
  cd : ∀ p ∈ S, CD (n+1) f p
  tr : EqOn f (s.trace b P) S
  flat : ∀ p ∈ S, Flat n (apRes P.e P.l f) p

private lemma other_tangent (s : Side) : s.other.tangent = s.normal := by cases s <;> rfl

/-- No extra assumption on normal jets at a corner is needed if we
can also test against the other face there: the initial conditions for
normal-jet determination hold by differentiating the trace agreement
along that other face. -/
private lemma TestFlat.pair (h : s.TestFlat a b P n f S) (g : s.other.TestFlat a b P n f T)
    (ht : ∀ p ∈ S, s.tangent.get p = s.start a b → p ∈ T) :
    s.Matches a b P S n f := by
  refine h.valid.matches_of_flat h.cd h.tr h.flat ?_
  intro i hi p hp he
  have hv := s.other.orth
  rw [s.other_tangent] at hv
  exact g.valid.det.dn_eq
    (fun _ hq => (g.cd _ hq).lower (hi.trans (Nat.le_succ _)))
    (fun _ hq => (g.valid.tr _ hq).lower (by have := Normal.le_need n; omega))
    g.tr hv (ht p hp he)

private lemma Valid.restrict (h : s.Valid a b P S n) (hs : T ⊆ S)
    (sl : s.Slab a b T) (det : s.normal.Determines T) :
    s.Valid a b P T n :=
  ⟨sl, det, fun _ hp => h.l _ (hs hp), fun _ hp => h.tr _ (hs hp),
   fun _ hp => h.ic _ (hs hp), fun _ hp => h.face _ (hs hp)⟩

end Side

namespace Data

variable (d : Data B r P n)
include d

/-- Conversely the correct trace and clean residual through n determine the lift jets. -/
lemma lift (hf : ∀ p ∈ B.set, CD (n+1) f p) (h : Trace B P f)
    (hr : Clean B P n f) : Lift B P n f := by
  have v : Side.axis.TestFlat B.lo (baseW B) P n f B.axis :=
    ⟨d.axisValid, fun p hp => hf p hp.1, h.left, fun p hp => hr p (.inl hp)⟩
  have w (hb : B.bot = 0) : Side.scri.TestFlat B.lo (baseW B) P n f B.base :=
    ⟨d.scriValid hb, fun p hp => hf p hp.1, h.bot, fun p hp => hr p (.inr hp)⟩
  refine ⟨?_, fun hb => (w hb).pair v (fun _ hp hv => ⟨hp.1, hv⟩), h.thick⟩
  rcases eq_or_ne B.bot 0 with hb | hb
  · exact v.pair (w hb) (fun _ hp hw => base_mem hp hw)
  · refine v.valid.matches_of_flat v.cd v.tr v.flat ?_
    intro i _ p hp hw
    exact dn_congr_pt _ i (h.thick hb p (base_mem hp hw))

/-- Apply trace uniqueness on a piece of the axis. -/
private lemma eq_left {S : Set Pt} (hs : S ⊆ B.axis)
    (sl : cv.Slab cw B.lo (baseW B) S) (det : cv.Determines S)
    (hf : ∀ p ∈ S, CD 2 f p ∧ P.SolvesAt B f p) :
    EqOn f (leftTrace B P) S := by
  refine Axis.unique sl det (fun _ hp => d.l_two (hs hp).1)
    (fun p hp => ⟨(hf p hp).1, (hf p hp).2.full.axisAt⟩)
    (fun _ hp => ⟨d.left_two (hs hp), d.axis (hs hp)⟩)
    (fun p hp => ((hf p hp).2.left (hs hp).2).trans (Axis.psi ..).symm) ?_
  intro p hp hw
  have hb := base_mem (hs hp) hw
  exact ((hf p hp).2.bot hb.2).trans (d.corner ⟨hs hp, hb⟩).symm

lemma of_solves (hn : 1 ≤ n) (h : P.Solves ((n+1 : ℕ) : ℕ∞ω) B f) (ht : Thick B P f) :
    Lift B P n f := by
  have hc (p) (hp : p ∈ B.set) : CD (n+1) f p := h.cd p hp
  have he : Trace B P f :=
    { left := d.eq_left (subset_refl _) d.axisValid.slab d.axisValid.det
        (fun p hp => ⟨(hc p hp.1).lower (by omega), h.onSet p hp.1⟩)
      bot := fun p hp => (h.onSet p hp.1).bot hp.2
      thick := ht }
  refine d.lift hc he ?_
  intro p hp
  have hset : p ∈ B.set := hp.elim (·.1) (·.1)
  exact d.flat_of_full hset (hc p hset)
    (.of_forall fun q hq => (h.onSet q hq).full)

/-! ## Compatibility along the corner

A local genuine germ, of no fixed size, forces the left and bottom normal jets
to have compatible mixed derivatives. For a thick bottom we likewise get
agreement of the left jets with the derivatives of the bottom solution in
the overlap. -/

private lemma left_test {S : Set Pt} (hs : S ⊆ B.axis)
    (sl : cv.Slab cw B.lo (baseW B) S) (det : cv.Determines S)
    (hg : ∀ p ∈ S, Genuine B P n f p) :
    Side.axis.TestFlat B.lo (baseW B) P n f S := by
  have hc p hp := (hg p hp).small
  exact ⟨d.axisValid.restrict hs sl det, hc,
    d.eq_left hs sl det (fun p hp => ⟨(hg p hp).cd.lower (by omega), (hg p hp).here⟩),
    fun p hp => d.flat_of_full (hs hp).1 (hc p hp) (hg p hp).near⟩

private lemma scri_test (hb : B.bot = 0) {S : Set Pt} (hs : S ⊆ B.base)
    (sl : cw.Slab cv 0 B.lo S) (det : cw.Determines S)
    (hg : ∀ p ∈ S, Genuine B P n f p) :
    Side.scri.TestFlat B.lo (baseW B) P n f S := by
  have hc p hp := (hg p hp).small
  exact ⟨(d.scriValid hb).restrict hs sl det, hc,
    fun p hp => (hg p hp).here.bot (hs hp).2,
    fun p hp => d.flat_of_full (hs hp).1 (hc p hp) (hg p hp).near⟩

lemma thick_match (hb : B.bot ≠ 0) (hp : p ∈ B.axis) (hw : p.w - baseW B < r) :
    ∀ i ≤ n, dn dv i P.bot p = leftJet B P i p := by
  -- Restrict so the width condition holds everywhere.
  obtain ⟨t, ht, ht'⟩ := exists_between (sub_lt_iff_lt_add'.mp hw)
  let w := min (topW B) t
  have hlt : baseW B < w := lt_min (depth d.box) ((axis_w hp).1.trans_lt ht)
  let S := axisPart B.lo (baseW B) w angles
  have hs : S ⊆ B.axis := by
    rw [axis_eq d.box]
    exact fun q hq => ⟨hq.1, ⟨hq.2.1.1, hq.2.1.2.trans (min_le_left ..)⟩, hq.2.2⟩
  have hg (q) (hq : q ∈ S) : Genuine B P n P.bot q := by
    apply d.thick_gen hb (hs hq).1
    rw [hq.1]
    exact sub_lt_iff_lt_add'.mpr (hq.2.1.2.trans_lt ((min_le_right ..).trans_lt ht'))
  have v := d.left_test hs (slab_axisPart _ (left_mem_Icc.mpr hlt.le) _)
    (det_axisPart _ hlt angles_open) hg
  have m := v.valid.matches_of_flat v.cd v.tr v.flat (fun _ _ _ _ _ => rfl)
  have hm : p ∈ S := ⟨hp.2, ⟨(axis_w hp).1, le_min (axis_w hp).2 ht.le⟩, hp.1.2.2⟩
  exact fun i hi => m i hi hm

-- First work on a suitable pair of restricted faces through the corner,
-- assuming a genuine solution along them to order n+n+2.

private lemma mixed_aux (hb : B.bot = 0)
    {S T : Set Pt} (hs : S ⊆ B.axis) (ht : T ⊆ B.base)
    (ss : cv.Slab cw B.lo (baseW B) S) (ds : cv.Determines S)
    (st : cw.Slab cv 0 B.lo T) (dt : cw.Determines T)
    (sv : ∀ q ∈ S, q.w = baseW B → q ∈ T)
    (tv : ∀ q ∈ T, q.v = B.lo → q ∈ S)
    (sp : p ∈ S) (tp : p ∈ T)
    (hg : ∀ q ∈ S ∪ T, Genuine B P n f q)
    {i j} (hi : i ≤ n) (hj : j ≤ n) :
    dn dw j (leftJet B P i) p = dn dv i (bottomJet B P j) p := by
  have s := d.left_test hs ss ds (fun q hq => hg q (.inl hq))
  have t := d.scri_test hb ht st dt (fun q hq => hg q (.inr hq))
  have e : EqOn (dn dv i f) (leftJet B P i) S := s.pair t sv i hi
  have e' : EqOn (dn dw j f) (bottomJet B P j) T := t.pair s tv j hj
  calc
    _ = dn dw j (dn dv i f) p := ds.dn_eq
      (fun _ hq => (d.leftJet_cd hi (d.pad_axis (hs hq))).lower (by omega))
      (fun q hq => (hg q (.inl hq)).cd.dn _ (by omega))
      e.symm rfl sp
    _ = dn dv i (dn dw j f) p := dn_comm _ _
      ((hg p (.inl sp)).cd.lower (by omega))
    _ = _ := dt.dn_eq
      (fun q hq => (hg q (.inr hq)).cd.dn _ (by omega))
      (fun _ hq => (d.bottomJet_cd hb hj (d.pad_scri hb (ht hq))).lower (by omega))
      e' rfl tp

omit d in
private lemma segment {a b : ℝ} (hab : a < b) {s : Set ℝ} (hs : s ∈ 𝓝 a) :
    ∃ c, a < c ∧ c ≤ b ∧ Icc a c ⊆ s := by
  obtain ⟨c, hc, h⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (nhdsWithin_le_nhds (inter_mem hs (ge_mem_nhds hab)))
  exact ⟨c, hc, (h (right_mem_Icc.mpr hc.le)).2, h.trans inter_subset_left⟩

/-- Mixed compatibility. -/
lemma mixed (hb : B.bot = 0) (hp : p ∈ B.corner) {i j} (hi : i ≤ n) (hj : j ≤ n) :
    dn dw j (leftJet B P i) p = dn dv i (bottomJet B P j) p := by
  obtain ⟨f, g⟩ := d.works.corner hb
  have hg : ∀ᶠ q in 𝓝 ((B.lo, baseW B), p.u), q ∈ B.set → Genuine B P n f q := by
    rw [← baseW_corner hp, ← hp.1.2]
    filter_upwards [(g p hp).eventually_nhds] with q e hq
    exact ⟨e.self_of_nhds.2 (B.set_subset_quadrant hq),
      CD.lower e.self_of_nhds.1 (le_price n),
      e.mono (fun _ h hn => (h.2 (B.set_subset_quadrant hn)).full)⟩
  -- Shrink down to a product; choose the restricted faces here.
  obtain ⟨R, hR, W, hW, hRW⟩ := mem_nhds_prod_iff.mp hg
  obtain ⟨I, hI, J, hJ, hIJ⟩ := mem_nhds_prod_iff.mp hR
  obtain ⟨Ω, hΩ, o, pΩ⟩ := mem_nhds_iff.mp
    (inter_mem hW (angles_open.mem_nhds hp.1.1.2.2))
  obtain ⟨v, hv, hv', vi⟩ := segment d.box.time hI
  obtain ⟨w, hw, hw', wj⟩ := segment (depth d.box) hJ
  have vi₀ := left_mem_Icc.mpr hv.le
  have wj₀ := left_mem_Icc.mpr hw.le
  let S := axisPart B.lo (baseW B) w Ω
  let T := scriPart B.lo v Ω
  have hs : S ⊆ B.axis := by
    rw [axis_eq d.box]
    exact fun _ h => ⟨h.1, Icc_subset_Icc le_rfl hw' h.2.1, (hΩ h.2.2).2⟩
  have ht : T ⊆ B.base := by
    rw [base_eq d.box hb]
    exact fun _ h => ⟨h.1, Icc_subset_Icc le_rfl hv' h.2.1, (hΩ h.2.2).2⟩
  have s_mem {q : Pt} (qΩ : q.u ∈ Ω) (qv : q.v = B.lo) (qw : q.w = baseW B) :
      q ∈ S := ⟨qv, by rw [qw]; exact wj₀, qΩ⟩
  have t_mem {q : Pt} (qΩ : q.u ∈ Ω) (qv : q.v = B.lo) (qw : q.w = baseW B) :
      q ∈ T := ⟨qw.trans (baseW_zero hb), by rw [qv]; exact vi₀, qΩ⟩
  refine d.mixed_aux (f := f) hb hs ht (slab_axisPart _ wj₀ _) (det_axisPart _ hw o)
    (slab_scriPart vi₀ _) (det_scriPart hv o)
    (fun _ h => t_mem h.2.2 h.1)
    (fun _ h qv => s_mem h.2.2 qv (h.1.trans (baseW_zero hb).symm))
    (s_mem pΩ hp.1.2 (baseW_corner hp)) (t_mem pΩ hp.1.2 (baseW_corner hp)) ?_ hi hj
  rintro q (h | h)
  · have qv : q.v ∈ I := by rw [h.1]; exact vi vi₀
    exact hRW ⟨hIJ ⟨qv, wj h.2.1⟩, (hΩ h.2.2).1⟩ (hs h).1
  · have qw : q.w ∈ J := by rw [h.1, ← baseW_zero hb]; exact wj wj₀
    exact hRW ⟨hIJ ⟨vi h.2.1, qw⟩, (hΩ h.2.2).1⟩ (ht h).1

end Data

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep

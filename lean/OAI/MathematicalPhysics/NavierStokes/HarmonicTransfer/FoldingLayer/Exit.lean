module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.PrimStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.MeanderProof
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Rigging
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Coarse
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.DeckChart
import OAI.Analysis.AsymptoticField.ConormalBounds.Extras
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Weak.EstimatesOnPatches
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Pull
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Data.Disks

/-!
# From terminal fold to stretch input (A5.5)
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-!
## The flat patch on the torus and the second primitive

Passage to stretching uses two types of patches for the tangent field:

* Here, **flat** patches, still in torus coordinates. Immediate from the
  terminal frame, and the transverse cancellation passes from the second
  primitive via weak generation.
* Local physical patches on a saturated set of marks, for Tip input.
  Constructed later from these.

Also, pushing data itself and cutoffs; marks and bending geometry.
-/

namespace HarmonicTransfer.FoldingLayer
open Analysis.AsymptoticField Meridian Long Set
variable [Scale]

/-- Convert a restored terminal sample into data in physical coordinates,
with all hypotheses to enter the stretching stage. -/
public structure Passes [Params] (r : Route) (b : Lab → 𝓡) (K : 𝓡)
    (F : Tip.Feed) (readout : Sample → Tip.Data) : Prop where
  valid {s : Sample} (hs : s.Terminal r b K) (hf : s.Full)
      {τ : 𝓡} (hτ : ‖τ‖ ≤ de (-100000)) :
    Tip.Input.Valid F.entry ⟨readout s, τ⟩
  raw {s : Sample} (hs : s.Terminal r b K) {f}
      (hf : s.Represents r r.N f) :
    (readout s).raw = f
  plot {s : 𝓡 → Sample}
      (hs : ∀ z, ‖z‖ < 1 → (s z).Terminal r b K) (hd : Sample.Plot s) :
    Tip.Data.Plot (fun z => readout (s z))

open Tip Metric Filter Topology
open scoped FastCol

variable [Params]

/-- Bundle the setting of passage to stretches at the terminal folding node. -/
structure Exit [FarApart] where
  route : Route
  good : route.Good
  T : Turn
  layout : route.LaidOut T
  cost : ‖route.q route.N‖ = de 1
  b : Lab → 𝓡
  K : 𝓡
  frame : Frame b K
  rate : ‖K‖ = de 1 * pe 1
  slope : ∀ x, |b x| ≤ 1 / 4

namespace Exit

variable [FarApart] (e : Exit)

abbrev Valid (s : Sample) := s.Terminal e.route e.b e.K

def normal (x : Lab) : Lab := asymptoticUnitVec 2 - e.b x • asymptoticUnitVec 0

def flat (x : Lab) : Patch :=
  ⟨2, fun v => e.normal (x + v)⟩

section
variable {Y : Type} {Y₀ : ℕ → Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

lemma flat_co (x : Lab) {f : Lab → Y} {A} (hf : Con e.b e.K f A) (v) :
    CoAt (e.flat x).fields (fun w => f (x + w)) v A := by
  refine coAt_of_stable (fun u => ∃ f, Con e.b e.K f A ∧ u = fun w => f (x + w)) ⟨_, hf, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨(hf.reg.after ((RegularOn.const x).add RegularOn.id)).regAt univ_mem, hf.le _, ?_⟩
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · unfold cv
    simp only [fderiv_comp_add_left]
    refine ⟨_, con_const_cv_small e.frame hf (d := fineAxis • asymptoticUnitVec i) ?_, rfl⟩
    rw [norm_smul, e.rate]
    trop [norm_asymptoticUnitVec_le i]
  · let w (y : Lab) := (e.flat 0).tg i y
    have hw : Con e.b e.K (cv w f) A := by
      fin_cases i
      · simpa [w, Patch.tg, flat, normal, asymptoticUnitVec,
          cv, funext (leaf_eq e.b)] using hf.cv e.frame leaf_mem
      · simpa [w, Patch.tg, flat, normal, asymptoticUnitVec, cv] using hf.angle
      · unfold cv
        simpa [w, Patch.tg, flat, normal, asymptoticUnitVec, cv] using
          (Con.zero.mono hf.nonneg : Con e.b e.K (fun _ => (0 : Y)) A)
    have he (z) : (e.flat x).tg i z = w (x + z) := by simp [w, Patch.tg, flat]
    unfold cv
    simp only [fderiv_comp_add_left, he, map_smul]
    exact ⟨_, (hw.const_smul (ts (-1))).mono
      (mul_le_of_le_one_left hf.nonneg (by trop)), rfl⟩

lemma con_normal : Con e.b e.K e.normal 1 :=
  (Con.const (norm_asymptoticUnitVec_le 2)).sub_same
    ((e.frame.con.smul (Con.const (norm_asymptoticUnitVec_le 0))).mono (by simp))

lemma flat_good (x : Lab) : (e.flat x).Good := by
  have hn := e.con_normal
  refine ⟨hn.reg.after ((RegularOn.const x).add RegularOn.id),
    fun _ _ => by simp [flat, normal, asymptoticUnitVec],
    fun _ _ => e.flat_co x hn _, fun j _ _ => ?_⟩
  have hd y : dirDerivWithin univ (asymptoticUnitVec j) (e.flat x).n y =
    -(cv (fun _ => asymptoticUnitVec j) e.b (x + y)) • asymptoticUnitVec 0 := by
    change dirDerivWithin univ _ (fun y => e.normal (x + y)) y = _
    rw [dirDerivWithin_univ, fderiv_comp_add_left]
    have hb := (e.frame.con.reg.regAt (x := x + y) univ_mem).diff
    unfold normal
    rw [fderiv_const_sub, fderiv_smul_const hb, neg_smul]
    rfl
  rw [funext hd]
  apply e.flat_co x (f := fun y => -cv
    (fun _ => asymptoticUnitVec j) e.b y • (asymptoticUnitVec 0 : Lab))
  exact (((con_const_cv e.frame e.frame.con e.frame.con_vv _).neg.smul
    (Con.const (norm_asymptoticUnitVec_le 0)))).mono (by simpa using norm_asymptoticUnitVec_le j)

abbrev vort (s : Sample) := s.vort e.route e.route.N

def ratio : 𝓡 := (e.route.J * e.route.lam e.route.N)⁻¹

lemma ratio_cost : ‖e.ratio‖ = 1 := by
  simp [ratio, e.good.norm_J, (e.good.node e.good.N_node).norm_lam]

lemma vort_eq {s} (hs : e.Valid s) : e.vort s = fun x => vv s.alpha x * e.ratio := by
  funext x
  simp [vort, Sample.vort, hs.eta_zero, vv, cv, div_eq_mul_inv, ratio]

lemma vort_con {s} (hs : e.Valid s) : Con e.b e.K (e.vort s) (pe 1) := by
  rw [e.vort_eq hs]
  apply ((hs.profile.alpha.vv e.frame).mul_const _).mono
  rw [e.ratio_cost, e.rate, e.cost]
  trop

/-- Weak transverse cancellation in flat charts, generated by the
small second primitive from the folding stage. -/
lemma flat_weak {s} (hs : e.Valid s) (x) :
    Weak ((e.flat x).n 0) (fun w => e.vort s (x + w)) (de (-1.99)) := by
  have h := Weak.generate (e.flat_good x)
    (hs.second.reg.after ((RegularOn.const x).add RegularOn.id))
      (fun v _ => e.flat_co x hs.second v) 2 2
  have ha := hs.profile.alpha
  have hd y : dirDerivWithin univ (asymptoticUnitVec 2)
    (fun w => prim s.alpha (x + w)) y = s.alpha (x + y) := by
    rw [dirDerivWithin_univ, fderiv_comp_add_left]
    exact congrFun ((ha.coarse e.frame).spec.vv_odd ha.reg.ni ha.per hs.profile.odd_alpha) _
  rw [funext hd] at h
  refine ((h.smul (Short.const isOpen_ball e.ratio)).mono ?_).congr (fun y _ => ?_)
  · rw [e.ratio_cost, e.cost]
    trop
  · dsimp only
    rw [dirDerivWithin_univ, fderiv_comp_add_left, e.vort_eq hs]
    exact mul_comm _ _

/-! ### Payload -/

abbrev c := e.route.chart e.route.N

lemma base : e.c.Base := e.good.chart e.good.N_node
lemma chart : e.c.Good := e.base.good
lemma node : e.route.At e.route.N := e.good.node e.good.N_node

lemma turn_level (g : O2) (x) : e.c.level (turn g x) = e.c.level x :=
  (e.route.axis_level _).foot_eq (foot_turn ..)

lemma turn_site (g : O2) (x) : e.c.site (turn g x) = g.act (e.c.site x) :=
  e.route.turn_place ..

lemma turn_mask (g : O2) (a x) : e.c.mask a (turn g x) = e.c.mask a x := by
  simp [DeckChart.mask, e.turn_level]

def payload (s : Sample) (x : Lab) : Payload :=
  (e.vort s x, ![s.a x, s.g x, e.c.mask 40 x], e.c.mask 40 x • e.c.site x)

def data (s : Sample) : Data := e.c.push (e.payload s)

variable {s : Sample}

omit [ModelVectorSpace Y Y₀] in
lemma pair {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
    [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
    {f : Lab → Y} {g : Lab → Z} {A}
    (hf : Con e.b e.K f A) (hg : Con e.b e.K g A) :
    Con e.b e.K (fun x => (f x, g x)) A :=
  ⟨hf.reg.prod hg.reg, fun _ _ h => Prod.ext (hf.per _ _ h) (hg.per _ _ h),
    fun _ => ((hf.co _).prodMk (hg.co _)).mono (max_self _).le⟩

lemma payload_con (hs : e.Valid s) : Con e.b e.K (e.payload s) (pe 1) := by
  have cm := con_of_cjet e.frame (e.base.regular_mask 40) (e.base.per_mask _) (e.base.jet_mask _)
  have cs := con_of_cjet e.frame e.base.reg e.base.per e.base.jet
  refine e.pair (e.vort_con hs) ((e.pair ?_ ((cm.smul cs).mono (one_mul _).le)).mono (by trop))
  apply Con.pi zero_le_one
  intro i
  fin_cases i
  · exact hs.profile.a
  · exact hs.profile.g
  · exact cm

lemma payload_action (hs : e.Valid s) (g : O2) (x) :
    e.payload s (turn g x) = Payload.act g (e.payload s x) := by
  rw [payload, payload, e.turn_mask, e.turn_site, e.vort_eq hs,
    hs.profile.ax_a.foot_eq (foot_turn ..), hs.profile.ax_g.foot_eq (foot_turn ..)]
  dsimp only
  rw [hs.profile.ax_alpha.vv.foot_eq (foot_turn ..), ← map_smul]
  rfl

lemma payload_zero (hs : e.Valid s) {x} (hx : e.c.level x < 40) :
    e.payload s x = 0 := by
  have h : e.c.level x < 50 := hx.trans (by norm_num)
  simp only [payload, e.vort_eq hs, hs.profile.supp_alpha h, hs.profile.supp_a h,
    hs.profile.supp_g h, DeckChart.mask_zero hx.le, zero_mul, zero_smul]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  fin_cases i <;> rfl

lemma payload_ink (hs : e.Valid s) : e.c.Ink (e.payload s) where
  reg := (e.payload_con hs).reg
  per := (e.payload_con hs).per
  even x := by
    simp only [payload, e.vort_eq hs, vv_of_odd hs.profile.alpha.reg hs.profile.odd_alpha,
      hs.profile.even_a, hs.profile.even_g, e.base.even_mask, e.base.even]
  supp hx := e.payload_zero hs (hx.trans (by norm_num))

lemma eval (hs : e.Valid s) {x} (hx : 1 ≤ e.c.level x) :
    e.data s (e.c.site x) = e.payload s x :=
  (e.payload_ink hs).eval e.chart hx

lemma data_regular (hs : e.Valid s) : Regular (e.data s) :=
  (e.payload_ink hs).regular_push e.chart

lemma data_supp (hs : e.Valid s) {y} (hy : e.data s y ≠ 0) :
    ∃ x, 40 ≤ e.c.level x ∧ e.c.site x = y := by
  obtain ⟨x, _, hx, hne⟩ := (e.payload_ink hs).on hy
  exact ⟨x, le_of_not_gt fun h => hne (e.payload_zero hs h), hx⟩

omit [ModelVectorSpace Y Y₀] in
lemma action {f : Lab → Y} (hf : e.c.Ink f) (g : O2) (act : Y → Y) (ha : act 0 = 0)
    (h : ∀ x, f (turn g x) = act (f x)) (y) :
    e.c.push f (g.act y) = act (e.c.push f y) := by
  by_cases hy : y ∈ e.c.exterior
  · have hv : g.act y ∈ e.c.exterior := by
      rintro ⟨x, hx, hxy⟩
      refine hy ⟨turn g⁻¹ x, ?_, by rw [e.turn_site, hxy, g.inv_act_cancel]⟩
      simpa only [mem_ofPred_eq, e.turn_level] using hx
    rw [hf.off hy, hf.off hv, ha]
  · obtain ⟨x, hx, rfl⟩ := not_not.mp hy
    have hx₁ := one_le_two.trans hx
    rw [← e.turn_site, hf.eval e.chart hx₁, hf.eval e.chart
      (by rwa [e.turn_level]), h]

lemma data_action (hs : e.Valid s) (g : O2) (y) :
    e.data s (g.act y) = Payload.act g (e.data s y) :=
  e.action (e.payload_ink hs) g (Payload.act g) (map_zero _) (e.payload_action hs g) y

lemma marks (hs : e.Valid s) (hf : s.Full) (y) :
    ((e.data s y).2).Marker ∧
    ‖((e.data s y).2).g‖ ≤ 1 ∧
    ((e.data s y).1 ≠ 0 → ((e.data s y).2).A = 1) ∧
    ((e.data s y).2).X = ((e.data s y).2).A • y := by
  by_cases hy : e.data s y = 0
  · rw [hy]
    exact ⟨⟨fun h => (h rfl).elim, fun h => (h rfl).elim⟩, show ‖(0 : 𝓡)‖ ≤ _ by simp,
      fun h => (h rfl).elim, (zero_smul 𝓡 y).symm⟩
  obtain ⟨x, hx, rfl⟩ := e.data_supp hs hy
  rw [e.eval hs (le_trans (by norm_num) hx)]
  have buffer (h : e.c.level x < 50 → False) : e.c.mask 40 x = 1 :=
    DeckChart.mask_one (le_trans (by norm_num) (le_of_not_gt h))
  refine ⟨⟨hf x, fun hn => buffer (fun h => hn (hs.profile.supp_g h))⟩,
    hs.profile.g.le x, fun hn => buffer (fun h => hn ?_), rfl⟩
  change e.vort s x = 0
  simp [e.vort_eq hs, hs.profile.supp_alpha h]

lemma represents (hs : e.Valid s) :
    s.Represents e.route e.route.N (e.data s).raw := by
  have site : s.Site e.route e.route.N = e.c.site := by
    funext x
    rw [Sample.Site, hs.eta_zero, slide, Pi.zero_apply, zero_smul, add_zero]
    rfl
  constructor
  · rw [site]
    intro y hy
    have hn : e.data s y ≠ 0 := by
      intro h
      apply hy
      unfold Data.raw Data.ω Data.b Data.tag
      rw [h]
      exact Prod.ext (zero_smul 𝓡 _) (Prod.ext (zero_smul 𝓡 _) rfl)
    obtain ⟨x, hx, rfl⟩ := e.data_supp hs hn
    exact ⟨x, le_trans (by norm_num) hx, rfl⟩
  · intro x hx
    change (e.data s _).1 • O2.spin _ = _
    rw [site, e.eval hs (one_le_two.trans hx)]
    rfl
  · intro x hx
    change (e.data s _).2.g • O2.spin _ = _
    rw [site, e.eval hs (one_le_two.trans hx)]
    rfl
  · intro x hx
    change (e.data s _).2.a = _
    rw [site, e.eval hs (one_le_two.trans hx)]
    rfl

lemma plot {s : 𝓡 → Sample} (hs : ∀ z, ‖z‖ < 1 → e.Valid (s z)) (hd : Sample.Plot s) :
    Data.Plot (fun z => e.data (s z)) := by
  have hp x : Disc (fun z => e.payload (s z) x) := by
    refine Disc.prodMk ?_ (Disc.prodMk (Disc.pi ?_) (Disc.const _))
    · have := Disc.cd (x := x) (f := fun z => (s z).alpha)
        (Eventually.of_forall hd.alpha)
        (fun z hz => (hs z hz).profile.alpha.reg.regAt univ_mem) (asymptoticUnitVec 2)
      refine (this.mul (Disc.const e.ratio)).congr (fun z hz => ?_)
      rw [dirDerivWithin_univ, e.vort_eq (hs z hz)]
      rfl
    · intro i
      fin_cases i
      · exact hd.a _
      · exact hd.g _
      · exact Disc.const _
  intro y
  unfold data DeckChart.push
  dsimp only
  split
  · exact hp _
  · exact Disc.const _

/-! ### Physical geometry at well covered points -/

lemma bend {x} (hx : 2 ≤ e.c.level x) :
    ∃ da dz, e.T.Bend (area (e.c.site x)) (e.c.site x 2) da dz ∧
      radial (e.c.site x) da dz = dirDerivWithin univ (leaf e.b x) e.c.site x := by
  have h := e.layout.bend ((e.node.score_iff ⟨one_le_two, by norm_num⟩).mp hx) (e.slope x)
  have a : area (e.c.site x) = (e.route.Y e.route.N (foot x)).1 :=
    area_revolve (e.node.area_pos _).le _
  rw [a]
  refine ⟨_, _, h, ?_⟩
  have d : foot (leaf e.b x) = eu + e.b x • ev := by simp [leaf_eq]
  change _ = dirDerivWithin _ _ (e.route.place e.route.N) x
  rw [e.node.dirDerivWithin_place, d, show leaf e.b x 1 = 0 from rfl, mul_zero, dirDerivWithin_univ]
  rw [radial, a]
  simp only [polarVec, zero_mul, sub_zero, add_zero]
  funext i; fin_cases i <;> rfl

structure Box (y : AsymptoticVector3) : Prop extends Turn.Seat e.T y where
  height : ‖Tip.K y‖ = 1

lemma box {x} (hx : 2 ≤ e.c.level x) : e.Box (e.c.site x) := by
  obtain ⟨da, dz, hb, _⟩ := e.bend hx
  exact ⟨e.layout.good.entry_seat hb, hb.norm_K⟩

namespace Box
variable {e} {y : AsymptoticVector3} (h : e.Box y)
include h

lemma short : shortLen y = 1 := by simp [shortLen, h.unit, h.height]
lemma near {v} (hv : ‖v‖ < 1) : ‖pos y v - y‖ < 1 :=
  (h.dist_lt (h.pos_mem_cell.mpr hv)).trans_eq h.long

end Box

/-- Saturated images for marks. -/
def marked (m : 𝓡) (y : AsymptoticVector3) : Prop :=
  ∃ x, m ≤ e.c.level x ∧ ‖y - e.c.site x‖ < 1

/-- Room to construct patches on the belt and a little further. -/
def safe (y : AsymptoticVector3) : Prop :=
  ∃ x, 4 < e.c.level x ∧ e.c.site x = y

abbrev belt := e.marked 5
abbrev inner := e.marked 20

variable {m : 𝓡} {y : AsymptoticVector3}

lemma inner_belt : e.inner y → e.belt y :=
  Exists.imp fun _ ⟨hx, h⟩ => ⟨le_trans (by norm_num) hx, h⟩

lemma belt_safe (hy : e.belt y) : e.safe y := by
  obtain ⟨x, hx, h⟩ := hy
  obtain ⟨w, hw, d⟩ := e.chart.reach (le_trans (by norm_num) hx) h
  exact ⟨w, e.base.move' (d.trans_lt h) (le_trans (by norm_num) hx), hw⟩

lemma safe_box (hy : e.safe y) : e.Box y := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact e.box (le_trans (by norm_num) hx.le)

lemma belt_box (hy : e.belt y) : e.Box y := e.safe_box (e.belt_safe hy)

lemma marked_stable (h : e.Box y) (hy : e.marked m y)
    {v} (hv : ‖v‖ < 1) : e.marked m (pos y v) := by
  obtain ⟨x, hx, d⟩ := hy
  refine ⟨x, hx, ?_⟩
  rw [← sub_add_sub_cancel _ y]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (h.near hv) d)

lemma marked_action (hy : e.marked m y) (g : O2) : e.marked m (g.act y) := by
  obtain ⟨x, hx, d⟩ := hy
  refine ⟨turn g x, by rwa [e.turn_level], ?_⟩
  rwa [e.turn_site, ← map_sub, g.norm_act]

lemma data_marked (hs : e.Valid s) (hy : e.data s y ≠ 0) : e.inner y := by
  obtain ⟨x, hx, rfl⟩ := e.data_supp hs hy
  exact ⟨x, le_trans (by norm_num) hx, by simp⟩

def cut := e.c.push (e.c.mask 10)

lemma cut_ink : e.c.Ink (e.c.mask 10) :=
  ⟨e.base.regular_mask _, e.base.per_mask _, e.base.even_mask _,
    fun hx => DeckChart.mask_zero (le_trans hx.le (by norm_num))⟩

lemma cut_regular : Regular e.cut := e.cut_ink.regular_push e.chart

lemma cut_cost (y) : JetBound {v | ‖v‖ ≤ 1} e.cut y 1 :=
  e.cut_ink.jet_base e.base zero_lt_one le_rfl (e.base.jet_mask _) y

lemma cut_action (g : O2) (y) : e.cut (g.act y) = e.cut y :=
  e.action e.cut_ink g id rfl (e.turn_mask _ _) y

lemma cut_belt (hy : e.cut y ≠ 0) : e.belt y := by
  obtain ⟨x, _, rfl, h⟩ := e.cut_ink.on hy
  refine ⟨x, le_of_not_gt (fun hx => h (DeckChart.mask_zero ?_)), by simp⟩
  exact hx.le.trans (by norm_num)

lemma cut_inner (hy : e.inner y) : e.cut y = 1 := by
  obtain ⟨x, hx, h⟩ := hy
  obtain ⟨w, rfl, d⟩ := e.chart.reach (le_trans (by norm_num) hx) h
  have hw : 10 + 1 ≤ e.c.level w := (e.base.move' (d.trans_lt h)
    (le_trans (by norm_num) hx)).le
  exact (e.cut_ink.eval e.chart (le_trans (by norm_num) hw)).trans (DeckChart.mask_one hw)

end

/-!
## Local inverses and intrinsic tangents for passage to stretch patches
-/

/-- An inverse placement chart in box coordinates. -/
structure Lens (x : Lab) (y : AsymptoticVector3)
    (φ : AsymptoticVector3 → Lab) : Prop extends Patch.Local φ where
  level : ∀ ⦃v⦄, v ∈ small → 1 ≤ e.c.level (x + φ v)
  exact : ∀ ⦃v⦄, v ∈ small → e.c.site (x + φ v) = pos y v

lemma lens {y} (hy : e.safe y) : ∃ x φ, e.Lens x y φ := by
  have hb := e.safe_box hy
  obtain ⟨x, hx, hxy⟩ := hy
  have hx₁ : 1 ≤ e.c.level x := le_trans (by norm_num) hx.le
  have hr := e.base.reg.mono (subset_univ (ball x 1))
  have hj := fun z (_ : z ∈ ball x 1) => e.base.jet z
  have hd := e.base.jac hx₁
  have hl {z} (hz : z ∈ ball x 1) : 1 ≤ e.c.level z :=
    (e.base.move' (by rwa [← dist_eq_norm]) (le_trans (by norm_num) hx.le)).le
  have hi : InjOn e.c.site (ball x 1) := by
    intro z hz w hw h
    rw [← sub_eq_zero, ← norm_eq_zero, ← unit_iso_det hr hj hd hw hz, h,
      sub_self, norm_zero]
  let U := e.c.site '' ball x 1
  let r (q : AsymptoticVector3) := -x + Function.invFunOn e.c.site (ball x 1) q
  have maps : MapsTo (pos y) small U := by
    intro v hv
    apply unit_fill_det hr hj hd
    rw [hxy, mem_ball, dist_eq_norm]
    exact hb.near (mem_small.mp hv)
  have reg : RegularOn r U :=
    (RegularOn.const _).add (hr.leftInv (OpenRep.ball ..)
      (fun _ hz => e.chart.bijective (hl hz)) hi.leftInvOn_invFunOn)
  have eq {z} (hz : z ∈ ball x 1) : r (e.c.site z) = -x + z := by
    unfold r; rw [hi.leftInvOn_invFunOn hz]
  have near {z} (hz : z ∈ ball x 1) : ‖-x + z‖ < 1 := by
    rwa [add_comm, ← sub_eq_add_neg, ← dist_eq_norm]
  have jet : ∀ q ∈ U, JetBound {v | ‖v‖ ≤ 1} r q 1 := by
    rintro _ ⟨z, hz, rfl⟩
    refine JetBound.descend ?_ (hj z hz).map (e.chart.bijective (hl hz)) (by simp)
      (fun _ hv _ hw => um_sub hv hw)
      (fun v hv => (e.chart.iso (hl hz) v).symm.trans_le hv)
    exact (jet_affine (-x) (.id 𝓡 Lab) (near hz).le (fun _ => id)).congr
      (mem_of_superset (isOpen_ball.mem_nhds hz) fun _ hw => eq hw)
  have aux {v} (hv : v ∈ small) : r (pos y v) ∈ small ∧
      1 ≤ e.c.level (x + r (pos y v)) ∧ e.c.site (x + r (pos y v)) = pos y v := by
    obtain ⟨z, hz, h⟩ := maps hv
    rw [← h, eq hz, add_neg_cancel_left]
    exact ⟨mem_small.mpr (near hz), hl hz, rfl⟩
  refine ⟨x, r ∘ pos y, ⟨reg.comp ((regular_pos y).mono (subset_univ _)) maps,
    fun _ hv => (aux hv).1, ?_⟩,
    fun _ hv => (aux hv).2.1, fun _ hv => (aux hv).2.2⟩
  intro v hv
  exact (jet _ (maps (mem_small.mpr hv))).comp (hb.jet_pos hv).map

variable {x : Lab} {y : AsymptoticVector3} {φ : AsymptoticVector3 → Lab}

abbrev D (x) := fderiv 𝓡 e.c.site x

namespace Lens
variable {e} (h : e.Lens x y φ)
include h

lemma deriv {v} (hv : v ∈ small) (u) :
    e.D (x + φ v) (dirDerivWithin univ u φ v) = Tip.S y u := by
  have d := h.reg.regAt (isOpen_ball.mem_nhds hv)
  have eq : e.c.site ∘ (fun w => x + φ w) =ᶠ[𝓝 v] pos y :=
    mem_of_superset (isOpen_ball.mem_nhds hv) fun _ hw => h.exact hw
  have := eq.fderiv_eq (𝕜 := 𝓡)
  rw [fderiv_comp _ (e.base.reg.regAt univ_mem).diff (d.diff.const_add _),
    fderiv_const_add, fderiv_pos] at this
  rw [dirDerivWithin_univ]
  exact DFunLike.congr_fun this u

/-- Make a physical patch: test the pulled back normal on the displacement
corresponding to a vector pairing to one with the flat normal. -/
lemma repatch (hb : e.Box y) :
    ∃ q : Patch, q.Good ∧ (e.flat x).Pull q φ ∧ ‖len y q.i‖ = shortLen y := by
  have hz : 0 ∈ small := by simp
  have hn := (e.flat_good x).unitCov (mem_small.mp (h.maps hz))
  obtain ⟨w, hw, he⟩ := hn.one
  change (e.flat x).n (φ 0) ⬝ᵥ w = 1 at he
  let u := Sinv y (e.D (x + φ 0) w)
  have hu : ‖e.D (x + φ 0) w‖ ≤ shortLen y := by
    have hi := e.chart.iso (h.level hz) w
    rw [dirDerivWithin_univ] at hi
    rw [hb.short]
    exact hi.trans_le hw
  have d : dirDerivWithin univ u φ 0 = w := (e.chart.bijective (h.level hz)).1
    ((h.deriv hz u).trans (hb.S_Sinv _))
  refine (e.flat_good x).exists_patch h.toLocal hu ?_
  rw [Patch.row_dot, d, he, norm_one]

lemma datum {s} (hs : e.Valid s) {v} (hv : v ∈ small) :
    e.data s (pos y v) = e.payload s (x + φ v) := by
  rw [← h.exact hv, e.eval hs (h.level hv)]

end Lens

/-! ### Intrinsic fields -/

lemma pairing (x w) : e.normal x ⬝ᵥ w = w 2 - e.b x * w 0 := by
  simp [normal, asymptoticUnitVec]

/-- Physical tangent-plane membership, via some (equivalently any)
covered lift. -/
def tangent (y u : AsymptoticVector3) : Prop :=
  ∃ x w, 1 ≤ e.c.level x ∧ e.c.site x = y ∧ e.D x w = u ∧ e.normal x ⬝ᵥ w = 0

lemma D_blink (x w) : e.D (blink x) (blink w) = e.D x w := by
  unfold D
  rw [fderiv_comp_blink e.base.reg, funext e.base.even]

lemma tangent_iff (hx : 1 ≤ e.c.level x) (w) :
    e.tangent (e.c.site x) (e.D x w) ↔ e.normal x ⬝ᵥ w = 0 := by
  refine ⟨?_, fun hw => ⟨x, w, hx, rfl, rfl, hw⟩⟩
  rintro ⟨z, v, hz, hsite, hd, hn⟩
  have aux {p q} (hp : Period (x - p)) (h : e.D p q = e.D x w)
      (h0 : e.normal p ⬝ᵥ q = 0) : e.normal x ⬝ᵥ w = 0 := by
    have eq : e.D x = e.D p := e.base.per.fderiv.sub hp
    rw [← eq] at h
    rw [← (e.chart.bijective hx).1 h, normal, e.frame.con.per.sub hp]
    exact h0
  rcases e.base.inj hx hz hsite.symm with h | h
  · exact aux h hd hn
  · refine aux h ((e.D_blink z v).trans hd) ?_
    rw [pairing, sub_eq_zero] at hn
    simp [pairing, e.frame.even, hn]

lemma tangent_action {u} (ht : e.tangent y u) (g : O2) :
    e.tangent (g.act y) (g.act u) := by
  obtain ⟨x, w, hx, rfl, rfl, hw⟩ := ht
  refine ⟨turn g x, turnL g w, by rwa [e.turn_level], e.turn_site _ _, ?_, ?_⟩
  · rw [D, ← fderiv_comp_turn e.base.reg, funext (e.turn_site g)]
    rw [fderiv_fun_comp _ g.act.differentiableAt (e.base.reg.regAt univ_mem).diff,
      g.act.fderiv]
    rfl
  · rw [pairing, e.frame.axis.turn]
    rw [pairing] at hw
    simpa [turnL, locL_apply, loc] using hw

lemma tangent_equiv (g : O2) (u) : e.tangent (g.act y) (g.act u) ↔ e.tangent y u := by
  refine ⟨fun h => ?_, fun h => e.tangent_action h g⟩
  simpa using e.tangent_action h g⁻¹

lemma tangent_spin (hy : e.safe y) : e.tangent y (O2.spin y) := by
  obtain ⟨x, hx, rfl⟩ := hy
  refine ⟨x, (2 * cpi)⁻¹ • asymptoticUnitVec 1, le_trans (by norm_num) hx.le, rfl, ?_, ?_⟩
  · have d : e.D x (asymptoticUnitVec 1) = (2 * cpi) • O2.spin (e.c.site x) := by
      simpa only [dirDerivWithin_univ] using! e.node.dirDerivWithin_place_spin x
    rw [map_smul, d, inv_smul_smul₀ (mul_ne_zero two_ne_zero cpi_ne_zero)]
  · rw [pairing]; simp [asymptoticUnitVec]

lemma tangent_bend (hy : e.safe y) :
    ∃ da dz, e.tangent y (radial y da dz) ∧ e.T.Bend (area y) (y 2) da dz := by
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨da, dz, hb, hd⟩ := e.bend (le_trans (by norm_num) hx.le)
  refine ⟨da, dz, ?_, hb⟩
  rw [hd, dirDerivWithin_univ]
  exact (e.tangent_iff (le_trans (by norm_num) hx.le) _).mpr (by rw [pairing]; simp [leaf])

lemma Lens.tangent {e : Exit} (h : e.Lens x y φ) (hb : e.Box y)
    {q : Patch} (hp : (e.flat x).Pull q φ)
    {v} (hv : v ∈ small) (u) :
    q.n v ⬝ᵥ Sinv y u = 0 ↔ e.tangent (pos y v) u := by
  rw [← norm_eq_zero, ← hp.norm (mem_small.mp hv), norm_eq_zero]
  exact (e.tangent_iff (h.level hv) _).symm.trans (by rw [h.deriv hv, hb.S_Sinv, h.exact hv])

/-! ### Making the physical patches -/

structure Physical (y : AsymptoticVector3) (p : Patch) : Prop where
  good : p.Good
  pivot : ‖len y p.i‖ = shortLen y
  chart : ∃ x φ, e.Lens x y φ ∧ (e.flat x).Pull p φ

def patch (y : AsymptoticVector3) : Patch :=
  @Classical.epsilon _ ⟨e.flat y⟩ (e.Physical y)

lemma physical (hy : e.safe y) : e.Physical y (e.patch y) := by
  apply Classical.epsilon_spec
  obtain ⟨x, φ, h⟩ := e.lens hy
  obtain ⟨_, good, pull, pivot⟩ := h.repatch (e.safe_box hy)
  exact ⟨_, good, pivot, x, φ, h, pull⟩

lemma kernel (hy : e.safe y) {v} (hv : ‖v‖ < 1) (u) :
    (e.patch y).n v ⬝ᵥ Sinv y u = 0 ↔ e.tangent (pos y v) u := by
  obtain ⟨x, φ, h, hp⟩ := (e.physical hy).chart
  exact h.tangent (e.safe_box hy) hp (mem_small.mpr hv) u

def shape : Shape := ⟨e.T.radius, 1, e.belt, fun _ => False, e.patch⟩

def feed : Feed := ⟨e.shape, e.inner, e.cut⟩

lemma tan (hy : e.safe y) (u) : e.shape.tan y u ↔ e.tangent y u :=
  (e.kernel hy (v := 0) (by simp) u).trans (by rw [pos_zero])

lemma goodShape : e.shape.Good where
  radius_one := e.layout.good.radius_one
  radius_arch := e.layout.good.radius_arch
  m_pos := zero_lt_one
  m_le := norm_one.le
  m_ge := by change _ ≤ ‖(1 : 𝓡)‖; rw [norm_one]; trop
  box _ hy := (e.belt_box hy).toSpot
  radius_bound _ hy := (e.belt_box hy).bound e.layout.good
  L_ge _ hy := by rw [(e.belt_box hy).unit]; trop
  K_ge _ hy := (e.belt_box hy).K_ge
  full _ hy _ hv := e.marked_stable (e.belt_box hy) hy hv
  equiv _ hy g := e.marked_action hy g
  reach _ hy := by
    rw [(e.belt_box hy).long, Shape.height, (e.belt_box hy).height,
      show e.shape.m = 1 from rfl, norm_one, max_self]
  near_disk _ hy h := (h.ne (e.belt_box hy).height).elim
  star _ _ hx hy _ := by
    simp [(e.belt_box hx).unit, (e.belt_box hy).unit,
      (e.belt_box hx).height, (e.belt_box hy).height, shape]
  cap_len _ _ h := False.elim h
  cap_equiv _ _ _ := Iff.rfl
  slope _ hy _ := (e.physical (e.belt_safe hy)).good
  pivot _ hy _ := (e.physical (e.belt_safe hy)).pivot
  spin _ hy _ := (e.tan (e.belt_safe hy) _).mpr (e.tangent_spin (e.belt_safe hy))
  tan_pos _ hy _ _ hv u :=
    (e.tan (e.belt_safe (e.marked_stable (e.belt_box hy) hy hv)) u).trans
      (e.kernel (e.belt_safe hy) hv u).symm
  tan_equiv _ hy _ g u := by
    rw [e.tan (e.belt_safe (e.marked_action hy g)), e.tan (e.belt_safe hy), e.tangent_equiv]

/-- Descent of the projective normal field. Pull back the ratio
along the tangent map (with two test vectors). On the cover we
compute it directly from the flat normal, since it depends only
on the kernel. -/
lemma reg_ratio : RegularOn e.shape.ratio e.shape.ratioSet := by
  let U : Set (Lab × Lab × Lab) := {q | 4 < e.c.level q.1 ∧ e.normal q.1 ⬝ᵥ q.2.2 ≠ 0}
  let g (q : Lab × Lab × Lab) := (e.D q.1 q.2.1, e.D q.1 q.2.2)
  let f q := (e.c.site q.1, g q)
  have rg : Regular g := by
    have d : Regular (fun p : Lab × Lab => e.D p.1 p.2) := by
      simpa using e.base.reg.tangent_open isOpen_univ
    exact (d.after (.prod RegularOn.id.fst RegularOn.id.snd.fst)).prod
      (d.after (.prod RegularOn.id.fst RegularOn.id.snd.snd))
  have rf : RegularOn f U := ((e.base.reg.after RegularOn.id.fst).prod rg).mono (subset_univ _)
  have den : Regular (fun q : Lab × Lab × Lab => e.normal q.1 ⬝ᵥ q.2.2) :=
    (e.con_normal.reg.after RegularOn.id.fst).dot RegularOn.id.snd.snd
  have ou : OpenRep U := ((e.base.openRep_level _).preimage NearlyInternalOn.id.fst).inter
    ((OpenRep.compl_singleton 0).preimage den.ni)
  have lev {x} (hx : 4 < e.c.level x) : 1 ≤ e.c.level x := le_trans (by norm_num) hx.le
  have plane {x} (hx : 4 < e.c.level x) (w) :
      e.shape.tan (e.c.site x) (e.D x w) ↔ e.normal x ⬝ᵥ w = 0 :=
    (e.tan ⟨_, hx, rfl⟩ _).trans (e.tangent_iff (lev hx) _)
  refine (rf.descend ?_ ou ?_).mono ?_
  · exact (((e.con_normal.reg.after RegularOn.id.fst).dot RegularOn.id.snd.fst).div
      (den.mono (subset_univ _)) (fun _ h => h.2)).congr (fun q h =>
        ratio_of_kernel ((e.shape.row _ 0).comp (e.D _)) (dotBiLinear _) (plane h.1) _ _)
  · intro q h
    have b := e.chart.bijective (lev h.1)
    refine bijective_fderiv_triangular (g := g) (e.base.reg.regAt univ_mem).diff
      (rg.regAt univ_mem).diff b ?_
    change Function.Bijective (fderiv 𝓡 ((e.D q.1).prodMap (e.D q.1)) _)
    rw [ContinuousLinearMap.fderiv]
    exact b.prodMap b
  · rintro ⟨y, a, b⟩ ⟨m, n⟩
    obtain ⟨x, hx, rfl⟩ := e.belt_safe m
    obtain ⟨u, rfl⟩ := (e.chart.bijective (lev hx)).2 a
    obtain ⟨v, rfl⟩ := (e.chart.bijective (lev hx)).2 b
    exact ⟨(x, u, v), ⟨hx, mt (plane hx _).mpr n⟩, rfl⟩

lemma goodFeed : e.feed.Good e.T where
  radius := rfl
  m := rfl
  safe _ := id
  belt := e.goodShape
  bend _ hy := by
    obtain ⟨da, dz, ht, hb⟩ := e.tangent_bend (e.belt_safe hy)
    exact ⟨da, dz, (e.tan (e.belt_safe hy) _).mpr ht, hb⟩
  reg_ratio := e.reg_ratio
  cut_regular := e.cut_regular
  cut_cost := e.cut_cost
  cut_equiv := e.cut_action
  outer _ h := e.cut_belt h
  inner _ h := e.cut_inner h
  full _ hy _ hv := e.marked_stable (e.belt_box (e.inner_belt hy)) hy hv
  equiv _ hy g := e.marked_action hy g

variable {s : Sample}

lemma data_co (hs : e.Valid s) (hy : e.safe y) :
    e.feed.entry.Co y (e.data s) (pe 1) := by
  obtain ⟨x, φ, h, hp⟩ := (e.physical hy).chart
  constructor
  · exact (e.data_regular hs).after ((regular_pos y).mono (subset_univ _))
  · intro v hv
    rw [Shape.fields_safe (show ¬e.feed.entry.cap y from id)]
    exact (hp.cost (e.physical hy).good h.toLocal hv
      (e.flat_co x (e.payload_con hs) _)).congr
      (mem_of_superset (isOpen_ball.mem_nhds (mem_small.mpr hv))
        (fun _ hw => h.datum hs hw))

lemma data_weak (hs : e.Valid s) (hy : e.safe y) :
    Weak ((e.patch y).n 0) (fun v => (e.data s (pos y v)).1) (de (-1.99)) := by
  obtain ⟨x, φ, h, hp⟩ := (e.physical hy).chart
  exact ((e.flat_weak hs x).comp_patch (e.flat_good x) (e.physical hy).good
    h.toLocal hp).congr
      (fun v hv => congrArg Prod.fst (h.datum hs hv))

lemma data_base (hs : e.Valid s) : Data.Base e.feed.entry (e.data s) where
  nonneg := (Real.exp_pos _).le
  weak_nonneg := (Real.exp_pos _).le
  reg := e.data_regular hs
  support _ hy := e.data_marked hs hy
  equiv := e.data_action hs
  co _ hy := e.data_co hs (e.belt_safe (e.inner_belt hy))
  weak _ hy _ := e.data_weak hs (e.belt_safe (e.inner_belt hy))

lemma data_splits (hs : e.Valid s) : (e.data s).Splits e.feed.entry := by
  refine ⟨_, e.data_base hs, ?_⟩
  rw [sub_self]
  exact Data.Fits.zero _ (Real.exp_pos _).le (Real.exp_pos _).le

lemma passes : Passes e.route e.b e.K e.feed e.data where
  valid hs hf _ hτ :=
    ⟨⟨e.data_splits hs, fun y => (e.marks hs hf y).1, fun y => (e.marks hs hf y).2.1⟩,
      fun y => (e.marks hs hf y).2.2.1, fun y => (e.marks hs hf y).2.2.2, hτ⟩
  raw hs _ hf := (e.represents hs).unique hf
  plot := e.plot

end Exit

public theorem Route.Good.pass [FarApart] {r : Route} (hr : r.Good) {T} (ht : r.LaidOut T)
    (hq : ‖r.q r.N‖ = de 1) {b K} (hb : Frame b K)
    (hK : ‖K‖ = de 1 * pe 1) (hs : ∀ x, |b x| ≤ 1 / 4) :
    ∃ F : Tip.Feed, ∃ readout, F.Good T ∧ Passes r b K F readout := by
  let e : Exit := ⟨r, hr, T, ht, hq, b, K, hb, hK, hs⟩
  exact ⟨e.feed, e.data, e.goodFeed, e.passes⟩

end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes

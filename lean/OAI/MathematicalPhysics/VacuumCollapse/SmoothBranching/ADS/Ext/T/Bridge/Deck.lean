module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.BridgeDeck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Screw.BridgeTimeLaws
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.BoilerHelpers

/-!
# The stationary feedback pass

Here is the main iteration (see also `Deck`), organized from the top
down. We reach `Bridged` (the criterion that both sides were obtained,
at precision for the intended uses). For that we will need

* **anchor laws** (from the junction modelling);
* **motor laws** stated next (from the solver, local editing, and
  restoration of conservation).

We do just one pass; then `Purse` takes us to the end.

This is the feedback on the *two sides*, not a convergence of
suggested metrics into a single one: we actually edit a quiet solution
into a solution for use on the active side. It needs not yet be vacuum
there. The remaining source there is our defect. It is compensated by
subtracting it from the quiet-preparation **source**, for the next pass.
The edited metric may differ locally from the quiet one by the *full*
wave insertion size; yet the new defect is reduced, through

1. stability of the anchor jump and
2. second differences of the local field equation.

There are also restoration errors because the suggested quiet-source
update was not itself divergence free; these too have a second-order
gain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Deck

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith
section

open ZoomCalc Ell J.Anchor EE.Spot

abbrev restoreFee (r : ℝ) := 10 ^ 30 * r

variable [Request] [Design] [Forecast] [Block] [KRespond]
variable {ι : Type} (d : Deck ι)

structure Agrees (p : ℝ) (X Y : Shot) : Prop where
  metric : Close kBelt p (d.field X) (d.field Y)
  frame (i) : Screw.Close p (d.frame X i) (d.frame Y i)

structure Cold (r : ℝ) (X : Shot) : Prop where
  quiet : d.Done r X
  empty : X.H = 0
  lam : X.lam = 0
  support : Function.support X.S ⊆ d.shell .pos r

structure Edit (r : ℝ) (k : KFieldM) : Prop where
  src : KSourceM r k
  center : Function.support k ⊆ d.center
  price : Price (1.8 * d.E) k

/-- In particular, solutions on the two sides use identical frames. -/
structure Pair (r : ℝ) (X Y : Shot) (k : KFieldM) : Prop extends d.Cold r X where
  active : d.Done r Y
  zero : Y.lam = 0
  edit : d.Edit r k
  eqn : Set.EqOn (d.field Y) (d.field X + k) kBelt
  unchanged : Set.EqOn Y.S X.S d.centerᶜ
  frame : d.frame Y = d.frame X

/-- Reached the goal of this pass, as far as sources are concerned. -/
structure Passed (r q : ℝ) (X Y : Shot) (k : KFieldM) : Prop extends d.Pair r X Y k where
  shells : Function.support Y.S ⊆ d.shells r
  defect : Price q (d.plus r Y.S)

/-- Quiet reset at quality p, with source reset to higher precision Q.
Here X and Y are the old shots and X' is new. -/
structure Reset (r p Q : ℝ) (X Y X' : Shot) : Prop extends d.Agrees p X' X where
  recovered : Price Q (X'.S - (X.S - d.plus r Y.S))

structure Serviced (w : ℝ) (X : Shot) : Prop extends Local kBelt w (d.field X) where
  size : ∀ x ∈ kBelt, Price 0 (d.field X x)
  metric : ∀ x ∈ kBelt, IsMetricAt (d.field X) x
  frame : ∀ i, (d.frame X i).Mild
  vacuum {x} : x ∈ d.neck → (X.S x = 0 ↔ ricci (d.field X) x = X.lam • d.field X x)

structure Drives : Prop where
  service {w X} : d.Done w X → d.Serviced w X

  pair {w X k} : d.Cold w X → d.Edit w k → ∃ Y, d.Pair w X Y k

  mixed {w W X Y k X' Y' k' p Q} :
    d.Pair w X Y k → d.Pair W X' Y' k' →
    Q ≤ p + 0.8 * d.E →
    d.Agrees p X' X → Price (Q + 0.05 * d.E) (k'-k) →
    Price Q ((Y'.S - X'.S) - (Y.S - X.S))

  reset {r q X Y k} :
    d.b.Allowed r → 1.8 * d.E ≤ q → q ≤ d.b.top → d.Passed r q X Y k →
    ∃ X', d.Cold (restoreFee r) X' ∧
      d.Reset r (q - 0.02 * d.E) (q + d.E) X Y X'

  finish {X Y k} :
    d.b.Allowed d.b.target → d.Passed d.b.target d.b.top X Y k →
    ∃ X' Y', d.Done d.endWidth X' ∧ d.Done d.endWidth Y' ∧
      X'.H = 0 ∧ X'.lam = d.lam ∧ Y'.lam = 0 ∧
      Function.support X'.S ⊆ d.shell .pos d.endWidth ∧
      Function.support Y'.S ⊆ d.shell .neg d.endWidth ∧
      d.Agrees (d.b.top / 2) X' X ∧ d.Agrees (d.b.top / 2) Y' Y

end

/-!
## Zones in both frames

Tools for going between anchor frames and physical ones. A change of
frame affects what was already small at second order.
-/

section

open ZoomCalc Ell J.Anchor EE.Spot

open scoped Matrix

section
variable [Zoom] {U V : Set (KV 4)} {f g : KFieldM} {w r p q : ℝ} {x : KV 4}

theorem Local.weaken (hf : Local U w f) (hw : w ≤ r) (h : V ⊆ U) : Local V r f where
  lifts := hf.lifts.mono h
  hol _ hx := (hf.hol _ (h hx)).mono (disc_anti hw)
  symm _ hx := hf.symm _ (h hx)
  toric _ hx := hf.toric _ (h hx)
  rev _ hx := hf.rev _ (h hx)

theorem Local.sub (hf : Local U w f) (hg : Local U w g) : Local U w (f-g) where
  lifts := hf.lifts.sub hg.lifts
  hol _ hx := (hf.hol _ hx).sub (hg.hol _ hx)
  symm _ hx := (hf.symm _ hx).sub (hg.symm _ hx)
  toric _ hx := ⟨fun t => congrArg₂ (·-·) ((hf.toric _ hx).time t) ((hg.toric _ hx).time t),
    fun z => by rw [Pi.sub_apply, (hf.toric _ hx).axial, (hg.toric _ hx).axial,
      Pi.sub_apply, mul_sub, sub_mul]⟩
  rev _ hx := by
    unfold AxK.ReversibleAt
    rw [Pi.sub_apply, hf.rev _ hx, hg.rev _ hx, Pi.sub_apply, mul_sub, sub_mul]

theorem Local.patch {lam} (hf : J.Anchor.Patch w U lam f) : Local U w f :=
  ⟨hf.rate.lifts, hf.rate.hol, hf.symm, hf.toric, hf.rev⟩

theorem Local.src (h : KSourceM w f) : Local U w f :=
  ⟨h.lifts.mono (Set.subset_univ _), fun x _ => h.hol x, fun x _ => h.symm x,
    fun x _ => h.toric x, fun x _ => h.rev x⟩

open Screw.Theory

structure Round (U : Set (KV 4)) : Prop where
  belt : U ⊆ kBelt
  time (t) : Set.MapsTo (AxK.shiftT t) U U
  rot (z) : Set.MapsTo (AxK.rot z) U U

lemma round_belt [AxK.Theory] : Round kBelt :=
  ⟨Set.Subset.rfl, fun t _ => (kBelt_shiftT t).mpr, fun z _ => (kBelt_rot z).mpr⟩

variable [Screw.Theory] {c d : Screw K}

lemma Round.map (h : Round U) (c : Screw K) : Set.MapsTo c.map U U :=
  fun x hx => by rw [zoom.move]; exact h.rot _ (h.time _ hx)

lemma Local.toro (hf : Local U w f) (hu : Round U) (hx : x ∈ U) :
    c.pull f x = c.pullToro f x :=
  c.pull_toro (hf.toric _ hx) fun _ => hf.toric _ (hu.time _ hx)

variable [AxK.Theory]

omit [Screw.Theory] in
theorem sp_price (hx : x ∈ kBelt) : Price 0 (ksp x) :=
  AxK.price_srad_iff.mp (kBelt_price hx)

theorem pull_price (hc : c.Mild) (hx : x ∈ kBelt) (hp : Price p (f (c.map x))) :
    Price p (c.pull f x) :=
  let j := jet_price hc (sp_price hx)
  ((j.transposeZ.mul hp).mul j).mono (by simp)

theorem Local.pull (hf : Local U w f) (hu : Round U) (hc : c.Mild) (hw : 0 ≤ w) :
    Local U w (c.pull f) where
  lifts := by
    have rc := Reads.rep c
    have m := (models_map rc).lifts.mono (Set.subset_univ U)
    have j := (models_jet rc).lifts.mono (Set.subset_univ U)
    have t : LiftsOn (fun x => (c.jet x)ᵀ) U := .matrix fun i k => j.entry k i
    exact (t.mul (hf.lifts.comp m (hu.map c))).mul j
  hol x hx :=
    let m := (hol_map hc.b x).mono (disc_anti hw)
    let j := (hol_jet hc.b x).mono (disc_anti hw)
    (j.transposeZ.mul ((hf.hol _ (hu.map c hx)).comp m
      (map_disc hw hc (sp_price (hu.belt hx))))).mul j
  symm _ hx := c.pull_symm (hf.symm _ (hu.map c hx))
  toric _ hx :=
    let hy := hu.map c hx
    c.pull_toric (hf.toric _ hy) (fun _ => hf.toric _ (hu.time _ hy))
  rev _ hx := c.pull_rev (hf.rev _ (hu.map c hx))

theorem Local.change (hf : Local U w f) (hu : Round U) (hc : c.Mild) (hd : d.Mild)
    (h : Screw.Close p c d) (hx : x ∈ U) (hs : Price q (f x)) :
    Price (p+q) (c.pull f x - d.pull f x) := by
  have sp := sp_price (hu.belt hx)
  have pc := roll_price hc sp
  have pd := roll_price hd sp
  have m := roll_close h sp
  rw [hf.toro hu hx, hf.toro hu hx, Screw.pullToro, Screw.pullToro]
  refine Price.sub_trans (b := (d.roll x)ᵀ * f x * c.roll x) ?_ ?_
  · rw [← sub_mul, ← sub_mul, ← Matrix.transpose_sub]
    exact ((m.transposeZ.mul hs).mul pc).mono (by simp)
  · rw [← mul_sub, add_comm p q]
    exact ((pd.transposeZ.mul hs).mul m).mono (by simp)

end

variable [Request] [Design] [Forecast] [Block] [KRespond]
variable {ι : Type} {d : Deck ι} {w r p : ℝ} {X Y : Shot}

theorem Qualified.round_zone (g : d.Qualified) (i : ι) (hr : d.b.fee ≤ r) :
    Round (d.zone i r) where
  belt := (g.zone_berth hr).trans ((g.ann i).trans kSourceAnn_subset)
  time t := by intro x hx; rw [mem_zone, g.pitch_time]; exact hx
  rot z := by intro x hx; rw [mem_zone, g.pitch_rot]; exact hx

variable [AxK.Theory] [Screw.Theory]

theorem Agrees.view (h : d.Agrees p X Y) (hx : d.Serviced w X) (hy : d.Serviced r Y) (i) :
    Close kBelt p (d.view X i) (d.view Y i) := by
  intro x xm
  have a := h.metric _ (round_belt.map (d.frame X i) xm)
  have b := pull_price (hx.frame i) xm (f := d.field X - d.field Y) a
  rw [Screw.pull_sub, Pi.sub_apply] at b
  have c := hy.toLocal.change round_belt (hx.frame i) (hy.frame i) (h.frame i) xm (hy.size _ xm)
  rw [add_zero] at c
  exact b.sub_trans c

namespace Serviced
variable (h : d.Serviced w X) {i : ι} {x : KV 4}
include h

lemma local_view (hw : 0 ≤ w) : Local kBelt w (d.view X i) :=
  h.toLocal.pull round_belt (h.frame i) hw

lemma price_view (hx : x ∈ kBelt) : Price 0 (d.view X i x) :=
  pull_price (h.frame i) hx (h.size _ (round_belt.map _ hx))

lemma ricci_view (hx : x ∈ kBelt) :
    ricci (d.view X i) x = (d.frame X i).pull (ricci (d.field X)) x :=
  Screw.Theory.ricci _ (h.frame i).ne_zero (h.metric _ (round_belt.map _ hx))

variable (hz : X.lam = 0) {U : Set (KV 4)} (hu : Round U) (hn : U ⊆ d.neck)
include hz hu hn

/-- Vacuum Cartesian patch with this view. -/
lemma patch (hw : 0 ≤ w) (hr : w ≤ r) (hs : Set.EqOn X.S 0 U) :
    J.Anchor.Patch r U 0 (d.view X i) := by
  have f := (h.local_view (i := i) hw).weaken hr hu.belt
  refine ⟨⟨⟨f.lifts, f.hol⟩, ?_⟩, f.symm, f.toric, f.rev, ?_⟩
  · intro x hx y hy
    have p := hw.trans hr
    exact (h.price_view (kBelt_disc (hu.belt hx) (disc_anti p hy))).mono (neg_nonpos.mpr p)
  intro x hx
  have hy := hu.map (d.frame X i) hx
  rw [h.ricci_view (hu.belt hx), Screw.pull, (h.vacuum (hn hy)).mp (hs hy)]
  simp [hz]

lemma seam_zero [Cal.ZoomTheory] (hw : 0 ≤ w) (hu' : WideZ U) (f : KFieldM)
    (he : Set.EqOn (d.view X i) f U) (hv : Set.EqOn (ricci f) 0 U) :
    Set.EqOn X.S 0 U := by
  -- transfer via locality, pull Ricci back
  have v : Set.EqOn ((d.frame X i).pull (ricci (d.field X))) 0 U := by
    intro x hx
    have n : Cal.niceM (d.view X i) x :=
      Cal.niceM_zoom.mpr ⟨_, (h.local_view hw).hol _ (hu.belt hx)⟩
    have e := Filter.eventually_of_mem (mem_nhdsZ.mpr (hu'.near hx)) he
    rw [← h.ricci_view (hu.belt hx), ricci, he hx, dm_congr n e, ddm_congr n e]
    exact hv hx
  intro x hx
  apply (h.vacuum (hn hx)).mpr
  rw [hz, zero_smul, ← Screw.Theory.zoom.unwind_pull (h.frame i).ne_zero
    (ricci (d.field X)), Screw.pull, v (hu.map _ hx), Pi.zero_apply, mul_zero, zero_mul]

end Serviced

end

/-!
## Anchored checkpoints

On clearance of the seam and automatic support control.
-/

section

open ZoomCalc Ell J.Anchor EE.Spot

section
variable [Zoom] {w W : ℝ}

lemma widen_m {s} (h : KSourceM w s) (hw : w ≤ W) :
    KSourceM W s :=
  ⟨h.toKSymM, h.lifts, fun x => (h.hol x).mono (disc_anti hw), h.support⟩

lemma widen_v {s} (h : KSourceV w s) (hw : w ≤ W) :
    KSourceV W s :=
  ⟨h.toKSymV, h.lifts, fun x => (h.hol x).mono (disc_anti hw), h.support⟩

end

variable [Request] [Design] [Forecast] [Block] [KRespond]
variable {ι : Type} {d : Deck ι} {r R q : ℝ} {X Y : Shot} {k : KFieldM}

omit [KRespond] in
lemma Valid.weaken (h : d.Valid r X) (hw : r ≤ R) (hw' : R ≤ d.endWidth) : d.Valid R X :=
  {h with
   width := ⟨h.width.1.trans hw, hw'⟩
   seam := widen_m h.seam hw
   pit := widen_m h.pit hw
   gauge := widen_v h.gauge hw}

lemma Done.weaken (h : d.Done r X) (hw : r ≤ R) (hw' : R ≤ d.endWidth) : d.Done R X :=
  ⟨h.toValid.weaken hw hw', h.seam_div, h.pit_div⟩

lemma Cold.weaken (h : d.Cold r X) (hw : r ≤ R) (hw' : R ≤ d.endWidth) : d.Cold R X :=
  ⟨h.quiet.weaken hw hw', h.empty, h.lam, h.support.trans (shell_mono hw)⟩

namespace Qualified

variable (g : d.Qualified)

include g

lemma width_pos (h : d.Allows r) : 0 < r :=
  g.fee_pos.trans_le h.1

variable (hr : d.b.Allowed r)
include hr

lemma eight : 8 * d.b.fee ≤ r := by
  have := hr.1
  unfold Purse.factor at this
  karith [this, g.fee_pos]

lemma eighth : d.b.fee ≤ r/8 := by karith [g.eight hr]
lemma fourth : d.b.fee ≤ r/4 := by karith [g.eighth hr, g.fee_pos]
lemma slack : d.b.fee < r := by karith [g.eighth hr, g.fee_pos]
lemma positive : 0 < r := g.fee_pos.trans (g.slack hr)
lemma allows : d.Allows r := ⟨(g.slack hr).le, by
  unfold endWidth; karith [hr.2, g.positive hr]⟩

omit hr in
lemma wide (i) (r) : WideZ (d.zone i r) :=
  ⟨_, fun _ hx => g.zone_disc hx le_rfl⟩

end Qualified

omit [KRespond] in
lemma zone_neck {i} (h : d.b.fee ≤ r) : d.zone i r ⊆ d.neck :=
  (zone_center h).trans center_neck

variable [Oracle]

/-- Anchor placed on a fresh quiet side, with room to spare for
matching the active side. -/
structure Flag (d : Deck ι) (t : Step) (r : ℝ) (X : Shot) (i : ι) (c : Cut) : Prop where
  good : Good (d.rack i) t c
  width : c.w ≤ r/8
  lam : c.lam = 0
  cold : Set.EqOn c.cold (d.view X i) (d.zone i (r/8))

/-- Placed with jump matched. -/
structure Park (d : Deck ι) (t : Step) (r : ℝ) (X : Shot) (k : KFieldM) (i : ι)
    (c : Cut) : Prop extends d.Flag t r X i c where
  jump : Set.EqOn c.jump ((d.frame X i).pull k) (d.zone i (r/4))

def Checkpoint (d : Deck ι) (t : Step) (r q : ℝ) : Prop :=
  ∃ X Y k, d.Passed r q X Y k ∧ ∀ i, ∃ c, d.Park t r X k i c

namespace Qualified
variable {t : Step} {i : ι} {c : Cut}
variable (g : d.Qualified) (hr : d.b.Allowed r) (h : d.Pair r X Y k)
include g hr

lemma cold_eq (a : d.Flag t r X i c) : Set.EqOn c.cold (d.view X i) (d.zone i (r/4)) :=
  a.cold.mono (zone_anti (by karith [g.positive hr]))

variable [Screw.Theory]
include h

lemma hot_eq (a : d.Park t r X k i c) : Set.EqOn c.hot (d.view Y i) (d.zone i (r/4)) := by
  intro x hx
  have u := g.round_zone i (g.fourth hr)
  have e : d.view Y i x = (d.frame X i).pull (d.field X + k) x := by
    rw [view, h.frame, Screw.pull, h.eqn (u.belt (u.map _ hx))]; rfl
  rw [e, Screw.pull_add, Pi.add_apply, ← a.jump hx, Cut.jump, Pi.sub_apply,
    g.cold_eq hr a.toFlag hx, view, add_sub_cancel]

variable [AxK.Theory] [Cal.ZoomTheory] [Laws] (m : d.Drives)
include m

lemma free (a : d.Park t r X k i c) : Set.EqOn Y.S 0 (d.zone i (r/4)) := by
  have w := g.fourth hr
  have u := g.round_zone i w
  have s := m.service h.active
  apply s.seam_zero h.zero u (zone_neck w) (g.positive hr).le (g.wide ..) _ (g.hot_eq hr h a).symm
  intro x hx
  have cw : c.w ≤ r/4 := by karith [a.width, g.positive hr]
  rw [(Laws.regular (g.valid i) a.good).hot.vac x (zone_anti cw hx), a.lam, zero_smul,
    Pi.zero_apply]

lemma shells (a : ∀ i, ∃ c, d.Park t r X k i c) : Function.support Y.S ⊆ d.shells r := by
  intro x hx
  refine mem_shells ?_ (show r/4 < r by karith [g.positive hr]) fun i hz =>
    let ⟨_, a⟩ := a i
    hx (g.free hr h m a hz)
  by_cases hc : x ∈ d.center
  · exact center_window (g.slack hr) hc
  change Y.S x ≠ 0 at hx
  rw [h.unchanged hc] at hx
  exact shell_window (h.support hx)

end Qualified
end

/-!
## Closing a checkpoint

Assume a reset and newly placed flags. Here is where the gain in price
is banked.
-/

section

open ZoomCalc Ell J.Anchor EE.Spot

variable [Request] [Design] [Forecast] [Block] [KRespond] [Oracle]

variable {ι : Type} {d : Deck ι}

def Placed (d : Deck ι) (t : Step) (R Q : ℝ) (X : Shot) (k : KFieldM) : Prop :=
  ∀ i, ∃ c, d.Flag t R X i c ∧
    Close (d.zone i (R/8)) (Q + 0.05 * d.E) c.jump ((d.frame X i).pull k)

namespace Qualified

variable [Laws] {t : Step} {r p R Q : ℝ} {X Y X' Y' : Shot} {k k' : KFieldM}
variable (g : d.Qualified) (hR : d.b.Allowed R)
include g hR

lemma local_jump {i : ι} {c} (a : d.Flag t R X i c) :
    Local (d.zone i (R/8)) R c.jump :=
  let u := Laws.regular (g.valid i) a.good
  ((Local.patch u.hot).sub (.patch u.cold)).weaken (by karith [a.width, g.positive hR])
    (zone_anti a.width)

variable (hQ : 1.8 * d.E ≤ Q) (hr : r ≤ R)
include hQ hr

lemma park [Screw.Theory] [AxK.Theory] [Finite ι] [ElemTheory]
    (hj : d.Edit r k)
    (a : d.Placed t R Q X k) (hm : ∀ i, (d.frame X i).Mild) :
    ∃ k', d.Edit R k' ∧ Price (Q + 0.05 * d.E) (k'-k) ∧
      ∀ i, ∃ c, d.Park t R X k' i c := by
  choose c hc hp using a
  have w := (g.positive hR).le
  have u (i) := g.round_zone i (g.eighth hR)
  have v (i) := g.round_zone i (g.fourth hR)
  have hm' (i) := Screw.Theory.unwind_mild (hm i)
  have sk := widen_m hj.src hr
  let F i := (d.frame X i).unwind.pull ((c i).jump - (d.frame X i).pull k)
  have loc i : Local (d.zone i (R/8)) R (F i) :=
    ((g.local_jump hR (hc i)).sub
      ((Local.src sk).pull (u i) (hm i) w)).pull (u i) (hm' i) w
  have bound i x (hx : x ∈ d.zone i (R/8)) : Price (Q + 0.05 * d.E) (F i x) :=
    pull_price (hm' i) ((u i).belt hx) (hp i _ ((u i).map _ hx))
  obtain ⟨f, sf, pf, zf, e⟩ := g.extend (g.eight hR) F loc bound
  refine ⟨k+f, ⟨sk.add sf, ?_, ?_⟩, ?_, fun i => ⟨_, hc i, ?_⟩⟩
  · exact (Function.support_add _ _).trans (Set.union_subset hj.center zf)
  · exact hj.price.add (pf.mono (by karith [hQ, d.b.E_pos]))
  · rwa [add_sub_cancel_left]
  · intro x hx
    have px : (d.frame X i).pull f x = (d.frame X i).pull (F i) x := by
      rw [Screw.pull, e i ((v i).map _ hx)]; rfl
    unfold F at px
    rw [Screw.pull_add, Pi.add_apply, px, Screw.Theory.zoom.pull_unwind (hm i).ne_zero,
      Pi.sub_apply, add_sub_cancel]

variable (m : d.Drives) (hq : Q ≤ p + 0.8 * d.E)
variable (old : d.Pair r X Y k) (sup : Function.support Y.S ⊆ d.shells r)
variable (re : d.Reset r p Q X Y X')
include m hq old sup re

omit [Oracle] [Laws] hQ in
lemma gain (new : d.Pair R X' Y' k') (diff : Price (Q + 0.05 * d.E) (k'-k)) :
    Price Q (d.plus R Y'.S) := by
  have high : Price Q (Y'.S - (Y.S - d.plus r Y.S)) := by
    have mix := m.mixed old new hq re.toAgrees diff
    convert mix.add re.recovered using 1
    abel
  apply plus_price
  intro x hx
  have no : x ∉ d.shell .neg r :=
    fun h => Set.disjoint_left.mp (g.shells_disjoint (g.slack hR).le) hx (shell_mono hr h)
  have h := high.apply x
  rwa [Pi.sub_apply, Pi.sub_apply, plus_off sup no, sub_self, sub_zero] at h

lemma bank [Screw.Theory] [AxK.Theory] [Finite ι] [ElemTheory] [Cal.ZoomTheory]
    (fresh : d.Cold R X') (a : d.Placed t R Q X' k) : d.Checkpoint t R Q := by
  obtain ⟨k', j, diff, ok⟩ := g.park hR hQ hr old.edit a (m.service fresh.quiet).frame
  obtain ⟨Y', new⟩ := m.pair fresh j
  exact ⟨X', Y', k', ⟨new, g.shells hR new m ok, g.gain hR hr m hq old sup re new diff⟩, ok⟩

end Qualified
end

/-!
## Running through the steps

The insertion and motion budgets ensure placement. Finally we let
both sides use their exact solutions, with the price tolerances
replacing exact matching in the seam zone.
-/

open ZoomCalc Ell J.Anchor EE.Spot

namespace Qualified
variable [Request] [Design] [Forecast] [Block] [KRespond]
variable {ι : Type} {d : Deck ι} (g : d.Qualified)
include g

lemma initial_pair : d.Pair d.b.fee d.start d.start 0 where
  quiet := g.start
  empty := rfl
  lam := rfl
  support := fun _ h => (h rfl).elim
  active := g.start
  zero := rfl
  edit := ⟨.zero, fun _ h => (h rfl).elim, .zero⟩
  eqn := by rw [add_zero]; exact fun _ _ => rfl
  unchanged := fun _ _ => rfl
  frame := rfl

omit g in
lemma initial_reset (p q) : d.Reset d.b.fee p q d.start d.start d.start where
  metric _ _ := by rw [sub_self]; exact .zero
  frame _ := .refl _
  recovered := by
    rw [sub_sub_cancel]
    exact plus_price (fun _ _ => Price.zero)

variable {t t' : Step} {r R q Q : ℝ}

lemma restore_wider (h : d.b.Allowed r) : r ≤ restoreFee r := by
  unfold restoreFee; karith [g.positive h]

lemma slot (h : d.b.Allowed r) (pay : Purse.factor * r ≤ R) :
    restoreFee r ≤ R/8 := by
  unfold Purse.factor at pay
  unfold restoreFee
  karith [g.positive h, pay]

lemma slot_toll (h : d.b.Allowed r) (pay : Purse.factor * r ≤ R) :
    toll * restoreFee r ≤ R/8 := by
  unfold Purse.factor at pay
  unfold toll restoreFee
  karith [g.positive h, pay]

variable [Forecast.Ready]

omit g [KRespond] in
lemma precision (h : d.b.Valid t r q) : 1.8 * d.E ≤ q :=
  (d.b.floor_ge t).trans h.precision.1

omit g [KRespond] in
lemma budget_move (m : d.b.Move t q t' Q) : Q ≤ q + 0.5 * d.E := by
  rcases m with h|⟨_, rfl, rfl⟩
  · exact h.2
  · karith [d.b.floor_top t', d.b.E_pos]

lemma insert (t) (i) :
    d.b.floor t + 0.05 * d.E ≤ t.insert (d.rack i).p := by
  rw [g.par]
  karith [d.b.floor_insert t, d.b.E_pos]

variable [Oracle]

lemma placed_first [Laws] (h : d.b.Allowed r) :
    d.Placed .solo r (d.b.floor .solo) d.start 0 := by
  intro i
  obtain ⟨hot, good, close⟩ := Laws.seed (g.valid i)
  have er := g.eighth h
  have hw := (g.fee i).trans er
  refine ⟨_, ⟨good, hw, g.zero i, (g.aligned i).symm.mono (g.zone_berth er)⟩, fun x hx => ?_⟩
  rw [Screw.pull, Pi.zero_apply, mul_zero, zero_mul, sub_zero]
  exact (close x (zone_anti hw hx)).mono (g.insert _ i)

variable [AxK.Theory] [Screw.Theory]
variable {X Y X' : Shot} {k : KFieldM}
variable (m : d.Drives)
include m

lemma change (h : d.b.Valid t r q) (old : d.Cold r X) (fresh : d.Cold (restoreFee r) X')
    (agree : d.Agrees (q - 0.02 * d.E) X' X) {i c} (a : d.Flag t r X i c) :
    Change (d.rack i) t c (q - 0.02 * d.E) (restoreFee r) 0 (d.view X' i) := by
  have rw := g.restore_wider h.fee
  have rp := g.positive h.fee
  have w := fresh.quiet.width.1
  have rw' : r/8 ≤ restoreFee r := by karith [rp, rw]
  have u := g.round_zone i w
  have s := m.service fresh.quiet
  refine ⟨a.width.trans rw', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g.par]
    apply le_trans _ (d.b.par_ceiling g.budget)
    unfold toll restoreFee Purse.factor; karith [h.fee.2, rp]
  · apply s.patch fresh.lam u (zone_neck w) (rp.le.trans rw) (by karith [rp, rw])
    exact fun _ hx => not_ne_iff.mp (fun hn => g.shell_not_zone (fresh.support hn) w i hx)
  · rw [g.par]
    have := h.precision.1
    unfold Purse.floor at this
    karith [this, d.b.E_pos]
  · rw [g.par]; karith [h.precision.2, d.b.par_max, d.b.E_pos]
  · rw [a.lam, sub_zero]; exact .zero
  · intro x hx
    rw [a.cold (zone_anti rw' hx)]
    exact agree.view s (m.service old.quiet) i x (u.belt hx)

variable [Laws]

lemma placed_next (h : d.b.Valid t r q) (pay : Purse.factor * r ≤ R)
    (move : d.b.Move t q t' Q)
    (old : d.Pair r X Y k) (fresh : d.Cold (restoreFee r) X')
    (agree : d.Agrees (q - 0.02 * d.E) X' X)
    (flags : ∀ i, ∃ c, d.Park t r X k i c) : d.Placed t' R Q X' k := by
  intro i
  obtain ⟨c, a⟩ := flags i
  have hw := g.slot_toll h.fee pay
  have hr := (g.restore_wider h.fee).trans (g.slot h.fee pay)
  have rp := g.positive h.fee
  have hz : r/4 ≤ R/8 := by karith [rp, hr]
  have u := g.round_zone i (g.fourth h.fee)
  have hm := budget_move move
  obtain ⟨hot, good, close⟩ := Laws.move (g.valid i) a.good
    (g.change m h old.toCold fresh agree a.toFlag)
  have c' : Close (d.zone i (R/8)) (Q + 0.05 * d.E)
      (hot - d.view X' i) ((d.frame X' i).pull k) := by
    intro x hx
    have h₁ := close x (zone_anti hw hx)
    have hz' := zone_anti hz hx
    rw [a.jump hz', g.par, d.b.par_cost] at h₁
    have h₂ := (Local.src old.edit.src).change u
      ((m.service old.quiet).frame i) ((m.service fresh.quiet).frame i)
      (agree.frame i).symm hz' (old.edit.price.apply x)
    exact (h₁.mono (by karith [hm, d.b.E_pos])).sub_trans
      (h₂.mono (by karith [hm, d.b.E_pos]))
  rcases move with ⟨rfl, _⟩|⟨next, _, rfl⟩
  · exact ⟨_, ⟨good, hw, rfl, fun _ _ => rfl⟩, c'⟩
  obtain ⟨j, good, insert⟩ := Laws.advance (g.valid i) good next
  refine ⟨_, ⟨good, hw, rfl, fun _ _ => rfl⟩, fun x hx => Price.sub_trans ?_ (c' x hx)⟩
  change Price _ ((j x - d.view X' i x) - (hot x - d.view X' i x))
  rw [sub_sub_sub_cancel_right]
  exact (insert x (zone_anti hw hx)).mono (g.insert t' i)

variable [Cal.ZoomTheory] [ElemTheory] [Finite ι]

lemma campaign : d.b.Campaign d.Checkpoint where
  seed {r} h :=
    let Q := d.b.floor .solo
    let old := g.initial_pair
    have w := g.allows h
    g.bank h (d.b.floor_ge _) w.1 m (by karith [d.b.E_pos])
      old (fun _ he => (he rfl).elim) (initial_reset Q Q)
      (old.toCold.weaken w.1 w.2) (g.placed_first h)
  pass := by
    intro t t' r R q Q h checkpoint h' pay move
    obtain ⟨X, Y, k, p, flags⟩ := checkpoint
    obtain ⟨X', fresh, re⟩ := m.reset h.fee (precision h) h.precision.2 p
    have a := g.placed_next m h pay move p.toPair fresh re.toAgrees flags
    have grow : restoreFee r ≤ R := by karith [g.slot h.fee pay, g.positive h'.fee]
    have b := budget_move move
    refine g.bank h'.fee (precision h') ((g.restore_wider h.fee).trans grow) m
      ?_ p.toPair p.shells ⟨re.toAgrees, re.recovered.mono ?_⟩
      (fresh.weaken grow (g.allows h'.fee).2) a
    · karith [b, d.b.E_pos]
    · karith [b, d.b.E_pos]

theorem bridge : ∃ X Y, d.Bridged X Y := by
  obtain ⟨h, X, Y, k, p, flags⟩ := d.b.advance g.budget (g.campaign m)
  obtain ⟨X', Y', cold, hot, e, l, z, left, right, b, c⟩ := m.finish h.fee p
  have t := g.positive h.fee
  have w := g.fourth h.fee
  have wide : d.b.target/4 ≤ d.endWidth := by unfold endWidth; karith [t]
  refine ⟨X', Y', cold, hot, left, right, e, l, z, ?_, ?_⟩
  · intro i
    exact (b.frame i).trans (p.frame ▸ (c.frame i).symm)
  · intro i
    obtain ⟨cut, a⟩ := flags i
    have u := g.round_zone i w
    refine ⟨_, a.good, by karith [a.width, wide, t], a.lam, fun x hx => ?_, fun x hx => ?_⟩
    · have hx := zone_anti wide hx
      rw [g.cold_eq h.fee a.toFlag hx]
      exact (b.view (m.service cold) (m.service p.quiet) i x (u.belt hx)).sub_symm
    · have hx := zone_anti wide hx
      rw [g.hot_eq h.fee p.toPair a hx]
      exact (c.view (m.service hot) (m.service p.active) i x (u.belt hx)).sub_symm

end Qualified

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Deck

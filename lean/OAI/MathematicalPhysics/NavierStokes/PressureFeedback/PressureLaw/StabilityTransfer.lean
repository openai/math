module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.ShadowEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Statement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Stability transfer: from smooth to sliced channels
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw

open Analysis.AsymptoticField Filter Set Topology

variable [Scale]

open scoped FastCol Matrix Matrix.Norms.Elementwise Quick


section Construction

open Compile

variable [Params]

open Slice

/-! ### Routing estimates -/

namespace Channel

variable {ι κ σ : Type} [Index ι] [Index κ] [Index σ]
variable (C : Channel ι κ σ)

/-- Return levels, including the regularity required of a family. -/
structure Returns (v : Venue) (f : ι → AsymptoticVector3 → 𝓡) (A : ℝ) : Prop where
  store : Store v.b.Ω f
  level (i) : LevelX v (C.upper i) (f i) A

/-- Return comparison. -/
structure Link (v : Venue) (f r : ι → AsymptoticVector3 → 𝓡) (A : ℝ) : Prop where
  smooth : Store v.b.Ω f
  clear : Store v.b.Ω r
  compare (i) : CompareX v (C.upper i) (f i) (r i) A

/-- Common conditions on a rack of deliveries. -/
structure Rack (v : Venue) (W : κ → FieldOn AsymptoticMatrix3) : Prop where
  store : Store v.b.dom W
  level (k) : Level v 5 (W k) (cost 675)
  holds (k) : v.b.Holds v.R (W k)
  off {k} : ¬ 5 ≤ C.upper (C.taps k) → EqOn (W k) 0 (v.b.slab wide)

variable {C} {v : Venue} {W : κ → FieldOn AsymptoticMatrix3} {f r : ι → AsymptoticVector3 → 𝓡} {A : ℝ}

section
omit [Index κ] [Index σ]

lemma Returns.nonneg (h : C.Returns v f A) : 0 ≤ A :=
  (h.level (Index.decode 0)).nonneg

lemma Link.left (h : C.Link v f r A) : C.Returns v f A :=
  ⟨h.smooth, fun i => (h.compare i).pair.left⟩

lemma Link.right (h : C.Link v f r A) : C.Returns v r A :=
  ⟨h.clear, fun i => (h.compare i).pair.right⟩

lemma Link.mono (h : C.Link v f r A) {B} (p : A ≤ B) : C.Link v f r B :=
  ⟨h.smooth, h.clear, fun i => (h.compare i).mono p⟩

end

namespace Rack

variable (h : C.Rack v W)
include h

omit [Index ι] [Index σ] in
lemma support (k) : v.b.Holds v.R (C.sendOut W f k) :=
  (h.holds k).smul _

omit [Index ι] [Index σ] in
lemma inactive {k} (l : ¬ 5 ≤ C.upper (C.taps k)) {t} (ht : t ∈ span) :
    EqOn (slice (C.sendOut W f k) t) 0 v.b.Ω := by
  intro x hx
  rw [slice, sendOut, h.off l ⟨span_wide ht, hx⟩, Pi.zero_apply, smul_zero]
  rfl

variable (ok : C.OK v) (hv : v.OK) (p : C.Returns v f A)
include ok hv p

lemma bill : Bill (full.box v 5) (C.sendOut W f) (cost 675 * A) := by
  have st := ok.store_sendOut h.store p.store
  rw [mul_comm]
  refine ⟨st, fun k => ?_⟩
  by_cases l : 5 ≤ C.upper (C.taps k)
  · exact ((p.level _).drop l |>.static_lane full).smul (h.level k)
  have q : 0 ≤ A * cost 675 := mul_nonneg p.nonneg (Real.exp_pos _).le
  exact Lane.full_horizontal.of_slice hv (st.slice k) q fun _ ht =>
    (Tab.zero.mono q).congr hv.board.openΩ.isOpen (h.inactive l ht)

lemma stress [HarmonicTransfer.FarApart] :
    Level v 5 (fun z => total fun k => C.sendOut W f k z) (cost 675.1 * A) :=
  ((h.bill ok hv p).tab_total hv.board.isOpen).mono
    (fee2 p.nonneg ((fee1 (Real.exp_pos _).le ok.delivery_size).trans (by tfast)))

end Rack

namespace OK

variable (ok : C.OK v) [HarmonicTransfer.FarApart] {g : Vie} {c : Cut}
include ok

lemma rack (h : ClearDay v c) : C.Rack v (C.deliver c.v) := by
  have b := ok.bill_deliver h
  refine ⟨b.store, fun k => ?_, ok.holds_deliver h, fun l => ok.deliver_off h l⟩
  exact ((Costs.profile (b.tab k) 5).lane full).mono (by tfast)

lemma end_rack (h : ClearDay v c) : C.Rack v (C.endDelivery c) where
  store := (ok.bill_end h).store
  level k := ((Costs.profile ((ok.bill_end h).tab k) 5).lane full).mono (by tfast)
  holds k := (ok.holds_tapered h k).smul _
  off l := fun p hp => by
    rw [endDelivery, ok.tapered_off h l hp, Pi.zero_apply, smul_zero]

/-- Comparison for the bare delivery (before masking and taper). -/
lemma shipment (h : Matchup v g c) (p : C.Link v f r A) (k) :
    Compare v 5
      (C.sendOut (C.deliver (smoothView g)) f k)
      (C.sendOut (C.deliver c.v) r k) (cost 675 * A) := by
  have l := ok.rack h.day.uncut
  have n := ok.rack h.clear
  have hv := h.day.venue
  rw [mul_comm]
  by_cases u : 5 ≤ C.upper (C.taps k)
  · have act := h.cmd start_span (C.endStation k) (ok.bill_act.tab k)
    exact (((p.compare _).drop u).static hv).smul (act.drop (by decide))

  -- With insufficient level, the program is off and the claim is
  -- trivial on every slice.
  have q : 0 ≤ A * cost 675 := mul_nonneg p.left.nonneg (Real.exp_pos _).le
  exact Compare.of_slice hv q
    (l.bill ok hv p.left |>.store.slice k) (n.bill ok hv p.right |>.store.slice k)
    fun _ ht => ((Shadow.zero hv.board.openΩ.isOpen).mono q).congr
      (l.inactive u ht) (n.inactive u ht)

/-! #### The other route: transmitting to gate inputs -/

omit [HarmonicTransfer.FarApart] in
lemma muted (h : ClearDay v c) {i} (l : ¬ C.lower i ≤ 3) (y) :
    EqOn (c.v.g.listen start finish (C.instrument c.v i) y) 0 v.b.Ω := by
  intro x hx
  have time := h.venue.wide
  refine (natural_integrate h.board (time start_wide)).zero_at
    (f := c.v.g.watch (C.instrument c.v i) y) (time finish_wide) hx (fun t ht => ?_)
  have e := ok.reader_off h l (x := (t, x))
    ⟨ordConnected_Icc.uIcc_subset start_wide finish_wide ht, hx⟩
  have q (i) : (0 : AsymptoticMatrix3).col i = 0 := rfl
  simp [Vie.watch, Shot.watch, slice, e, q]

lemma compare_read (h : Matchup v g c) {x y} (b : Compare v 4 x y A) (i) :
    CompareX v (C.lower i)
      (g.listen start finish (C.instrument (smoothView g) i) x)
      (c.v.g.listen start finish (C.instrument c.v i) y)
      (cost 675.1 * A) := by
  by_cases l : C.lower i ≤ 3
  · have s := h.cmd finish_span (C.src i) (ok.bill_sense.tab i)
    exact ((h.listen (s.drop (by decide)) b).drop l).mono (fee1 b.slow.nonneg (by tfast))
  · exact ((Shadow.zero h.day.venue.board.openΩ.isOpen).mono
      (mul_nonneg (Real.exp_pos _).le b.slow.nonneg)).congr
      (ok.muted h.day.uncut l _) (ok.muted h.clear l _)

lemma compare_mix (hv : v.OK) (p : C.Link v f r A) (i) :
    CompareX v (C.lower i)
      (fun x => total fun j => C.splice f i j x)
      (fun x => total fun j => C.splice r i j x)
      (cost 675.1 * A) := by
  have u := (Change.const i).prod (Change.id (ι := ι))
  refine (Shadow.total hv.board.openΩ.isOpen
    ((ok.splice p.smooth).pull u) ((ok.splice p.clear).pull u)
    (A := cost 675 * A) ?_).mono ?_
  · intro j
    by_cases l : C.lower i ≤ C.upper j
    · have s : CompareX v 6 (C.mix i j) (C.mix i j) (cost 675) :=
        .same ((Costs.design_slowX hv (ok.bill_mix.tab (i, j))).mono (by tfast))
      exact (s.drop (ok.lower i).2).smul ((p.compare j).drop l)
    · have z g : EqOn (C.splice g i j) 0 v.b.Ω := fun x hx =>
        mul_eq_zero_of_left (not_ne_iff.mp fun n => l (ok.connect i j x hx n).2.1) _
      exact ((Shadow.zero hv.board.openΩ.isOpen).mono
        (mul_nonneg (Real.exp_pos _).le p.left.nonneg)).congr (z _) (z _)
  · exact fee2 p.left.nonneg ((fee1 (Real.exp_pos _).le ok.wire_size).trans (by tfast))

lemma compare_source (h : Matchup v g c) {z : Contest σ} (hz : z.OK)
    (small : z.size ≤ A)
    (p : C.Link v f r A) {x y} (b : Compare v 4 x y A) (i) :
    CompareX v (C.lower i)
      (C.source (smoothView g) z x f i)
      (C.source c.v z y r i) (cost 675.1 * A) := by
  have hv := h.day.venue
  have ext : CompareX v 6 (C.external z i) (C.external z i) (cost 675.1 * A) := by
    have raw := (ok.bill_external hv hz).tab i
    have base := raw.mono (fee3 hz.nonneg (s := cost 675.05)
      ((fee1 (Real.exp_pos _).le (fee1 (Real.exp_pos _).le ok.signal_size)).trans (by tfast)))
    exact .same ((Costs.design_slowX hv base).mono ((fee2 hz.nonneg (by tfast)).trans
      (mul_le_mul_of_nonneg_left small (Real.exp_pos _).le)))
  exact (((ok.compare_read h b i).add (ext.drop (ok.lower i).2)).add
    (ok.compare_mix hv p i)).mono (max_le (max_le le_rfl le_rfl) le_rfl)

end OK
end Channel

namespace Slice
/-! ### Stability transfer: setup -/

/-- The sliced candidate, hypotheses for the stability transfer
and a bootstrap budget D not smaller than our target:
  error `e` ⊔ (data size / cost 679). -/
structure Trial where
  ι : Type
  κ : Type
  σ : Type
  [wires : Index ι]
  [deliveries : Index κ]
  [signals : Index σ]
  v : Venue
  g : Vie
  c : Cut
  C : Channel ι κ σ
  test : Contest σ
  s : Team
  u : Team
  m : FieldOn AsymptoticVector3
  ret : ι → AsymptoticVector3 → 𝓡
  z : ι → AsymptoticVector3 → 𝓡
  e : ℝ
  D : ℝ

  matchup : Matchup v g c
  graph : C.OK v
  contest : test.OK
  teams : test.Match v s u
  candidate : C.Background v c test u m ret z e
  covers : e ≤ D
  size : test.size ≤ cost 679 * D
  boot : C.Budget v m ret z (cost 680 * D)

  stable : C.Stable v g test s

namespace Trial
attribute [instance] wires deliveries signals
variable (p : Trial)

abbrev b := p.v.b
abbrev view := smoothView p.g
abbrev gClear := p.c.v.g

/-- Smooth gate with slices still on input. -/
def returnHat (i) := p.C.gate p.v p.view i (p.C.mask p.c p.z i)

/-- First proxy observed field. -/
def wind := p.g.vo p.b.Ω p.s.Q p.m

/-- Proxy state. -/
def mHat :=
  p.g.swirl p.wind - p.g.kick (p.C.stress p.view p.returnHat)

/-- Proxy observed field from proxy state. -/
def windHat := p.g.vo p.b.Ω p.s.Q p.mHat

def sendHat := p.C.send p.v p.view p.test p.s p.mHat p.returnHat

def windClear := p.gClear.vo p.b.Ω p.u.Q p.m

lemma day : Day p.v p.g := p.matchup.day
lemma venue : p.v.OK := p.day.venue
lemma board : p.b.OK := p.venue.board
lemma rw_belt : p.v.R ⊆ p.v.W := p.venue.core.trans p.venue.cover

lemma m_support : p.b.Holds p.v.W p.m := p.candidate.support

lemma clear : ClearDay p.v p.c := p.matchup.clear

lemma nn : 0 ≤ p.D := p.candidate.slack.le.trans p.covers
lemma tender : 0 ≤ reserve p.D := reserve_nonneg p.nn

lemma returns : p.C.Returns p.v p.ret (cost 680 * p.D) :=
  ⟨p.candidate.ret_store, p.boot.returns⟩

variable [HarmonicTransfer.FarApart]

lemma sun : ClearDay p.v (uncut p.g) := p.day.uncut

lemma small : p.test.size ≤ reserve p.D :=
  p.size.trans (fee1 p.nn (by tfast))

lemma probe : SlowX p.v 4 p.s.probe (cost 548) :=
  Costs.probe p.venue p.teams.probe

lemma test_level : LevelX p.v 0 p.s.probe (cost 548) :=
  p.probe.tab.level (Nat.zero_le _)

lemma incident : Compare p.v 4 p.s.Q p.u.Q (reserve p.D) := by
  have j := Costs.incident (k := 4) p.venue p.teams.incident
  refine .of_diff (j.mono ?_) (p.teams.incident_diff.mono ?_)
  · exact (mul_le_mul_of_nonneg_left p.size (Real.exp_pos _).le).trans (fee2 p.nn (by tfast))
  · rw [due]
    exact (mul_le_mul_of_nonneg_left p.size (Real.exp_pos _).le).trans
      ((fee2 p.nn (s := 1) (by tfast)).trans_eq (one_mul _))

/-! #### Gates and returns -/

section

omit [HarmonicTransfer.FarApart]

lemma step (i) : Kernel.Step (p.C.lower i) (p.C.upper i) (p.C.degree i) :=
  ⟨p.graph.degree i, (p.graph.lower i).1, (p.graph.lower i).2, p.graph.gain i⟩

lemma pre (i) : Kernel.Coef p.v (p.C.pre i) :=
  ⟨p.graph.pre_support i, p.graph.bill_pre.tab i⟩

lemma post (i) : Kernel.Coef p.v (p.C.post i) :=
  ⟨p.graph.post_support i, p.graph.bill_post.tab i⟩

end

lemma gate_pair [GateTheory] (i) :
    Kernel.Pair p.b.Ω (p.C.lower i) (p.C.upper i) (fun _ => True)
      (p.C.gate p.v p.view i) (p.C.gate p.v p.c.v i) :=
  (p.matchup.across (span_wide (p.graph.decision i).span)).gate _ _
    (p.pre i) (p.post i) (p.graph.axis i) (p.step i)

lemma gate_act [Projection] (i) :
    Act p.b.Ω (fun f => RegularOn f p.b.Ω) (p.C.gate p.v p.view i) :=
  (p.graph.gate_runs (w := p.view) p.venue p.day.vie (fun _ => .const _) i).toAct

lemma support_return [Projection] (i) : Inside p.b.Ω p.v.Q (p.returnHat i) :=
  (p.graph.gate_runs (w := p.view) p.venue p.day.vie (fun _ => .const _) i).support
    (p.post i).inside _

lemma store_return [Projection] : Store p.b.Ω p.returnHat :=
  p.day.vie.store_gate p.board p.graph.time_var
    (fun i => p.venue.span (p.graph.decision i).span)
    (p.graph.src_var.store (fun i => Store.const (.const (fixed i))))
    (p.graph.dst_var.store (fun i => Store.const (.const (fixed i))))
    p.graph.bill_pre.store p.graph.bill_post.store p.venue.law
    (p.venue.cover.trans p.venue.workspace) p.graph.pre_support
    p.graph.axis_var p.graph.degree_var
    (p.graph.store_mask p.clear p.candidate.z_store)

lemma masked (i) :
    LevelX p.v (p.C.lower i) (p.C.mask p.c p.z i) (cost 680.1 * p.D) :=
  ((p.clear.mask _).level.mul (p.boot.sends i)).mono (fee2 p.nn (by tfast))

variable [GateTheory]

lemma close_return (i) :
    LevelX p.v (p.C.upper i) (p.ret i - p.returnHat i) p.D := by
  rw [← sub_add_sub_cancel (p.ret i) (p.C.gate p.v p.c.v i (p.C.mask p.c p.z i))]
  exact ((p.candidate.fault i).add ((p.gate_pair i).compare trivial (p.masked i))).mono
    (max_le p.covers ((fee2 p.nn (s := 1) (by tfast)).trans_eq (one_mul _)))

lemma link [Projection] : p.C.Link p.v p.returnHat p.ret (reserve p.D) where
  smooth := p.store_return
  clear := p.candidate.ret_store
  compare i := .of_diff
    (((p.gate_pair i).slow trivial (p.masked i)).mono (fee2 p.nn (by tfast)))
    (by rw [due]; exact p.close_return i)

/-! #### Tr and first wind -/

omit [HarmonicTransfer.FarApart] in
lemma tr_pair {t} (ht : t ∈ span) :
    Kernel.Pair p.b.Ω 4 4 (Tucked p.b.Ω)
      ((p.g.shot t).tr p.b.Ω) ((p.gClear.shot t).tr p.b.Ω) :=
  (p.matchup.across (span_wide ht)).tr _ (by decide)

omit [HarmonicTransfer.FarApart] [GateTheory] in
lemma tucked {x : FieldOn AsymptoticVector3} (s : p.b.Holds p.v.W x) {t} (ht : t ∈ span) :
    Tucked p.b.Ω (slice x t) :=
  ⟨p.v.W, p.venue.outer, p.venue.workspace, s _ (p.venue.span ht)⟩

variable [Projection]

lemma tr_slow {x A} (s : p.b.Holds p.v.W x) (b : Level p.v 4 x A) :
    Slow p.v 4 (p.g.tr p.b.Ω x) (cost 674.1 * A) :=
  .of_slice p.board (p.sun.tr s b).reg (mul_nonneg (Real.exp_pos _).le b.nonneg)
    (fun _ _ => rfl) fun _ ht _ =>
      (p.tr_pair ht).slow (p.tucked s ht) (b.at_time p.venue ht)

lemma compare_tr :
    Compare p.v 4 (p.g.tr p.b.Ω p.m) (p.gClear.tr p.b.Ω p.m) (reserve p.D) := by
  refine .of_diff ((p.tr_slow p.m_support p.boot.state).mono (fee2 p.nn (by tfast))) ?_
  rw [due]
  exact Lane.full_horizontal.of_slice p.venue
    ((p.clear.tr p.m_support p.boot.state).reg.sub (p.sun.tr p.m_support p.boot.state).reg)
    p.nn
    (fun _ ht => ((p.tr_pair ht).compare (p.tucked p.m_support ht)
      (p.boot.state.at_time p.venue ht)).mono
      ((fee2 p.nn (s := 1) (by tfast)).trans_eq (one_mul _)))

lemma wind_pair : Compare p.v 4 p.wind p.windClear (reserve p.D) :=
  (p.incident.add p.compare_tr).mono (max_le le_rfl le_rfl)

end Trial
end Slice

end Construction


namespace Slice

open Compile
variable [Params]

namespace Trial
variable (p : Trial)

/-! ### Hiding from Tr and probe

We can hide (1) a small error and (2) a density oscillation times
a slow state. Also sums of these. -/

structure Hidden (x : FieldOn AsymptoticVector3) (A : ℝ) : Prop where
  reg : RegularOn x p.b.dom
  support : p.b.Holds p.v.W x
  tr : Level p.v 4 (p.g.tr p.b.Ω x) A
  score : ‖p.test.score p.v p.s x‖ ≤ A

namespace Hidden

variable {p} {x y : FieldOn AsymptoticVector3} {A B : ℝ}

lemma mono (f : p.Hidden x A) (h : A ≤ B) : p.Hidden x B :=
  { f with tr := f.tr.mono h, score := f.score.trans h }

lemma payload (f : p.Hidden x A) : p.b.Payload x :=
  ⟨f.reg, p.venue.pack f.support⟩

variable [HarmonicTransfer.FarApart] [Projection]

lemma sub (f : p.Hidden x A) (g : p.Hidden y A) : p.Hidden (x - y) A where
  reg := f.reg.sub g.reg
  support := f.support.sub g.support
  tr := ((f.tr.sub g.tr).mono (max_le le_rfl le_rfl)).congr p.board.isOpen
    (p.sun.moving.sub f.payload g.payload)
  score := by
    rw [p.venue.score_sub p.contest.instant p.test_level.reg f.payload g.payload, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le f.score ((norm_neg _).trans_le g.score))

lemma add (f : p.Hidden x A) (g : p.Hidden y A) : p.Hidden (x + y) A := by
  simpa using f.sub ((g.sub g).sub g)

lemma aggregate {ι : Type} [Index ι] {z : ι → FieldOn AsymptoticVector3} (st : Store p.b.dom z)
    (e : EqOn x (fun a => total fun i => z i a) p.b.dom)
    (h : ∀ i, p.Hidden (z i) A) :
    p.Hidden x (‖Index.size ι‖ * A) := by
  have rx : RegularOn x p.b.dom :=
    (st.reg_total p.board.isOpen).congr e
  have s := (Board.Holds.total fun i => (h i).support).congr e
  have through t (ht : t ∈ span) :
      EqOn (slice x t) (fun a => total fun i => z i (t, a)) p.b.Ω :=
    fun _ hx => e ⟨p.venue.span ht, hx⟩
  have stt t (ht : t ∈ span) :=
    st.atTime (.const t) (fun _ => p.venue.span ht)
  have u := p.contest.instant
  refine ⟨rx, s, ?_, p.venue.test_total (x := slice x p.test.instant)
    p.test_level.reg (stt _ u)
    (fun i => (h i).support _ (p.venue.span u)) (through _ u)
    (fun i => (h i).score)⟩
  exact Lane.full_horizontal.of_slice p.venue
    (p.sun.moving.reg ⟨rx, p.venue.pack s⟩)
    (mul_nonneg (norm_nonneg _) (h (Index.decode 0)).tr.nonneg)
    (fun t ht => p.venue.tr_total (g := p.g.shot t) (x := slice x t)
      (p.day.vie.shot (p.venue.span ht)) (stt _ ht)
      (fun i => (h i).support _ (p.venue.span ht)) (through _ ht)
      (fun i => (h i).tr.at_time p.venue ht))

end Hidden

section Pieces
private lemma slope {v : Venue} {f : AsymptoticVector3 → 𝓡} {A}
    (b : SlowX v 4 f A) {z} (hz : z ∈ v.b.Ω) :
    ‖dirDerivWithin univ (asymptoticUnitVec 2) f z‖ ≤ bandwidth * A := by
  have e := b.extra.norm hz ⟨trivial, trivial⟩
  rw [riseDir, dirDerivWithin_smul_dir, norm_smul, norm_cpowN, Real.exp_neg] at e
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp e

variable [HarmonicTransfer.FarApart] [Projection]
  {x y : FieldOn AsymptoticVector3} {m : AsymptoticVector3 → 𝓡}

lemma hide (s : p.b.Holds p.v.W x) (b : Level p.v 4 x (cost 675.2 * p.D)) :
    p.Hidden x (cost 675.25 * p.D) where
  reg := b.reg
  support := s
  tr := (p.sun.tr s b).mono (fee1 p.nn (by tfast))
  score := (p.venue.norm_score p.contest.instant p.test_level b (p.venue.pack s)).trans
    (fee3 p.nn (by tfast))

omit [Projection] in
private lemma oscillating_score (l : Layer p.v m)
    (s : p.b.Holds p.v.W x) (b : Slow p.v 4 x (cost 675.2 * reserve p.D)) :
    ‖p.test.score p.v p.s (paint (m - 1) x)‖ ≤ cost 675.25 * p.D := by
  have j : SlowX p.v 4 (fun z => p.s.probe z ⬝ᵥ x (p.test.instant, z)) _ :=
    p.probe.dot (b.at_time p.venue p.contest.instant)
  have src := Payload.source ⟨b.tab.reg, p.venue.pack s⟩ (p.venue.span p.contest.instant)
  refine (p.venue.test_osc l.wisp p.test_level.reg src
    (mul_nonneg (Real.exp_pos _).le j.nonneg) (fun _ hz => slope j hz)).trans ?_
  unfold reserve
  simp only [← mul_assoc]
  rw [mul_right_comm _ p.D, mul_right_comm _ p.D]
  exact fee1 p.nn (by tfast)

variable [GateTheory]

lemma hide_layer (l : Layer p.v m)
    (s : p.b.Holds p.v.W x) (b : Slow p.v 4 x (cost 675.2 * reserve p.D)) :
    p.Hidden (paint (m - 1) x) (cost 675.25 * p.D) := by
  have a : RegularOn (paint (m - 1) x) p.b.dom :=
    (l.wisp.reg.comp RegularOn.id.snd (fun _ hx => hx.2)).smul b.tab.reg
  have t : p.b.Holds p.v.W (paint (m - 1) x) := s.smul _
  refine ⟨a, t, Lane.full_horizontal.of_slice p.venue
    (p.sun.moving.reg ⟨a, p.venue.pack t⟩)
    (mul_nonneg (Real.exp_pos _).le p.nn) ?_, p.oscillating_score l s b⟩
  exact fun _ ht => ((p.tr_pair ht).kill (p.tucked s ht)
    (b.at_time p.venue ht) l.wisp).mono (fee3 p.nn (by tfast))

/-- If smooth state piece x is slow and y ≈ m x with m a cleared
density mask, then y−x is sufficiently small for comparison. -/
lemma veil (l : Layer p.v m) (s : p.b.Holds p.v.W x) (t : p.b.Holds p.v.W y)
    (b : Slow p.v 4 x (cost 675.2 * reserve p.D))
    (e : Level p.v 4 (y - paint m x) (cost 675.2 * p.D)) : p.Hidden
    (y - x) (cost 675.25 * p.D) := by
  rw [show y - x = (y - paint m x) + paint (m - 1) x by ext; simp [paint, sub_smul]]
  exact (p.hide (t.sub (s.smul _)) e).add (p.hide_layer l s b)

end Pieces

/-! ### Decomposition into pieces

The **bare** delivery on the sliced side still uses the unmasked
and untapered actor, so is compared to the smooth delivery through
the whole chain. Its contribution to momentum, times station mask,
is what we use to compare to the actual sliced delivery contribution.

Deliveries collected by hyperfinite index; hide each discrepancy
as well as the swirl discrepancy; hence hide the state difference.
-/

-- All stations.
abbrev stress := p.C.stress p.view p.returnHat
abbrev stressClear := p.C.sliced p.c p.ret

abbrev ship := p.C.sendOut (p.C.deliver p.view) p.returnHat
abbrev shipBare := p.C.sendOut (p.C.deliver p.c.v) p.ret
abbrev shipClear := p.C.sendOut (p.C.endDelivery p.c) p.ret
abbrev mask (k) := p.c.mask (p.C.endStation k)

lemma kick_support {r} (h : ClearDay p.v r) {W} (s : p.b.Holds p.v.R W) :
    p.b.Holds p.v.R (r.v.g.kick W) :=
  h.duct_kick.holds p.venue.inner.isClosed s

variable [HarmonicTransfer.FarApart]

lemma rack : p.C.Rack p.v (p.C.deliver p.view) :=
  p.graph.rack (c := uncut p.g) p.sun

lemma rack_end : p.C.Rack p.v (p.C.endDelivery p.c) :=
  p.graph.end_rack p.clear

lemma swirl_support :
    p.b.Holds p.v.R (p.g.swirl p.wind) :=
  p.sun.natural_passive.holds (p.day.support.eddy _)

omit [HarmonicTransfer.FarApart] in
lemma swirl_clear_support :
    p.b.Holds p.v.W (p.gClear.swirl p.windClear) :=
  p.clear.natural_passive.holds (p.clear.support.eddy _)

lemma hat_support : p.b.Holds p.v.R p.mHat :=
  p.swirl_support.sub (p.kick_support p.sun (.total p.rack.support))

lemma hat_here : p.b.Holds p.v.W p.mHat := p.hat_support.mono p.rw_belt

lemma stress_clear : Level p.v 5 p.stressClear (cost 680.1 * p.D) :=
  (p.rack_end.stress p.graph p.venue p.returns).mono (fee2 p.nn (by tfast))

lemma taper (k) :
    Level p.v 4
      (p.gClear.kick (p.shipClear k) - paint (p.mask k) (p.gClear.kick (p.shipBare k)))
      (cost 675.2 * p.D) := by
  have m : Layer p.v (p.mask k) := p.clear.mask _
  refine (p.clear.kick_taper m
    (((p.graph.rack p.clear).bill p.graph p.venue p.returns).tab k)
    ((p.rack_end.bill p.graph p.venue p.returns).tab k)
    ?_).mono (fee3 p.nn (by tfast))
  intro t ht e x hx
  rw [slice, Channel.sendOut, Channel.endDelivery, p.graph.tapered_early p.clear ht e hx]
  exact smul_comm _ _ _

variable [Projection] [GateTheory]

lemma defect :
    Level p.v 4
      (p.m - (p.gClear.swirl p.windClear - p.gClear.kick p.stressClear)) p.D :=
  (p.candidate.residue.mono p.covers).congr p.board.isOpen fun _ hx =>
    congrArg₂ (· - ·) rfl
      (p.clear.response_split _ _ p.wind_pair.pair.right.reg p.stress_clear.reg hx).symm

lemma swirl : Slow p.v 4 (p.g.swirl p.wind) (cost 675.2 * reserve p.D) :=
  (p.matchup.swirl_slow p.wind_pair.slow).mono (fee1 p.tender (by tfast))

/-- The one-mask comparison for the swirl piece is also useful on
reconstruction; this piece need not have a direct non-peak budget. -/
lemma swirl_paint :
    Level p.v 4 (p.gClear.swirl p.windClear - paint p.c.χ (p.g.swirl p.wind))
      (cost 675.2 * p.D) := by
  have t := p.matchup.swirl_diff p.wind_pair
  rw [due_mul] at t
  exact t.mono (fee1 p.nn (by tfast))

lemma stress_price : Level p.v 5 p.stress (cost 675.1 * reserve p.D) :=
  p.rack.stress p.graph p.venue p.link.left

lemma hat : Level p.v 4 p.mHat (cost 675.2 * reserve p.D) :=
  (p.swirl.tab.sub (p.sun.kick p.stress_price)).mono
    (max_le le_rfl (fee2 p.tender (by tfast)))

lemma hide_one (k) :
    p.Hidden (p.gClear.kick (p.shipClear k) - p.g.kick (p.ship k)) (cost 675.25 * p.D) := by
  have m : Layer p.v (p.mask k) := p.clear.mask _
  have b : Compare p.v 4 (p.g.kick (p.ship k)) (p.gClear.kick (p.shipBare k))
      (cost 675.1 * reserve p.D) :=
    (p.matchup.kick (p.graph.shipment p.matchup p.link k)).mono (fee2 p.tender (by tfast))
  refine p.veil m ((p.kick_support p.sun (p.rack.support k)).mono p.rw_belt)
    ((p.kick_support p.clear (p.rack_end.support k)).mono p.rw_belt)
    (b.slow.mono (fee1 p.tender (by tfast))) ?_
  have d := b.pair.diff
  rw [due_mul] at d
  refine (((p.taper k).add (m.paint_level d)).mono
    (max_le le_rfl (fee2 p.nn (by tfast)))).congr p.board.isOpen ?_
  intro z _
  simp only [paint, Pi.sub_apply, smul_sub, sub_add_sub_cancel]

lemma hide_kick :
    p.Hidden (p.gClear.kick p.stressClear - p.g.kick p.stress) (cost 675.3 * p.D) := by
  have d := p.sun.duct_kick
  have d' := p.clear.duct_kick
  have st : Store p.b.dom p.ship := (p.rack.bill p.graph p.venue p.link.left).store
  have st' : Store p.b.dom p.shipClear := (p.rack_end.bill p.graph p.venue p.returns).store
  have x := d.store st
  have y := d'.store st'
  refine (Hidden.aggregate (y.sub x) ?_ p.hide_one).mono (fee2 p.nn
    ((fee1 (Real.exp_pos _).le p.graph.delivery_size).trans (by tfast)))
  intro z hz
  exact (congrArg₂ (· - ·) (d'.total st' hz) (d.total st hz)).trans
    (total_sub (y.varies hz) (x.varies hz)).symm

/-- Proxy versus original state. -/
lemma hide_state : p.Hidden (p.m - p.mHat) (cost 675.3 * p.D) := by
  have t : p.b.Holds p.v.W (p.gClear.kick p.stressClear) :=
    (p.kick_support p.clear (p.graph.holds_sliced p.clear)).mono p.rw_belt
  have s := p.veil p.clear.layer (p.swirl_support.mono p.rw_belt) p.swirl_clear_support
    p.swirl p.swirl_paint
  have f := p.hide (p.m_support.sub (p.swirl_clear_support.sub t))
    (p.defect.mono (le_mul_of_one_le_left p.nn (one_le_cost _)))
  rw [← sub_add_sub_cancel _
      (p.gClear.swirl p.windClear - p.gClear.kick p.stressClear),
    mHat, sub_sub_sub_comm (p.gClear.swirl p.windClear)]
  exact (f.mono (fee1 p.nn (by tfast))).add ((s.mono (fee1 p.nn (by tfast))).sub p.hide_kick)

/-! ### The proxy candidate

Its wind (from the proxy state!) compares well too. Thus we can
compare through the whole send path. -/

lemma hat_payload : p.b.Payload p.mHat :=
  ⟨p.hat.reg, p.venue.pack p.hat_here⟩

lemma wind_gap : Level p.v 4 (p.wind - p.windHat) (cost 675.3 * p.D) := by
  rw [Trial.wind, Trial.windHat, Vie.vo, Vie.vo, add_sub_add_left_eq_sub]
  exact p.hide_state.tr.congr p.board.isOpen (p.sun.moving.sub
    ⟨p.boot.state.reg, p.venue.pack p.m_support⟩ p.hat_payload).symm

lemma wind_proxy : Compare p.v 4 p.windHat p.windClear (cost 675.4 * reserve p.D) := by
  refine .of_diff
    ((p.incident.slow.add (p.tr_slow p.hat_here p.hat)).mono
      (max_le (le_mul_of_one_le_left p.tender (one_le_cost _))
        (fee2 p.tender (by tfast)))) ?_
  have d := p.wind_pair.pair.diff
  rw [due] at d
  rw [due_mul, ← sub_add_sub_cancel p.windClear p.wind]
  exact (d.add p.wind_gap).mono (max_le (le_mul_of_one_le_left p.nn (one_le_cost _))
    (fee1 p.nn (by tfast)))

lemma send_proxy (i) :
    CompareX p.v (p.C.lower i) (p.sendHat i) (p.z i) (cost 675.6 * reserve p.D) := by
  have b := (p.matchup.bay p.wind_proxy).mono
    (show _ ≤ cost 675.5 * reserve p.D from fee2 p.tender (by tfast))
  have e := le_mul_of_one_le_left p.tender (one_le_cost 675.5)
  exact ((p.graph.compare_source p.matchup p.contest (p.small.trans e)
    (p.link.mono e) b i).congr (fun _ _ => rfl) (p.candidate.send i)).mono
      (fee2 p.tender (by tfast))

lemma sends_diff (i) :
    LevelX p.v (p.C.lower i) (p.z i - p.sendHat i) (cost 675.6 * p.D) := by
  rw [← due_mul]
  exact (p.send_proxy i).pair.diff

/-- Gate faults: change the input, then kill the remaining oscillatory
part now multiplied by a slow input. -/
lemma fault (i) :
    LevelX p.v (p.C.upper i)
      (p.returnHat i - p.C.gate p.v p.view i (p.sendHat i)) (cost 676 * p.D) := by
  let m := p.c.mask (p.C.src i)
  let g := p.C.gate p.v p.view i
  have l : Layer p.v m := p.clear.mask _
  have b : SlowX p.v (p.C.lower i) (p.sendHat i) _ := (p.send_proxy i).slow
  have mx := l.level.mul b.tab
  rw [← sub_add_sub_cancel (p.returnHat i) (g (m • p.sendHat i))]
  have d : LevelX p.v (p.C.lower i)
      (p.C.mask p.c p.z i - m • p.sendHat i) _ :=
    smul_sub m (p.z i) (p.sendHat i) ▸
      (show LevelX p.v _ (m • (p.z i - p.sendHat i)) _ from l.level.mul (p.sends_diff i))
  have k := (p.gate_pair i).kill trivial b l.wisp
  rw [sub_smul, one_smul] at k
  have o := p.board.openΩ.isOpen
  have a := p.gate_act i
  exact ((((p.gate_pair i).slow trivial d).tab.congr o
        (a.sub (p.masked i).reg mx.reg).symm).add
      (k.congr o (a.sub mx.reg b.tab.reg).symm)).mono
      (max_le (fee3 p.nn (by tfast)) (fee3 p.nn (by tfast)))

/-- The smooth proxy is a candidate. -/
lemma transfer :
    p.C.Candidate p.v p.g p.test p.s p.mHat p.returnHat (cost 676 * p.D) where
  nonneg := mul_nonneg (Real.exp_pos _).le p.nn
  reg := p.hat.reg
  support := p.hat_support
  store := p.store_return
  ret_support := p.support_return
  momentum := by
    refine ⟨p.g.eddy (p.wind - p.windHat),
      ((p.sun.eddy p.wind_gap).restrict (Drum.Gives.body_plain le_rfl).box).mono
        (fee2 p.nn (by tfast)),
      p.day.support.eddy _, ?_⟩
    have e :
        p.g.force p.windHat p.stress + p.g.eddy (p.wind - p.windHat)
          = p.g.force p.wind p.stress := by
      funext x
      rw [Pi.add_apply, Vie.force, Vie.force, Vie.eddy, Pi.sub_apply, Matrix.mulVec_sub]
      abel
    erw [e]
    exact (p.sun.response_split _ _ p.wind_pair.pair.left.reg p.stress_price.reg).symm.mono
      (prod_mono p.venue.span Subset.rfl)
  faults i := (p.fault i).restrict (Drum.Gives.body_plain le_rfl).spatial

/-! #### Reconstruction -/

lemma verdict : p.C.Estimate p.v p.g p.test p.s p.mHat p.returnHat
    (cost 676 * p.D) :=
  p.stable _ _ _ p.transfer

lemma sharpen :
    p.C.Budget p.v p.mHat p.returnHat p.sendHat (cost 679.1 * p.D) := by
  have e := p.verdict
  have price :=
    calc
      cost 675 * (p.test.size ⊔ cost 676 * p.D) ≤ cost 675 * (cost 679 * p.D) :=
        mul_le_mul_of_nonneg_left (max_le p.size (fee1 p.nn (by tfast))) (Real.exp_pos _).le
      _ ≤ cost 679.1 * p.D := fee2 p.nn (by tfast)
  exact ⟨(e.state.interp_body p.venue p.hat).mono price,
    fun i => ((e.returns i).interp_spatial p.venue (p.link.left.level i)).mono price,
    fun i => ((e.sends i).interp_spatial p.venue (p.send_proxy i).pair.left).mono price⟩

lemma sharpen_ret :
    p.C.Returns p.v p.ret (cost 679.1 * p.D) := by
  refine ⟨p.candidate.ret_store, fun i => ?_⟩
  rw [← sub_add_cancel (p.ret i) (p.returnHat i)]
  exact ((p.close_return i).add (p.sharpen.returns i)).mono
    (max_le (le_mul_of_one_le_left p.nn (one_le_cost _)) le_rfl)

/-- Recover swirl by subtracting off the deliveries in smooth
geometry and using the *single-mask* proxy relation. -/
lemma recover_swirl :
    Level p.v 4 (p.gClear.swirl p.windClear) (cost 679.3 * p.D) := by
  have e := p.sharpen
  have k : Level p.v 4 (p.g.kick p.stress) (cost 679.2 * p.D) := by
    exact (p.sun.kick (p.rack.stress p.graph p.venue ⟨p.store_return, e.returns⟩)).mono
      (fee3 p.nn (by tfast))
  have t : Level p.v 4 (p.g.swirl p.wind) (cost 679.2 * p.D) := by
    rw [← sub_add_cancel (p.g.swirl p.wind) (p.g.kick p.stress)]
    exact (e.state.add k).mono (max_le (fee1 p.nn (by tfast)) le_rfl)
  rw [← sub_add_cancel (p.gClear.swirl p.windClear) (paint p.c.χ (p.g.swirl p.wind))]
  exact (p.swirl_paint.add (p.clear.layer.paint_level t)).mono
    (max_le (fee1 p.nn (by tfast)) (fee2 p.nn (by tfast)))

lemma recover :
    p.C.Budget p.v p.m p.ret p.z (cost 679.4 * p.D) where
  returns i := (p.sharpen_ret.level i).mono (fee1 p.nn (by tfast))
  sends i := by
    rw [← sub_add_cancel (p.z i) (p.sendHat i)]
    exact ((p.sends_diff i).add (p.sharpen.sends i)).mono
      (max_le (fee1 p.nn (by tfast)) (fee1 p.nn (by tfast)))
  state := by
    have k : Level p.v 4 (p.gClear.kick p.stressClear) (cost 679.2 * p.D) := by
      exact (p.clear.kick (p.rack_end.stress p.graph p.venue p.sharpen_ret)).mono
        (fee3 p.nn (by tfast))
    rw [← sub_add_cancel p.m (p.gClear.swirl p.windClear - p.gClear.kick p.stressClear)]
    exact (p.defect.add (p.recover_swirl.sub k)).mono
      (max_le (le_mul_of_one_le_left p.nn (one_le_cost _))
        (max_le (fee1 p.nn (by tfast)) (fee1 p.nn (by tfast))))

omit [Projection] [GateTheory] in
private lemma probe_error :
    ‖p.test.score p.v p.u p.m - p.test.score p.v p.s p.m‖ ≤ cost 677 * p.D := by
  let a : Team := ⟨p.s.Q, p.u.probe - p.s.probe⟩
  have r : LevelX p.v 0 a.probe fine :=
    p.teams.probe_close.restrict Drum.Gives.comparison_body.spatial
  have k := p.venue.pack p.m_support
  have f := Payload.source ⟨p.boot.state.reg, k⟩ (p.venue.span p.contest.instant)
  have e : p.test.score p.v a p.m = p.test.score p.v p.u p.m - p.test.score p.v p.s p.m := by
    rw [eq_sub_iff_add_eq]
    refine (labelIntegral_add p.board.openΩ (f.dot_left r.reg)
      (f.dot_left p.test_level.reg)).symm.trans ?_
    simp only [a, Pi.sub_apply, sub_dotProduct, sub_add_cancel]
    rfl
  rw [← e]
  exact (p.venue.norm_score p.contest.instant r p.boot.state k).trans (fee3 p.nn (by tfast))

lemma win : p.test.Win p.v p.u p.m (cost 677 * p.D) := by
  refine p.verdict.win.of_gap ?_ ((fee2 p.nn (by tfast)).trans le_sup_right)
  rw [← sub_add_sub_cancel _ (p.test.score p.v p.s p.m),
    ← p.venue.score_sub p.contest.instant p.test_level.reg
      ⟨p.boot.state.reg, p.venue.pack p.m_support⟩ p.hat_payload]
  exact (IsUltrametricDist.norm_add_le_max ..).trans ((max_le p.probe_error
    (p.hide_state.score.trans (fee1 p.nn (by tfast)))).trans le_sup_right)

end Trial

/-! ### Closing the bootstrap -/

variable {ι κ σ : Type} [Index ι] [Index κ] [Index σ]

omit [Index ι] [Index κ] [Index σ] in
lemma raise_budget {C : Channel ι κ σ} {v m f z A B}
    (b : C.Budget v m f z A) (e : A ≤ B) :
    C.Budget v m f z B :=
  ⟨b.state.mono e, fun i => (b.returns i).mono e, fun i => (b.sends i).mono e⟩

variable [HarmonicTransfer.FarApart] [Projection] [GateTheory]

/-- Stability transfer to sliced station gates (Paper III N4). -/
theorem transfer {v : Venue} {g : Vie} {c : Cut} (matchup : Matchup v g c)
    {C : Channel ι κ σ} (ok : C.OK v)
    {t : Contest σ} (ht : t.OK) {s u} (teams : t.Match v s u)
    (stable : C.Stable v g t s) :
    C.Sliced v c t u := by
  intro m f z e bg
  let L := (cost 679)⁻¹ * t.size ⊔ e
  let B D := C.Budget v m f z (cost 680 * D)
  let trial D (d : L ≤ D) (b : B D) : Trial :=
    { ι, κ, σ, v, g, c, C, test := t, s, u, m, ret := f, z, e, D,
      matchup, graph := ok, contest := ht, teams, candidate := bg,
      covers := le_sup_right.trans d,
      size := (inv_mul_le_iff₀ (Real.exp_pos _)).mp (le_sup_left.trans d),
      boot := b, stable }

  -- Improve the boot quote down to L.
  have h : B L := by
    let r := (cost 679.5)⁻¹
    have pos : 0 < L := bg.slack.trans_le le_sup_right
    have start : ∃ D, B D := by
      obtain ⟨A, b⟩ := bg.band
      exact ⟨A, raise_budget b (le_mul_of_one_le_left b.state.nonneg (one_le_cost _))⟩
    have step D (d : L < D) (b : B D) :
        B (r * D ⊔ L) := by
      refine raise_budget (trial D d.le b).recover (le_trans ?_
        (mul_le_mul_of_nonneg_left le_sup_left (Real.exp_pos _).le))
      change cost 679.4 * D ≤ _
      rw [← mul_assoc]
      exact fee1 (pos.trans d).le (by unfold r; tfast)
    obtain ⟨D, d, b⟩ := tighten (r := r) pos (inv_nonneg.mpr (Real.exp_pos _).le)
      (by unfold r; tfast) start step
    exact raise_budget b (mul_le_mul_of_nonneg_left d (Real.exp_pos _).le)

  -- Final prices. The target lets the score tolerance absorb
  -- the part of the leakage charged against data size.
  have small : L ≤ t.size ⊔ e :=
    max_le ((mul_le_of_le_one_left ht.nonneg (by tfast)).trans le_sup_left) le_sup_right
  refine ⟨raise_budget h (mul_le_mul_of_nonneg_left small (Real.exp_pos _).le),
    le_trans (trial L le_rfl h).win (max_le le_sup_left ?_)⟩
  change cost 677 * L ≤ _
  unfold L
  rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
  exact max_le ((fee2 ht.nonneg (by tfast)).trans (ht.tol.trans le_sup_left))
    ((fee1 bg.slack.le (by tfast)).trans le_sup_right)

end Slice

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes

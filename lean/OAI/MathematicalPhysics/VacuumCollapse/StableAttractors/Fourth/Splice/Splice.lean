module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.SeamLamp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler.MacroAdmit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Reading -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Route -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Trip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroSpeed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Bin.Valid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroPatchAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Clock -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand

-- internal

/-!
# Splicing seam waves

We get simultaneous propagation and control for a whole bin (a phase-space family
of incoming tiles). There is one ordinary matrix, one spill matrix and a global
scaled norm on all fibers at once. The conclusion includes matching *physical*
waves on both sides and constructing bodies with the desired residual-source
equations throughout a step.

This implements ESplice in a variant using direct changes of section on WKB
solutions and thin-slab matching, bypassing a formal compatibility calculus
for asymptotic pseudodifferential operators.

First use short-slab uniqueness to justify replacing a spliced traveler by
the incident leg in an interior free bin. Then construct the physical field
(by cutting at seam collars) and assemble a transfer matrix in each bin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice

set_option autoImplicit false
noncomputable section
open scoped Price

-- begin internal

section
open Run
open Ep (K)
open Filter Topology
open scoped Accelerate

variable [Epoch] {R : Region} {k : Shape}
variable {s : Stage R k} {f : Fiber k} {p : ℋ (X 4)}

namespace Stage
open scoped Dominance
variable (s : Stage R k)

lemma tight {y : ℋ (X 4)} (hp : s.Close p) (hy : s.Close y) :
    Ev (dist p y ≤ √s.c.d / 2) := by
  simp only [dist_eq_norm, Clock.d]
  dominance only [via hp (reverse hy)]

/-- The view used for interpolation: slightly wider than Span. -/
def belted : View K (X 4) := ⟨fun p => s.Belt (p 0), fun _ => 1⟩

lemma reg : s.belted.Reg s.slope := by
  intro p hp
  refine ⟨0, 1, K.const_bd 0, Ev.all one_pos, (K.const_mag one_ne_zero).2, ?_⟩
  intro u hu r hr t ht _
  have h : K.Bd 0 u := Scale.Bd.of_le (by simpa using hu)
  have hd : K.Bd (-1.5*R.soft) (p + t • u - p) := by
    simp only [add_sub_cancel_left]
    exact (ht.smul h).mono (by fees s [hr])
  exact ⟨s.belt_near hp (apart hd 0), Gauge.Dom.refl⟩

lemma cap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : View K (X 4)) {b : ℝ} {u : ℋ (X 4 → E)}
    (h : ∀ p : ℋ (X 4), d.has p → s.Sized p b u) :
    d.bare.Cap s.slope u :=
  ⟨b, (View.band_zero_bare (by fees s)).mpr (fun p hp => (h p hp).2)⟩

/-- The uniqueness box, on Span within the bin slab. -/
def box [Cur] : ShortWave.Box :=
  ⟨s.bin.s, s.bin.t + R.h, X.tail s.bin.home, √s.c.d⟩

abbrev fullBox := View.of K s.box.slab
abbrev zoneBox := View.of K s.box.zone

lemma box_belt (hp : s.zoneBox.has p) : s.Belt (p 0) :=
  Span.belt (p := p) (by evt [hp]; exact hp.1)

lemma fits : s.c.Fits R s.box := by
  evt [s.valid.safe, s.valid.left, s.quarter.pos, s.short, s.valid.setup] with g hl hm hs b
  specialize g (X.cons s.bin.s (X.tail s.bin.home)) ⟨hl, by
    change dist _ (X.tail s.bin.home) ≤ √s.c.d
    rw [X.tail_cons, dist_self]
    price only⟩
  dsimp only [box, ShortWave.Box.dt]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, g.mono (by price only [hm])⟩
  · price only [b.sep.1, Stage.h_pos (R := R), hs]
  · price only [b.sep.2, hs, s.c.pos]
  · price only
  · price only

lemma coupled : s.zoneBox.Cap s.slope s.C.host := by
  refine s.cap s.zoneBox (b := 0) fun p hp => ?_
  have hs : Ev (R.safeAt (0.25*s.c.δ) p) := by
    evt [hp, s.belt_time (s.box_belt hp), s.quarter.pos, s.valid.safe] with hp ht hm g
    exact (g p ⟨ht, hp.2⟩).mono (by price only [hm])
  exact (s.back_sized hs).snd

end Stage

/-! ### Free-bin uniqueness (in I)

Compare incident leg and traveler in the host. Difference is zero
at the entry seam. In free case in I, both solve to negligible errors
throughout the belt (off Live just by vanishing), hence bend is
negligible on Span by short uniqueness. -/

def Stage.Straight (s : Stage R k) : Prop := s.Free ∧ R = .interior

namespace Job
variable {j : ℋ (Job s f)}

/-- Difference of two candidate travelers. -/
def bend [Cur] (j : Job s f) := j.wave false - j.trip

namespace OK
variable (h : OK j)
include h

lemma bend_dead (hb : s.Belt (p 0)) (hn : ¬ s.Live p) : Dead p j.bend := by
  evt [h.wave_dead hb hn false, h.trip_dead hb hn] with hw ht
  simpa only [sub_self] using! hw.sub ht

lemma bend_sized (hb : s.Belt (p 0)) : s.Sized p (30*s.bill) j.bend := by
  by_cases hp : s.Live p
  · exact ((h.wave_sized false p).mono (by fees s)).sub (h.trip_sized hp.close)
  · exact Scale.Tame.of_zero (h.bend_dead hb hp)

lemma bend_host_sized (hb : s.Belt (p 0)) : s.Sized p (40*s.bill) (s.back.act j.bend) := by
  by_cases hp : s.Live p
  · exact ((h.bend_sized hb).act (s.back_sized (s.safe hp.close))).mono (by fees s)
  · apply Scale.Tame.of_zero
    evt [h.bend_dead hb hp] with ha
    filter_upwards [ha.eventuallyEq_nhds] with y hy using s.back.act_eq_zero hy

lemma bend_support :
    Ev (∀ p ∈ s.box.slab, 9*s.box.r/10 < dist (X.tail p) s.box.x → j.bend p = 0) := by
  refine Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun hp => ?_
  by_cases g : s.Live p
  · evt [s.tight g.close (y := s.bin.home) here] with hd
    rw [dist_eq_norm] at hd
    intro he
    refine False.elim (not_lt_of_ge ?_ he)
    dsimp only [Stage.box]
    rw [dist_eq_norm, ← X.tail_sub]
    exact (X.norm_tail_le _).trans (hd.trans (by price only))
  · evt [h.bend_dead (Stage.Span.belt (p := p) hp) g] with ha
    exact fun _ => ha.self_of_nhds

lemma bend_initial : Ev (∀ p ∈ s.box.zone, p 0 = s.box.lo → j.bend =ᶠ[𝓝 p] 0) := by
  refine Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun _ => Ev.imp_iff.mpr fun e => ?_
  have he : s.Edge p false := by
    evt [e]
    rw [e]; exact ⟨le_rfl, le_add_of_nonneg_right Stage.h_pos.le⟩
  evt [h.seam he] with g
  filter_upwards [g] with y hy
  exact sub_eq_zero.mpr hy.symm

variable (hs : s.Straight)
include hs

lemma bend_host (hb : s.Belt (p 0)) : K.Negl (s.back.act j.bend p) := by
  by_cases hn : ¬ s.Live p
  · refine Scale.Negl.zero.congr ?_
    evt [h.bend_dead hb hn] with ha
    exact (s.back.act_eq_zero ha).symm
  intro b
  have hq : Stage.Test R p (b-40*s.bill) := Ev.all (.inl hs.2)
  have hp := (not_not.mp hn).check hq
  have hw := h.residual false hp (.inl hs.1)
  have ht := h.trip_solve hp
  refine ((hw.mono (by fees s)).sub (ht.mono (by fees s))).congr ?_
  evt [(hp.on_host (.inl hs.1)).op, (h.wave_sized false p).two, (h.trip_sized hp.close).two]
    with e gw gt
  exact (s.op.act_sub gw gt).symm.trans (Twin.act_congr_left e _)

/-- Interpolate on the belt to get residual derivatives. -/
lemma bend_host_null : s.zoneBox.Null (s.back.act j.bend) := by
  have g : s.belted.Null (s.back.act j.bend) :=
    s.reg.null (s.cap s.belted (fun _ => h.bend_host_sized)) (fun b =>
      (View.bd_bare (d := s.belted)).mpr fun _ hb => h.bend_host hs hb b)
  exact g.restrict (fun _ hp => ⟨s.box_belt hp, Gauge.Dom.refl⟩)

lemma bend_null : s.fullBox.Null j.bend :=
  s.valid.clock.unique s.fits ⟨_, s.coupled⟩
    (fun p hp => UCAt.of_ev (h.bend_sized (Stage.Span.belt (p := p) hp)).smooth)
    h.bend_support h.bend_initial (h.bend_host_null hs)

lemma bend_small (hp : s.Span p) (b : ℝ) : s.Sized p b j.bend :=
  ⟨(h.bend_sized hp.belt).smooth,
    View.Null.bare_sym (d := s.fullBox) (h.bend_null hs) _ hp _ _⟩

end OK
end Job

/-! ### The physical field -/

lemma Stage.straight (s : Stage R k) : Ev (R = .interior → s.bin.free → s.Straight) :=
  Ev.imp_iff.mpr fun h => Ev.imp_iff.mpr fun g => by
    have e := h.exists
    exact Ev.all ⟨g, e.choose_spec⟩

namespace Job

section
variable [Cur] (j : Job s f)

def origin := (s.entry.atom j.i f).pt

open Classical in
/-- Traveler to use, after possible straightening. -/
def carry := if s.Straight then j.wave false else j.trip

def body := s.curtain • j.carry

lemma clear (hs : s.Straight) :
    j.body = price s.x f • j.B.toBook.leg ⟨s.bin.s, j.i, f⟩ s.bin.t := by
  rw [body, carry, ite_eq_left hs, wave_entry]
  exact funext fun p => smul_comm (s.curtain p) (price s.x f) _

end

namespace OK

variable {j : ℋ (Job s f)} (h : OK j)
include h

lemma cutting (hp : s.Close p) : s.Sized p (30*s.bill) (s.curtain • j.trip) :=
  (s.curtain_sized p).weight (h.trip_sized hp)

/-- Straightening doesn't change the cut field, up to negligible errors. -/
lemma adjustment (hp : s.Span p) (b : ℝ) : s.Sized p b (j.body - s.curtain • j.trip) := by
  simp only [body, ← smul_sub]
  apply (s.curtain_sized p).weight
  by_cases hs : s.Straight
  · simp only [carry, ite_eq_left hs]; exact h.bend_small hs hp b
  · simp only [carry, ite_eq_right hs, sub_self]; exact .zero

lemma body_dead (hp : ¬ (s.Span p ∧ s.Live p)) : Dead p j.body := by
  by_cases g : s.Span p
  · have hn : ¬ s.Live p := fun e => hp ⟨g, e⟩
    apply Dead.right
    by_cases hs : s.Straight
    · simp only [carry, ite_eq_left hs]; exact h.wave_dead g.belt hn false
    · simp only [carry, ite_eq_right hs]; exact h.trip_dead g.belt hn
  · exact (s.curtain_dead g).left

lemma body_sized (p : ℋ (X 4)) : s.Sized p (30*s.bill) j.body := by
  by_cases hp : s.Span p ∧ s.Live p
  · simpa only [Pi.sub_apply, sub_add_cancel] using!
      (h.adjustment hp.1 _).add (h.cutting hp.2.close)
  · exact Scale.Tame.of_zero (h.body_dead hp)

lemma support : Ev (∀ p, j.body p ≠ 0 →
    p 0 ∈ Set.Icc s.bin.s (s.bin.t + R.h) ∧ dist p j.origin ≤ √s.c.d) := by
  refine Ev.forall_iff.mpr fun p => ?_
  by_cases hp : s.Span p ∧ s.Live p
  · have ho : s.Close j.origin := h.shot.atom_close
    evt [hp.1, s.tight hp.2.close ho] with hp hd
    exact fun _ => ⟨hp, hd.trans (by price only)⟩
  · evt [h.body_dead hp] with ha
    exact fun hn => False.elim (hn ha.self_of_nhds)

lemma equation {q : ℝ} (hq : Stage.Test R p q) :
    K.Bd (40*s.bill+q)
      (s.op.act j.body p - j.current false p + j.current true p) := by
  by_cases hp : s.Span p ∧ s.Live p
  · have hd := ((h.adjustment hp.1 q).act (s.op_sized hp.2.close)).val
    refine ((hd.mono (by fees s)).add (h.masked_trip (hp.2.check hq))).congr ?_
    evt [(h.body_sized p).two, (h.cutting hp.2.close).two] with g gt
    rw [Twin.act_sub s.op g gt]
    abel
  · have g (d) : Ev (j.current d p = 0) := h.current_zero (fun he hl => hp ⟨he.span, hl⟩)
    refine Scale.Bd.zero.congr ?_
    evt [h.body_dead hp, g false, g true] with hd e₁ e₂
    rw [e₁, e₂, sub_zero, add_zero, s.op.act_eq_zero hd]

end OK
end Job

/-! ### Assembly -/

namespace Stage
variable (s : Stage R k)

section
variable [Cur] (B : LitBook R k) (cols : Cols R k)

def job (i : R.Tile) (f : Fiber k) : Job s f := ⟨B, cols, i⟩

def bodies (i : R.Tile) (f : Fiber k) := (s.job B cols i f).body

def assembled := s.transfer cols (s.bodies B cols)

lemma residual (i : R.Tile) (f : Fiber k) :
    (s.assembled B cols).residual B.toBook s.C s.x s.bin.s s.bin.t i f =
      s.op.act (s.job B cols i f).body -
      (s.job B cols i f).current false + (s.job B cols i f).current true := by
  simp only [Job.current, Job.voices, Finset.sum_singleton,
    Job.coeff, one_smul, Finset.sum_product]
  rfl

end

lemma exists_transfer (hrt : s.Route) (hr : s.Rich) {B : ℋ (LitBook R k)} (hb : s.Lit B) :
    ∃ T, Transfer.Fit s.c B.toBook s.C s.x s.m s.bin T := by
  have input := s.port_lit hr hb s.entry_good
  obtain ⟨cols, hc⟩ := hrt _ (s.balanced hb) _ _ input (s.port_lit hr hb s.exit_good)
  have ok (i : ℋ R.Tile) (hi : Ev (i ∈ s.bin.tiles)) (f : Fiber k) :
      Job.OK (s.job B cols i f) := ⟨hr, hb, input, hc, hi⟩
  refine ⟨s.assembled B cols, ?_, hc.exits, ?_, ?_⟩
  · have supp : Ev (∀ i ∈ s.bin.tiles, ∀ f p, s.bodies B cols i f p ≠ 0 →
        p 0 ∈ Set.Icc s.bin.s (s.bin.t + R.h) ∧
        dist p (s.job B cols i f).origin ≤ √s.c.d) :=
      Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi =>
        eventually_all.mpr fun f => (ok i hi f).support
    evt [hc.bound, supp] with g h
    exact ⟨g.out, g.norm, h⟩
  · evt [s.straight] with hs
    intro hI hf i _ f
    exact (s.job B cols i f).clear (hs hI hf)
  · intro i hi f
    constructor
    · exact fun p => ((ok i hi f).body_sized p).weaken (by fees s) (by fees s)
    · intro p q hq
      simp only [residual]
      exact ((ok i hi f).equation hq).mono (by fees s)

end Stage

lemma rich (h : 10^7 * Axial.penalty ≤ surge) (s : Stage R k) : s.Rich := by
  have he : s.m + cost ≤ 10000 * (Ep.a + s.x) := by fees s
  have hpos : 0 ≤ Ep.a + s.x := by fees s
  unfold Stage.Rich Stage.loss Stage.bill
  price only [Axial.one_le_penalty, h, he, hpos]

end

-- end internal

open Run

/-- Bin transfer for the seam wave construction. -/
public theorem splice : Usually (
    ∀ (R : Region) (k : Shape) (c : Clock) (C : ℋ (Coupler k)) (x : ℝ),
      c.Good R → Coupler.Good R C → R.base ≤ x →
      ∀ B : ℋ (LitBook R k), LitBook.Lit c C x B →
        Local c B.toBook C x) := /-impl-/ by
  have penalty := (Early.const 90000 (10^7 * Axial.penalty)).lt_big
  apply (route.and (ladder.and penalty)).mono
  rintro _ ⟨hr, hl, hp⟩ R k c C x _ hc hx B hb m hm b hv
  obtain ⟨hw, hw'⟩ := hv.stage.waist
  obtain ⟨a, ha⟩ := hw.modt.mag hw'.not_negl
  let s : Stage R k :=
    ⟨c, C, x, m, b, hl, hx, hc, hm, hv, -a, by rw [neg_neg]; exact ha,
     by price only [ha.2.le hw], by price only [hw'.le ha.1]⟩
  exact s.exists_transfer (hr R k s) (rich hp.le s) hb

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice

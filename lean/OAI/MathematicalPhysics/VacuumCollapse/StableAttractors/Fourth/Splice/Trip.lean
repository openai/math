module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Pass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Route
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroSpeed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthRunCut
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Passage
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod

/-!
# The traveler

Physical solution in the bin: two legs, decoded center, with a
partition of unity based on optical U and an extremely thin transition
zone in which we have a full glue estimate. The center is also cut off
around the incident spot so that we can work entirely inside a good
patch and have exact agreement of the traveler and leg at a seam.

The conclusion for the uncut traveler is `trip_solve` (residual at
Checks). Also `trip_sized` (a global price near deck center), and
`trip_dead` (zero germ in belt off Live). Then cut at both seams;
`masked_trip` includes exact seam currents.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Price
open Run
open Ep (K)
open Filter Topology
open scoped Accelerate

abbrev Dead {E : Type} [Zero E] (p : ℋ (X 4)) (u : ℋ (X 4 → E)) :=
  Ev (u =ᶠ[𝓝 p] 0)

section
variable {p : ℋ (X 4)} {E : Type} [AddCommGroup E] [Module ℝ E]
variable {χ : ℋ (X 4 → ℝ)} {u : ℋ (X 4 → E)}

lemma Dead.left (h : Dead p χ) : Dead p (χ • u) := by
  evt [h]
  filter_upwards [h] with y hy using show χ y • u y = 0 by rw [hy]; exact zero_smul ..

lemma Dead.right (h : Dead p u) : Dead p (χ • u) := by
  evt [h]
  filter_upwards [h] with y hy using show χ y • u y = 0 by rw [hy]; exact smul_zero _

end

lemma Dead.add {p : ℋ (X 4)} {E : Type} [AddCommGroup E] {u v : ℋ (X 4 → E)}
    (hu : Dead p u) (hv : Dead p v) : Dead p (u+v) := by
  evt [hu, hv]
  simpa only [add_zero] using hu.add hv

variable [Epoch] {R : Region} {k : Shape}
variable {p x : ℋ (X 4)}

namespace Stage

section
variable {s : Stage R k} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {χ : ℋ (X 4 → ℝ)} {u : ℋ (X 4 → E)} {b : ℝ}

lemma Sized.weight (hc : s.Sized p 0 χ) (hu : s.Sized p b u) : s.Sized p b (χ • u) :=
  (hc.smul hu).mono (by simp)

lemma Sized.two (hu : s.Sized p b u) : Ev (CAt 2 u p) :=
  hu.smooth.mono fun h => h.lower le_top

end

variable (s : Stage R k)

lemma sized_one (p : ℋ (X 4)) : s.Sized p 0 (1 : ℋ (X 4 → ℝ)) :=
  Scale.Tame.const (K.const_bd _)

/-! ### Partition at the interface -/

def U [Cur] (p : X 4) : ℝ := s.act.inv p 0

def thin [Cur] := K.val ^ (-s.slope)

lemma thin_pos [Cur] : 0 < s.thin := Real.rpow_pos_of_pos K.pos _

lemma thin_mag : K.Mag (-s.slope) s.thin := K.pow_mag _

lemma thin_lt : Ev (s.thin < s.bin.deck.w) := by
  dominance only [s.thin_mag, s.ready.shutter, s.w_pos, show δ < s.slope by fees s]

lemma U_smooth (hp : s.Close p) : Ev (CAt ⊤ s.U p) := by
  evt [s.inv_smooth hp] with h
  exact CAt.pi_iff.mp h _

section
variable [Cur]

def step (d : Bool) (p : X 4) : ℝ :=
  Real.smoothTransition (s.thin⁻¹ * (s.U p - (s.leg d).u))

/-- Partition weight for leg. -/
def arm : Bool → (X 4 → ℝ)
  | false => 1 - s.step false
  | true => s.step true

/-- Central weight. -/
def heart : X 4 → ℝ := s.step false - s.step true

end

lemma step_sized (hp : s.Close p) (d : Bool) : s.Sized p 0 (s.step d) := by
  constructor
  · evt [s.U_smooth hp] with h
    exact Real.smoothTransition.contDiffAt.comp _ (contDiffAt_const.mul (h.sub contDiffAt_const))
  · have h : Swing p s.slope (-s.slope) s.U :=
      (s.swing_inv hp (by fees s)).coord 0
    have h' : Swing p s.slope (-s.slope) (fun x => s.U x - (s.leg d).u) :=
      h.sub (.const _)
    simp only [Real.rpow_zero]
    apply Gauge.Drift.smoothTransition
    simpa only [Scale.Wander, neg_neg, add_neg_cancel, Real.rpow_zero] using!
      h'.ksmul s.thin_mag.inv.1

lemma arm_sized (hp : s.Close p) (d : Bool) : s.Sized p 0 (s.arm d) := by
  cases d
  · exact (s.sized_one p).sub (s.step_sized hp false)
  · exact s.step_sized hp true

lemma heart_sized (hp : s.Close p) : s.Sized p 0 s.heart :=
  (s.step_sized hp false).sub (s.step_sized hp true)

local notation "lo" => (Leg.u (s.leg false))
local notation "hi" => (Leg.u (s.leg true))
local notation "w" => (s.bin.deck.w)

lemma lo_eq [Cur] : lo = -3*w := rfl

lemma hi_eq [Cur] : hi = if s.bin.free then lo else 3*w := rfl

lemma both : Ev (-3*w = lo ∧ lo ≤ hi ∧ hi ≤ 3*w) := by
  evt [s.w_pos] with h
  rw [s.hi_eq, s.lo_eq]
  split <;> price only [h]

lemma heart_dead (hf : s.Free) : Dead p s.heart := by
  evt [hf]
  have e : s.step true = s.step false := by
    funext x
    rw [step, step, s.hi_eq, ite_eq_left hf]
  rw [heart, e, sub_self]

variable {d : Bool}

lemma step_left (hp : s.Close p) (hu : Ev (s.U p < (s.leg d).u)) : Dead p (s.step d) := by
  evt [s.U_smooth hp, hu] with h hu
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds hu)] with x hx
  apply Real.smoothTransition.zero_of_nonpos
  price only [hx, s.thin_pos]

lemma step_right (hp : s.Close p) (hu : Ev ((s.leg d).u + s.thin < s.U p)) :
    Ev (s.step d =ᶠ[𝓝 p] 1) := by
  evt [s.U_smooth hp, hu] with h hu
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds hu)] with x hx
  apply Real.smoothTransition.one_of_one_le
  price only [hx, s.thin_pos]

/-- Strictly on one side of the transition. -/
def Wing (p : ℋ (X 4)) : Bool → Prop
  | false => Ev (s.U p < lo)
  | true => Ev (hi + s.thin < s.U p)

/-- Central region, includes transition strips. -/
def Center (p : ℋ (X 4)) : Prop := Ev (lo ≤ s.U p ∧ s.U p ≤ hi + s.thin)

lemma partition (p : ℋ (X 4)) : (∃ d, s.Wing p d) ∨ s.Center p := by
  refine or_iff_not_imp_left.mpr (fun h => ?_)
  have hl := not_exists.mp h false
  have hr := not_exists.mp h true
  rw [Wing, ← Ev.not_iff] at hl
  rw [Wing, ← Ev.not_iff] at hr
  evt [hl, hr]
  exact ⟨le_of_not_gt hl, le_of_not_gt hr⟩

variable {s}

lemma Wing.outside (h : s.Wing p d) : s.Outside p := by
  refine or_iff_not_imp_left.mpr (fun hf => ?_)
  change Ev (2*w < |s.U p|)
  cases d <;> rw [Wing] at h
  · evt [h, s.w_pos] with h hw
    rw [s.lo_eq] at h
    price only [h, hw]
  · evt [h, Ev.not_iff.mpr hf, s.w_pos] with h f hw
    rw [s.hi_eq, ite_eq_right f] at h
    price only [h, hw, s.thin_pos]

lemma Wing.step (h : s.Wing p d) (hp : s.Close p) (a : Bool) :
    Ev (s.step a =ᶠ[𝓝 p] (if d then 1 else 0)) := by
  cases d <;> rw [Wing] at h
  · apply s.step_left hp
    evt [h, s.both] with h e
    cases a <;> price only [h, e]
  · apply s.step_right hp
    evt [h, s.both] with h e
    cases a <;> price only [h, e]

lemma Center.width (h : s.Center p) : Ev (|s.U p| ≤ 4*w) := by
  evt [h, s.thin_lt, s.both] with h ht e
  price only [h, ht, e]

lemma Center.congr {p' : ℋ (X 4)} (h : s.Center p) (e : Ev (p' = p)) : s.Center p' := by
  evt [h, e]; rwa [e]

lemma Center.lap (h : s.Center (s.act.y x)) (hx : s.Local x)
    (ha : ¬ Dead (s.act.y x) (s.arm d)) :
    s.Lap d x := by
  have hp := s.act_close hx
  have hu : Ev (s.U (s.act.y x) = x 0) := by
    evt [s.act_left hx] with e
    exact congrFun e 0
  refine (Scale.Bd.of_le (b := -s.slope) ?_).mono (by fees s)
  change Ev (‖x 0 - (s.leg d).u‖ ≤ s.thin)
  by_contra hn
  replace hn := Ev.not_iff.mpr hn
  simp only [Real.norm_eq_abs] at hn
  apply ha
  cases d
  · have he : Ev (lo + s.thin < s.U (s.act.y x)) := by
      evt [h, hu, hn]
      price only [h, hu, hn]
    evt [s.step_right hp he] with e
    simpa only [arm, sub_self] using EventuallyEq.sub (EventuallyEq.refl _ 1) e
  · apply s.step_left hp
    evt [h, hu, hn]
    price only [h, hu, hn]

end Stage

variable {s : Stage R k} {f : Fiber k}

namespace Job

section
variable [Cur] (j : Job s f)

abbrev hit := (s.entry.spot j.i).x

/-- Support cutoff near the incident marker. -/
def hood := cut (δ/10) (s.act.y j.hit)

abbrev raw := s.field j.Q

/-- Traveler. -/
def trip : k.Field :=
  s.arm false • j.wave false + s.arm true • j.wave true + s.heart • j.hood • j.raw

lemma difference :
    j.trip - j.raw =
      s.arm false • (j.wave false - j.raw) +
      s.arm true • (j.wave true - j.raw) +
      s.heart • (j.hood - 1) • j.raw := by
  simp only [trip, Stage.heart, Stage.arm, smul_sub, sub_smul, one_smul]
  abel

end

variable {j : ℋ (Job s f)}

lemma hood_sized (p : ℋ (X 4)) : s.Sized p 0 j.hood :=
  cut_tame.weaken (by fees s) le_rfl

lemma wing (hp : s.Close p) {d : Bool} (hw : s.Wing p d) :
    Ev (j.trip =ᶠ[𝓝 p] j.wave d) := by
  evt [hw.step hp false, hw.step hp true] with hl hr
  filter_upwards [hl, hr] with y hy hz
  simp only [trip, Stage.heart, Stage.arm, Pi.add_apply, Pi.smul_apply', Pi.sub_apply, hy, hz,
    sub_self, zero_smul, add_zero]
  cases d <;> simp

namespace OK
variable (h : OK j)
include h

lemma hood_support (hp : ¬ Dead p j.hood) :
    s.Close p ∧ Ev (p 0 ∈ s.middle) := by
  have hd : K.Bd (-(δ/10)) (p - s.act.y j.hit) :=
    by_contra fun hn => hp (cut_zero hn)
  have hy := s.act_close h.shot.small
  have hc := s.close_near hy hd (by fees s)
  have he := via (s.act_inv_bd hc hy hd) (same (s.act_left h.shot.small))
  have hx := s.inner_near h.shot.inner he (by fees s)
  refine ⟨hc, ?_⟩
  evt [s.act_gap hx, s.act_right hc] with g e
  rwa [e] at g

lemma wave_dead (hb : s.Belt (p 0)) (hn : ¬ s.Live p) (d) : Dead p (j.wave d) :=
  by_contra fun ha => hn (h.live d hb ha)

lemma trip_dead (hb : s.Belt (p 0)) (hn : ¬ s.Live p) : Dead p j.trip := by
  refine ((h.wave_dead hb hn false).right.add (h.wave_dead hb hn true).right).add ?_
  by_cases hf : s.Free
  · exact (s.heart_dead hf).left
  · have hc : Dead p j.hood :=
      by_contra fun he => hn (s.live_of_real hf hb (h.hood_support he).1)
    exact hc.left.right

lemma trip_sized (hc : s.Close p) : s.Sized p (30*s.bill) j.trip := by
  let hg d := (s.arm_sized hc d).weight (h.wave_sized d p)
  exact (((hg false).add (hg true)).mono (by fees s)).add
    ((s.heart_sized hc).weight ((hood_sized p).weight (h.cable.sized hc)))

/-! ### Solve through the shutter -/

lemma localized (i) : s.scene.Loc4 (Leg.Pos s.entry j.i) (s.decode j.Q i) :=
  have stable := s.entry_good.stable j.i
  s.scene.dec2_loc s.admits stable h.cable.band
    (h.solved.full.loc _ stable (h.input.pos h.entry f)) i

variable {q : ℝ}

lemma decoded_loc (hx : s.Desk x q) (i) (hne : ¬ K.Negl (s.decode j.Q i x)) :
    K.Bd (-0.35*δ) (x - j.hit) := by
  have hy : Ev (X.tail x ∈ Torus.cube 3) := by
    have hy' : Ev (‖x‖ < Real.pi) := by
      dominance only [hx.here, Real.pi_pos]
    evt [hy']
    exact Torus.mem_cube_of_lt ((X.norm_tail_le x).trans_lt hy')
  have ht := s.entry_good.near_of_pos h.entry (h.localized i _ hne) hy
  apply Scale.Bd.pi
  exact Fin.cases
    ((via (hx.u_bd.sub s.entry_good.u_mag.1)
      (reverse (same h.shot.section_eq))).mono (by fees s))
    (apart ht)

/-- Can erase support cutoff for free here: the decoded wave must
be negligible throughout the zone unless we are near the marker. -/
lemma hood_diff (hx : s.Desk x q) (b : ℝ) :
    s.Sized (s.act.y x) b ((j.hood - 1) • j.raw) := by
  by_cases hc : Dead (s.act.y x) (j.hood - 1)
  · exact Scale.Tame.of_zero hc.left
  have hd : s.Sized (s.act.y x) 0 (j.hood - 1) :=
    (hood_sized _).sub (s.sized_one _)
  apply hd.weight
  refine h.cable.sized_of hx.check.close (s.zone_of_eq (s.act_left hx.here)) ?_
  intro i y hy
  suffices K.Negl (s.decode j.Q i y) from this _
  by_contra hn
  apply hc
  have hx' : K.Bd (-0.35*δ) (x - j.hit) :=
    via ((reverse (s.zone_bd hy)).mono (by fees s))
      (h.decoded_loc (hx.near hy) i hn)
  have e : Ev (j.hood =ᶠ[𝓝 (s.act.y x)] 1) :=
    cut_one (s.act_y_bd hx.here h.shot.small hx') (by fees s)
  evt [e]
  simpa only [sub_self] using e.sub (EventuallyEq.refl _ 1)

/-- Comparison with the decode: on Lap use overlap agreement with
the relevant leg, otherwise that leg's cutoff is dead. -/
lemma trip_diff (hx : s.Desk x q) (hc : s.Center (s.act.y x)) :
    s.Sized (s.act.y x) (30*s.bill+q) (j.trip - j.raw) := by
  have hp := hx.check.close
  have left (d) :
      s.Sized (s.act.y x) (30*s.bill+q) (s.arm d • (j.wave d - j.raw)) := by
    by_cases ha : Dead (s.act.y x) (s.arm d)
    · exact Scale.Tame.of_zero ha.left
    exact (s.arm_sized hp d).weight ((h.plug d).glue h.cable hx (hc.lap hx.here ha))
  simp only [difference]
  exact ((left false).add (left true)).add ((s.heart_sized hp).weight (h.hood_diff hx _))

lemma trip_center (hx : s.Desk x q) (hc : s.Center (s.act.y x)) :
    K.Bd (40*s.bill+q) (s.op.act j.trip (s.act.y x)) := by
  have hp := hx.check.close
  refine follow ?_ ((h.cable.solve hx).mono (by fees s))
  refine (((h.trip_diff hx hc).act (s.op_sized hp)).val.mono (by fees s)).congr ?_
  evt [(h.trip_sized hp).two, (h.cable.sized hp).two] with ht hd
  exact s.op.act_sub ht hd

lemma trip_solve (hp : s.Check p q) :
    K.Bd (40*s.bill+q) (s.op.act j.trip p) := by
  rcases s.partition p with ⟨d, hw⟩ | hc
  · refine ((h.residual d hp hw.outside).mono (by fees s)).congr ?_
    evt [wing (j := j) hp.close hw] with e
    exact s.op.act_congr e.symm
  · have e := s.act_right hp.close
    refine (h.trip_center (hp.enter hc.width) (hc.congr e)).congr ?_
    evt [e]; rw [e]

end OK
end Job

/-! ### Exact seam collars -/

namespace Stage
variable (s : Stage R k)

/-- Full temporal span allowed to the traveler after cutting. -/
abbrev Span (p : ℋ (X 4)) := Ev (s.bin.s ≤ p 0 ∧ p 0 ≤ s.bin.t + R.h)

/-- Collar of a seam. -/
abbrev Edge (p : ℋ (X 4)) (d : Bool) :=
  Ev ((s.leg d).seam ≤ p 0 ∧ p 0 ≤ (s.leg d).seam + R.h)

lemma sep : Ev (s.bin.s < s.bin.t) := by
  evt [s.valid.setup] with g
  price only [g.sep.1, s.c.pos]

variable {s} {d : Bool}

lemma Edge.span (he : s.Edge p d) : s.Span p := by
  evt [he, s.sep] with he h
  cases d
  · exact ⟨he.1, he.2.trans (add_le_add_left h.le _)⟩
  · exact ⟨h.le.trans he.1, he.2⟩

lemma Span.belt (hp : s.Span p) : s.Belt (p 0) := by
  refine ⟨min (p 0) s.bin.t, ?_, (Scale.Bd.of_le (b := -R.mesh) ?_).mono (by fees s)⟩
  · evt [hp, s.sep] with hp h
    exact ⟨le_min hp.1 h.le, min_le_right ..⟩
  · evt [hp]
    rw [Real.norm_eq_abs]
    change |p 0 - min (p 0) s.bin.t| ≤ R.h
    rcases le_total (p 0) s.bin.t with e | e
    · rw [min_eq_left e, sub_self, abs_zero]; exact h_pos.le
    · rw [min_eq_right e, abs_of_nonneg (sub_nonneg.mpr e)]; exact sub_le_iff_le_add'.mpr hp.2

lemma Edge.not_middle (he : s.Edge p d) : ¬ Ev (p 0 ∈ s.middle) := by
  rw [← Ev.not_iff]
  evt [he]
  intro h
  cases d
  · exact not_lt_of_ge he.2 h.1
  · exact not_lt_of_ge he.1 h.2

variable (s)

def blade [Cur] (d : Bool) := R.cut (s.leg d).seam

def curtain [Cur] := s.blade false - s.blade true

lemma blade_sized (p : ℋ (X 4)) (d : Bool) : s.Sized p 0 (s.blade d) :=
  (R.tame_cut _ _).weaken (by fees s) le_rfl

lemma blade_const (h : ¬ s.Edge p d) :
    Ev (∃ c, s.blade d =ᶠ[𝓝 p] fun _ => c) := by
  evt [Ev.not_iff.mpr h] with h
  rcases not_and_or.mp h with g | g
  · exact ⟨0, R.cut_left (not_le.mp g)⟩
  · exact ⟨1, R.cut_right (not_le.mp g)⟩

lemma curtain_sized (p : ℋ (X 4)) : s.Sized p 0 s.curtain :=
  (s.blade_sized p false).sub (s.blade_sized p true)

lemma curtain_dead (h : ¬ s.Span p) : Dead p s.curtain := by
  evt [Ev.not_iff.mpr h, s.sep] with g h
  rcases not_and_or.mp g with g | g
  · simpa only [sub_self] using!
      (R.cut_left (not_le.mp g)).sub (R.cut_left ((not_le.mp g).trans h))
  · simpa only [sub_self] using!
      (R.cut_right ((add_lt_add_left h _).trans (not_le.mp g))).sub (R.cut_right (not_le.mp g))

end Stage

namespace Job.OK
variable {j : ℋ (Job s f)} (h : OK j) {d : Bool}
include h

lemma at_edge (he : s.Edge p d) (k' : Bool) (ha : ¬ Dead p (j.wave k')) : s.Wing p d := by
  obtain ⟨_, hi, ht⟩ := h.track k' ha
  have hw := hi.separate (s.belt_time he.span.belt) ht
  cases d <;> rw [Stage.Wing] <;> unfold Stage.U
  · evt [hw, he, s.w_pos] with hw e g
    exact (hw.1 e.2).trans (by rw [s.lo_eq]; price only [g])
  · evt [hw, he, s.both, s.thin_lt] with hw e g ht
    exact lt_trans (by price only [g.2.2, ht, s.thin_pos]) (hw.2 e.1)

/-- Exact agreement on the collar. -/
lemma seam (he : s.Edge p d) : Ev (j.trip =ᶠ[𝓝 p] j.wave d) := by
  by_cases ha : ∀ k', Dead p (j.wave k')
  · have hg : Dead p j.hood := by_contra fun hn => he.not_middle (h.hood_support hn).2
    have ht : Dead p j.trip := ((ha false).right.add (ha true).right).add hg.left.right
    evt [ht, ha d] with ht hd
    exact ht.trans hd.symm
  · obtain ⟨k', ha⟩ := not_forall.mp ha
    exact wing (h.live k' he.span.belt ha).close (h.at_edge he k' ha)

lemma current_blade (d : Bool) (p : ℋ (X 4)) :
    Ev (s.back.comm (s.blade d) (j.wave d) p = j.current d p) :=
  h.current_comm d p (s.blade_sized p d).two

lemma current_off_edge (he : ¬ s.Edge p d) : Ev (j.current d p = 0) := by
  evt [h.current_blade d p, s.blade_const he, (h.wave_sized d p).two] with g hc hw
  obtain ⟨_, hc⟩ := hc
  exact g.symm.trans (s.back.comm_eq_zero_of_const hc hw)

lemma current_zero (hn : s.Edge p d → ¬ s.Live p) : Ev (j.current d p = 0) := by
  by_cases he : s.Edge p d
  · evt [h.current_blade d p, h.wave_dead he.span.belt (hn he) d] with g hw
    exact g.symm.trans (s.back.comm_eq_zero _ hw)
  · exact h.current_off_edge he

/-- In fact current on actual, with traveler, is exactly the book current. -/
lemma current_trip (hp : s.Live p) (d : Bool) :
    Ev (s.op.comm (s.blade d) j.trip p = j.current d p) := by
  by_cases he : s.Edge p d
  · suffices Ev (s.op.comm (s.blade d) (j.wave d) p =
        s.back.comm (s.blade d) (j.wave d) p) by
      evt [this, h.current_blade d p, h.seam he] with e g hs
      rw [s.op.comm_congr (EventuallyEq.refl _ _) hs, e, g]
    by_cases ha : Dead p (j.wave d)
    · evt [ha]
      rw [s.op.comm_eq_zero _ ha, s.back.comm_eq_zero _ ha]
    · evt [(hp.on_host (h.at_edge he d ha).outside).op] with e
      rw [Twin.comm, Twin.comm, Twin.act_congr_left e, Twin.act_congr_left e]
  · evt [h.current_off_edge he, s.blade_const he, (h.trip_sized hp.close).two] with g hc ht
    obtain ⟨_, hc⟩ := hc
    exact (s.op.comm_eq_zero_of_const hc ht).trans g.symm

omit [Epoch] h in
private lemma comm_identity {ι : Type} [Fintype ι] (op : Twin ι) {p : X 4}
    {u : Twin.Field ι ℂ} {χ ψ : X 4 → ℝ}
    (hu : CAt 2 u p) (hc : CAt 2 χ p) (hg : CAt 2 ψ p) :
    op.act ((χ - ψ) • u) p - op.comm χ u p + op.comm ψ u p =
      (χ p - ψ p) • op.act u p := by
  have hc' : CAt 2 (χ • u) p := hc.smul hu
  have hg' : CAt 2 (ψ • u) p := hg.smul hu
  rw [sub_smul, op.act_sub hc' hg', sub_smul]
  unfold Twin.comm
  have e (χ : X 4 → ℝ) : χ • u = fun y => χ y • u y := rfl
  rw [e, e]
  abel

/-- Residual after cutting, accounting for both seam currents. -/
lemma masked_trip {q : ℝ} (hp : s.Check p q) :
    K.Bd (40*s.bill+q)
      (s.op.act (s.curtain • j.trip) p - j.current false p + j.current true p) := by
  have bg := (s.curtain_sized p).val.smul (h.trip_solve hp)
  rw [zero_add] at bg
  refine bg.congr ?_
  evt [h.current_trip hp.toLive false, h.current_trip hp.toLive true,
    (h.trip_sized hp.close).two, (s.blade_sized p false).two, (s.blade_sized p true).two]
    with el er ht hl hr
  rw [← el, ← er]
  exact (comm_identity s.op ht hl hr).symm

end Job.OK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice

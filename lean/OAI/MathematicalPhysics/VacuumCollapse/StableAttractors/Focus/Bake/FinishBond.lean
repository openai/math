module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Bake.FinishOven
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Output
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondCarveLeading
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Device
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailTransportBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.WideAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Foundation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BookAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.PortsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Health
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.ScrollEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Eval
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailFinish

/-!
# Final assembly of a focused play

From a world and its H6 completion:
* `Train.output`: Image construction, weighted estimates off nodes,
  negligible defect estimates with tail decay.
* `Train.lead`: leading amplitudes and profiles in the carving case.

For pinned solutions (both training specifically and carving):
pass through H6, joining the estimates in `Oven` to those of H6,
and making consistent use of the available responses about this
world (they don't change its primal mock).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Bake

set_option autoImplicit false
noncomputable section

open Filter Set Topology

open ER Gauge
open scoped Accelerate

open Veil Aug

open Wedge
variable {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale}
  {u : ℋ (Harp j)} {r : ℋ Target} {w : ℋ (World j)}
  {x : ℋ Sp}

local notation "ω" => (K.val)
local notation "M" => (World.mock v K.val w)
local notation "S" => (World.wide v w)

namespace Batch
open Corner

/-! ## Estimates in the vertex room after H6 -/

variable {p : ℋ (Play c)}
  (h : Batch v K true 0 u Target.zero w)
  (d : Mock.Done v K u (World.mock v K.val w) p) (i : j.Id)

/-- Box around the vertex in its axis coordinates. -/
def cell (v : j.Venue) (i : j.Id) : Set Sp :=
  {x | |x 0 - j.tv i| < 2*v.half ∧ radius x < 4*(2*v.half)}

lemma lab {x : Sp} (hx : x ∈ cell v i) : (v.hub i 0).ax.lab x ∈ v.wideRoom i 0 := by
  simp only [Job.Venue.wideRoom, neg_zero, mem_ofPred, Job.echo_zero]
  exact ⟨x, hx, rfl⟩

lemma cell_open : IsOpen (cell v i) :=
  (isOpen_lt (((continuous_apply 0).sub continuous_const).abs) continuous_const).inter
    (isOpen_lt radius_continuous continuous_const)

include h

lemma center_mem : X.cons (j.tv i) 0 ∈ cell v i := by
  simp [cell, radius, len, h.s.half_pos]

lemma vertex : j.vertex i ∈ v.wideRoom i 0 := by
  have hx := lab i (h.center_mem i)
  rw [Axis.lab_zero] at hx
  exact hx

lemma cell_subset : cell v i ⊆ (v.hub i 0).dom := by
  intro x hx
  change |x 0 - j.tv i| + 4*radius x < v.T
  have hh : 0 < v.T/100 := h.s.half_pos
  obtain ⟨hx, hx'⟩ := hx
  unfold Job.Venue.half at hx hx'
  linarith only [hx, hx', hh]

variable [c.Ready]

lemma cell_local {x : Sp} (hx : x ∈ cell v i) :
    v.into i 0 ((v.hub i 0).ax.lab x) = x := by
  have here := h.s.into_here h.g i 0 (h.cell_subset i hx)
  rw [Job.here, Job.echo_zero] at here
  exact here

include d

lemma cores : Ev (EqOn p.pull ((M).metric 0) (v.wideRoom i 0)) :=
  d.cores.mono fun e => e.mono
    ((h.s.room_full h.g).trans (h.s.roomFull_sub h.g i 0))

/-- Literal agreement with coil in the wide room, even after correction. -/
lemma corrected :
    Ev (EqOn p.pull ((w.coil i 0).metric (v.hub i 0) ω 0 ∘ v.into i 0) (v.wideRoom i 0)) := by
  evt [h.cores d i, h.display.room] with e m
  exact e.trans (m i 0 _)

lemma smooth :
    Ev (∀ x ∈ cell v i, CAt ⊤ p.pull ((v.hub i 0).ax.lab x)) := by
  evt [h.cores d i, h.display.smooth] with e sm
  intro x hx
  let y := (v.hub i 0).ax.lab x
  have hy := lab i hx
  have hf : CAt ⊤ ((M).metric 0) y :=
    (sm (0, y) ⟨trivial, h.s.room_subset h.g _ _ hy⟩).comp y
      (contDiffAt_const.prodMk contDiffAt_id)
  exact hf.congr_of_eventuallyEq
    (Eventually.mono ((h.s.open_room h.g i 0).mem_nhds hy) fun _ hn => e hn)

lemma lens (ho : j.order = 1) (ctl : Controller v K u)
    (no : World.Halt v 0 w) :
    ∃ (U : Set Sp) (series : ℋ Lens.Series),
      X.cons (j.tv i) 0 ∈ interior U ∧
      Lens.Spec K U (j.beam i).a j.base.pull p.pull series
        (Lens.BeamEq j.base.ice j.base.pull) := by
  have rd : Coil.Round (v.hub i 0) K (w.coil i 0) (v.tip u i) := by
    have he : beginning j true = ⟨1, false⟩ := Tick.ext ho rfl
    refine ⟨by rw [←he]; exact h.book.opening.tip i,
      by rw [←he]; exact h.book.opening.starts i 0, ?_⟩
    evt [ctl.circular] with cir
    exact fun y hy => cir i y hy.2 hy.1

  refine ⟨cell v i, ?_⟩
  rw [exists_and_left, (cell_open i).interior_eq]
  refine ⟨h.center_mem i, ?_⟩
  apply (h.book.ready i 0).lens (h.hub i) rd (no i 0)
    (ℓ := fun y => -y 0) _ (cell_open i) (h.cell_subset i) p.pull (h.smooth d i)
  · intro x hx q
    apply Sym.zero.congr
    evt [hx, h.corrected d i] with hx e
    filter_upwards [(cell_open i).mem_nhds hx] with y hy
    exact sub_eq_zero.mpr ((e (lab i hy)).trans (congrArg _ (h.cell_local i hy)))
  · intro x hx
    have hy : j.here i 0 x ∈ v.roomFull i 0 := by
      change v.into _ _ _ ∈ (v.hub i 0).dom
      rw [h.s.into_here h.g i _ hx]
      exact hx
    rw [Job.here, Job.echo_zero] at hy
    have hc := h.s.roomFull_sub h.g i 0 hy
    exact ⟨(contDiffAt_apply ℝ ℝ 0 _).neg, h.g.deck.ice_z
      (interior_subset (h.s.cores_subset h.g.deck hc).1).1⟩

/-- Core size estimates and profile near the vertex. -/
lemma at_vertex (hx : Cv x (j.vertex i)) :
    K.g.Sym ⊤ (p.pull - j.base.pull) x (fun _ => ω) (j.capSize i ω x) ∧
    (Ev (radius ((j.beam i).a.localize x) ≤ a ω ^ 3) →
      K.g.Sym ⊤ (p.pull - j.base.pull - a ω ^ j.order • v.center ω u i) x (fun _ => ω)
        (a ω ^ j.order * a ω ^ (1/4 : ℝ))) ∧
    (Ev (a ω ^ 3 ≤ radius ((j.beam i).a.localize x)) →
      K.g.Sym ⊤ (p.pull - j.base.pull) x (fun _ => ω) (a ω ^ j.order * a ω ^ (1/4 : ℝ))) := by
  have loc : v.into i 0 = (j.beam i).a.localize := by
    funext y
    rw [v.into_eq, neg_zero, Job.echo_zero]
  have hr := hx.ev ((h.s.open_room h.g i 0).mem_nhds (h.vertex i))
  have hp [Cur] : a ω ^ 3 ≤ 2 * a ω ^ 3 :=
    le_mul_of_one_le_left (pow_nonneg (Real.rpow_pos_of_pos K.pos _).le _) (by norm_num)
  have eq : Ev (p.pull - j.base.pull =ᶠ[𝓝 x]
      Coil.Ready.increment (v.hub i 0) (w.coil i 0) ω false ∘ (j.beam i).a.localize) := by
    evt [h.room_base hr, h.corrected d i, h.near hr] with e m nr
    filter_upwards [nr, e] with y hy hey
    rw [Function.comp_apply, ←loc]
    exact congrArg₂ (·-·) (m hy) hey.symm
  have hy := h.dom hr
  have fit := fits_uniform (h.fit hr)
  rw [loc] at hy fit
  obtain ⟨l, g, z⟩ := (h.book.ready i 0).leading (h.hub i) h.pos
    (h.book.opening.tip i) (h.book.opening.starts i 0) _ hy
  refine ⟨?_, fun e => ?_, fun e => ((z e).comp fit).congr eq⟩
  · by_cases hi : Ev (radius ((j.beam i).a.localize x) ≤ 2*a ω ^ 3)
    · apply ((l.comp fit).congr eq).mono
      apply Dom.refl.congr_right
      evt [hi]
      rw [Job.capSize, ite_eq_left hi, mul_one]; rfl
    replace hi := Ev.not_iff.mpr hi
    apply (((z (hi.mono fun e => hp.trans (le_of_not_ge e))).comp fit).congr eq).mono
    apply Dom.refl.congr_right
    evt [hi]
    rw [Job.capSize, ite_eq_right hi]; rfl
  · exact ((g (e.mono fun h => h.trans hp)).comp fit).congr
      (eq.mono fun eq => eq.sub (EventuallyEq.refl _ _))

end Batch

/-! ## Sending a train or a disk -/

/-- Bundle of hypotheses on a world. Allows response to admissible targets.
Only need an actual controller in the order-one case. -/
public structure Train (v : j.Venue) (K : Scale) (u : ℋ (Harp j)) (w : ℋ (World j)) : Prop where
  g : Ground j
  s : v.Sound
  seams : v.Seams
  pos : 0 < j.order
  harp : Harp.OK j K 0 u
  armed : World.Armed v K u w
  ctl : j.order = 1 → Controller v K u

namespace Train
variable [c.Ready]

variable (h : Train v K u w)
include h

omit [c.Ready] in
lemma answer (hr : Admissible j K r) {w' : ℋ (World j)}
    (a : World.Atlas v K true 0 j.insertTick u r w') :
    Batch v K true 0 u r w' :=
  ⟨h.g, h.s, fun _ => h.seams, h.pos, ⟨le_rfl, div_pos h.s.pos (by norm_num)⟩,
    h.harp, hr, a, by simp⟩

omit [c.Ready] in
public lemma prep : Batch v K true 0 u Target.zero w :=
  h.answer admiss h.armed.toAtlas

public lemma finish : ∃ p, Mock.Done v K u M p :=
  Mock.finish h.g h.s h.pos h.harp h.prep.prepared

open Tail

variable {p : ℋ (Play c)} (d : Mock.Done v K u (World.mock v K.val w) p)
include d

lemma pins (hr : Admissible j K r) : ∃ x, ApproxLin K p (r.force p) x := by
  obtain ⟨w', e, a⟩ := h.armed.response r hr
  have f := h.answer hr a
  apply d.pins _ hr _ _ f.prepared
  evt [h.armed.base, e, h.prep.display.primal, f.display.primal] with b e l r
  rw [←r, e, ←l, b]

end Train

/-! ## The image

Make the shifted representation of the completed play. Use the wide
amplitude everywhere and just define the slow term by subtraction.
On Outer this has a precise local formula: the mock slow field plus
the mock-to-corrected change of metric. That is what's needed for
the drift and tail split, and underlies reuse of our pencil estimates
via a negligible change of canvas (`Trace.polish`).
-/

/-- Repackage by enforcing the zero-shift image identity globally. -/
def picture (v : j.Venue) (w : World j) (k : ℝ) (p : Play c) : Image :=
  let V := aria (World.wide v w) (a k, 0)
  let phi := (World.wide v w).phi (a k, 0)
  ⟨fun x => p.pull x - k⁻¹ • V (x, k * phi x), phi, V⟩

namespace Train
open scoped Dominance

variable [c.Ready] (h : Train v K u w) {p : ℋ (Play c)}
  (d : Mock.Done v K u (World.mock v K.val w) p)
local notation "P" => (picture v w ω p)
local notation "W" => (paper S w.ink (a ω, 0))

include h

lemma enhanced (hx : j.Outer x) :
    Ev ((P).slow =ᶠ[𝓝 x] (M).enhanced ω p) := by
  evt [h.prep.display.house _ hx] with inHouse
  filter_upwards [inHouse] with y hy
  change p.pull y - ω⁻¹ • (P).V (y, _) = (W).G y + (p.pull y - (M).metric 0 y)
  have hy : (M).metric 0 y = (W).G y + ω⁻¹ • (P).V (y, _) := hy 0
  rw [hy]
  abel

lemma support (hx : j.Outer x) (hd : Ev (x ∉ (P).dark)) :
    j.Optic x ∧ ∀ e > 0, Ev (x ∈ j.tubes e) := by
  have thin : ∀ e > 0, Ev (x ∈ j.tubes e) := by
    intro e he
    by_contra miss
    have : Ev (x ∈ (P).dark) := by
      evt [h.prep.dark hx he (Ev.not_iff.mpr miss)] with g
      exact mem_interior_iff_mem_nhds.mpr (g.mono fun _ h θ => h _ θ)
    exact Ev.not_iff.mp hd this
  exact ⟨h.s.optic_of_thin h.g.deck hx thin, thin⟩

include d

lemma change (hx : j.Outer x) (b : ℝ) :
    K.g.Sym ⊤ ((P).slow - (W).G) x (j.cost x) (ω^b) := by
  refine (d.change x hx.1 b).congr ?_
  evt [h.enhanced (p := p) hx] with e
  filter_upwards [e] with y hy
  dsimp only [Pi.sub_apply]
  rw [hy]
  exact add_sub_cancel_left _ _

lemma slow (hx : j.Outer x) :
    K.g.Sym ⊤ ((P).slow - j.base.pull) x (j.cost x) (j.drift ω) := by
  have err := h.change d hx (-((1/4 : ℝ) * (j.order+1)))
  have err' := err.mono (t := j.drift ω) (by unfold Job.drift Focus.a; dominance only)
  exact sym_trans err' (h.prep.slow_drift hx.1)

omit d [c.Ready] in
lemma cove : j.D.strip ⊆ j.D.cove j.D.tail :=
  (soundD h.g).band_subset_cove (by linarith only [(soundD h.g).tail_small])

omit d [c.Ready] in
lemma clear {a : ℝ} (ha : a ≤ 2*v.half) {x : Sp} (hx : x ∈ j.D.cove j.D.tail) :
    x ∉ closure (j.boxes a) := fun bad =>
  (h.s.cores_subset h.g.deck (interior_subset (h.s.boxes_cores h.g.deck ha bad))).2 hx

omit d in
lemma outer
    (hx : Ev (x ∈ j.D.cove j.D.tail ∧ x ∈ j.D.punct ∧ j.D.v x ≤ j.D.hi (j.D.θ x))) :
    j.Outer x := by
  refine h.prep.house (.inr ?_)
  have sound := soundD h.g
  evt [hx] with g
  refine ⟨⟨(sound.wedge_on_cove ?_).mpr g.2.2, g.2.1⟩,
    fun bad => h.clear (by linarith only [h.s.half_pos]) g.1 (subset_closure bad)⟩
  exact sound.cove_mono (by linarith only [sound.tail_pos]) g.1

lemma split :
    ∃ f : ℋ TenF, Tail.CoveSplit K.g j.D univ (fun _ => j.drift ω) j.m
      ((P).slow - j.base.pull) f := by
  obtain ⟨f, hsplit⟩ := d.split.split
  have eq (x : ℋ Sp)
      (hx : Ev (x ∈ j.D.cove j.D.tail ∧ x ∈ j.D.punct ∧ j.D.v x ≤ j.D.hi (j.D.θ x))) :
      Ev ((P).slow - j.base.pull - f =ᶠ[𝓝 x] (M).enhanced ω p - j.base.pull - f) :=
    (h.enhanced (h.outer hx)).mono fun e => (e.sub .rfl).sub .rfl
  refine ⟨f, hsplit.regular, ?_, ?_, ?_⟩
  · refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun ht => Ev.imp_iff.mpr fun hx =>
      Ev.imp_iff.mpr fun hp => Ev.imp_iff.mpr fun le => ?_
    evt [ht, hx, hp, le, hsplit.pure.below,
      eq x (hx.and (hp.and (le.mono fun g => g.trans ((soundD h.g).lo_le_hi _))))] with
        ht hx hp le hg e
    exact e.self_of_nhds.trans (hg x ht hx hp le)
  · exact fun x hx => (hsplit.pure.local_uc x hx).congr (eq x (hx.mono And.right))
  · exact fun x hx => (hsplit.pure.band x hx).congr (eq x (hx.mono fun g =>
      ⟨h.cove g.2.1, g.2.2, g.2.1.2.2⟩))

local notation "Q" => (Canvas.polish W (Image.slow P) (Mock.ports M j ω Target.zero 0))

lemma ready (hx : j.Optic x) :
    Trace K x (j.cost x) (j.ρ x) j.m Q :=
  ((h.prep.engine (.inl hx)).ready hx).polish
    (fun b => (h.prep.basic.ports_match h.g h.s h.prep.adm h.armed.receipt x hx.1.1 b).1.cost
      (unit_rate _ h.g hx.1.1)) (h.change d hx.1)

lemma residual (hx : j.Optic x) (θ : ℋ ℝ) (b : ℝ) :
    K.g.Sym ⊤ ((P).defect ω p.ice) (x, θ) (j.fees x) (ω^b * j.ρ x ^ (j.m - 10)) := by
  have hi : Ev ((Q).Using p.ice) := by
    evt [d.ice] with e
    rw [e]
    intro z
    simp only [Canvas.polish, Mock.ports, zero_mul, Target.pack, Target.bias, zero_smul,
      sub_zero, Play.ice]
  refine sym_equal ((h.ready d hx).defect_bound hi θ b) (Ev.all ?_)
  intro _
  have wave (l) : (Q).wave ω l = (P).wave ω l := by
    funext z
    rw [Canvas.wave, Canvas.val, show (Q).period = ω⁻¹ from root_id K]
    rfl
  funext z
  simp only [Image.defect, defect, ringF, sub_self, wave]
  rfl

omit d in
lemma phase_germ (tiny : K.Negl (j.ρ x)) :
    Ev ((P).Φ =ᶠ[𝓝 x] (M).scroll.phi (a ω, 0)) := by
  have strip : Ev (x ∈ j.D.strip) := by
    by_contra miss
    have eq : Ev (j.ρ x = 1) := (Ev.not_iff.mpr miss).mono fun h => ite_eq_right h
    dominance only [eq, tiny]
  evt [h.prep.display.ok, h.prep.packed.neat, strip] with ok neat hx
  have avoid : x ∉ closure (j.boxes v.half) :=
    h.clear (by linarith only [h.s.half_pos]) (h.cove hx)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds avoid] with y hy
  change Book.eval _ (S).phase y = Book.eval _ w.scroll.phase y
  rw [Book.eval_apply ok.phase, Book.eval_apply neat.phase]
  congr 1
  exact funext fun z => dite_eq_right (fun bad => hy (subset_closure bad))

lemma eik (hx : j.Optic x) (b : ℝ) :
    K.g.Sym ⊤ (P).eik x (j.cost x) (ω^b / j.ρ x) := by
  -- In very shallow scales use the estimate from H6 on the tail field.
  -- Else use our weighted residual estimate.
  by_cases tiny : K.Negl (j.ρ x)
  · refine (d.eik _ hx tiny b).congr ?_
    evt [h.enhanced (p := p) hx.1, h.phase_germ (p := p) tiny] with sl ph
    filter_upwards [sl, ph.eventuallyEq_nhds] with y sy py
    rw [Image.eik, sy, show grad4 (P).Φ y = _ from funext fun i => pd_congr i py]
    rfl
  exact (h.ready d hx).eik_bound b tiny

lemma resolves : Resolves j K p P where
  eval := Ev.all (funext fun _ => by simp [Image.wave, picture])
  periodic := Ev.all (Scroll.V_periodic _ _)
  slow _ := h.slow d
  split := h.split d
  support _ := h.support
  fast _ θ hx := h.prep.aria_quiet hx θ
  phase _ hx := h.prep.phase_bound hx
  eik _ := h.eik d
  residual _ := h.residual d

public lemma output : Output j K p where
  image := ⟨_, h.resolves d⟩
  slots := d.slots
  settings x := sym_equal (h.prep.settings x) (by
    evt [d.frozen] with eq
    unfold labSet
    rw [eq])
  lens ho i := h.prep.lens d i ho (h.ctl ho) (h.armed.halt ho)
  cap _ i _ hx := (h.prep.at_vertex d i hx).1
  upper := d.upper
  approx := d.approx
  pins _ := h.pins d

public lemma lead (ho : j.order ≠ 1) : Lead v K u p where
  support := d.support ho
  msg x := d.msg x ho
  center i _ hx := (h.prep.at_vertex d i hx).2.1
  outer i _ hx := (h.prep.at_vertex d i hx).2.2
  image := by
    refine ⟨_, h.resolves d, fun i x θ hx hi stay => ?_⟩
    refine ((sym_step
      (recital j.insertTick h.prep.display.ok h.prep.display.mute (h.prep.amp_est hx.1 θ)).2
      ((h.prep.lead hx i hi).mono fun lead => jet_smul (riff_match lead.2 θ) _)).cost ?_).mono ?_
    · exact Sum.rec (cheap K h.g stay) (fun _ => Dom.refl)
    · have bud := budget K h.g hx.1.1
      simp only [Focus.a, Job.insertTick]
      dominance only [bud.bound, bud.pos, h.g.m_nonneg]

end Train

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Bake

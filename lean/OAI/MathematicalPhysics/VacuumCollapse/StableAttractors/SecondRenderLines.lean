module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Run
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus.Song
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMist
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MarkGeometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus.ParaAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Replay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkGap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fld.SobPeriodicFldParam
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsPara
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI

/-!
# Pulse trains along the position curve

In an audition, slots describe an actual null cusp. Time dependence is only
moderately regular. But at each time the cusp uses just position data
(metric at focus, slots, rates), and has *high* regularity as a function
of position data together with spacetime. We set up the calculus here.
Our encoder maps this field to a Fourier path to be used in rendering.
The pulse train (or "line") is like a track of music. In particular,
we're interested in its response to the (paralinear) wave operator,
including in playback with small edits.

* Schedules: loop (same profile for all centers); truncate to centers
  up through n; single pulse. Ink = aligned-back cusp as a function of
  spacetime and position; high joint regularity; smooth for truncations.
  For schedules rejoining the loop, convergence of jets off the focus,
  by local finiteness.
* Take: note (field obtained by inputting the position along the
  audition); dnote (formal variation). Linearity, periodicity, off-focus
  convergence; high spatial slices of data by ink regularity.
* Capture = encoded data pair at any time. For the truncated schedules,
  the data jump across one period is the projected test pulse.
* Sheet: a plot of actual null cusp constructions (exact in
  time and parameter locally, not necessarily periodic). Invoke the Source Chorus
  framework. The constant plot (audition) also has the required bounds
  along converging trials with pulse omissions.
* Booth: for sheets, use high regularity of the para wave in parametric form
  (ParaAPI). Transfer from unprojected to projected Fourier slices by locality,
  using that slice derivatives agree with the rolled derivatives and thus have
  ample regularity themselves (Song). Also differentiate in the parameter:
  a score of this sort gives high regularity of the parametric wave variation.
* Returning to actual auditions with schedules, convergence on slabs:
  bounded + pointwise convergence off-focus gives convergence for the slices,
  hence for their wave. Accounting for the smoothing kick, we obtain
  `Factory.sound` (including the truncation), completing the existence part.
* In order to linearize at a station, replay the null cusp construction on
  time-local sheets: obtain high regularity of the wave variation, hence
  `Take.Air.formal`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

noncomputable section
open StableAttractors.Extensions
open scoped Render.Factory
set_option autoImplicit false
open scoped Accelerate FastAdditive

section
namespace Render

open Cyl ER Source Set _root_.Filter Topology

namespace Line

def fade (p : Line) (n : ℤ) : Schedule := fun i => if i ≤ n then p.val else 0
def solo (p : Line) (n : ℤ) : Schedule := fun i => if i = n then p.val else 0

theorem valid (p : Line) : Valid p.val := p.property

end Line

/-- The loop of profile p, possibly with some omissions. -/
def Song (p : Line) (q : Schedule) := ∀ i, q i = p.val ∨ q i = 0

/-- Schedules with no late pulses. Used for truncations and single pulses. -/
structure Faded (q : Schedule) : Prop where
  plays : Playlist ⊤ q
  late : ∃ n, ∀ i ≥ n, q i = 0

theorem Line.song (p : Line) : Song p p.loop := fun _ => Or.inl rfl

namespace Song

variable {p : Line} {q : Schedule} (h : Song p q)
include h

theorem valid (i) : Valid (q i) := by
  rcases h i with e|e
  · exact e ▸ p.valid
  · exact e ▸ Valid.zero

theorem support (i) : tsupport (q i) ⊆ tsupport p.val := by
  rcases h i with e|e <;> simp [e]

theorem plays : Playlist ⊤ q where
  finite := ((Set.finite_singleton 0).insert p.val).subset (range_subset_iff.mpr h)
  tight i := (h.valid i).tight
  reg i := (h.valid i).reg

end Song

namespace Line

variable (p : Line) (n : ℤ)

theorem song_fade : Song p (p.fade n) := by intro; unfold fade; split <;> simp
theorem faded : Faded (p.fade n) := ⟨(p.song_fade n).plays, n+1, fun _ hi => ite_eq_right (by omega)⟩
theorem solo_faded : Faded (p.solo n) := by
  have h : Song p (p.solo n) := by intro; unfold solo; split <;> simp
  exact ⟨h.plays, n+1, fun _ hi => ite_eq_right (by omega)⟩

theorem seam : p.fade n = (fun i => p.fade n (i+1)) + p.solo n := by
  funext i
  simp only [fade, solo, Pi.add_apply]
  split_ifs <;> first | omega | simp

end Line
end Render
end

/- Dot-notation shorthand for compositions in this file and Production;
we keep CAt (for `.lower` etc.); `thenPost` composes in reading order. -/

section
namespace CAt

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ∞} {x : E} {u : E → F × G}

lemma p1 (h : CAt k u x) : CAt k (fun y => (u y).1) x := h.fst
lemma p2 (h : CAt k u x) : CAt k (fun y => (u y).2) x := h.snd

lemma join {f : E → F} {g : E → G} (h : CAt k f x) (i : CAt k g x) :
    CAt k (fun y => (f y, g y)) x := h.prodMk i

lemma clock {f : E → X 4} (h : CAt k f x) : CAt k (fun y => f y 0) x :=
  h.clm (.proj 0)
lemma xyz {f : E → X 4} (h : CAt k f x) : CAt k (fun y => X.tail (f y)) x :=
  h.xtail
lemma stamp {f : E → ℝ} {g : E → X 3} (h : CAt k f x) (i : CAt k g x) :
    CAt k (fun y => X.cons (f y) (g y)) x :=
  h.xcons i

end CAt
end

section
namespace Render
open Cyl ER Source Set _root_.Filter Topology

lemma here {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ∞) (x : E) :
    CAt k (fun y => y) x := contDiffAt_id

/-! ## Cusp shape and trial position -/

namespace Factory
variable (F : Factory)

abbrev Print := X 4 × F.Position
/-- The cusp shape; at a point y, given positioned data at that time
(metric at focus, slots, rates). Includes change to lab coordinates,
i.e. samples the aligned cusp at the spatial point `backXY`. -/
abbrev ink (q : Schedule) : F.Print → Ten ℝ := Function.uncurry (F.shape q)
abbrev backXY (p : F.Print) := p.2.2.1.pose.back (X.tail p.1)

structure Seat (a : F.Position) : Prop where
  temporal : Temporal (unpack a.1)
  pose : a.2.1.pose.Valid
  source : Source.Good F.c a.2.2
  close : |a.2.2.s - F.r| < 2

namespace Seat
variable {F}

theorem back_reg {x} (h : F.Seat x.2) : CAt ⊤ F.backXY x :=
  ((here ⊤ x).p2.p2.p1.p1.p1.join (here ⊤ x).p1.xyz).thenPost (h.pose.smooth_back _)

variable {x : F.Print} (h : F.Seat x.2) {q : Schedule}
include h

private theorem regular (k : ℕ) (hq : Playlist ⊤ q)
    (hk : F.backXY x = Cyl.focus → k < m x.2.2.2) :
    CAt k (F.ink q) x := by
  have hx := here k x
  exact cusp_reg (p := x) (g := fun z => z.2.1) (s := fun z => z.2.2.1)
    (v := fun z => z.2.2.2) (φ := fun _ => q) (L := fun _ => F.L)
    (t := fun z => z.1 0) (x := F.backXY)
    h.temporal h.pose h.source F.pos hk
    hx.p2.p1 hx.p2.p2.p1 hx.p2.p2.p2 (.const _)
    ((hq.lower le_top).cue _) hx.p1.clock (h.back_reg.lower le_top)

/-- High joint regularity in the point y and the position data.
Uses repeatedly: spatial slices still enjoy very high regularity,
even after substituting position data with time regularity not that high. -/
theorem reg (hq : Playlist ⊤ q) : CAt (F.body + 2 : ℕ) (F.ink q) x :=
  h.regular _ hq fun _ => by bill F [h.source.m_bounds.1, (abs_lt.mp h.close).1]

/-- Smooth for truncated schedules (the cusp now vanishes near the focus). -/
theorem faded (hq : Faded q) : CAt ⊤ (F.ink q) x := by
  let hx := here ⊤ x
  by_cases e : F.backXY x = Cyl.focus
  · obtain ⟨B, hB, hqB⟩ := hq.plays.active
    obtain ⟨n, hn⟩ := hq.late
    have hy := message_past (p := x) (φ := fun _ => q) (L := fun _ => F.L)
      (v := fun z => z.2.2.2) (t := fun z => z.1 0) (x := F.backXY)
      h.source F.pos e hB (.of_forall fun _ => hqB) ⟨n, .of_forall fun _ => hn⟩
      hx.p2.p2.p2.continuousAt continuousAt_const hx.p1.clock.continuousAt h.back_reg.continuousAt
    refine (CAt.const 0).congr ?_
    filter_upwards [hy] with z hz
    change cusp _ _ _ _ q _ (F.backXY z) = _
    simp [cusp, singular, hz]
  exact contDiffAt_infty.mpr fun k => by
    exact_mod_cast h.regular k hq.plays fun he => (e he).elim

end Seat
end Factory

/-- Returning to the loop along its omissions — agrees eventually on
any finite set of indices. For example, truncations tending to the loop. -/
structure Rejoins (q : ℋ Schedule) (p : Line) : Prop where
  song : ∀ [Cur], Song p q
  all : ∀ i, Ev (q i = p.val)

theorem Line.rejoins (p : Line) : Rejoins p.loop p :=
  ⟨p.song, fun _ => .all rfl⟩

theorem Line.fade_rejoins (p : Line) {n : ℋ ℕ} (hn : Follows n atTop) :
    Rejoins (p.fade n) p where
  song := p.song_fade _
  all i := by
    evt [hn.ev (eventually_ge_atTop i.toNat)] with hi
    exact ite_eq_left (by omega)

private theorem ink_eq {F : Factory} {p : Line} {q : Schedule} (hq : Song p q) (x : F.Print)
    (S : Finset ℤ)
    (hS : audience (tsupport p.val) x.2.2.2 F.L (x.1 0) (F.backXY x) ⊆ S)
    (he : ∀ i ∈ S, q i = p.val) :
    F.ink q x = F.ink p.loop x := by
  change cusp _ _ _ _ q _ (F.backXY x) = cusp _ _ _ _ p.loop _ (F.backXY x)
  rw [cusp_sum (S := S), cusp_sum (S := S)]
  · apply congrArg
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [he i hi]
    rfl
  · exact fun i hi hz => hi (hS hz)
  · exact fun i hi hz => hi (hS (hq.support i hz))

/-- Convergence off the focus: by local determination by finitely many pulses. No estimates. -/
theorem Rejoins.ink {F : Factory} {q : ℋ Schedule} {p : Line} (h : Rejoins q p)
    {y : F.Print} (hy : F.Seat y.2) (he : F.backXY y ≠ focus)
    {x : ℋ F.Print} (hx : Cv x y) :
    CvJet (F.body+2 : ℕ) (F.ink q) x (F.ink p.loop) y := by
  apply (CvJet.fixed (hy.reg p.song.plays) hx).congr _ .rfl
  let hear (z : F.Print) := audience (tsupport p.val) z.2.2.2 F.L (z.1 0) (F.backXY z)
  have hf : (hear y).Finite := p.valid.tight.audience_finite hy.source F.pos
  have hu : ∀ᶠ z in 𝓝 y, hear z ⊆ hear y := by
    let hi := here ⊤ y
    exact (hi.p2.p2.p2.join ((CAt.const F.L).join (hi.p1.clock.join hy.back_reg))).continuousAt
      (p.valid.tight.audience_upper hy.source F.pos he)
  have eq : Ev (∀ i ∈ hear y, q i = p.val) :=
    (eventually_all_finite hf).mpr fun i _ => h.all i
  evt [eq, hx.ev hu.eventually_nhds] with e hh
  filter_upwards [hh] with z hz
  exact ink_eq h.song _ hf.toFinset (by simpa using hz) (by simpa using e)

def address {c : Config} (t) (s : Slots c) := s.pose.event t

theorem address_reg {c : Config} {s : Slots c} (t) (h : s.Valid) :
    CAt ⊤ (Function.uncurry address) (t, s) :=
  (here ⊤ (t, s)).p1.stamp
    (((here ⊤ (t, s)).p2.p1.p1.join (.const _)).thenPost
      ((show s.pose.Valid from h).smooth_fwd _))

theorem address_add {c : Config} (s : Slots c) (t u) :
    address (t+u) s = address t s + X.cons u 0 := by
  change X.cons _ _ = X.cons _ _ + _
  rw [← X.cons_add, add_zero]

/-! ### The position path and the note

Now substitute the actual position curve (`place`) in `ink` to get
the spacetime field `note`. And similarly for its formal variation
(`dplace`: input slots and rate response, including motion of the
focus in reading off the metric; `dnote`: apply differential of ink).
Both the position and the field have regularity W.

Encoding the note (with constant schedule) gives precisely S in
the score. Encoding dnote gives dS, used for control.
-/

namespace Take
variable {F : Factory} (a : Take F)

abbrev spot := F.focus a.x
abbrev place := F.place a.x
abbrev dspot := F.dfocus a.x
abbrev dplace := F.dplace a.x
abbrev note := F.note a.x
abbrev dnote := F.dnote a.x

variable {a} {z : ℋ (Take F)} {u : Reel IdS}

namespace Rolls
variable (h : Rolls z a) {t : ℋ ℝ} {r}
include h

theorem spot (ht : Cv t r) : CvJet F.c.W z.spot t a.spot r :=
  ((CvJet.id ht).prodMk (h.slots ht)).smooth ((address_reg _ (h.last.valid r)).lower le_top)

theorem place (ht : Cv t r) : CvJet F.c.W z.place t a.place r :=
  ((h.spot ht).thenPost (h.work.jet_decode (by bill F) (by bill F) (h.spot ht).val)).prodMk
    ((h.slots ht).prodMk (.const h.rates))

theorem dplace {w : ℋ (Reel IdS)} (hw : F.actors.Con w u) (ht : Cv t r) :
    CvJet F.c.W (z.dplace w) t (a.dplace u) r := by
  have hx := h.spot ht
  have hs := h.dslots hw ht
  have hy : CvJet F.c.W (z.dspot w) t (a.dspot u) r :=
    (((CvJet.id ht).prodMk (h.slots ht)).smooth
      ((address_reg _ (h.last.valid r)).fderiv_snd le_top)).eval hs
  have hd := (h.work.jet_decode (k := F.t) le_rfl (by bill F) hx.val).fderivJet
    (l := F.c.W) (by bill F)
  exact ((hx.thenPost (hw.jet_decode (by bill F) (by bill F) hx.val)).add
    ((hx.thenPost hd).eval hy)).prodMk (hs.prodMk (.const (h.read (F.actor_low.con hw))))

end Rolls

namespace Audition
variable (h : a.Audition)
include h

theorem close : |a.v.s - F.r| < 2 := by
  bill F [h.rates]

theorem seat (t) : F.Seat (a.place t) :=
  ⟨F.temporal (h.safe (h.focus_in t)), h.valid t, h.source, h.close⟩

theorem place_reg (t) : CAt F.c.W a.place t :=
  (h.rolls.place cv_const).reg

theorem spot_shift (t) : a.spot (t+F.L) = a.spot t + X.cons F.L 0 := by
  change address _ (a.slots _) = _
  rw [h.normal.periodic t, address_add]
  rfl

theorem place_per : Function.Periodic a.place F.L := by
  intro t
  change (a.lab (a.spot _), a.slots _, _) = _
  rw [h.spot_shift, h.lab_scene.per _, h.normal.periodic t]
  rfl

theorem dspot_shift (hu : F.actors.Has u) (t) : a.dspot u (t+F.L) = a.dspot u t := by
  have e : address (c := F.c) (t+F.L) = fun s => address t s + X.cons F.L 0 :=
    funext (fun s => address_add ..)
  change fderiv ℝ (address _) (a.slots _) (a.dslots u _) = _
  rw [h.normal.periodic t, (h.response hu).periodic t, e, fderiv_add_const]
  rfl

theorem dplace_per (hu : F.actors.Has u) : Function.Periodic (a.dplace u) F.L := by
  intro t
  change (decode u (a.spot _) + fderiv ℝ a.lab (a.spot _) (a.dspot u _), a.dslots u _, _) = _
  rw [h.spot_shift, hu.actor_scene.per _, h.dspot_shift hu, (h.response hu).periodic t,
    h.lab_scene.per.fderiv_real]
  rfl

theorem note_reg {q} (hq : Playlist ⊤ q) (y) : CAt F.c.W (a.note q) y :=
  ((here _ y).join ((here _ y).clock.thenPost (h.place_reg _))).thenPost
    ((Factory.Seat.reg (x := (y, _)) (h.seat _) hq).lower (by bill F))

omit h in
private theorem shift_shape (q : Schedule) (y) :
    F.shape q (y+X.cons F.L 0) = F.shape (fun i => q (i+1)) y := by
  funext b
  unfold Factory.shape
  rw [Pi.add_apply, X.cons_zero, X.tail_add, X.tail_cons, add_zero,
    show y 0 + F.L = y 0 + (1:ℤ)*F.L by simp]
  simp_rw [cusp, message_shift]

theorem shift (q : Schedule) (y : X 4) :
    a.note q (y + X.cons F.L 0) = a.note (fun i => q (i+1)) y := by
  change F.shape _ _ (a.place _) = _
  rw [shift_shape, Pi.add_apply, X.cons_zero, h.place_per _]
  rfl

theorem scene (p : Line) : Scene F.L F.c.W (a.note p.loop) :=
  ⟨h.shift _, fun _ _ => h.note_reg p.song.plays _⟩

theorem dnote_loop (p : Line) (hu : F.actors.Has u) : Periodic (a.dnote p.loop u) F.L := by
  intro y
  change fderiv ℝ (F.shape _ _) (a.place _) (a.dplace u _) = _
  rw [shift_shape, Pi.add_apply, X.cons_zero, h.place_per _, h.dplace_per hu _]
  rfl

theorem note_add {q q'} (hq : Playlist ⊤ q) (hq' : Playlist ⊤ q') :
    a.note (q+q') = a.note q + a.note q' :=
  funext fun _ => cusp_add h.source F.pos (hq.lower le_top) (hq'.lower le_top)

theorem note_smul {q} (hq : Playlist ⊤ q) (z : ℝ) : a.note (z • q) = z • a.note q :=
  funext fun _ => cusp_smul h.source F.pos (hq.lower le_top) z

theorem low (p : Line) : COn 2 (a.note p.loop) (Cyl.tube 1) :=
  (h.scene p).reg.lower (by bill F)

theorem column : Column a.d.S := by
  constructor
  · intro p q
    exact (congrArg encode (h.note_add (Line.song p).plays (Line.song q).plays)).trans
      (encode_add (h.low p) (h.low q))
  · intro z p
    exact (congrArg encode (h.note_smul (Line.song p).plays z)).trans
      (encode_smul (h.low p) z)

theorem clear (p : Line) : F.band.Clear (a.d.S p) :=
  ⟨(h.scene p).enc (j := 2) (k := 4) F.pos (by decide) (by bill F),
    cut_encode (h.low p)⟩

end Audition

namespace Rolls
variable (h : Rolls z a)
include h

theorem note {q : ℋ Schedule} {p : Line} (hq : Rejoins q p)
    {x : ℋ (X 4)} {y} (hx : Cv x y)
    (he : X.tail y ≠ X.tail (a.spot (y 0))) :
    CvJet F.c.W (z.note q) x (a.note p.loop) y := by
  have hi := CvJet.id (k := F.c.W) hx
  have hr := hi.prodMk ((hi.apply 0).thenPost (h.place (hi.apply 0).val))
  refine hr.thenPost ((hq.ink (y := (y, _)) (h.last.seat _) ?_ hr.val).lower (by bill F))
  let t := y 0
  intro e
  apply he
  change _ = X.tail (X.cons _ _)
  rw [X.tail_cons]
  exact ((h.last.seat t).pose.fwd_back _).symm.trans (congrArg _ e)

theorem dnote {w : ℋ (Reel IdS)} (hw : F.actors.Con w u)
    (p : Line) {x : ℋ (X 4)} {y} (hx : Cv x y) :
    CvJet F.c.W (z.dnote p.loop w) x (a.dnote p.loop u) y := by
  have hi := CvJet.id (k := F.c.W) hx
  have ht := hi.apply 0
  exact ((hi.prodMk (ht.thenPost (h.place ht.val))).smooth
    ((Factory.Seat.reg (x := (y, _)) (h.last.seat _) p.song.plays).fderiv_snd
      (by bill F))).eval (ht.thenPost (h.dplace hw ht.val))

end Rolls

namespace Audition
variable (h : a.Audition) {v : Reel IdS}
include h

theorem dscene (p : Line) (hu : F.actors.Has u) : Scene F.L F.c.W (a.dnote p.loop u) :=
  ⟨h.dnote_loop p hu, fun _ _ => (h.rolls.dnote hu.const p cv_const).reg⟩

private theorem readLin : F.actors.Lin (Room.full _) (F.read a.g) :=
  F.actor_low.trans h.low_read

theorem dplace_add (hu : F.actors.Has u) (hv : F.actors.Has v) :
    a.dplace (u+v) = a.dplace u + a.dplace v := by
  funext t
  have es : a.dslots (u+v) = _ := h.dslots_add hu hv
  have er := h.readLin.map_add hu hv
  unfold dslots at es
  simp only [dplace, Factory.dplace, Factory.dfocus, hu.decode_add hv (by bill F), es,
    Pi.add_apply, map_add]
  rw [er, add_add_add_comm]
  rfl

private theorem dlow (p : Line) (hu : F.actors.Has u) :
    COn 2 (a.dnote p.loop u) (Cyl.tube 1) :=
  (h.dscene p hu).reg.lower (by bill F)

/-- Our formal variation depends linearly (and continuously)
on the trial variation. -/
theorem dS (p : Line) : F.actors.Lin F.band.base (F.dS a.x p) := by
  refine Room.lin_of_con ?_ ?_
  · intro u v hu hv
    refine (congrArg encode ?_).trans (encode_add (h.dlow p hu) (h.dlow p hv))
    funext x
    change fderiv ℝ _ _ (a.dplace _ _) = _
    rw [h.dplace_add hu hv, Pi.add_apply, map_add]
    rfl
  · intro w u hw
    have hc : Scenes F.L F.c.W (a.dnote p.loop w) (a.dnote p.loop u) :=
      ⟨h.dscene p hw.has, hw.ev.mono fun v => h.dscene p v,
        fun _ _ hx _ => h.rolls.dnote hw p hx⟩
    exact hc.enc (j := 2) (k := 4) F.pos (by decide) (by bill F)

end Audition
end Take

open Wave (slice)

/-! ### Spatial regularity of data

From ink regularity. Gives spatial regularity of note displacement and
velocity on any slice, and hence of their encoding. For schedules that
cut off late we get arbitrarily high slice regularity, but do not try
to control this as the truncation changes. Also get high (but below
critical) trace regularity for dS, which we'll need for bootstrapping.
-/

def Edged (k : ℕ∞) (f : TenF) (t : ℝ) : Prop :=
  (∀ x, CAt k (slice f t) x) ∧ ∀ x, CAt k (slice (pd 0 f) t) x

private theorem edged {k : ℕ∞} {t : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ → E} {F : X 4 × E → Ten ℝ} (hc : CAt 1 c t)
    (hf : ∀ x, CAt (k+1) F (X.cons t x, c t)) :
    Edged k (fun y => F (y, c (y 0))) t := by
  have hi (x) := ((CAt.const t).stamp (here k x)).join (.const (c t))
  constructor
  · intro x
    exact (hi x).thenPost ((hf x).lower le_self_add)
  have e : slice (pd 0 (fun y => F (y, c (y 0)))) t =
      fun x => fderiv ℝ F (X.cons t x, c t) (X.cons 1 0, deriv c t) := by
    funext x
    have hi := here 1 (X.cons t x)
    refine (Wave.hasDerivAt_slice
      ((hi.join (hi.clock.thenPost hc)).thenPost ((hf x).lower le_add_self)).diff1).unique ?_
    exact ((hf x).diff le_add_self).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id' t).xcons (hasDerivAt_const t x)).prodMk hc.diff1.hasDerivAt)
  rw [e]
  exact fun x => ((hi x).thenPost ((hf x).fderiv_c le_rfl)).clm_apply (CAt.const _)

/-- Encoding displacement and velocity of a spacetime field. -/
def capture (f : TenF) (t : ℝ) : Wave.State IdS :=
  (encode f t, encode (pd 0 f) t)

theorem Scene.capture {f : TenF} {L : ℝ} (h : Scene L 3 f) (t) :
    duo (encode f) t = Render.capture f t := by
  unfold duo
  rw [h.dot_encode]
  rfl

theorem Edged.has {f : TenF} {t : ℝ} {k : ℕ∞} (h : Edged k f t) {j : ℕ}
    (hj : 2 ≤ j) (hjk : j ≤ k) : (Ybox j).Has (capture f t) :=
  (Ypair IdS (sub_le_self _ zero_le_one)).has
    ((frame_regular hj (fun x _ => (h.1 x).lower hjk)).2.pair
      (frame_regular hj (fun x _ => (h.2 x).lower hjk)).2)

namespace Take.Audition
variable {F : Factory} {a : Take F} (h : a.Audition)
include h

theorem edged_faded {q} (hq : Faded q) (t) : Edged ⊤ (a.note q) t :=
  edged (F := F.ink q) ((h.place_reg t).lower (by bill F))
    (fun x => (Factory.Seat.faded (x := (X.cons t x, _)) (h.seat _) hq).lower le_top)

theorem edged_dnote (p : Line) {u : Reel IdS} (hu : F.actors.Has u) (t) :
    Edged F.body (a.dnote p.loop u) t := by
  refine edged (F := fun x => fderiv ℝ (F.shape p.loop x.1) x.2.1 x.2.2)
    (((h.place_reg t).join (h.rolls.dplace hu.const cv_const).reg).lower (by bill F)) ?_
  intro x
  have hi := here (F.body+1) (X.cons t x, a.place t, a.dplace u t)
  exact ((hi.p1.join hi.p2.p1).thenPost
    ((Factory.Seat.reg (x := (X.cons t x, _)) (h.seat _) p.song.plays).fderiv_snd
      (by bill F))).clm_apply hi.p2.p2

theorem trace_dS (p : Line) {u : Reel IdS} (hu : F.actors.Has u) :
    F.band.Trace F.body (F.dS a.x p u) := by
  have hd := h.dscene p hu
  refine ⟨⟨(h.dS p).has hu, cut_encode (h.dlow p hu)⟩, ?_⟩
  change (Ybox F.body).Has (duo (encode (a.dnote p.loop u)) 0)
  rw [(hd.lower (by bill F)).capture]
  exact (h.edged_dnote p hu 0).has (by bill F) le_rfl

end Take.Audition

/-! ### Realizing the cusp-construction hypotheses -/

open Wave Torus

abbrev BT := ℝ × ℝ

/-- A plot of cusp constructions with a single profile schedule.
Coordinate B (variation parameter) and time coordinate T. The `song`
is this data in the `Source.Chorus` framework (lab coordinates, unit
amplitude); `Plays` means it meets their hypotheses. -/
structure Sheet (F : Factory) where
  ice : Frozen
  g : ℝ → TenF
  v : ℝ → Rates
  slots : ℝ → ℝ → Slots F.c
  A : ℝ → LinearEq IdS
  q : Schedule

namespace Sheet
variable {F : Factory} (s : Sheet F)

def song (x : ℝ) : Chorus F.c where
  f := s.ice
  g := s.g x
  v := s.v x
  s := s.slots x
  profiles := s.q
  A := s.A x

abbrev loc (p : BT) := address p.2 (s.slots p.1 p.2)
abbrev place (p : BT) : F.Position := (s.g p.1 (s.loc p), s.slots p.1 p.2, s.v p.1)
abbrev field (x) (y : X 4) := F.shape s.q y (s.place (x, y 0))
abbrev tone (p : BT) := slice (s.A p.1) p.2
abbrev Plays (p : BT) := Chorus.Score true F.L s.song p.1 p.2

theorem field_eq (x) : (s.song x).field true F.L = s.field x :=
  funext fun y => one_smul ℝ (s.field x y)

/-- Bridge to the exactness hypothesis (including matching of wave
coefficients after alignment). -/
theorem exactness (p : BT)
    (hu : Usable (F.c.arity + 1) s.ice (s.g p.1) (s.v p.1) p.2 (s.slots p.1 p.2))
    (hs : HasDerivAt (s.slots p.1)
      (velocity s.ice (s.g p.1) (s.v p.1) p.2 (s.slots p.1 p.2)) p.2)
    (hz : Raw.z (s.ice.a (s.loc p)) = -dtCov)
    (hw : s.A p.1 =ᶠ[𝓝 (s.loc p)] s.ice.eWave (s.g p.1))
    (hp : Per (s.tone p)) :
    (s.song p.1).Plays p.2 ∧
    (s.song p.1).Matches ((s.song p.1).coeff true) p.2 ∧ Per (s.tone p) := by
  refine ⟨Conductor.plays_unit hu hs hz, tape_congr ?_, hp⟩
  let φ := slice (s.song p.1).phi p.2
  have hv : (s.slots p.1 p.2).pose.Valid := hu.valid
  have ht : Tendsto φ (𝓝 focus) (𝓝 (s.loc p)) :=
    ((CAt.const p.2).stamp (hv.fwd_reg focus)).continuousAt
  filter_upwards [ht.eventually hw] with x hx
  change (s.A p.1 (φ x)).pull _ = (s.ice.eWave (s.g p.1) (φ x)).pull _
  rw [hx]

namespace Plays
variable {s} {p} (h : s.Plays p)
include h

theorem near : ∀ᶠ z in 𝓝 p, s.Plays z := Chorus.Score.near h

theorem field (x) : CAt 2 (s.field p.1) (X.cons p.2 x) :=
  s.field_eq p.1 ▸ h.field_reg rfl true

theorem tone : (Fbox _ 5).Has (s.tone p) := by
  refine fbox_has.mpr (Fld.has_slice (f := Function.uncurry s.tone) (p := p)
    (l := 5 * F.c.D) (by bill F) ?_ h.exactness.self_of_nhds.2.2)
  intro x
  have hi := here ↑(5 * F.c.D) (p, x)
  exact (hi.p1.p1.join (hi.p1.p2.stamp hi.p2)).thenPost (h.coeff x)

end Sheet.Plays

namespace Take
variable {F : Factory} {a : Take F}

/-- Constant in the plot parameter. -/
def sheet (a : Take F) (q : Schedule) : Sheet F :=
  ⟨a.ice, fun _ => a.lab, fun _ => a.v, fun _ => a.slots, fun _ => a.wave, q⟩

theorem Audition.focus_near (h : a.Audition) (t) :
    ∀ᶠ y in 𝓝 (a.spot t), y ∈ Cyl.tube 1 := by
  change Cyl.tube 1 ∈ 𝓝 (F.focus _ _)
  rw [← mem_interior_iff_mem_nhds, tube_interior]
  have hv : (a.slots t).pose.Valid := h.valid t
  exact lt_of_le_of_lt (tube_mem.mp (hv.event_mem t)) (by norm_num)

theorem Audition.sheet (h : a.Audition) {q} (hq : Playlist ⊤ q) (p) :
    (a.sheet q).Plays p := by
  have hp := (here ↑(5 * F.c.D) p).p2.thenPost ((h.place_reg p.2).lower (by bill F))
  exact {
    close := h.close
    clock := F.pos
    exactness := .of_forall fun z => (a.sheet q).exactness z
      ((h.usable z.2).of_le (by bill F)) (h.normal.deriv z.2) (a.ice_z _)
      ((h.focus_near z.2).mono fun _ hy => h.plays.wave_eq hy)
      (h.plays.wave_space z.2)
    cue := (hq.lower le_top).cue _
    rate := .const _
    slots := hp.p2.p1
    amp := .const _
    metric := hp.p1
    coeff := fun x => (here _ (p.1, X.cons p.2 x)).p2.thenPost
      ((h.wave_reg _ (mem_univ _)).lower (by bill F)) }

end Take

/-! ### Truncated notes and jump at the seam -/

namespace Take
variable {F : Factory}

theorem pulse (a : Take F) (p : Line) (n : ℤ) (w : Wings) :
    a.note (p.solo n) = (a.trial w).pulse p.val n := by
  funext y
  change cusp _ _ _ _ (p.solo n) _ _ = _
  rw [cusp_sum (S := {n})]
  · rw [Finset.sum_singleton, show p.solo n n = p.val from ite_eq_left rfl]
    rfl
  · intro i hi
    rw [show p.solo n i = 0 from ite_eq_right (by simpa using hi)]
    simp

variable {a : Take F}

namespace Audition
variable (h : a.Audition)
include h

theorem capture_shift (q : Schedule) :
    capture (a.note q) F.L = capture (a.note (fun i => q (i+1))) 0 := by
  let f := a.note q
  have e : a.note (fun i => q (i+1)) = fun y => f (y + X.cons F.L 0) :=
    (funext (h.shift q)).symm
  have eq (x) : X.cons F.L x = X.cons 0 x + X.cons F.L (0 : X 3) := by
    rw [← X.cons_add, zero_add, add_zero]
  rw [e]
  refine Prod.ext (congrArg frame ?_) (congrArg frame ?_)
  · funext x
    unfold slice
    rw [eq]
  · funext x
    unfold slice
    rw [eq, pd_comp_add_right]

theorem capture_add {q q'} (hq : Playlist ⊤ q) (hq' : Playlist ⊤ q') (t) :
    capture (a.note (q+q')) t = capture (a.note q) t + capture (a.note q') t := by
  rw [h.note_add hq hq']
  have r {q} (hq : Playlist ⊤ q) (x) := (h.note_reg hq x).lower (l := 3) (by bill F)
  have rc {q} (hq : Playlist ⊤ q) : COn 3 (a.note q) (Cyl.tube 1) := fun _ _ => r hq _
  have e : pd 0 (a.note q + a.note q') = pd 0 (a.note q) + pd 0 (a.note q') :=
    funext fun x => pd_add _ ((r hq x).diff (by decide)) ((r hq' x).diff (by decide))
  unfold capture
  rw [e, encode_add ((rc hq).lower (by decide)) ((rc hq').lower (by decide)),
      encode_add ((rc hq).pd 0 le_rfl) ((rc hq').pd 0 le_rfl)]
  rfl

theorem jump (p : Line) (n : ℤ) :
    capture (a.note (p.fade n)) 0 - capture (a.note (p.fade n)) F.L =
      capture (a.note (p.solo n)) 0 := by
  rw [h.capture_shift (p.fade n)]
  conv_lhs => lhs; rw [p.seam n]
  rw [h.capture_add ((p.faded n).plays.reindex _) (p.solo_faded n).plays, add_sub_cancel_left]

theorem away (q : Schedule) (t x) (hx : 2 < ‖x‖) : slice (a.note q) t x = 0 := by
  change (a.sheet q).field 0 (X.cons t x) = _
  rw [← Sheet.field_eq]
  refine Chorus.field_support ?_ hx
  exact h.valid t

theorem away_pd {q} (hq : Playlist ⊤ q) (t x) (hx : 2 < ‖x‖) :
    slice (pd 0 (a.note q)) t x = 0 :=
  (hasDerivAt_slice ((h.note_reg hq _).diff (by bill F))).unique
    ((hasDerivAt_const t 0).congr_of_eventuallyEq (.of_forall fun r => h.away _ r _ hx))

end Take.Audition

private theorem record {f : X 3 → Ten ℝ} (hf : ∀ x, CAt ⊤ f x)
    (he : ∀ x, 2 < ‖x‖ → f x = 0) (s : ℝ) :
    (Sbox s).Has (fcrPi (roll f)) ∧ frame f = (unitBand IdS).cap (fcrPi (roll f)) := by
  have hs (x) (hx : f x ≠ 0) : ‖x‖ ≤ 2 := le_of_not_gt fun h => hx (he x h)
  have hc : HasCompactSupport f :=
    .of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx => by simpa using hs x hx
  have hg := contDiff_roll hc (contDiff_iff_contDiffAt.mpr hf)
  have high r := has_of_smooth r (per_roll f) hg
  have eq := roll_eqOn_cube (fun x hx => cube_two (hs x hx))
  exact ⟨HScale.box_has.mpr (high s).fcrPi,
    (Framed.fourier (high _) (eq.mono ball_cube)).frame_eq⟩

/-- **Seam jump formula**. The same pulse used in the crossing argument
is (after spatial projection) precisely our jump of recorded data on
the faded schedule. The pulse itself has arbitrarily high regularity.

`pulse` is the note field with a one-pulse schedule. `Trial.test` works
with Fourier data of this pulse (unprojected, using periodization).
We must check the periodization agrees on the ball, which it does by
support. -/
theorem Take.Audition.signal {F : Factory} {a : Take F} (h : a.Audition)
    (p : Line) (n : ℕ) (w : Wings) (s : ℝ) :
    (Ybox s).Has ((a.trial w).test p.val n) ∧
    capture (a.note (p.fade n)) 0 - capture (a.note (p.fade n)) F.L =
      F.band.proj ((a.trial w).test p.val n) := by
  have he := h.edged_faded (p.solo_faded n) 0
  obtain ⟨h₀, e₀⟩ := record he.1 (h.away _ 0) s
  obtain ⟨h₁, e₁⟩ := record he.2 (h.away_pd (p.solo_faded n).plays 0) (s-1)
  rw [h.jump]
  unfold Trial.test
  rw [← a.pulse p n]
  refine ⟨(Ypair _ le_rfl).has (h₀.pair h₁), ?_⟩
  let g := a.note (p.solo n)
  let y := (fcrPi (roll (slice g 0)), fcrPi (roll (slice (pd 0 g) 0)))
  have hy : (Y IdS).bar y = y := Prod.ext (bar_fcrPi _) (bar_fcrPi _)
  change capture g 0 = F.band.proj y
  calc
    _ = F.band.pr y := Prod.ext e₀ e₁
    _ = _ := (F.band.proj_eq_pr hy).symm

/-! ### Chorus bounds on converging trials -/

namespace Take
open Gauge

/-- Bounds even with arbitrary omissions. For the full loop we have
convergence of the chorus input data along the trial, so also bounds
(`Score.bounded_cv`). Now mute the schedule. -/
theorem Rolls.bounds {F : Factory} {z : ℋ (Take F)} {a} (h : Rolls z a)
    {t : ℋ ℝ} {r} (ht : Cv t r)
    {p : Line} {q : ℋ Schedule} (hq : ∀ [Cur], Song p q) :
    ∃ B : ℋ _, Chorus.Bounds ordinary true F.L (z.sheet q).song 0 t B
      (fun _ => 1) ⊤ 1 1 := by
  have hc : Cv ((0:ℝ), t) (0, r) := cv_const.prodMk_nhds ht
  have hp := ((CvJet.id hc).snd.thenPost (h.place ht)).lower (l := 5 * F.c.D) (by bill F)
  have h₀ := h.last.sheet p.song.plays (0, r)
  have hd : Ev ((z.sheet p.loop).Plays (0, t)) := h.late.mono fun hz => hz.sheet p.song.plays _
  -- Keep profiles explicit in Eq.refl (avoids kernel comparing the sheets).
  obtain ⟨B, hb⟩ := h₀.bounded_cv hc hd (.all (fun _ => Eq.refl p.loop)) (.const h.rates)
    hp.snd.fst (.const cv_const) hp.fst (by
      intro x y hx
      have hi := (CvJet.id (k := 5 * F.c.D) hx).snd
      exact hi.thenPost ((h.jets _ (.all trivial) _ trivial hi.val).lower (by bill F)))
  -- Keep just the pulses we need.
  let I : ℋ (Set ℤ) := {i | q i = p.val}
  have e : @q = (fun [Cur] => I.indicator p.loop) := by
    funext _ i
    by_cases h : q i = p.val
    · rw [indicator_of_mem (show i ∈ I from h)]
      exact h
    · rw [indicator_of_notMem (show i ∉ I from h)]
      exact (hq i).resolve_left h
  rw [e]
  exact ⟨B, hb.muted I⟩

end Take
end Render
end

/-!
## Booth: encoding sheets, using parametric regularity

A **sheet** gives cusp constructions around a parameter and time;
the coefficient operator is in `tone`. Now encode the cusp field
and compute its para wave. In this local discussion the actual
whole-trajectory wave is not defined; we use its formula from
`playback` without the smoothing kick:

* tick j = j-th time partial; pulse j = j-th partial of rolled
  slices in high spatial Sobolev. By induction, they agree through
  two time derivatives on the cube.
* gauge = encoded (projected) Fourier data of ticks; equivalently
  projection of ff = Fourier data of pulses. piano = gauge 0 and 1,
  encoded displacement and velocity.
* chord = para wave (projected): gauge 2 minus acceleration term.
  This also agrees with simply projecting the full para wave PS:
  **locality**.
* Thus our projected data have the slopes of the full Fourier data,
  simply projected as well. For chord this gives us slopes in especially
  high Sobolev, by `Score.cAt` (ParaAPI). We'll also get continuity across
  trials, using compactness in the spatial scales.
* We call it the booth as if recording this music. `pulse` here is
  like taking a clock pulse (not referring to `Trial.pulse`).
-/

section
namespace Render

open Set _root_.Filter Topology
open Cyl ER Source Wave Torus

def tick (j : ℕ) (u : TenF) := pds (List.replicate j 0) u

abbrev meter (j : ℕ) (u : TenF) := encode (tick j u)

namespace Sheet

variable {F : Factory} (s : Sheet F)

abbrev rollP (p : BT) := Fld.bundle F.shell ((s.song p.1).rolled true F.L p.2)
abbrev pulse (j : ℕ) := pds (List.replicate j (Sum.inr ())) s.rollP
abbrev gauge (j : ℕ) (p : BT) := meter j (s.field p.1) p.2
abbrev piano (p : BT) := capture (s.field p.1) p.2

/-- Wave of encoded displacements, before kick. -/
def chord (p : BT) := s.gauge 2 p - F.band.noise (s.tone p) (s.piano p)
abbrev PS (p : BT) := (s.song p.1).PS true F.L F.band.c F.band.b p.2

end Sheet

theorem time_lens (p : BT) : Tendsto (fun t => (p.1, t)) (𝓝 p.2) (𝓝 p) :=
  tendsto_const_nhds.prodMk_nhds tendsto_id

theorem sheet_lens (p : BT) : Tendsto (fun x => (x, p.2)) (𝓝 p.1) (𝓝 p) :=
  tendsto_id.prodMk_nhds tendsto_const_nhds

theorem Room.slope_val {E : Type} [AddCommGroup E] [Module ℝ E] {x : Room E}
    {f : ℝ → x.B} {d t} (h : HasDerivAt f d t) :
    x.Slope (fun s => x.val (f s)) (x.val d) t :=
  ⟨_, _, h, .of_forall (fun _ => rfl), rfl⟩

theorem tick_slope {u : TenF} {t : ℝ} {x : X 3} (h : CAt 2 u (X.cons t x))
    {j : ℕ} (hj : j+1 ≤ 2) :
    HasDerivAt (fun t => slice (tick j u) t x) (slice (tick (j+1) u) t x) t :=
  hasDerivAt_slice ((h.pds (List.replicate j 0) (by
    rw [List.length_replicate, add_comm]; exact_mod_cast hj)).diff le_rfl)

namespace Sheet.Plays
variable {F : Factory} {s : Sheet F} {p} (h : s.Plays p) {j : ℕ}
include h

theorem pulse_reg (hj : j ≤ 2) : CAt 4 (s.pulse j) p :=
  (h.cAt_rolled (s := F.shell) (by bill F)).pds (List.replicate j _)
    (by simp only [List.length_replicate]; bill F [hj])

theorem pulse_t (hj : j ≤ 2) :
    HasDerivAt (fun t => s.pulse j (p.1, t)) (s.pulse (j+1) p) p.2 :=
  ((h.pulse_reg hj).diff (by decide)).along_right

theorem pulse_eq (hj : j ≤ 2) {x} (hx : x ∈ cube 3) :
    (s.pulse j p).val x = slice (tick j (s.field p.1)) p.2 x := by
  induction j generalizing p with
  | zero =>
    change (s.rollP p).val x = s.field p.1 _
    rw [rollP, Fld.val_bundle (h.has_rolled (by bill F)),
      Chorus.rolled_eq (b := s.song p.1) (t := p.2) h.valid
        ((norm_le_of_mem_cube hx).trans (le_add_of_nonneg_right zero_le_one)), field_eq]
  | succ j ih =>
    have hj' : j ≤ 2 := by omega
    exact ((Fld.eval (by bill F) x).hasFDerivAt.comp_hasDerivAt _ (h.pulse_t hj')).unique
      ((tick_slope (h.field x) hj).congr_of_eventuallyEq <|
        ((time_lens p).eventually h.near).mono fun _ h' => ih h' hj')

end Sheet.Plays

abbrev Factory.shellBox (F : Factory) := Sbox (ι := IdS) F.shell

theorem Factory.input_lin (F : Factory) {s : ℝ} :
    (Fbox (Ten ℝ) s).Lin (Sbox s) (fun u => F.band.cap (fcrPi u)) :=
  (fcr_lin IdS _).trans (F.band.cap_lin _)

theorem Factory.take_input (F : Factory) {u : Fld 3 F.shell (Ten ℝ)}
    {f : X 3 → Ten ℝ} (he : EqOn u.val f (cube 3)) :
    F.band.cap (fcrPi u.val) = frame f :=
  (Framed.fourier (u.has.lower (by bill F)) (he.mono ball_cube)).frame_eq.symm

namespace Sheet

variable {F : Factory}
abbrev ff (s : Sheet F) (j : ℕ) (p) := fcrPi (s.pulse j p).val

namespace Plays
variable {s : Sheet F} {p} (h : s.Plays p) {j : ℕ}
include h

theorem ff_eq (hj : j ≤ 2) :
    fcrPi (slice (tick j (s.field p.1)) p.2) = s.ff j p :=
  funext fun i => fc_congr ((ae_cube 3).mono fun _ hx =>
    congrArg (fun z => (z i : ℂ)) (h.pulse_eq hj hx).symm)

theorem gauge (hj : j ≤ 2) : s.gauge j p = F.band.cap (s.ff j p) :=
  (F.take_input (u := s.pulse j p) (fun _ hx => h.pulse_eq hj hx)).symm

theorem slope (hj : j+1 ≤ 2) :
    F.shellBox.Slope (fun t => s.gauge j (p.1, t)) (s.gauge (j+1) p) p.2 := by
  have hj' : j ≤ 2 := by omega
  exact (F.input_lin.slope (Room.slope_val (h.pulse_t hj'))).congr
    (((time_lens p).eventually h.near).mono fun _ h' => (h'.gauge hj').symm)
    (h.gauge (by omega)).symm

/-- Projection commutes at the level of para waves too, by locality. -/
theorem projected :
    F.band.pr (s.piano p) = s.piano p ∧ s.chord p = F.band.cap (s.PS p) := by
  have ey (j) : F.shellBox.Has (s.ff j p) := HScale.box_has.mpr (s.pulse j p).has.fcrPi
  let y : State IdS := (s.ff 0 p, s.ff 1 p)
  have hy : (Ybox F.shell).Has y := (Ypair _ (by bill F)).has ((ey 0).pair (ey 1))
  have by' : (Y IdS).bar y = y := Prod.ext (bar_fcrPi _) (bar_fcrPi _)
  have ps : s.PS p = s.ff 2 p - F.band.mode.acc (s.tone p) y := by
    unfold PS Chorus.PS
    rw [field_eq]
    change fcrPi (slice (tick 2 (s.field p.1)) p.2) -
      F.band.mode.acc (s.tone p)
        (fcrPi (slice (tick 0 (s.field p.1)) p.2), fcrPi (slice (tick 1 (s.field p.1)) p.2)) = _
    rw [h.ff_eq (by decide), h.ff_eq (by decide), h.ff_eq (by decide)]
  have piano : s.piano p = F.band.pr y :=
    Prod.ext (h.gauge (j := 0) (by decide)) (h.gauge (j := 1) (by decide))
  have hy' := HScale.box_has.mp hy
  have acc : F.band.noise (s.tone p) (F.band.pr y) =
      F.band.cap (F.band.mode.acc (s.tone p) y) :=
    F.band.noise_local h.tone F.band.cover.samples_self hy' by'
  rw [Sheet.chord, piano, acc, h.gauge (by decide), ps]
  refine ⟨F.band.pr_pr hy', ?_⟩
  exact ((F.band.cap_lin _).map_sub
    (((Wave.Acc IdS).box_lower (by bill F)).has (ey _)) ((F.band.acc_bilin _).has h.tone hy)).symm

end Sheet.Plays

abbrev Factory.upper (F : Factory) := Sbox (ι := IdS) F.highPS

namespace Sheet
variable {F : Factory}

/-- Master recording: full-para PS projected, lifted into high Sobolev.
Equals chord by the preceding lemma. -/
def master (s : Sheet F) (p : BT) : F.upper.B :=
  (F.band.cap_lin _).clm ((Wave.Acc IdS).pack F.highPS (s.PS p))

def variation (s : Sheet F) (p : BT) := F.upper.val (pd (Sum.inl ()) s.master p)

namespace Plays
variable {s : Sheet F} {p} (h : s.Plays p)
include h

theorem master : F.upper.val (s.master p) = s.chord p := by
  have he : F.upper.val ((Wave.Acc IdS).pack F.highPS (s.PS p)) = s.PS p :=
    (h.has _ _ (by bill F)).pack_val
  rw [Sheet.master, Room.Lin.val, he, h.projected.2]

theorem fixed_chord : F.band.cap (s.chord p) = s.chord p := by
  rw [h.projected.2]
  exact F.band.cap_cap (s := F.highPS) (h.has _ _ (by bill F))

theorem master_reg : CAt 4 s.master p :=
  ((h.cAt _ _ (by bill F)).clm _).lower (by decide)

theorem chord_slope :
    ∃ v, F.upper.Slope (fun t => s.chord (p.1, t)) v p.2 :=
  ⟨_, _, _, (h.master_reg.diff (by decide)).along_right,
    ((time_lens p).eventually h.near).mono (fun _ h' => h'.master), rfl⟩

theorem variation : F.upper.Slope (fun x => s.chord (x, p.2)) (s.variation p) p.1 :=
  ⟨_, _, (h.master_reg.diff (by decide)).along_left,
    ((sheet_lens p).eventually h.near).mono (fun _ h' => h'.master), rfl⟩

theorem variation_slope : ∃ v, F.upper.Slope (fun t => s.variation (p.1, t)) v p.2 :=
  ⟨_, Room.slope_val (((h.master_reg.pd (Sum.inl ()) (by decide)).diff le_rfl).along_right)⟩

end Sheet.Plays

namespace Sheet
variable {F : Factory} (s : Sheet F)

/-- Parameter variation represented physically through a time neighborhood. -/
def Varies (t : ℝ) (f g : TenF) : Prop :=
  ∀ᶠ u in 𝓝 t, s.Plays (0, u) ∧
    ∀ y, y 0 = u → CAt 2 g y ∧ Run 0 (fun z => s.field z y) (f y) (g y)

abbrev octave (j : ℕ) := pd (Sum.inl ()) (s.pulse j)

namespace Varies
variable {s} {t f g} (h : s.Varies t f g)
include h

theorem plays : s.Plays (0, t) := h.self_of_nhds.1
theorem near : ∀ᶠ u in 𝓝 t, s.Varies u f g := eventually_eventually_nhds.mpr h

variable {j : ℕ}

theorem octave_t (hj : j ≤ 2) :
    HasDerivAt (fun u => s.octave j (0, u)) (s.octave (j+1) (0, t)) t := by
  have r := h.plays.pulse_reg hj
  change HasDerivAt _ (pd _ (pd _ (s.pulse j)) _) _
  rw [pd_comm _ _ (r.lower (by decide))]
  exact ((r.pd _ (by decide)).diff le_rfl).along_right

theorem octave_eq (hj : j ≤ 2) {x} (hx : x ∈ cube 3) :
    (s.octave j (0, t)).val x = slice (tick j g) t x := by
  let e := Fld.eval (E := Ten ℝ) (s := F.shell) (by bill F) x
  induction j generalizing t with
  | zero =>
    have hd := ((h.plays.pulse_reg hj).diff (by decide)).along_left
    exact (e.hasFDerivAt.comp_hasDerivAt _ hd).unique
      ((h.self_of_nhds.2 (X.cons t x) rfl).2.der.congr_of_eventuallyEq <|
        ((sheet_lens _).eventually h.plays.near).mono fun _ h' => h'.pulse_eq hj hx)
  | succ j ih =>
    have hj' : j ≤ 2 := by omega
    exact (e.hasFDerivAt.comp_hasDerivAt _ (h.octave_t hj')).unique
      ((tick_slope (h.self_of_nhds.2 (X.cons t x) rfl).1 hj).congr_of_eventuallyEq <|
        h.near.mono fun _ h' => ih h' hj')

theorem slope (hj : j ≤ 2) :
    F.shellBox.Slope (fun z => s.gauge j (z, t)) (meter j g t) 0 := by
  have d := ((h.plays.pulse_reg hj).diff (by decide)).along_left
  exact (F.input_lin.slope (Room.slope_val d)).congr
    (((sheet_lens _).eventually h.plays.near).mono fun _ h' => (h'.gauge hj).symm)
    (F.take_input (fun _ hx => h.octave_eq hj hx))

theorem piano : s.piano (0, t) = capture f t := by
  have he (x : X 3) : s.field 0 =ᶠ[𝓝 (X.cons t x)] f :=
    ((show Tendsto (fun y : X 4 => y 0) (𝓝 (X.cons t x)) (𝓝 t)
      from (continuous_apply _).continuousAt).eventually h).mono fun y hy => (hy.2 y rfl).2.eq
  exact Prod.ext (congrArg frame (funext fun x => (he x).eq_of_nhds))
    (congrArg frame (funext fun x => pd_congr _ (he x)))

/-- Two ways to differentiate the para wave. The high variation
using `master` agrees with the variation formula using the field,
by uniqueness of derivative in lower Sobolev. -/
theorem variation {d} (hd : (Fbox _ 5).Slope (fun z => s.tone (z, t)) d 0) :
    s.variation (0, t) = meter 2 g t - F.band.noise (s.tone (0, t)) (capture g t) -
      F.band.noise d (capture f t) := by
  have hp : (Ybox F.shell).Slope (fun z => s.piano (z, t)) (capture g t) 0 :=
    (Ypair _ (by bill F)).slope
      ((h.slope (j := 0) (by decide)).pair (h.slope (j := 1) (by decide)))
  have hm := ((Wave.Acc IdS).box_lower (r := F.shell-2) (by bill F)).slope (h.slope le_rfl)
  rw [sub_sub, ← h.piano]
  have hn := (F.band.noise_bilin _).smooth.slope (hd.pair hp)
  have low := hm.sub hn
  have high := ((Wave.Acc IdS).box_lower (r := F.shell-2) (by bill F)).slope h.plays.variation
  exact high.unique low

end Sheet.Varies

/-! ### Compactness in the booth -/

open Gauge

private theorem strip_compact {r s : ℝ} (h : r < s) :
    (Sbox (ι := IdS) s).Compact (Sbox r) (fun x => x) :=
  (Wave.Acc IdS).box_compact ((proper_tor _).pi _) h

/-- Bounded + pointwise convergence a.e. in the period cube. -/
private theorem field_limit {r s : ℝ} (hr : 2 ≤ r) (hs : r < s)
    {u : ℋ (Fld 3 s (Ten ℝ))} (hu : ordinary.Dom u 1) {v : Fld 3 s (Ten ℝ)}
    (hc : ∀ᵐ x ∂μ 3, Cv (u.val x) (v.val x)) :
    (Fbox _ r).Con u.val v.val := by
  obtain ⟨_, hb⟩ := hu
  obtain ⟨w, hw⟩ := ((fcr_lin IdS s).post_compact (strip_compact hs)).exists_con u hb
  have h : (Fbox _ r).Con u.val (synrPi w) :=
    ((syn_lin _ hr).con hw).congr (.all (u.has.synrPi_fcrPi (embed3 (hr.trans hs.le)))) rfl
  have hw := fbox_has.mp h.has
  exact h.congr (.all rfl) (hw.per.eq_of_ae v.has.per hw.cont v.has.cont (hc.mono fun _ hx =>
    tendsto_nhds_unique (h.fbox_val hr cv_const) hx))

namespace Take

variable {F : Factory}

abbrev gauge (a : Take F) (q : Schedule) (j : ℕ) (t : ℝ) :=
  (a.sheet q).gauge j (0, t)
abbrev piano (a : Take F) (q : Schedule) (t : ℝ) :=
  capture (a.note q) t
abbrev chord (a : Take F) (q : Schedule) (t : ℝ) :=
  (a.sheet q).chord (0, t)

namespace Rolls
variable {z : ℋ (Take F)} {a} (h : Rolls z a)
  {p : Line} {q : ℋ Schedule} (hq : Rejoins q p)
include h hq

theorem plays (t : ℋ ℝ) : Ev ((z.sheet q).Plays (0, t)) := by
  exact h.late.mono fun ha => ha.sheet hq.song.plays _

variable {t : ℋ ℝ} {r} (ht : Cv t r)
include ht

theorem off {x : X 3} (hx : x ≠ X.tail (a.spot r)) {j : ℕ} (hj : j ≤ 2) :
    Cv (slice (tick j (z.note q)) t x) (slice (tick j (a.note p.loop)) r x) :=
  ((h.note hq (ht.xcons cv_const) (by simpa using hx)).pds
    (l := 0) (List.replicate j 0)
    (by simp only [List.length_replicate]; bill F [hj])).val

theorem pulse {j : ℕ} (hj : j ≤ 2) :
    ordinary.Dom ((z.sheet q).pulse j (0, t)) 1 := by
  obtain ⟨_, hb⟩ := h.bounds ht hq.song
  have s := hb.sym_rolled (s := F.shell) (by bill F)
  simpa using s.bound (List.replicate j (Sum.inr ()))
    (by simp only [List.length_replicate]; bill F [hj])

theorem gauge {j : ℕ} (hj : j ≤ 2) :
    (Sbox F.body).Con (z.gauge q j t) (a.gauge p.loop j r) := by
  have hl := h.last.sheet p.song.plays (0, r)
  refine (F.input_lin.con (field_limit (by bill F) (by bill F)
    (v := (a.sheet p.loop).pulse j (0, r)) (h.pulse hq ht hj) ?_)).congr
    ((h.plays hq t).mono fun hs => (hs.gauge hj).symm) (hl.gauge hj).symm
  apply ae_μ_iff.mpr
  refine (MeasureTheory.volume.ae_ne (X.tail (a.spot r))).mono fun x hx hm => ?_
  rw [hl.pulse_eq hj hm]
  exact (h.off hq ht hx hj).congr_ev ((h.plays hq t).mono fun hs => (hs.pulse_eq hj hm).symm)

theorem piano :
    (Ybox F.body).Con (z.piano q t) (a.piano p.loop r) :=
  (Ypair _ (by bill F)).con ((h.gauge hq ht (j := 0) (by decide)).pair
    (h.gauge hq ht (j := 1) (by decide)))

theorem chord_low :
    (Sbox (F.body-2 : ℝ)).Con (z.chord q t) (a.chord p.loop r) :=
  (((Wave.Acc IdS).box_lower (by bill F)).con (h.gauge hq ht (j := 2) (by decide))).sub
    ((F.band.noise_bilin _).con (h.coeff.slice ht) (h.piano hq ht))

theorem chord :
    (Sbox F.studio.top).Con (z.chord q t) (a.chord p.loop r) := by
  obtain ⟨_, hb⟩ := h.bounds ht hq.song
  have hs := hb.sym (s := F.highPS) (cover := F.band.c) (j := F.band.b)
    (fun _ => cv_const.dom) (by bill F)
  have hm : ordinary.Dom ((z.sheet q).master (0, t)) 1 :=
    (by simpa only [one_mul] using! hs.val.clm (F.band.cap_lin F.highPS).clm)
  obtain ⟨_, hm⟩ := hm
  obtain ⟨v, hv⟩ := (strip_compact (show F.studio.top < F.highPS by bill F)).exists_con _ hm
  have hv : (Sbox F.studio.top).Con (z.chord q t) v :=
    hv.congr ((h.plays hq t).mono fun hs => hs.master) rfl
  exact hv.congr (Ev.all rfl)
    ((((Wave.Acc IdS).box_lower (by bill F)).con hv).unique (h.chord_low hq ht))

end Take.Rolls

/-! ### Time regularity and kick -/

open HScale

theorem Scene.ddot {L} {u : TenF} (h : Scene L 4 u) :
    dot (dot (encode u)) = meter 2 u :=
  (congrArg dot (h.lower (by decide)).dot_encode).trans
    ((h.partial_scene 0 le_rfl).dot_encode)

namespace Take
variable {F : Factory}

/-- For a schedule (not necessarily periodic), the chord plus kick
based on data at t=0. This is the correct projected wave both for
the periodic cusp and the slab evolution with omissions. -/
def cd (a : Take F) (q : Schedule) (t : ℝ) :=
  a.chord q t + F.band.tap (a.piano q 0) t

namespace Audition
variable {a : Take F} (h : a.Audition)
include h

section
variable {q : Schedule} (hq : Playlist ⊤ q)
include hq

theorem gauge_slope {j : ℕ} (hj : j+1 ≤ 2) (t) :
    F.shellBox.Slope (a.gauge q j) (a.gauge q (j+1) t) t :=
  (h.sheet hq (0, t)).slope hj

theorem piano_slope (t) :
    (Ybox F.shell).Slope (a.piano q) (a.gauge q 1 t, a.gauge q 2 t) t :=
  (Ypair _ (by bill F)).slope ((h.gauge_slope hq (j := 0) (by decide) t).pair
    (h.gauge_slope hq (j := 1) (by decide) t))

theorem piano : (Y IdS).ContOn F.body (a.piano q) univ :=
  (Room.slope_cont (fun t => ⟨_, h.piano_slope hq t⟩)).lower (by bill F)

theorem piano_low (t) : (Ybox 4).Has (a.piano q t) :=
  box_has.mpr (((h.piano hq).lower (by bill F)).has (mem_univ _))

theorem chord : (Wave.Acc IdS).ContOn F.studio.top (a.chord q) univ :=
  (Room.slope_cont (fun t => (h.sheet hq (0, t)).chord_slope)).lower (by bill F)

theorem tap_roll : (reel F.L 0 F.studio.top).Has (F.band.tap (a.piano q 0)) :=
  (F.band.tap_lin (by norm_num) _).has (h.piano_low hq 0)

theorem cd : (Wave.Acc IdS).ContOn F.studio.top (a.cd q) univ :=
  (h.chord hq).add (h.tap_roll hq).cont

theorem cd_fixed (t) : F.band.cap (a.cd q t) = a.cd q t := by
  have g : F.band.cap (a.chord q t) = a.chord q t := (h.sheet hq (0, t)).fixed_chord
  rw [Take.cd,
    (F.band.cap_lin _).map_add (box_has.mpr ((h.chord hq).has trivial)) ((h.tap_roll hq).slice t),
    g, F.band.tap_fixed (by norm_num) (h.piano_low hq 0)]

theorem play : F.band.Plays a.wave (a.piano q) (a.cd q) := by
  refine ⟨((h.piano hq).lower (by bill F)).mono (subset_univ _),
    ((h.cd hq).lower (by bill F)).mono (subset_univ _),
    fun t _ => (h.sheet hq (0, t)).projected.1, fun _ _ => h.cd_fixed hq _, ?_⟩
  refine DOn.mono (Room.slope_dOn (s := F.shell) fun t =>
    (h.piano_slope hq t).congr (.refl ..) ?_) (subset_univ _)
  exact Prod.ext rfl (F.band.rate_snd a.wave t _ _ (a.gauge q 2 t)).symm

end

variable (p : Line)

theorem wave_encode {g : TenF} (hg : Scene F.L F.c.W g)
    (hc : F.band.Clear (encode g)) (t) :
    a.d.W (encode g) t = meter 2 g t - F.band.noise (a.d.aPath t) (capture g t)
      + F.band.tap (duo (encode g) 0) t := by
  refine (h.drum.comp.playback hc t).trans ?_
  rw [(hg.lower (by bill F)).ddot, (hg.lower (by bill F)).capture t]
  rfl

theorem duo : duo (a.d.S p) = a.piano p.loop :=
  funext (((h.scene p).lower (by bill F)).capture)

theorem cusp_has : (traj F.L 0 F.body).Has (Render.duo (a.d.S p)) :=
  Room.has_cycle F.pos (Band.base_duo (h.clear p).has).per
    (by rw [h.duo p]; exact h.piano p.song.plays)

theorem wave_cd : a.d.W (a.d.S p) = a.cd p.loop := by
  funext t
  unfold Take.cd
  rw [← h.duo p]
  exact h.wave_encode (h.scene p) (h.clear p) t

theorem wave_has : (reel F.L 0 F.studio.top).Has (a.d.W (a.d.S p)) :=
  Room.has_cycle F.pos (h.drum.comp.wave.has (h.clear p).has).per
    (by rw [h.wave_cd p]; exact h.cd p.song.plays)

end Audition

namespace Rolls
variable {z : ℋ (Take F)} {a} (h : Rolls z a)
include h

theorem cd {q : ℋ Schedule} {p} (hq : Rejoins q p) {t : ℋ ℝ} {r} (ht : Cv t r) :
    (Sbox F.studio.top).Con (z.cd q t) (a.cd p.loop r) :=
  (h.chord hq ht).add
    (((F.band.tap_lin (by bill F) _).con (h.piano hq cv_const)).slice ht)

variable (p : Line)

theorem wave_cusp :
    (reel F.L 0 F.studio.top).Con (z.d.W (z.d.S p)) (a.d.W (a.d.S p)) :=
  Room.Con.base F.pos (h.last.wave_has p) (by evt [h.late] with h; exact h.wave_has p)
    (fun _ _ ht => (h.cd p.rejoins ht).congr
      (by evt [h.late] with h; rw [h.wave_cd p]) (by rw [h.last.wave_cd p]))

theorem cusp : (traj F.L 0 F.body).Con (duo (z.d.S p)) (duo (a.d.S p)) :=
  Room.Con.base F.pos (h.last.cusp_has p) (by evt [h.late] with h; exact h.cusp_has p)
    (fun _ _ ht => (h.piano p.rejoins ht).congr
      (by evt [h.late] with h; rw [h.duo p]) (by rw [h.last.duo p]))

end Rolls

namespace Audition
variable {a : Take F} (h : a.Audition)
include h

theorem fades {q : ℋ Schedule} {p} (hq : Rejoins q p) :
    Wane (Wave.Acc IdS) (F.studio.high-1) F.band.I (a.cd q - a.d.W (a.d.S p)) := by
  rw [h.wave_cd p]
  constructor
  · evt []
    exact (((h.cd hq.song.plays).sub (h.cd p.song.plays)).lower (by bill F)).mono (subset_univ _)
  · intro t ht
    obtain ⟨u, -, hu⟩ := exists_cv_mem isCompact_Icc ht
    exact ((Wave.Acc IdS).box_lower (s := F.studio.top) (by bill F)).con
      (((h.rolls.cd hq hu).sub (h.rolls.cd p.rejoins hu)).congr (Ev.all rfl) (sub_self _))

/-- Assemble faded-schedule data in exactly the form needed by Packet.
The jumps have arbitrary regularity; we beat the high threshold
in their dynamics (the para wave). We stay below it for convergence
of the data themselves. -/
theorem trunc (p : Line) (w : Wings) :
    ∃ J : ℕ → (Y IdS).Space F.studio.high,
      (∀ n, (J n).val = (a.trial w).test p.val n) ∧
      ∀ r ≤ F.studio.raw, F.band.Trunc a.wave r F.studio.high (a.d.S p) J := by
  refine ⟨fun n => ⟨_, box_has.mp (h.signal p n w _).1⟩, fun _ => rfl, fun r hr =>
    ⟨fun n => a.piano (p.fade n), fun n => a.cd (p.fade n), fun n hn =>
      ⟨?_, ?_, h.fades (p.fade_rejoins hn)⟩⟩⟩
  · evt []
    refine ⟨h.play (p.faded _).plays, ?_, (h.signal p _ w F.studio.high).2⟩
    exact ((Y IdS).box_lower (by bill F)).has
      ((h.edged_faded (p.faded _) _).has (j := F.r+2) (by bill F) le_top)
  · exact ((Y IdS).box_lower (hr.trans (by bill F))).con <|
      (h.rolls.piano (p.fade_rejoins hn) cv_const).congr (Ev.all rfl) (congrFun (h.duo p) 0).symm

end Take.Audition

/-- Thus the cusp hypotheses for rendering all hold. -/
theorem Factory.sound (F : Factory) : F.Sound where
  cusp h := h.cusp
  wave h p := (h.wave_cusp p).lower le_rfl (by bill F)
  clear h := h.clear
  column h := h.column
  trunc h := h.trunc

end Render
end

/-!
## Formal variation of the packet update

Once rendered and at a station candidate, feedback actuators vanish near the ray. Thus
given a trial variation h at this station we may replay near any time t:
integrate slot velocities (at metric g+zh, varying rates by the linear
readout) using fixed frozen coefficients. This yields a sheet in which
the slots vary by the canonical response and the pulse field varies by
dnote. The variation of the chord (paralinear wave) is high by Booth.
Thus L = dS (encode dnote) satisfies

  `W Lh + W'[h] S` high.

We already know that g-S is high as rendered. Since
`D h = R'[h] - W'[h] g` and `R'[h]` is high, this is just

  `D h - W Lh` high,

the cusp compatibility for Score.Formal.

-/

namespace Render

open Set _root_.Filter Topology
open Cyl ER Torus Wave Source

namespace Take
variable {F : Factory} {a : Take F} {p : Line} {w : Wings}

namespace Air
variable (h : a.Air p w)
include h

theorem master : a.Master p := F.sound.master h.toCut

theorem still (t) :
    ∀ᶠ y in 𝓝 (a.spot t), ∀ g, (a.law.freeze g).data y = (F.settings a.i).base.data y := by
  have hs : (F.settings a.i).Inner 0 F.L (w.H .inner) := h.good.setup.inner
  obtain ⟨_, _, hc⟩ := hs.channels
  have hm : a.law.Mist (a.spot t) := by
    refine hc.mist_repeated hs.scale (fun n hx => ?_)
    apply hx.2.1.ne
    have ho : a.optic w := h.good.geometry.geo.toStationOpt
    have hz : gap (w.H .inner) (a.spot t) = 0 := by
      rw [spot, h.focus_eq]
      exact ho.mark_gap t
    exact ((gap_periodic (ho.horPeriodic _)).int_mul n _).trans hz
  exact hm.ev.mono fun _ hy g => hy.data g

theorem mist (t) : a.ice.data =ᶠ[𝓝 (a.spot t)] (F.settings a.i).base.data :=
  (h.still t).mono fun _ he => he a.lab

end Air

section
variable (a) (p) (u : Reel IdS)

abbrev bend (z : ℝ) := a.lab + z • decode u
abbrev turn (z : ℝ) := a.v + z • a.d.read u
abbrev Mix (F : Factory) := ℝ → ℝ → Slots F.c

def edit (S : Mix F) : Sheet F :=
  ⟨a.ice, a.bend u, a.turn u, S, fun z => (a.line u z).wave, p.loop⟩

/-- A good edit, around time t. Use exactly this variation of metric,
rates and coefficient wave; use slots solving the plot ODE, thus also
getting the desired variation of the field at center parameter zero. -/
abbrev Edited (S : Mix F) (t : ℝ) :=
  (a.edit p u S).Varies t (a.note p.loop) (a.dnote p.loop u)

theorem turn_zero : a.turn u 0 = a.v := by simp [turn]
theorem bend_zero : a.bend u 0 = a.lab := by simp [bend]

theorem turn_reg (k z) : CAt k (a.turn u) z :=
  contDiffAt_const.add ((here k z).smul contDiffAt_const)

end

variable {u : Reel IdS}

theorem Audition.bend_reg (h : a.Audition) (hu : F.studio.X.Has u)
    (y) : CAt F.t (Function.uncurry (a.bend u)) y :=
  ((here F.t y).p2.thenPost (h.work.cAt_decode le_rfl (by bill F) _)).add
    ((here F.t y).p1.smul
      ((here F.t y).p2.thenPost (hu.cAt_decode le_rfl (by bill F) _)))

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Run.bend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {x dx y dy} (hf : Run 0 f x dx) (hg : Run 0 g y dy) :
    Run 0 (fun z => f z + z • g z) x (dx + y) := by
  refine ⟨by simp [hf.eq], ?_⟩
  simpa only [zero_smul, one_smul, zero_add, hg.eq] using
    hf.der.fun_add ((hasDerivAt_id' (0:ℝ)).fun_smul hg.der)

/-- Variation through any position curve with the right slot and rate variations. -/
abbrev Positioned (a : Take F) (u : Reel IdS) (t : ℝ) (f : ℝ → F.Position) :=
  Run 0 f (a.place t) (a.dplace u t)

theorem Audition.position (h : a.Audition) {t : ℝ} {s : ℝ → Slots F.c} {v : ℝ → Rates}
    (hs : Run 0 s (a.slots t) (a.dslots u t)) (hv : Run 0 v a.v (a.d.read u))
    {H : TenF} (hH : DifferentiableAt ℝ H (a.spot t)) (eH : H (a.spot t) = decode u (a.spot t)) :
    a.Positioned u t (fun z => ((a.lab + z • H) (address t (s z)), s z, v z)) := by
  have hp : Run 0 (fun z => address t (s z)) (a.spot t) (a.dspot u t) :=
    hs.map ((((CAt.const t).join (here _ _)).thenPost (address_reg t (h.valid t))).diff le_top)
  have dg : DifferentiableAt ℝ a.lab (a.spot t) := (h.usable t).reg.diff (by bill F)
  have h₁ := (hp.map dg).bend (hp.map hH)
  rw [add_comm _ (H _), eH] at h₁
  exact h₁.pair (hs.pair hv)

theorem Positioned.shape {y : X 4} {f} (hf : a.Positioned u (y 0) f)
    (h : a.Audition) {q} (hq : Playlist ⊤ q) :
    Run 0 (fun z => F.shape q y (f z)) (a.note q y) (a.dnote q u y) :=
  hf.map ((((CAt.const y).join (here _ _)).thenPost
    (Factory.Seat.reg (x := (y, _)) (h.seat _) hq)).diff (by bill F))

private theorem Audition.edited (h : a.Audition) (hu : F.studio.X.Has u)
    {S : Mix F} {t} (hp : (a.edit p u S).Plays (0, t))
    (reset : ∀ᶠ r in 𝓝 t, Run 0 (fun z => S z r) (a.slots r) (a.dslots u r)) :
    a.Edited p u S t := by
  filter_upwards [(time_lens (0, t)).eventually hp.near, reset] with r hp hr
  refine ⟨hp, ?_⟩
  rintro y rfl
  refine ⟨(h.rolls.dnote (F.actor.has hu).const p cv_const).reg.lower (by bill F), ?_⟩
  exact (h.position hr (.line ..)
    ((hu.cAt_decode le_rfl (by bill F) _).diff (by bill F)) rfl).shape h p.song.plays

namespace Air
variable (h : a.Air p w) (hu : F.studio.X.Has u)
include h hu

/-- The coefficients from our plot match what's needed *as germs*,
without having to worry about the feedback actuators: they are off
in a whole neighborhood of the focus. -/
private theorem wave_line (t) :
    ∀ᶠ y in 𝓝 (a.spot t), ∀ z, (a.line u z).Plays →
      (a.line u z).wave y = a.ice.eWave (a.bend u z) y := by
  have hu' : F.studio.X₀.Has u := hu.lower (by bill F) (by bill F)
  filter_upwards [h.focus_near t, h.mist t, h.still t] with y hy he hm z hz
  have b : (a.line u z).ice.data y = a.ice.data y := (hm _).trans he.symm
  rw [hz.wave_eq hy, h.plays.line_lab hu']
  unfold bend Frozen.eWave Frozen.input
  rw [b]

/-- Replay a linearized slot variation, to make a genuine sheet. -/
theorem edits (t) : ∃ S, a.Edited p u S t := by
  -- Integrate. Our linearized slots are the canonical response.
  let k := 5 * F.c.D
  have hr := replay_local (k := (k : ℕ)) (s := a.slots) (ds := a.dslots u)
    (t := t) (f := fun _ => a.ice) (g := a.bend u) (v := a.turn u)
    (by unfold k; bill F)
    (by rw [turn_zero, bend_zero]; exact (h.usable t).of_le (by bill F))
    ((here _ _).p2.thenPost ((h.usable t).data.lower (by unfold k; bill F)))
    ((h.bend_reg hu _).lower (by unfold k; bill F))
    (a.turn_reg u _ _)
    (by rw [turn_zero, bend_zero]; exact Eventually.of_forall h.normal.deriv)
    (Eventually.of_forall (h.response (F.actor.has hu)).deriv)
  extract_lets S at hr
  clear_value S
  obtain ⟨rs, hs, reset⟩ := hr
  -- So the focus moves continuously, starting at the actual one.
  let o : BT := (0, t)
  let loc := (a.edit p u S).loc
  have loc_reg : CAt k loc o :=
    ((here _ _).p2.join rs).thenPost ((address_reg _ hs.self_of_nhds.1.valid).lower le_top)
  have loc₀ : loc o = a.spot t := congrArg (address t) reset.self_of_nhds.1
  have tend : Tendsto loc (𝓝 o) (𝓝 (a.spot t)) := loc₀ ▸ loc_reg.continuousAt
  -- Apply Audition.edited (identifies the field variation).
  -- Check all the Score hypotheses, leaving the germ condition for last.
  refine ⟨S, h.edited hu ?_ (reset.mono fun _ h => ⟨h.1, h.2⟩)⟩
  refine {
    close := ?_
    clock := F.pos
    exactness := ?_
    cue := (p.song.plays.lower le_top).cue _
    rate := a.turn_reg u _ _
    slots := rs
    amp := .const _
    metric := ((here _ _).p1.join loc_reg).thenPost ((h.bend_reg hu _).lower (by unfold k; bill F))
    coeff := fun _ => (h.wave_joint hu _).lower (by bill F) }
  · change |(a.turn u 0).s - F.r| < 2
    rw [turn_zero]
    exact h.close
  have hu' : F.studio.X₀.Has u := hu.lower (by bill F) (by bill F)
  filter_upwards [hs, tend.eventually (eventually_eventually_nhds.mpr (h.wave_line hu t)),
    (show Tendsto Prod.fst (𝓝 o) (𝓝 0) from continuous_fst.continuousAt).eventually
      (h.plays.line_play hu')]
    with y hy hw ha
  exact (a.edit p u S).exactness y hy.1 hy.2 (a.ice_z _)
    (hw.mono fun _ e => e _ ha) (ha.wave_space _)

end Air

abbrev trem (a : Take F) (p : Line) (u : Reel IdS) := encode (a.dnote p.loop u)

/-- Para part of the formal wave variation. We'll represent it as
the variation of the chord through *any* good edit. -/
def harmonic (a : Take F) (p : Line) (u : Reel IdS) :=
  a.d.W (a.trem p u) - a.modulation u (a.d.S p) - F.band.tap (duo (a.trem p u) 0)

theorem Edited.harmonic {S t} (e : a.Edited p u S t)
    (h : a.Audition) (hu : F.studio.X.Has u) :
    a.harmonic p u t = (a.edit p u S).variation (0, t) := by
  have low := F.studio.low.has hu
  have hd : (Fbox _ 5).Slope (fun z => (a.edit p u S).tone (z, t)) (F.dCoeff a.x (0, u) t) 0 :=
    (Room.time _ _ _ t).slope (h.plays.coeff_slope low)
  have tone : (a.edit p u S).tone (0, t) = a.d.aPath t := by
    change slice (a.line u 0).wave t = _
    rw [line_zero]
    rfl
  have wt : a.d.W (a.trem p u) t = _ := h.wave_encode (h.dscene p (F.actor.has hu))
    (h.trace_dS p (F.actor.has hu)).toClear t
  have cf : duo (a.d.S p) t = capture (a.note p.loop) t := congrFun (h.duo p) _
  rw [e.variation hd, tone, ← cf, Take.harmonic, Pi.sub_apply, Pi.sub_apply,
    sub_right_comm, wt, add_sub_cancel_right]
  rfl

namespace Air
variable (h : a.Air p w)
include h

theorem harmonic (hu : F.studio.X.Has u) :
    (F.band.forcesAt F.studio.high).Has (a.d.W (a.trem p u) - a.modulation u (a.d.S p)) := by
  have ht : F.band.Clear (a.trem p u) := (h.trace_dS p (F.actor.has hu)).toClear
  refine Room.has_cycle F.pos ((h.drum.comp.wave.has ht.has).sub
    ((h.plays.mod_lin (F.studio.low.has hu)).has (h.toAudition.clear p).has)).per ?_
  have hc : (Wave.Acc IdS).ContOn F.highPS (a.harmonic p u) univ := by
    refine Room.slope_cont (fun t => ?_)
    obtain ⟨S, e⟩ := h.edits hu t
    obtain ⟨v, d⟩ := e.plays.variation_slope
    exact ⟨_, d.congr
      (e.near.mono fun _ e => (Edited.harmonic e h.toAudition hu).symm) rfl⟩
  have hd := (F.band.tap_lin (by norm_num) F.highPS).has ((Band.base_duo ht.has).slice 0)
  have c := hc.add hd.cont
  exact (c.congr fun _ _ => (sub_add_cancel _ _).symm).lower (by bill F)

/-- The cusp compatibility for control follows. -/
theorem formal : a.d.Formal (F.dS a.x p) where
  toGain := h.master.album.gain h.master.ready.toLive
  Llin := F.actor.trans (h.dS p)
  traceL _ hu := (h.trace_dS p (F.actor.has hu)).lower (by bill F)
  highD _ hu := ((h.master.high_part hu).sub (h.harmonic hu)).congr
    (sub_sub_sub_cancel_right _ _ _)

end Take.Air
end Render

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job.Sunup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Kiln.Coupler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.PtZone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat

/-!
# Precision compatibility in insertion

First, reductions respect brushes on single marker panels (cf.
`Kiln.Spool.growRel`). Thus our washed marker rigs, which come from
the smaller-length catalog, have tone the sensor-prescribed reduction.
This propagates to wires with sufficiently long marker readings,
via detector injection point-by-point.

Thus the assembled scan has the desired compatibility at all twists
(by testing high). In particular it gives an urn, with all wide data
inherited from the yard (`Snow`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Log SharedCat Short _root_.CategoryTheory CategoryTheory

variable {R : Realization} [R.World]
variable {α β I : Type} {b : Budget α}
    {B : α → AxBlock ℝ I}

lemma Rig.LSM.tone
    {s : Sonde R b B} {m} {h : m ≤ s.n}
    {X Y : Seen R b B} {x : Rig (saw R b B) X} {y : Rig (saw R b B) Y} {f}
    (k : x.LSM y f) {d : s.Drop h X} {e : s.Drop h Y}
    (sq : d.Square e f) (hy : y.Tone e) :
    x.Tone d := by
  have := k.split
  exact hy.of_mono k.lift sq ((Pi.mono_iff f).mp inferInstance _)

variable [Finite I] [LinearOrder I] {V : Set I}

namespace Kiln

open Spool

private lemma redRel
    {p : Nat.Primes} (S : Sense R p I) {m} (h : m ≤ S.n)
    {ps : List (Cut (STw p I))}
    (rp : Reg S ps) (rq : Reg (S.withN m) ps)
    {z} (s : Spool V ps z) {x y} (f : Brush V x y) (d d') :
    ((S.red h x).qslot d).NatRel ((S.red h y).qslot d')
      (signal S f ps) (signal (S.withN m) f ps) := by
  refine Txn.natRel_pt (.id _) (rq.pm _).toIsWeak
    (rp.pm _).spannedHigh (rp.pm _).spannedHigh ?_
  intro v
  symm
  refine Pt.eq_of_le ?_ rfl
  erw [signal,signal,Sat.ap_nat,Sat.ap_nat]
  exact S.pt_eval_red_le h (rp x) d d' s.wf (s.restr _) (s.restr _)
    (f.avail.ready _) (f.avail.ready _) (s.brush f) (s.brush f)
    (fun _ _ => rfl) (silent_fee ..) (silent_fee ..) le_rfl v

end Kiln

section

variable (s : Sonde R b B) {m} (h : m ≤ s.n)
    {P : Panel b I} (hp : P.Safe)
    (w : α → Wrd I)

namespace Sonde

abbrev wireDrop (D) : s.Drop h (seat R B w D .nil) :=
  (s.sense.red h (w s.i)).app (plate s D)

include hp in
lemma panel_descends (x : Wrd I) :
    (s.sense.red h x).Descends (P.on s) (P.on s) :=
  s.sense.red_descends h x (hp.regular R B s x) (hp.regular R B (s.power m) x)

abbrev deskDrop (hp : P.Safe) (w : α → Wrd I) (D) :
    s.Drop h (seat R B w D P) :=
  ((s.sense.red h (w s.i)).qslot (s.panel_descends h hp _)).app (plate s D)

lemma desk_square {D} (k : Step R B D .nil D P) :
    (s.wireDrop h w D).Square (s.deskDrop h hp w D) (k.arrow w) := by
  unfold Drop.Square Step.arrow
  erw [QSlot.Step.arrow_peek,QSlot.Step.arrow_peek]
  exact without_expected_type
    (s.sense.red h _).natRel_π (s.panel_descends h hp (w s.i)) (plate s D)

open Kiln in
private lemma spool_square {v}
    (a : OpenOn R B P V)
    {z} (k : Spool V (P.on s) z)
    (f : BrushAll V w v) (D) :
    (s.deskDrop h hp w D).Square (s.deskDrop h hp v D) (a.arrow f D) :=
  without_expected_type redRel s.sense h (hp.regular R B s)
    (hp.regular R B (s.power m)) k (f s.i)
    (s.panel_descends h hp _) (s.panel_descends h hp _) (plate s D)

lemma beacon_square {w v : α → Wrd I} {x t}
    (a : OpenOn R B (.beacon x t) {x}) (f : BrushAll {x} w v) (D) :
    (s.deskDrop h (Panel.safe_beacon x t) w D).Square
      (s.deskDrop h (Panel.safe_beacon x t) v D) (a.arrow f D) :=
  s.spool_square h _ w a (Kiln.Spool.beacon x t) f D

end Sonde

lemma Urn.desk_tone {w} (u : Urn R b B w) (D) :
    (u.rig hp D).Tone (s.deskDrop h hp w D) :=
  without_expected_type ((u.red s h).panel P (u.reg hp) (s.panel_descends h hp _)).tone D

end

namespace Factor
open ShelfSpot

variable {M : ModelPlan} {n : ℕ∞}
    (C : Catalog R M n) (j : Job R M n b I (.ordinary R))
    (s : Sonde R b j.B) {m} (h : m ≤ s.n)
    {D E : OTb b I}

namespace Job

abbrev drop (D) : s.Drop h (j.p (wire D)) :=
  s.wireDrop h j.P D

abbrev markDrop (D t) : s.Drop h (j.p (mark j.x D t)) :=
  s.deskDrop h (j.safe t) j.P D

lemma drop_wire (l : D ≤ E) :
    (j.drop s h D).Square (j.drop s h E) (j.p.hop (wi l)) := by
  erw [← j.wire_hop l]
  exact without_expected_type (s.sense.red h (j.P s.i)).naturality ((plate s).monotone l)

lemma drop_mark (D t) :
    (j.drop s h D).Square (j.markDrop s h D t) (j.p.hop (rd ..)) :=
  s.desk_square h (j.safe t) j.P (.sub (List.nil_subset _))

lemma pm_tone (D t) :
    (j.pm C D t).Tone (j.markDrop s h D t) :=
  ((j.reads t).lIso_washRig j.pop (j.slot₀ C t) D).lsm.tone
    (s.beacon_square h (j.reads t) (fun i => (j.pop i).hom) D)
    ((j.pale C).desk_tone s h (j.safe t) D)

variable {C j}

lemma Course.Sharp.tone {p : j.Course C} {d : j.Wide D} {u}
    (k : p.Sharp d u) :
    u.Tone (j.drop s h D) := by
  obtain ⟨t,l,m⟩ := d.read_one (s.power m)
  exact (j.pm_tone C s h D t).of_mono (k.read l) (j.drop_mark ..) m

abbrev Disc (j : Job R M n b I (.ordinary R)) := Urn R b j.B j.P

abbrev Disc.dot (X : j.Disc) (D) : j.Spindle D := X.scan.rig D

structure Snow (C : Catalog R M n) {j : Job R M n b I (.ordinary R)} (X : j.Disc) : Prop where
  course : j.Course C
  frame : X.Frame j.margin
  sharp {D : OTb b I} (d : j.Wide D) : course.Sharp d (X.dot D)

open Filter

lemma Course.snow (p : j.Course C) :
    ∃ X : j.Disc, Snow C X := by
  obtain ⟨Y,T,a,l⟩ := p.scan
  have e {D} (d : j.Wide D) : p.Sharp d (T.rig D) := a.matchDots _ d
  refine ⟨⟨Y,T,⟨_,l⟩,?_⟩,p,l,e⟩
  intro s _ h
  exact .of_tone (j.tail.high.mono fun _ d => (e d).tone s h)

namespace Snow
variable {X : j.Disc} (x : Snow C X)
include x

lemma repr (d : j.Wide D) : (X.dot D).Represented :=
  X.scan.repr (x.frame.conc d)

lemma pull (q : β → α) :
    ∃ Y : (j.pull q).Disc, Snow C Y ∧ X.Pulls q .rfl Y :=
  let ⟨_,y⟩ := (x.course.pull q).snow
  ⟨_,y,.of_high (j.tail.high.mono fun _ d => y.frame.conc (d.pull q))
    (j.tail.high.mono fun _ d => Rig.LIso.same_trans
      ((x.sharp d).pull (x.repr d) q) (Rig.LIso.symm (y.sharp (d.pull q))))⟩

lemma tints {t : Span b.u} (l : Slate j.c t.val) :
    X.Tints (j.pale C) (j.safe t) j.pop := by
  apply Urn.Tints.of_high (j.reads t)
  have hi : ∀ᶠ D in (Dial.ord b I).rays.high, j.Wide (j.before D t) :=
    ((Dial.ord b I).rays.high_shift (-(iarch j.x t).val)).eventually j.tail.high
  filter_upwards [(X.slot Panel.safe_nil).lse_step_high (X.slot (j.safe t)), hi] with D m w
  have h : (X.dot D).LSE (X.rig (j.safe t) D) (j.p.hop (rd ..)) :=
    m (.sub (List.nil_subset _))
  exact ((j.reads t).lIso_washRig j.pop (j.slot₀ C t) D).replace
    (((x.sharp w.now).read_lse l w).targets h) (Rig.lIso_refl _)

end Snow
end Job
end Factor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

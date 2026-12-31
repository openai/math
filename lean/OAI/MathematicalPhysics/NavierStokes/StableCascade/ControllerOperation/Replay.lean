module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ControllerOperation.Catalog
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Recut
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Season
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposureLaw
import OAI.Analysis.AsymptoticField.Entropy.Basic


open OAI.Analysis.AsymptoticField.Entropy OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-!
## Carrying replica arrays

The passenger induction. One replica per setting, all taken
through exposures of actual films. We keep:
* qualifications for playing calls (`Seat`);
* the capsule spatiality needed for Pan Warrant billing;
* joint NI to pack (and count final tests across the Reel);
* sheet locality;
* a stamp: the assembled array is entered in the catalog.
-/

namespace StableCascade.ControllerOperation.Catalog
open Analysis.AsymptoticField RegularStages CapsuleExposure CascadeTransport ChronologicalExpansion
open Almanac Function Set
open ResponseSwitch (app)

-- For catalogue index Fintype.
set_option synthInstance.maxSize 1024

section
wvariable Activation.Screens Tests.Instrument FrameRegistration.Ops AmbientField.StageMaps Express Fleet
  Gates WakeConstruction.Palette Activation.Engine PortObservation.Op

structure Posted (b : Book) {d} (x : Mail b d) : Prop where
  seat (s) : Seat b.hall b.crew s (x s).val
  publish (s j) : Journal (dget (x s) j)
  same (s t j) : app s (sheet j) = app t (sheet j) → dget (x s) j = dget (x t) j

/-- Passenger induction invariant on film-index × setting. `ni` is joint;
`stamp` certifies a **whole** array in the ledger at each index. -/
structure Stamped (S : Set ReelId) (b : Book) {d} (C : Set (Manifest b d))
    (x : ReelId → Mail b d) : Prop where
  posted {i} : i ∈ S → Posted b (x i)
  ni : NearlyInternalOn (uncurry x) (S ×ˢ univ)
  stamp {i} : i ∈ S → fill (x i) ∈ C

variable {b : Book} {m : Mode} {S : Set ReelId} {l : Roll}

/-! ### Embarkation. -/

lemma canMint [Bid] (b : Book) {f} (v : Valid m f) : CanMint b f.mintIn :=
  fun _ => Bid.mint.mpr (Bid.mint.mp v.mintL.ok)

section
wvariable Running AmbientField.Glints Credit Bid Publisher Medley

lemma embark (e : Reel m S l) (b) :
    Stamped S b (leaves b) (fun i => reduced b (l i).mintIn) where
  posted {i} hi := by
    have v := e.valid hi
    have atMint (s : Setting b.bank) :
        (Gates.mint b.hall b.crew s).At (l i).mintIn (reduced b (l i).mintIn s) :=
      ⟨canMint b v s, rfl⟩
    have vf := AmbientField.Glints.velvet v.fog
    refine ⟨fun s => aboard (atMint s) (polish v vf), fun s => ?_, ?_⟩
    · exact Publisher.mint (x := (l i).exit) (atMint s) ⟨_, v.exit⟩
        (AmbientField.Glints.mist v.fog)
    · intro s t j eq
      exact Prod.ext_iff.mpr (Medley.mint j (atMint s) (atMint t) eq)
  ni := by
    have n := ni_wax.after (e.ni minus_offer)
    have n' := n.comp (S := S ×ˢ (univ : Set (Setting b.bank))) NearlyInternalOn.id.fst fun _ h => h.1
    have h := (ni_reduced b).comp (n'.prod NearlyInternalOn.id.snd)
      (fun _ h => ⟨canMint b (e.valid h.1), h.2⟩)
    exact h
  stamp {i} hi := ⟨_, ⟨⟨minusView (l i), e.shelf hi, rfl⟩,
    canMint b (e.valid hi)⟩, rfl⟩

end

/-! ### One leg -/

variable {k : Leg} {C : Set (Manifest b (embarks k))} {x : ReelId → Mail b (embarks k)}

wvariable FleetLaw ExpressLaw

lemma Stamped.fee (h : Stamped S b C x) (e : Reel m S l) {i} (hi : i ∈ S) (s) :
    (ride k b.crew).Ok (((l i).outside k).val, (x i s).val) :=
  ((h.posted hi).seat s).ok (fare _) ((e.valid hi).gate _)

abbrev send (b) (k : Leg) (f : Film) (x : Mail b (embarks k)) : Mail b (lands k) :=
  fun s => (ride k b.crew).run ⦗f.outside k, x s⦘

wvariable Running Seasons

lemma Stamped.move (h : Stamped S b C x) (e : Reel m S l) (r : rides k b.crew) :
    Stamped S b (crosses k b C) (fun i => send b k (l i) (x i)) := by
  let y i := send b k (l i) (x i)
  have n : NearlyInternalOn (uncurry y) (S ×ˢ univ) := by
    have a := e.ni (air_offer k)
    have p := Asymptotic.NIOn.playPair
      (a.comp NearlyInternalOn.id.fst (S := S ×ˢ (univ : Set (Setting b.bank)))
      fun _ h => h.1) h.ni
    have fareNI := ((fare k).reg b.crew).ni_run.comp p (fun _ hi => h.fee e hi.1 _)
    exact fareNI
  have warrant {i} (hi : i ∈ S) :
      ∃ w, ∀ s j, Haul w (Locator.pick (route k) b.crew j)
        (dget (x i s) j) (dget (y i s) j) := by
    obtain ⟨w, t⟩ := (Seasons.issued (e.valid hi) k).roster (.inl (by simp [Book.crew])) r
    exact ⟨w, fun s j => t _ j ((h.posted hi).publish s j)⟩
  refine (⟨?_, n, ?_⟩ : Stamped _ _ _ y)
  · intro i hi
    obtain ⟨_, t⟩ := warrant hi
    have g := (e.valid hi).gate k
    exact {
      seat s := ((h.posted hi).seat s).ride (fare k) g
      publish s j := (t s j).arr
      same s u j eq := ((fare k).acts (a := (l i).outside k) g b.crew).same j
        ((h.posted hi).same s u j eq)
    }
  · intro i hi
    obtain ⟨w, t⟩ := warrant hi
    refine ⟨_, h.stamp hi, w, Ultra.pair_induction ?_⟩
    intro s j
    unfold roster
    rw [dget_fill (ni_section h.ni hi), dget_fill (ni_section n hi), (projections ..).2]
    exact t ..

end

/-! ### The test at arrival -/

section
wvariable Gates

variable {b : Book} {x : Dot (Record3 b.hall).X} {y : Mail b (CapsuleExposure.landing b.hall)}

structure Cleared (b : Book) (x : Dot (Record3 b.hall).X)
    (y : Mail b (CapsuleExposure.landing b.hall)) :
    Prop where
  survey (s) : (Gates.survey b.hall b.crew).Ok (x.l.val, x.r.l.val, (y s).val)
  color (s) : TrueColor b.crew s (listen b x (y s)).val
  clear (s) : b.Clear x.l x.r.r (listen b x (y s))

lemma cleared [Credit] [Bid] (w : Mute _ x.l.val) (f : Faint x.r.l.val)
    (p : Faint x.r.r.val) (h : Posted b y) :
    Cleared b x y := by
  have sv (s) : (Gates.survey b.hall b.crew).Ok (x.l.val, x.r.l.val, (y s).val) :=
    Bid.survey.mpr ⟨w, f, (h.seat s).cap⟩
  have serves : Serves b.hall b.crew := by cases b <;> decide
  have color (s) : TrueColor b.crew s (listen b x (y s)).val :=
    Credit.survey (sv s) serves (by cases b <;> decide) (h.seat s)
  exact ⟨sv, color, fun s => ⟨w, p, s, color s⟩⟩

lemma Cleared.allowed (c : Cleared b x y) (n : NearlyInternal y) : Allowed b (x, fill y) := by
  intro s
  dsimp only
  rw [slice_fill n]
  exact ⟨c.survey s, c.clear s⟩

wvariable Medley Legacy Bid CapsuleExposure.Regular

lemma Cleared.pass (c : Cleared b x y) (h : Posted b y) (n : NearlyInternal y) (s) :
    (bank b).Pass s (mark b (x, fill y)) ↔
      ∀ r, Private.test b x.l x.r.r (listen b x (y s)) r = 0 := by
  have loc : Probe.Local (bank b) (score b (x, fill y)) := by
    intro s t r eq
    dsimp only [score]
    rw [slice_fill n]
    apply Medley.locality b (c.clear s) (c.clear t)
    intro j hj
    have e := h.same s t j (hj.symm ▸ eq)
    obtain ⟨w, f, _⟩ := Bid.survey.mp (c.survey s)
    exact Prod.ext_iff.mp ((Legacy.survey b.crew (w := x.l) (g := x.r.l) w f).same j e)
  rw [mark, Probe.zero (bank b) (ni_score_at (c.allowed n)) loc]
  dsimp only [score]
  rw [slice_fill n]

end

section
wvariable Locator Gates Private

/-- Some short list (of eligible ledger-tests all passed by `s`)
suffices to trigger `result`. -/
def Enough (b : Book) (s : Setting b.bank) (result : Setting b.bank → Prop) : Prop :=
  ∃ T, LowBits testBill T .count ∧ T ⊆ ledger b ∧
    (∀ t ∈ T, (bank b).Pass s t) ∧
    ∀ s', (∀ t ∈ T, (bank b).Pass s' t) → result s'

wvariable Activation.Screens

open ResponseSwitch (Phase)

abbrev window (f : Film) : (a : Phase) → Dot (Record3 a).X
  | .late => record3 (minusView f)
  | .early => mainView f

abbrev tags (m : Mode) : (a : Phase) → Tags a
  | .late => m.minus
  | .early => m.main

abbrev cup (f : Film) : (a : Phase) → Dot (Cup a).X
  | .late => f.cup
  | .early => f.cup2

/-- The replaced cargo is legal to survey, and the retagged call at the flash works. -/
structure Opened (b : Book) (m : Mode) (f : Film) (s : Setting b.bank)
    (y : Dot (Batch (CapsuleExposure.landing b.hall) b.crew).X) : Prop where
  survey : let x := window f b.hall
    (Gates.survey b.hall b.crew).Ok (x.l.val, x.r.l.val, y.val)
  flash : let x := window f b.hall
    (Gates.flash b.hall (b.retag (tags m _) s)).At ⦗x.l, b.pour (cup f _) (listen b x y)⦘ x.r.r

wvariable Running Credit Bid CapsuleExposure.Regular Medley Legacy

/-- Can trigger the replacements by short GS test list.

Use the local costs at the arrival display, sheet by sheet.
They are evaluated on arrivals that may span film-pairs; for
this step we only need the *last* film in each pair. `listened`:
the surveys at incumbent setting are what's actually recorded in
that film (including velocities). This ensures the tests pass
at incumbent. `h` and display shelf memberships ensure all the
tests are in the ledger. `few` and joint near-internality give a
short enough list. -/
lemma Stamped.finish {m S r b y} (h : Stamped S b (arrives b) y)
    (e : Reel m S r) (few : LowBits testBill S .count) (both : b.hall = .early → Both S r)
    (s : Setting b.bank) (listened : ∀ i ∈ S,
      listen b (window (r i) b.hall) (y i s) = b.take (cup (r i) b.hall)) :
    Enough b s (fun t => ∀ i ∈ S, Opened b m (r i) t (y i t)) := by
  have wn (a) : NearlyInternalOn (fun i => window (r i) a) S := by
    cases a
    · exact ni_record3.after (e.ni minus_offer)
    · exact e.ni main_offer
  have wf {i} (hi : i ∈ S) (a) (main : a = .early → Both S r) :
      window (r i) a ∈ shelf a := by
    cases a
    · exact ⟨minusView _, e.shelf hi, rfl⟩
    · exact main rfl i hi
  have flip {i} (hi : i ∈ S) (a) :
      let x := window (r i) a
      (Gates.flash a (tags m a)).At ⦗x.l, cup (r i) a⦘ x.r.r := by
    cases a
    · exact (e.valid hi).flash
    · exact (e.valid hi).flash2
  have paid {i} (hi : i ∈ S) (a) :
      let x := window (r i) a
      Mute a x.l.val ∧ Faint x.r.l.val ∧ Faint x.r.r.val := by
    cases a
    · obtain ⟨w, f, _⟩ := Bid.survey.mp (e.valid hi).surveyD.ok
      exact ⟨w, f, (Bid.tray.mp (e.valid hi).tray.ok).2⟩
    · obtain ⟨w, f, _⟩ := Bid.survey.mp (e.valid hi).surveyD2.ok
      exact ⟨w, f, (Bid.tray.mp (e.valid hi).tray2.ok).2⟩
  have c {i} (hi : i ∈ S) : Cleared b (window (r i) b.hall) (y i) := by
    obtain ⟨w, f, p⟩ := paid hi b.hall
    exact cleared w f p (h.posted hi)
  have n {i} (hi : i ∈ S) := ni_section h.ni hi
  have ok {i} (hi : i ∈ S) := (c hi).allowed (n hi)
  have ni := (ni_mark b).comp ((wn b.hall).prod (ni_fill h.ni)) (fun _ hi => ok hi)
  refine ⟨_, few.image ni, ?_, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, ⟨⟨wf hi _ both, h.stamp hi⟩, ok hi⟩, rfl⟩
  · rintro _ ⟨i, hi, rfl⟩
    apply ((c hi).pass (h.posted hi) (n hi) s).mpr
    rw [listened i hi]
    exact Medley.zero b (flip hi _)
  · intro t ht i hi
    have z := ((c hi).pass (h.posted hi) (n hi) t).mp (ht _ ⟨i, hi, rfl⟩)
    exact ⟨(c hi).survey t, Medley.replay b (flip hi _) ((c hi).color t) z⟩

end

/-!
## Three routes

Invoices on the film pair(s). At the incumbent setting,
the issue-to-input packet tie confirms this private calculation
exactly matches the on-film survey.
-/

section
wvariable Saved

lemma both_books {s : Setting .early} (h : s = Seeds.early)
    (c : Commission .early) {B D}
    (b : Enough .backup s B) (d : Enough .direct s D) :
    ∃ t, c.Hits t ∧ B t ∧ D t := by
  subst s
  obtain ⟨_, b₁, b₂, b₃, b⟩ := b
  obtain ⟨_, d₁, d₂, d₃, d⟩ := d
  obtain ⟨t, hit, k⟩ := Saved.early c.dials c.target c.fits
    (b₁.union d₁) (Set.union_subset_union b₂ d₂)
    (fun i h => h.elim (b₃ i) (d₃ i))
  exact ⟨t, hit, b t (fun i h => k i (.inl h)), d t (fun i h => k i (.inr h))⟩

end

wvariable Activation.Screens Tests.Instrument FrameRegistration.Ops AmbientField.StageMaps Express Fleet
  Gates WakeConstruction.Palette Activation.Engine PortObservation.Op

variable {m : Mode} {l r : Film}

/-! ### Survey at incumbent setting -/

lemma knownL (v : Valid m l) (w : Valid m r) (e : l.issue.l = r.packet) :
    Edit.check m.late l r = r.surveyL := by
  unfold Edit.check Edit.lands Edit.issued Edit.passed Edit.sent
  erw [v.mintL.2, (ship1_at.mp v.pass).late.2, (ship2_at.mp v.issue).late.2, e,
    (ship0_at.mp w.land).late.2]
  exact w.surveyL.2

lemma knownE (v : Valid m l) (w : Valid m r) (e : l.issue.l = r.packet) :
    Edit.check m.early l r = r.surveyE := by
  unfold Edit.check Edit.lands Edit.issued Edit.passed Edit.sent
  erw [v.mintE.2, (ship1_at.mp v.pass).early.2, (ship2_at.mp v.issue).early.2, e,
    (ship0_at.mp w.land).early.2]
  exact w.surveyE.2

lemma knownD (v : Valid m r) :
    Edit.check2 m.early r = r.surveyE2 := by
  unfold Edit.check2 Edit.lands2 Edit.sent
  erw [v.mintE2.2, (shipM_at.mp v.land2).early.2]
  exact v.surveyE2.2

/-! ### Late bank -/

wvariable Running FleetLaw ExpressLaw Seasons AmbientField.Glints Credit Bid Publisher Medley
variable {S : Set ReelId} {u v : Roll}

lemma issueL (e : Reel m S u) :
    Stamped S .side
      (crosses .issue _ (crosses .sail _ (leaves .side)))
      (fun i s => Edit.issued s (u i)) ∧
    ∀ i ∈ S, ∀ s : Setting .late, Edit.Dispatched s (u i) := by
  have a := embark e .side
  have b := a.move (k := .sail) e (by decide)
  have c := b.move (k := .issue) e (by decide)
  exact ⟨c, fun i h s =>
    ⟨canMint .side (e.valid h) s, a.fee (k := .sail) e h s, b.fee (k := .issue) e h s⟩⟩

variable [CapsuleExposure.Regular] [Legacy] [Seeds] [Saved]

lemma late (sp : Spool m S u v) (h : m.late = Seeds.late) (c : Commission .late) :
    ∃ s, c.Hits s ∧ ∀ i ∈ S, Edit.Final m s (u i) (v i) := by
  have a := (issueL sp.left).1
  have arrive : Stamped S .side (arrives .side) (fun i s => Edit.lands s (u i) (v i)) :=
    a.move (k := .arrive) sp.right (by decide)
  have g := arrive.finish sp.right sp.few (by intro e; contradiction) m.late
    (fun i h => knownL (sp.left.valid h) (sp.right.valid h) (sp.link h))
  obtain ⟨_, few, inc, seed, k⟩ := g
  rw [h] at seed
  obtain ⟨s, hit, j⟩ := Saved.late c.dials c.target c.fits few inc seed
  refine ⟨s, hit, fun i h => ?_⟩
  have paid := k s j i h
  exact
    { send := (issueL sp.right).2 i h s
      enter := ⟨a.fee (k := .arrive) sp.right h s, paid.survey⟩
      flash := paid.flash }

/-! ### Early bank

Through both itineraries, with the two sets of tests grouped to
invoke GS.
-/

lemma early (sp : Spool m S v v) (both : Both S v)
    (h : m.early = Seeds.early) (c : Commission .early) :
    ∃ s, c.Hits s ∧ ∀ i ∈ S, Edit.Preliminary m s (v i) := by
  have e := sp.left

  have ba := embark e .backup
  have bb := ba.move (k := .sail) e (by decide)
  have bc := bb.move (k := .issue) e (by decide)
  have bd : Stamped S .backup (arrives _) (fun i s => Edit.lands s (v i) (v i)) :=
    bc.move (k := .arrive) e (by decide)
  have b := bd.finish e sp.few (fun _ => both) m.early
    (fun _ hi => knownE (e.valid hi) (e.valid hi) (sp.link hi))

  have da := embark e .direct
  have db : Stamped S .direct (arrives _) (fun i s => Edit.lands2 s (v i)) :=
    da.move (k := .toMain) e (by decide)
  have d := db.finish e sp.few (fun _ => both) m.early (fun _ hi => knownD (e.valid hi))

  obtain ⟨s, hit, b, d⟩ := both_books h c b d
  refine ⟨s, hit, fun i hi => ?_⟩
  have vb := e.valid hi
  exact
    { send := ⟨canMint .backup vb s, ba.fee (k := .sail) e hi s, bb.fee (k := .issue) e hi s⟩
      enter := ⟨bc.fee (k := .arrive) e hi s, (b i hi).survey⟩
      flash := (b i hi).flash
      enter2 := ⟨canMint .direct vb s, da.fee (k := .toMain) e hi s, (d i hi).survey⟩
      flash2 := (d i hi).flash }

end StableCascade.ControllerOperation.Catalog

/-! ## Horizontal steps -/

namespace StableCascade.ControllerOperation
open Analysis.AsymptoticField RegularStages CapsuleExposure CascadeTransport
open scoped FastCol

section
variable [p : Params] [Separated p]
wvariable Catalog.Saved Running FleetLaw ExpressLaw Seasons AmbientField.Glints Credit Bid Publisher
  Medley CapsuleExposure.Regular Legacy DeskLaw HookRating

lemma early_play [ResponseSwitch.Stocked] : EarlyPlay where
  replay {m f} t v seed rest fix quiet z nt minus main := by
    obtain ⟨c, onHit⟩ :=
      EarlyCast.commission t v (AmbientField.Glints.velvet v.fog) rest quiet z nt
    obtain ⟨sp, both⟩ := spool_early v rest fix minus main Catalog.bill_pos
    obtain ⟨s, hit, k⟩ := Catalog.early sp both seed c
    obtain ⟨d, ready⟩ := onHit hit

    have slice : Edit.Preliminary m s f := k 0 rfl
    obtain ⟨g, gok, h, h', b, b', echo, meter⟩ := slice.splice v (sp.link (t := 0) rfl) ready

    obtain ⟨a, hf⟩ := slice.send.flows v
    have still : (Edit.update s f).vel = 0 := by
      rw [hf f v rfl, rest, map_zero]
    rw [still, rest] at h'
    rw [still, offered_zero v rest (Running.give m)] at b'
    exact ⟨s, g, _, gok, Prod.ext h h', Prod.ext b b', echo, meter⟩

wvariable ResponseSwitch.Stocked Width.Delayed Width.Poly

lemma late_play : LatePlay where
  replay {m S l r x w} L sp ne base seed knobs allowed := by
    obtain ⟨j, hj⟩ := ne
    have v := sp.right.valid hj
    obtain ⟨c, onHit⟩ :=
      LateCast.commission v (AmbientField.Glints.velvet v.fog) knobs allowed
    obtain ⟨s, hit, k⟩ := Catalog.late sp seed c
    obtain ⟨a, linear⟩ := (k j hj).send.flows v

    refine ⟨s, (Edit.update s (r j)).val, a, ?_⟩
    intro i hi
    have play := sp.right.valid hi
    have center := (base _ hj).2
    have le := (base _ hi).1.trans center.symm
    have ri := (base _ hi).2.trans center.symm
    obtain ⟨d, ready⟩ := onHit hit play ri
    have h := (k i hi).splice play (sp.link hi) ready
    rw [linear _ (sp.left.valid hi) le, linear _ play ri] at h
    exact h

end

public theorem horizontal_early :
    WStep (Catalog.Saved Running FleetLaw ExpressLaw Seasons AmbientField.Glints Credit Bid Publisher
      Medley CapsuleExposure.Regular Legacy DeskLaw HookRating ResponseSwitch.Stocked)
      (: EarlyPlay) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  exact early_play

public theorem horizontal_late :
    WStep (Catalog.Saved Running FleetLaw ExpressLaw Seasons AmbientField.Glints Credit Bid Publisher
      Medley CapsuleExposure.Regular Legacy DeskLaw HookRating
        ResponseSwitch.Stocked Width.Delayed Width.Poly)
      (: LatePlay) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  exact late_play

end StableCascade.ControllerOperation

end

end OAI.MathematicalPhysics.NavierStokes

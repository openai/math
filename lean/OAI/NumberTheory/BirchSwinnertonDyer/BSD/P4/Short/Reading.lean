module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Yarn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Tier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GermRig

/-!
# Yarn readings

On a yarn we read slots by a further quotient slot incorporating the
probes we use on the calculation in question. The further slot must
be safe and armed at the keys, so that the model knows this reading
(via the dry word).
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
open _root_.CategoryTheory CategoryTheory P2 SharedCat Log

variable {α I : Type} {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R}
variable {M : ModelPlan} {n : ℕ∞} (C : Catalog R M n)

/-- The dry word is in the catalog. -/
structure Tuned (_C : Catalog R M n) (b : Budget α) (B : α → AxBlock ℝ I)
    (y : Yarn α I) : Prop where
  ok : M.OK n b B y.dry

variable [Finite I] [LinearOrder I]
variable {C} {b : Budget α}

structure Chamber (V : Set I) (P : Panel b I) : Prop where
  safe : P.Safe
  armed : P.Armed V

variable {P Q U : Panel b I} {V W : Set I}

lemma Chamber.mono (h : Chamber V P) (h' : W ⊆ V) :
    Chamber W P :=
  ⟨h.safe,h.armed.mono h'⟩

lemma Chamber.union (h : Chamber V P) (k : Chamber W P) :
    Chamber (V ∪ W) P :=
  ⟨h.safe,h.armed.union k.armed⟩

namespace Tuned

variable {y : Yarn α I} {B : α → AxBlock ℝ I}
variable (h : Tuned C b B y)


include h in
lemma slot (c : Chamber y.keys P) :
    (C.station b B).Slot P.cuts y.dry :=
  c.safe.slot C h.ok

def rig (c : Chamber y.keys P) (x : OTb b I) :
    Rig (saw R b B) (seat R B y.word x P) :=
  (c.armed.openOn R B).washRig y.wash (h.slot c) x

variable {x z : OTb b I}

lemma lift (c : Chamber y.keys P) (d : Chamber y.keys Q)
    (e : Step R B x P z Q) :
    (h.rig c x).Lift (h.rig d z) (e.arrow y.word) :=
  e.wash_lift _ _ y.wash _ _

/-- Dry-word concentration. Leads to liftable splittings. -/
def Warm (_h : Tuned C b B y) (x : OTb b I) (P : Panel b I) : Prop :=
  (C.station b B).HotSeat y.dry x P

lemma warm_all (hp : P.Safe) (ha : P.Armed Set.univ) : h.Warm x P :=
  hp.warm_all C h.ok ha

lemma represented (c : Chamber y.keys P) (f : h.Warm x P) :
    (h.rig c x).Represented :=
  (c.armed.openOn R B).represented y.wash f

lemma split (c : Chamber y.keys P) (d : Chamber y.keys Q) (e : Chamber y.keys U)
    (s : Stripe x z P Q U)
    (f : h.Warm x P) :
    (h.rig c x).LSM (h.rig d z) ((s.fst R B).arrow y.word) ∧
      (h.rig d z).LSE (h.rig e z) ((s.snd R B).arrow y.word) :=
  s.wash_split _ _ _ y.wash f _ _


end Tuned

/-- Paint a slot by reading a quotient chamber. -/
structure Probe (V : Set I) (P : Panel b I) where
  shield : Panel b I
  chamber : Chamber V shield
  sub : P.cuts ⊆ shield.cuts

def Probe.less (p : Probe V Q) (s : P.cuts ⊆ Q.cuts) :
    Probe V P :=
  ⟨_, p.chamber, List.Subset.trans s p.sub⟩

def Probe.pure (c : Chamber V P) : Probe V P :=
  ⟨_, c, List.Subset.refl _⟩

def Probe.mono (p : Probe V P) (s : W ⊆ V) : Probe W P :=
  ⟨_, p.chamber.mono s, p.sub⟩

namespace Tuned

variable {y : Yarn α I} {B : α → AxBlock ℝ I}
variable (h : Tuned C b B y) {x z : OTb b I}

def paint (p : Probe y.keys P) (x : OTb b I) :
    Paint (seat R B y.word x P) where
  shade := seat R B y.word x p.shield
  read := (Step.sub p.sub).arrow y.word
  rig := h.rig p.chamber x

variable {p : Probe y.keys P} {q : Probe y.keys Q}

lemma covers (e : Step R B x P z Q)
    (f : Step R B x p.shield z q.shield) :
    (h.paint p x).read ≫ f.arrow y.word = e.arrow y.word ≫ (h.paint q z).read :=
  ((Step.sub p.sub).arrow_trans f y.word).trans
    (e.arrow_trans (Step.sub q.sub) _).symm

lemma reads (e : Step R B x P z Q)
    (f : Step R B x p.shield z q.shield) :
    (h.paint p x).Reads (h.paint q z) (e.arrow y.word) :=
  ⟨_, h.lift p.chamber q.chamber f, h.covers e f⟩


lemma less (q : Probe y.keys Q) (s : P.cuts ⊆ Q.cuts) :
    (h.paint (q.less s) x).Clear (h.paint q x) ((Step.sub s).arrow y.word) :=
  ⟨_, (h.paint q x).rig.lIso_refl.lsm,
    (Category.comp_id _).trans ((Step.sub s).arrow_trans (Step.sub q.sub) y.word).symm⟩

lemma paint_pure (c : Chamber y.keys P) (x : OTb b I) :
    h.paint (.pure c) x = Paint.pure (h.rig c x) :=
  congrArg (fun f => Paint.mk _ f (h.rig c x)) (Step.arrow_id _ _)

end Tuned

namespace Net

variable {N : Net b}

structure Reading (s : Audience N) (V : Set I) (ps : N.Ps I) where
  atPt (i : N.Pt) : s i → Probe V (i.see ps)

variable {s : Audience N} {ps qs : N.Ps I}

def Reading.less (q : Reading s V qs) (h : ps ⊆ qs) :
    Reading s V ps :=
  ⟨fun i w => (q.atPt i w).less (List.map_subset _ h)⟩

def Reading.mono (q : Reading s V qs) (h : W ⊆ V) :
    Reading s W qs :=
  ⟨fun i w => (q.atPt i w).mono h⟩

/-- Safe at all vertices. -/
def Secure (N : Net b) (ps : N.Ps I) : Prop :=
  ∀ i : N.Pt, (i.see ps).Safe

variable (R C)

/-- Cells for a fabric. -/
abbrev Fabric.cell (y : N.Fabric I) (B : Walls α I) :=
  Net.cell R B y.pattern


variable {R}

structure Ready (B : Walls α I) (y : N.Fabric I) : Prop where
  tuned : Tuned C b.bump B y.toYarn

variable {C} {B : Walls α I} {y : N.Fabric I} {x z : N.Weft I}

abbrev Fabric.ride (y : N.Fabric I) (e : Ride R B x ps z qs) :
    y.cell R B x ps ⟶ y.cell R B z qs :=
  e.arrow y.pattern

namespace Ready
variable (h : Ready C B y)

include h in
omit [Finite I] [LinearOrder I] in
lemma here (i : N.Pt) : Tuned C i.full (i.pre B) (y.here i) :=
  ⟨h.tuned.ok.reindex i.rr i.lift⟩

include h in
def mural (p : Reading s y.keys ps) (x : N.Weft I) :
    Mural s (y.cell R B x ps) :=
  ⟨fun i w => (h.here i).paint (p.atPt i w) (x i)⟩

variable {p : Reading s y.keys ps} {q : Reading s y.keys qs}

lemma full
    (f : ∀ i w, (h.here i).Warm (x i) (p.atPt i w).shield) :
    (h.mural p x).Full :=
  fun i w => (h.here i).represented (p.atPt i w).chamber (f i w)

lemma full_all (f : ∀ i w, (p.atPt i w).shield.Armed Set.univ) :
    (h.mural p x).Full :=
  h.full (fun i w => (h.here i).warm_all (p.atPt i w).chamber.safe (f i w))


lemma reads (e : Ride R B x ps z qs)
    (f : ∀ i w, Step R (i.pre B) (x i) (p.atPt i w).shield (z i) (q.atPt i w).shield) :
    (h.mural p x).Reads (h.mural q z) (y.ride e) :=
  fun i w => (h.here i).reads (e.atPt i) (f i w)

lemma less (q : Reading s y.keys qs) (sub : ps ⊆ qs) :
    (h.mural (q.less sub) x).Clear (h.mural q x) (y.ride (.sub sub)) :=
  fun i w => (h.here i).less (q.atPt i w) (List.map_subset _ sub)

variable {K : Type} {T : Walls α K}

abbrev look (t : Tier N Φ T B) (p : Reading s y.keys ps) (x : N.Weft I) :
    Lens (scene Φ T s) (t.send.obj (y.cell R B x ps)) :=
  (h.mural p x).lens t

lemma strong_less (t : Tier N Φ T B) (q : Reading s y.keys qs) (sub : ps ⊆ qs) :
    (h.look t (q.less sub) x).Strong (h.look t q x) (t.send.map (y.ride (.sub sub))) :=
  (h.less q sub).lens t

end Ready

end Net
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short

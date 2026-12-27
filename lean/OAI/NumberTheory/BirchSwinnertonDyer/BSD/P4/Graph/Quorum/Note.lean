module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Songbird
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.AdeScalar

/-!
# The notes: extra marks on a reduced pair

Take a quorum and a reduction. Although augmentation will use its
*designated* markings (shape: square), we will also consider arbitrary
other markings on the pre-augmentation complex. These give
arrows on the same reduced complex in lattices-**with-depth** (in seeds)
and in particular in lattices. This will let us treat both the square and
rectangular problems simultaneously. Since we reduced the
complex with muted arrows, nothing needs to be adjusted in the graph
for the new marks.

We also give names to a couple predicates:
* coordinates compatibility at finite places (`Tuned`),
* vanishing of the second cohomology of the complex in a realization
  (`Luck`); this will be used even *before* we have a basis of marks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum

open _root_.CategoryTheory CategoryTheory Limits Depth Rec Landing P3.Vol P3.Paired Nest

variable {B : Basin} {Y : Primary} {ι : Type} [Fintype ι]

def Tuned (Q : Quorum B Y ι) (b : ∀ p : Nat.Primes, Module.Basis ι ℚ_[p] (Y.tangent p)) :
    Prop :=
  ∀ p i, (B.pool.jetJ Y p).col (b p i) = (Q.basis.fin p).col i

variable {Q : Quorum B Y ι} {s : Soundings} {S : Finset Nat.Primes}

namespace Call

variable (h : Q.Call s S)

def color (m : Marking Y) : (wick B).bulb ⟶ h.roc.X.term 1 :=
  (h.paint m).raiseStrong (h.potent_paint m)

private lemma forget_color (m : Marking Y) :
    (SCat.forget _ _).map (h.color m) = h.paint m := rfl

lemma color_cycle {m : Marking Y} (e : Entry S m.E) :
    h.color m ≫ h.roc.d 1 = 0 := by
  apply viaForget
  rw [Functor.map_comp, forget_color, Roc.forget_d, Functor.map_zero]
  exact h.paint_d e (.unit _)

namespace Load

variable {h} (k : h.Load)

/-- First reduce in seeds. -/
def seed (m : Marking Y) : (tune B ι).oil ⟶ k.N.term 1 :=
  ((ballastR B.R).map (h.color m) ≫ k.move.hom 1 :
    (tune B ι).oil.under ⟶ (Seed.raised k.N).term 1)

lemma sprout (m : Marking Y) :
    (Seed.plant B.R.sat).map (k.seed m) =
      (ballastR B.R).map (h.color m) ≫ k.move.hom 1 := rfl

lemma seed_ms (i : ι) :
    k.seed (Q.ms i) = (tune B ι).rack.col i ≫ k.key (tune B ι) := by
  apply (Seed.plant B.R.sat).map_injective
  rw [k.col_key]
  exact (Category.id_comp _).symm

private lemma after_cycle {P : Probe.{0}} [P.Saturated]
    {R : Slots (Seed P)} {a : Pre (Seed.raised R)} {sl : Sleeve R} (r : Reduction a sl)
    {L : Seed P} (b : L ⟶ r.N.term 1) (x : L.under ⟶ a.X.term 1)
    (eq : (Seed.plant P).map b = x ≫ r.move.hom 1) (cx : x ≫ a.d 1 = 0) :
    b ≫ r.root.d 1 2 = 0 := by
  apply (Seed.plant P).map_injective
  erw [Functor.map_comp, Functor.map_zero, eq, Category.assoc, r.plant_d,
    ← r.move.commute_hom, ← Category.assoc, ← Pre.d_eq, cx, zero_comp]

lemma seed_cycle {m : Marking Y} (e : Entry S m.E) :
    k.seed m ≫ k.root.d 1 2 = 0 :=
  after_cycle k _ _ (k.sprout m) <|
    ((ballastR B.R).map_comp ..).symm.trans <|
      (congrArg (ballastR B.R).map (h.color_cycle e)).trans ((ballastR B.R).map_zero ..)

/-- Forgetting depth gives an arrow in lattices. -/
def note (m : Marking Y) : B.R.W.evalA.obj (wick B) ⟶ (k.verse.s 1).pt :=
  (Seed.forget B.R.sat).map (k.seed m)

lemma note_ms (i : ι) :
    (eggs B ι).col i ≫ k.verse.note = k.note (Q.ms i) := by
  rw [note, seed_ms, Functor.map_comp]
  rfl

/-- Closedness on the *rational* model (for example, this can now be
interpreted in its first cohomology; no incoming boundaries). -/
lemma note_toQ_cycle {m : Marking Y} (e : Entry S m.E) :
    (k.note m).toQ ≫ k.K.d 1 2 = 0 :=
  ((rational B.R.sat).map_comp ..).symm.trans <|
    (congrArg (rational B.R.sat).map (k.seed_cycle e)).trans
      ((rational B.R.sat).map_zero ..)

variable {κ : Type} [Fintype κ]

/-- An arbitrary family of marks (rectangular problem). -/
def chorus (ms : κ → Marking Y) : source B κ ⟶ (k.verse.s 1).pt :=
  (eggs B κ).desc (fun i => k.note (ms i))

lemma chorus_col (ms : κ → Marking Y) (i : κ) :
    (eggs B κ).col i ≫ k.chorus ms = k.note (ms i) :=
  (eggs B κ).col_desc ..

variable (p : Nat.Primes)

/-- A relation on realized notes (equivalently, on first cohomology,
when the markings are entered and thus the columns closed). -/
def NoteRel (ms : κ → Marking Y) (a : κ → ℚ_[p]) : Prop :=
  (∑ i, (B.R.W.evalA.obj (wick B)).padicScalars p (a i) ≫ (k.note (ms i)).adic p) = 0

/-- The realized, still muted, reduced complex. -/
abbrev score :=
  ((QForm.realizeFunctor B.R.sat (.finite p)).mapHomologicalComplex _).obj k.K

lemma score_d (i : ℤ) :
    (k.score p).d i (i+1) =
      (k.verse.x.blocks.d k.verse.s i).adic p := by
  erw [k.lyric_d]
  exact Lat.realizeMap_toQ (.finite p) _

lemma score_zero :
    (k.score p).d 0 1 = 0 := by
  erw [score_d, k.verse.padded.d]
  exact (Lat.adicFunctor B.R.sat p).map_zero ..

/-- Vanishing in degree two (in all finite realizations; actually
in one suffices, see later). -/
def Luck : Prop := ∀ p, (k.score p).ExactAt 2

end Load
end Call
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum

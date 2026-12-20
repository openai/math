module
public import OAI.NumberTheory.BSD.RADCOM.C02.Cue
public import OAI.NumberTheory.HeckeWeil.G.Embed

/-!
# Synchronization request on cone webs

`Voice` gives signal points in a web; `note` interprets broadcasts.
A song fits voices together isometrically.

-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

variable {F : Frame}

abbrev Voice (S : Signals F) (W : Web F) := ∀ {A}, S.Var A → W A

variable [Copies F] {S : Signals F} {A : F}
variable {W : Web F} [Lat W] [Blocks W] [Conic W]

/-- Interpretation as point (or "time one"). -/
def note (v : Voice S W) : {A : F} → Broadcast S A → W A
  | _, .var x s _ => dil s (v x)
  | _, .cue m => m.run W 1
  | _, .ten z z' => note v z ⊗ᵍ note v z'

variable {Y : Web F} [Lat Y] [Blocks Y]

/-- Lattice and array preservation. -/
structure Law (e : Emb W Y) : Prop extends Emb.Law e where
  stack {A : F} (I : Slots) (x : I → W A) :
    e (stack I x) = stack I (fun i => e (x i))
  mix {A : F} (I : Slots) (g : I.GLQ) (x : W (F.copy I ▣ A)) :
    e (mix I g x) = mix I g (e x)

namespace Law
variable {e : Emb W Y}

omit [Conic W] in
lemma cue (h : Law e) (m : Cue A) (t : ℝ) : e (m.run W t) = m.run Y t := by
  induction m <;> simp [Cue.run, h.anchor, h.stack, h.mix, e.ten, e.act, *]

lemma note_eq [Conic Y] (h : Law e) {v : Voice S W} {w : Voice S Y}
    (vw : ∀ {A} (x : S.Var A), e (v x) = w x) (z : Broadcast S A) :
    e (note v z) = note w z := by
  induction z <;> simp [note, e.dil, h.cue, e.ten, *]

omit [Conic W] in
lemma trivial (h : Law e) (t : TrivialCenter Y) : TrivialCenter W where
  center x hx := (e.center _).mp (t.center _ ((h.len x).trans hx))

end Law

/-- Cone web with a voice. -/
structure Singer (S : Signals F) where
  W : Web F
  [lat : Lat W]
  [blocks : Blocks W]
  [conic : Conic W]
  v : Voice S W

attribute [instance] Singer.lat Singer.blocks Singer.conic

variable {J : Type}

/-- All singers simultaneously represented. -/
structure Song (s : J → Singer S) extends Singer S where
  [tight : AllTight W]
  play (j : J) : Emb W (s j).W
  law (j) : Law (play j)
  var (j) {A : F} (x : S.Var A) : play j (v x) = (s j).v x

attribute [instance] Song.tight

structure Harmony (s : J → Singer S) : Prop where
  tight (j) {A : F} (x : S.Var A) : Tight ((s j).v x)
  center (j) {A : F} (x : S.Var A) : Center (dev ((s j).v x))
  pair (j k) {A : F} (m : Cue A) (z : Broadcast S A) :
    pair (m.run (s j).W 1) (note (s j).v z) =
    pair (m.run (s k).W 1) (note (s k).v z)

end OAI.NumberTheory.BSD.RADCOM.C02.Sync

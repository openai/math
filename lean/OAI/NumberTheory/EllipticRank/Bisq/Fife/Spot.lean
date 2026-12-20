module
public import OAI.NumberTheory.EllipticRank.Bisq.Fife.Loft
public import OAI.NumberTheory.EllipticRank.Bisq.Fife.Signal
public import OAI.NumberTheory.EllipticRank.Bisq.Balance

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack

/-- Ear-only arrays. Their `play` takes them into piles by repetition,
then uses `plant` as usual. -/
abbrev Spot (z : Archive) [z.Paver] :=
  {x : Ear z.E → Pebble z // Legal x}

namespace Spot

variable [z.Paver] (x y : Spot z)

def grain (i) := (x.val i).val

@[legal] theorem legal_grain : Legal (grain (z := z)) := by unfold grain; legal

def pile : Pile z := ⟨fun i => x.val (listen i), by legal⟩

@[legal] theorem legal_pile : Legal (pile (z := z)) := by unfold pile; legal

def signal : Signal z := fun i => (x.grain i).toRaw

@[legal] theorem legal_signal : Legal (signal (z := z)) := by unfold signal; legal

def shift (p : HPerm (Ear z.E)) : Spot z :=
  ⟨fun i => x.val (p i), by legal⟩

variable [z.Ukulele] [z.PaverOK]

def play (x : Spot z) := x.pile.plant

@[legal] theorem legal_play : Legal (play (z := z)) := by unfold play; legal

theorem act (p : HPerm (Ear z.E)) (h : ∀ i, y.grain (p i) = x.grain i) :
    action z p x.play = y.play :=
  x.pile.perm y.pile (loft p) fun f a => by
    change y.grain (listen _) = x.grain (listen _)
    rw [listen_pair,listen_pair,loft_seen,h]

theorem act_shift (p : HPerm (Ear z.E)) :
    action z p (x.shift p).play = x.play :=
  act _ _ _ fun _ => rfl

theorem d :
    x.play.d y.play ^ 2 = ravg (fun i => (x.grain i).valPt.d (y.grain i).valPt ^ 2) := by
  rw [play, play, Pile.d, ← listen_avg (fun i => (x.grain i).valPt.d (y.grain i).valPt ^ 2)]
  rfl

theorem pair :
    x.play.pair y.play = ravg (fun i => (x.grain i).valPt.pair (y.grain i).valPt) := by
  rw [play, play, Pile.pair]
  exact listen_avg (fun i => (x.grain i).valPt.pair (y.grain i).valPt)

theorem tail (a) :
    x.play.tail y.play a ^ 2 =
      ravg (fun i => (x.grain i).valPt.tail (y.grain i).valPt a ^ 2) := by
  rw [play, play, Pile.tail]
  exact listen_avg (fun i => (x.grain i).valPt.tail (y.grain i).valPt a ^ 2)

omit [z.Paver] [z.Ukulele] [z.PaverOK] in
private theorem reads {t u} (h : z.Z.Reads t u) :
    (t / z.rawDeck.dim).val =ₐ[topS.v] u.val := by
  rw [← size]
  exact z.Z.reads_iff.mp h

theorem profile (a : topS.R) :
    (x.signal.profile y.signal (z.main.G.res a.val)).val =ₐ[topS.v]
      (x.play.tail y.play a ^ 2).val := by
  rw [tail]
  exact reads (Arena.Obj.reads_ravg fun i =>
    (x.grain i).projects.tail2 (y.grain i).projects (by rtrop))

theorem rate :
    (x.signal.rate y.signal).val =ₐ[topS.v] (x.play.d y.play ^ 2).val := by
  rw [d]
  exact reads (Arena.Obj.reads_ravg fun i => (x.grain i).projects.dist2 (y.grain i).projects)

theorem agree (t : topS.Tiny (x.signal.rate y.signal).val) :
    x.play = y.play := by
  rw [← Arena.Pt.d_eq_zero]; rtrop [x.rate y]

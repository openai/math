module
public import OAI.NumberTheory.EllipticRank.Bisq.Fife.Air

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack

namespace Needle

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable (n : Needle z)

open Classical in
/-- Atomic chip performance. Read one dust from one ear.
Use *short* dust here to allow adding many times. -/
def dot (c : Chip z.E) : Pebble z :=
  (n.tune (if Soft (select (ifst c)) then select (ifst c) else silence z.E)).val (isnd c)

@[legal] theorem legal_dot : Legal n.dot := by unfold dot Soft; legal

theorem pure_dot (c t) : z.PureCut ((n.dot c).val.val.cut t) :=
  n.clean ..

theorem box_dot (c) : (n.dot c).val.Box short := by
  unfold dot tune
  apply n.thin
  split
  · assumption
  · rw [Soft,hush]; trop

theorem dot_blank : (n.dot (blank z.E)).val = Dust.null z := by
  unfold dot
  have e : select (ifst (blank z.E)) = silence z.E := by standardize; simp
  simp only [e,ite_self]
  exact n.flake_silence _

def lick (s : SongChip z.E) : Spot z := ⟨fun i => n.dot (s i), by legal⟩

@[legal] theorem legal_lick : Legal n.lick := by unfold lick; legal

def chip (s) := (n.lick s).play

@[legal] theorem legal_chip : Legal n.chip := by unfold chip; legal

theorem box_chip (s) : (n.chip s).box cueBox :=
  (n.lick s).pile.plant_box _ (by decide) fun _ => n.box_dot _

theorem hit_chip (k) (soft : Soft (select k)) : n.chip (hit k) = n.air (select k) := by
  unfold chip air
  congr 1; refine Subtype.ext (funext fun i => ?_)
  change n.dot (hit k i) = _
  rw [dot, show ifst (hit k i) = k by standardize; rfl, ite_eq_left soft,
    show isnd (hit k i) = i by standardize; rfl]

theorem blank_chip : n.chip (opack fun _ => blank z.E) = 0 := by
  have h (i : Ear z.E) : (n.dot (opack (fun _ => blank z.E) i)).val = Dust.null z := by
    rw [show opack (fun _ => blank z.E) i = blank z.E by standardize; rfl, dot_blank]
  exact (n.lick (opack fun _ => blank z.E)).pile.blank fun i => h (listen i)


theorem grain_lick (s i) : (n.lick s).grain i = (n.dot (s i)).val := rfl

theorem act_chip (p s) : action z p (n.chip s) = n.chip (hpush p s) := by
  unfold chip; apply Spot.act
  intro i
  rw [grain_lick,grain_lick, show hpush p s (p i) = s i by standardize; simp]

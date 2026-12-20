module
public import OAI.NumberTheory.EllipticRank.Gate.Bridge.Rise
public import OAI.NumberTheory.EllipticRank.Gate.Song.Gear
public import OAI.NumberTheory.EllipticRank.Gate.Lesson.DPI

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

lemma Player.over {B : Type} {p : t.Packet B} (w : Player r p) :
    Over {w.root} w.note :=
  ⟨w.L, fun _ => by rw [rootsTest_singleton]; exact (w.to_root _).trans (w.to_sym _)⟩

/-- Take either direction at the hinge. -/
def pm {A : Type} [AddCommGroup A] : Bool → A → A
  | true => id
  | false => (- ·)

lemma pm_flip {A : Type} [AddCommGroup A] (b : Bool) (x : A) :
    pm (!b) x = -pm b x := by cases b <;> simp [pm]

lemma pm_apply {A B : Type} [AddCommGroup A] (b : Bool) (f : B → A) (x : B) :
    pm b f x = pm b (f x) := by cases b <;> rfl

lemma pm_sig (j : Bool) {F : t.Frame r} (x : F.Track a) :
    (pm j x).sig = pm j x.sig := by cases j <;> rfl

/-- Signed hinge at two fresh seats of a pile. Bring in a translator
on fresh fuel and bend the second by the translated first. -/
structure Hinge (p : Pile t r a) where
  left : p.Seat
  right : p.Seat
  motor : t.Motor r
  lr : left.root ≠ right.root
  lm : left.root ≠ motor.root
  rm : right.root ≠ motor.root
  plus : Bool

namespace Hinge
variable {p : Pile t r a} (h : Hinge p)

abbrev rods := ({h.left.root} : Finset _) ∪ {h.right.root}
abbrev roots := h.rods ∪ {h.motor.root}

lemma l : h.left.root ∈ h.roots := by simp [roots,rods]
lemma r_mem : h.right.root ∈ h.roots := by simp [roots,rods]
lemma m : h.motor.root ∈ h.roots := by simp [roots]

lemma dlr : Disjoint ({h.left.root} : Finset _) {h.right.root} := by simpa using h.lr
lemma dm : Disjoint h.rods {h.motor.root} := by simp [rods,h.lm.symm,h.rm.symm]

abbrev start := t.clean r h.roots
abbrev τ := h.start.τ

abbrev x := h.left.sing h.l
abbrev y := h.right.sing h.r_mem
abbrev gas := h.motor.sym
abbrev gear : h.start.Gear := ⟨h.motor,L₀_mem _ h.m⟩

def push : h.start.Track a := pm h.plus (h.gear.go h.x)

/-- The moved signal. -/
def z : h.start.Track a := h.y + h.push

/-- The hinge pair. -/
def pair := h.x.pair h.z

lemma z_sig : h.z.sig = h.right.note + pm h.plus (t.pass h.motor a h.left.note) :=
  congrArg (h.right.note + ·) (pm_sig h.plus (h.gear.go h.x))

/-- Excess entropy of second after bending. -/
def gain := h.z.H - p.e

lemma base : h.y.H = p.e := h.right.steady _

lemma push_live {s} (l : h.left.root ∈ s) (m : h.motor.root ∈ s) :
    L₀ s h.push.sig := by
  rw [push,pm_sig]
  have n := pass_live h.motor h.left.tuned (h.left.on l) (L₀_mem _ m)
  rw [funext (fun x => pm_apply h.plus (h.gear.go h.x).sig x)]
  exact Live.map n (pm h.plus)

lemma gain_nn : 0 ≤ h.gain := by
  let s : Finset _ := {h.left.root} ∪ {h.motor.root}
  have d : Disjoint ({h.right.root} : Finset _) s := by simp [s,h.lr.symm,h.rm]
  have u : {h.right.root} ∪ s = h.roots :=
    (Finset.union_assoc ..).symm.trans
      (congrArg (· ∪ {h.motor.root}) (Finset.union_comm ..))
  have i := h.right.over.dpi (h.push_live (by simp [s]) (by simp [s])) d (0 : _ →+ a.Label)
  rw [u,h.right.H] at i
  unfold H₀ at i
  rw [(good_roots ..).H_zero (f := (0 : _ →+ a.Label) ∘ h.right.note) (fun _ _ => rfl),
      (good_roots ..).H_zero (f := (0 : _ →+ a.Label) ∘ (h.right.note + h.push.sig)) (fun _ _ => rfl),
      add_zero] at i
  exact i

end Hinge

/-- Hinge absorption; tests all hinges. -/
def Pile.Steady (p : Pile t r a) (δ : ℝ) :=
  ∀ h : Hinge p, h.gain ≤ δ

lemma Pile.Steady.mono {p : Pile t r a} {d e : ℝ} (h : p.Steady d) (m : d ≤ e) :
    p.Steady e := fun w => (h w).trans m

lemma Pile.Steady.full {p : Pile t r a} (e : p.e = a.vol) : p.Steady 0 :=
  fun w => sub_nonpos.mpr (w.z.cap.trans e.ge)

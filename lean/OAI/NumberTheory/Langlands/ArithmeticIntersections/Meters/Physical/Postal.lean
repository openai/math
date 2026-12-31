module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PoseAlbum

/-!
# Single-letter cards
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Photo Epoch Digit Drawer
open scoped SG _root_.Topology NNReal
open BX

namespace Physical

variable {T : PlaceTower} {p : Nat.Primes} {A B : Lab finiteKit}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}

variable {u : Basis} {d : DialWeight u.single}
variable {l : Look T u.U p} {t : PosReal}

abbrev Card (p : Nat.Primes) (A : Lab finiteKit) :=
  (j : Lantern p) → j.ear.r.Clip (fun _ => A)

namespace Card

def reel (α : Card p A) : Reel p A := fun j _ => α j

abbrev photo (u : Basis) (w) (α : Card p A) := Reel.photo u w α.reel

def pair (α : Card p A) (β : Card p B) : Card p (A.prod B) :=
  fun j => bothClip (α j) (β j)

def push (g : Gate A B) (α : Card p A) : Card p B :=
  fun j => pull (fun _ => g.toEquiv.symm) (α j)

def warm (p : Nat.Primes) (A : Lab finiteKit) (z : ℝ) : Card p A :=
  fun j => j.ear.r.heat (j.m+z)

def Thin (u : Basis) (α : Card p A) :=
  ∀ᶠ j in sky u.U p, j.ear.r.Tame (fun _ => 1) (α j)

lemma Thin.soft {α : Card p A} (h : α.Thin u) (w) :
    (α.photo u w).Soft u.U :=
  Reel.soft (h.mono fun _ h _ => h) _

def Curved (f : lanternFilter p) (α β : Card p A) (r : ℝ) :=
  ∀ᶠ j in f,
    j.ear.r.Curve (fun _ => 1) (α j) (β j) r ∧ j.ear.r.Curve (fun _ => 1) (β j) (α j) r


lemma Curved.meter {α β : Card p A} {r} (e : Curved l.f α β r) (w) :
    Metered (crown d) l.f (α.photo u w) (β.photo u w) (w.val * r) :=
  Reel.Travel.meter _ l.sky (e.mono fun _ h _ => ⟨_,fun _ => rfl,h⟩) _

variable [VerticalSystem]
def sample (i : Name p) : Card p i.D.lab := fun j => pose i j none
def negative (p : Nat.Primes) (x : Reading) (h : ℝ≥0) : Card p x.lab := fun j => shot p x h j none

end Card

open Card

variable [VerticalSystem] (v : Preview (album d T).tailor l t)

abbrev play (w : PosReal) : Play (script T) p (fun A => v.X (u.atlas w A)) := v.P.slot w

structure Postal (w) (x : v.X (u.atlas w A)) (α : Card p A) : Prop where
  thin : α.Thin u
  printed : v.Printed x (α.photo u w)

namespace Postal
variable {v} {w : PosReal} {x x' : v.X (u.atlas w A)} {y : v.X (u.atlas w B)}
variable {α α' : Card p A} {β : Card p B}

lemma score (h : Postal v w x α) (k : Postal v w x' α') {r} (e : Curved l.f α α' r) :
    v.dist _ x x'^2 = t.val * (w.val * r) :=
  h.printed.score k.printed ((e.meter _).spacing l.sky (h.thin.soft _) (k.thin.soft _))

lemma like (h : Postal v w x α) (k : α'.Thin u) (e : Curved l.f α α' 0) :
    Postal v w x α' := by
  have r := (e.meter (d := d) w).spacing l.sky (h.thin.soft _) (k.soft _)
  rw [mul_zero] at r
  exact ⟨k,h.printed.like (k.soft _) r⟩

lemma prod (h : Postal v w x α) (k : Postal v w y β) :
    Postal v w ((play v w).tens x y) (α.pair β) := by
  have b : (α.pair β).Thin u := (h.thin.and k.thin).mono fun _ h => h.1.pair h.2
  refine ⟨b, (h.printed.prod k.printed).gate ?_ (b.soft w)⟩
  refine ⟨_,(counts u).reps_mul w A B,.of_forall fun j =>
    ⟨_,fun _ => rfl, fun _ => ?_⟩⟩
  exact echo_prod _ (α j) (β j) _ fun _ _ _ => rfl

lemma push (h : Postal v w x α) (g : Gate A B) :
    Postal v w ((play v w).push g x) (α.push g) := by
  have b : (α.push g).Thin u := h.thin.mono fun _ h => h.pull _
  refine ⟨b,h.printed.gate ?_ (b.soft w)⟩
  refine ⟨_,(counts u).reps_gate w g,.of_forall fun j =>
    ⟨_,fun _ => rfl, fun _ => ?_⟩⟩
  have e : pull (fun _ => g.toEquiv) (α.push g j) = α j := by
    funext s
    change State.pull _ (State.pull _ _) = _
    rw [← State.pull_comp, Equiv.symm_comp_self, State.pull_id]
  exact (echo_pull _ (α.push g j) _ _ (.refl _) (fun _ _ _ => rfl)).trans (congrArg _ e)


lemma of_reel {a : Reel p A} (h : v.W x (gleam (crown d) t (Reel.photo u w a)))
    (e : ∀ j, a j none = α j) (b : Thin u α) :
    Postal v w x α := by
  refine ⟨b,Preview.printed (v.congr h (.of_forall fun j => ?_)) (b.soft w)⟩
  refine congrArg (j.w.mark j.k _) ((d.drum t).phys_congr _ j.ear.listener _ _ _ ?_)
  unfold Lantern.whirl Reel.photo Card.photo reel
  rw [e]
  rfl

variable (v w)

lemma anchor [TestAPI] (A : Lab finiteKit) (z : ℝ) :
    Postal v w ((play v w).anchor A z) (warm p A z) := by
  refine of_reel (a := Reel.fever p A z) ?_ ?_ ?_
  · rw [Reel.photo_fever,fever_gleam]; exact v.anchor _ z
  · simp [Reel.fever, reds, warm]
  unfold Thin
  filter_upwards [(sky_M u.U p).eventually (eventually_ge_atTop (-z))] with j hj
  exact heat_letter _ A (by linarith)

lemma model [PeriodAPI] [PacketAPI] [Digit.RowAPI] (i : Name p) :
    Postal v w ((play v w).sample i) (sample i) :=
  of_reel (a := pose i) (v.sample (w,i)) (fun _ => rfl)
    (.of_forall fun j => pose_bright _ j none)

lemma negate [ReadingGlow] (x : Reading) (h : ℝ≥0) :
    Postal v w ((play v w).shot x h) (negative p x h) :=
  of_reel (a := shot p x h) (by erw [wet d (w,x)]; exact v.shot (w,x) h) (fun _ => rfl)
    (.of_forall fun j => shot_bright _ _ j none)

end Postal
end Physical
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

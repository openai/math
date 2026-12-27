module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PathsSpec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Move
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Total
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Along

/-!
# Transport readability
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Common TruncPath
open scoped Common.Analytic

variable {R k V : Type} [CommRing R] [Field k]

namespace QP

variable (Y : QP R) (s : Y.Seat)
variable (a : k →+* R) (ha : a.Smooth)
variable (b : V → k →+* Qbar) (t : ∀ e : k →+* ℂ, Y.Threaded (.spec a e))
variable (d : ℕ)

local notation "Pt" => Sch.pt (Sch.spec a) (RingHom.id k)
local notation "Q" v:arg x:arg y:arg => PathQ (specTip a b v x) (specTip a b v y)
local notation "archBase" v:arg => Param.spec a (arch (b v))
local notation "move" v:arg => Threaded.tilt (t (arch (b v))) s d

/-- Loop fiber cord: fiber of Y over x, basepoint induced by s. -/
abbrev tiltFiber (i : R →+* k) [(Y.bc i).Linked] :=
  Cord.Kit.cord (G := Mesh.geo b)
    (A := fun v => Y.tPath (fiberArch i (b v)) d s s)
    ((Y.bc i).pathKit b d (s.bc i) (s.bc i))

local notation "P" y:arg => Y.tiltFiber s b d y.1

open Threaded

private def line : spec a ha ⟶ Y.restrict a ha :=
  ⟨{ app := fun _ x => ⟨x,s.hom.app x.1 ()⟩
     naturality := by
       intro _ _ _ _ _ _ i h x
       apply congrArg (Sigma.mk _)
       exact s.hom.naturality i (rfl : i.comp x.1 = _) () }⟩

local notation "topSeat" x:arg => seat (spec a ha) x ≫ line Y s a ha

private lemma linked_total (x : Pt) [(spec a ha).Linked] [(Y.bc x.1).Linked]
    (t : ∀ e : k →+* ℂ, Y.Threaded (.spec a e)) :
    (Y.restrict a ha).Linked :=
  ⟨fun e =>
    have : PathConnectedSpace ((Sch.spec a).pt e) := (spec a ha).connected e
    (t e).connected_total ((Sch.spec a).geometric e x) ((Y.bc x.1).connected e)⟩

section
private lemma upstairs_cord [(Y.restrict a ha).Linked]
    (x : Pt) [(Y.bc x.1).Linked] :
    (P x).Hom ((Y.restrict a ha).path b d (topSeat x) (topSeat x))
      (fun v => upstairs s (archBase v) d (specTip a b v x)) := by
  let j : Y.bc x.1 ⟶ Y.restrict a ha := Y.fiberRestrict a ha x
  have h : s.bc x.1 ≫ j = (topSeat x) := by rfl
  exact j.path b d h h

private lemma shift_cord [(spec a ha).Linked] [(Y.restrict a ha).Linked]
    (x y : Pt) [(Y.bc x.1).Linked] :
    (specPath a ha b d x y).Pair (P x) ((Y.restrict a ha).path b d (topSeat y) (topSeat y))
      (fun v => shift s (archBase v) d (specTip a b v x) (specTip a b v y)) :=
  (Conjugate.cord (Y.restrict a ha) b d (topSeat x) (topSeat y)).compl₁₂
    ((line Y s a ha).path b d rfl rfl) (upstairs_cord Y s a ha b d x)

end

variable [(spec a ha).Linked] (x y : (Sch.spec a).pt (.id k))
  [(Y.bc x.1).Linked] [(Y.bc y.1).Linked]

/-- Motion along base paths, projected along f. A common unipotence filtration
for base and fiber loops suffices; no other relationship to the length filtration is required. -/
lemma tilt_readable (A : Cord (Mesh.geo b)) (f) (hf : (P y).Hom A f)
    (F : ∀ v, ℕ → Submodule ℚ (Y.tPath (fiberArch y.1 (b v)) d s s))
    (top : ∀ v, F v 0 = ⊤) (anti : ∀ v, Antitone (F v))
    (kill : ∀ v p, p ∈ F v (d+1) → f v p = 0)
    (post : ∀ v i p, p ∈ F v i → ∀ g, p * cls ℚ d g - p ∈ F v (i+1))
    (vary : ∀ v i p, p ∈ F v i → ∀ q : Q v y y, (move v) q p - p ∈ F v (i+1)) :
    ∃ u, (specPath a ha b d x y).Pair (P x) A u ∧
      ∀ v (q : Q v x y) p, u v (cls ℚ d q) p = f v ((move v) q p) := by
  have := linked_total Y a ha x t
  choose g hg using fun v =>
    (t _).detect (specTip a b v y) s d (f v) (F v) (top v) (anti v) (kill v) (post v) (vary v)
  refine ⟨_, (shift_cord Y s a ha b d x y).through (upstairs_cord Y s a ha b d y)
    (fun v => (t _).shift_mem s d) g (hf.congr_apply (fun v p => (hg v p).symm)), ?_⟩
  exact fun v q p => (congrArg _ ((t _).shift_cls s d q p)).trans (hg v _)


end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

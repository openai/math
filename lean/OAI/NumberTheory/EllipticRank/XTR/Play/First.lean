module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Numbers

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain

def peel (b x : ℝˢ) := max 0 (x-|b|/2) + min 0 (x+|b|/2)

def peeling (G : Scale) (b : ℝˢ) : Curve G where
  run := peel b
  mono := by intro x y h; unfold peel; gcongr
  mod := by intros; unfold peel; trop +ring
  legal := by unfold peel; legal

omit [Deep G] in
theorem peel_soft {p : G.R} (b) : (peeling G b).Gentle p 1 := by
  unfold peeling peel; constructor
  · intros; dsimp; trop +ring
  · trop
  · dsimp; trop +ring

theorem peel_square {b x : ℝˢ} (n : 0 ≤ b) (h : b ≤ |x|) :
    x^2 ≤ 4 * peel b x ^ 2 := by unfold peel; xtrop

/-- Integrated squared excess outside |b|/2; controls full second moment
past b (b positive). -/
def burn (X : E.Ray) (b : ℝˢ) := (X.bend (peeling G b)).energy

omit [Deep G] in
@[trop_trigger burn] theorem burn_nn (X : E.Ray) (b) : 0 ≤ burn X b :=
  Ray.energy_nonneg _

omit [Deep G] in
theorem burn_beam {p : G.R} {F : Bay E p} {X Y} (e : F.Beam X Y) (b) :
    burn X b =ₐ[p] burn Y b := by
  have h := (e.bend (peel_soft b)).opp.energy
  have : (peeling G b).flip = peeling G b := by
    unfold peeling Curve.flip
    congr 1
    funext; dsimp [peel]; trop +ring
  rwa [this] at h

@[scoped trop_unfold] abbrev warm := Q 501000000
@[scoped trop_unfold] abbrev wGoal (G : Scale) := G.res (Q 500000000)

open Classical in
@[internal] def markMore (r : Reads) (u : Pairing) : Reads := ★(insert u r)

namespace Deck

/-- Statistics before slicing: through N can build positive reads
by appending singletons; through J, reads scaled by 1/N vanish;
singleton energy nondegenerate at price, and tails controlled at two scales. -/
structure First (d : Deck E) : Prop where
  add (r u) (h : u ∉ r) :
    d.Y (markMore r u) plus ≈ᵣ[nGoal G] d.Y r plus + d.X u plus
  zero : d.Y ∅ plus ≈ᵣ[nGoal G] 0
  low (u) : ¬ (d.X u plus).energy ≺ₐ[price G] 1
  high (u) : (d.X u plus).Mild (price G)
  short (r) : pool.on (d.Y r plus) ≈ᵣ[jGoal G] 0
  tail (u) : burn (d.X u plus) clip ≺ₐ[dGoal G] 1
  warm_tail (u) : burn (d.X u plus) warm ≺ₐ[wGoal G] 1

variable {d : Deck E}

theorem First.copy (h : d.First) {e : Deck E} (k : e.base = d.base) : e.First := by
  have x : e.X = d.X := by unfold X Deck.x; rw [k]
  have y : e.Y = d.Y := by unfold Y; rw [k]
  constructor
  · rw [x,y]; exact h.add
  · rw [y]; exact h.zero
  · rw [x]; exact h.low
  · rw [x]; exact h.high
  · rw [y]; exact h.short
  · rw [x]; exact h.tail
  · rw [x]; exact h.warm_tail

theorem First.mild (h : d.First) (u s) : (d.X u s).Mild (price G) := by
  have e := (d.X_beam u plus).opp.energy
  rw [rev_plus] at e
  rcases signs s with rfl|rfl
  · exact h.high u
  · rtrop only [e,h.high u]

theorem First.burn_clip (h : d.First) (u s) : burn (d.X u s) clip ≺ₐ[dGoal G] 1 := by
  have e := burn_beam (d.X_beam u plus) clip
  rw [rev_plus] at e
  rcases signs s with rfl|rfl
  · exact h.tail u
  · rtrop only [e,h.tail u]

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player

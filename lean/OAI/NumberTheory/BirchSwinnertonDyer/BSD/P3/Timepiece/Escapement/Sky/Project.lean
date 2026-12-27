module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.ReelFacts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Cast.Relay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Sky

/-!
# Project the reel to the reduced product
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement Cast Ramp P2 Category SharedCat

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n n' : ℕ} [R.World]

namespace Sky

variable {I : Type} [Fintype I] [LinearOrder I]

def relay (R : Realization) (u : Ultrafilter ℕ) :
    Relay ℕ (Cinema R) (reel R u).Raw where
  obj X := ⟨X⟩
  map := (reel R u).rawArrow _ _
  add := (reel R u).rawArrow_add _ _
  id _ := (reel R u).rawArrow_id _
  comp _ _ := ((reel R u).rawArrow_comp_rawArrow ..).symm

variable {u : Ultrafilter ℕ} {A : ℕ → Drama R z c p n} {A' : ℕ → Drama R z c p n'}
  {B : Block z I} {α : ℝ} {θ : uW u R c n ⟶ uW u R c n'}
  (η : Sky u A A' B α θ)

private theorem projector (A : ℕ → Drama R z c p n) (B : Block z I) (w : I → Wet R p) :
    (reel R u).rawArrow (uW u R c n) (uObj u A B (State.mount w (lull I)))
        (fun l => ((A l).production B w).iso.hom) =
      (reel R u).rawArrow _ (uObj u A B (.base ..)) (fun l => ((A l).pass B).hom) ≫
        (reel R u).rawArrow _ _ (fun l => (A l).arr B (State.mount_lull w).ge) := by
  rw [Ultra.rawArrow_comp_rawArrow]
  exact congrArg _ (funext (fun l => (A l).production_iso B w))

def mix (w : I → Wet R p) {v : I → Wet R p} (e : ∀ i, (w i).rot α = v i) :
    (relay R u).Mix (fun l => (A l).production B w)
      (fun l => (A' l).production B v) θ where
  atCube x := η.app (State.mount_rot w e x)
  natural f := η.naturality _ _ (State.mount_mono w f) (State.mount_mono v f)
  home := by
    change
      (reel R u).rawArrow (uW u R c n) (uObj u A B (State.mount w (lull I)))
          (fun l => ((A l).production B w).iso.hom) ≫ η.app (State.mount_rot w e (lull I)) =
        θ ≫ (reel R u).rawArrow _ (uObj u A' B (State.mount v (lull I)))
          (fun l => ((A' l).production B v).iso.hom)
    rw [projector, projector, assoc, η.naturality (State.base_rot ..)
      _ _ (State.mount_lull v).ge, ← assoc, η.pass, assoc]

section

variable (w : I → Wet R p) (s : I → Seg) {v : I → Wet R p}
  (e : ∀ i, (w i).rot α = v i)

theorem read (j : I → ℤ) :
    (reel R u).rawArrow (uObj u A B (.canvas w s)) _ (fun l => (A l).read B w s j) ≫ θ =
      η.app (State.canvas_rot w s e) ≫
        (reel R u).rawArrow _ _ (fun l => (A' l).read B v s j) :=
  (η.mix w e).read s j

theorem send (j : I → ℤ) :
    (reel R u).rawArrow (uW u R c n) _ (fun l => (A l).send B w s j) ≫
        η.app (State.canvas_rot w s e) =
      θ ≫ (reel R u).rawArrow _ _ (fun l => (A' l).send B v s j) :=
  (η.mix w e).send s j

theorem pane (i : I) (a b : ℝ) :
    (reel R u).rawArrow (uObj u A B (.canvas w s)) _ (fun l => (A l).pane B w s i a b) ≫
        η.app (State.canvas_rot w s e) =
      η.app (State.canvas_rot w s e) ≫
        (reel R u).rawArrow _ _ (fun l => (A' l).pane B v s i a b) :=
  (η.mix w e).pane s i a b

end

variable (w : Wet R p) {v : Wet R p} (e : w.rot α = v) (i : I)
include η e

theorem play (f : End (mark (Cinema R) passive)) :
    (reel R u).rawArrow (uW u R c n) (uW u R c n) (fun l => (A l).play (B.k i) w f) ≫ θ =
      θ ≫ (reel R u).rawArrow _ (uW u R c n') (fun l => (A' l).play (B.k i) v f) := by
  have h := (η.mix (fun _ => w) (v := fun _ => v) (fun _ => e)).play i f
  simp only [Drama.production_play] at h
  exact h

theorem high (j : ℤ) (a : ℝ) :
    (reel R u).rawArrow (uW u R c n) (uW u R c n) (fun l => (A l).high (B.k i) w j a) ≫ θ =
      θ ≫ (reel R u).rawArrow _ (uW u R c n') (fun l => (A' l).high (B.k i) v j a) :=
  η.play w e i _

end Sky

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer

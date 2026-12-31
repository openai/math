module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Epoch.Coil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Spool

/-!
# Repeating clips

Single-letter curves `m = fun _ => 1` become row curves, scaling their energy by
the rate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements Filter

variable {rawFog : UFrame ℕ} [RawFree rawFog]

namespace Epoch

open Cuts

variable {p : ℕ} [Fact p.Prime] {N : Type} {r : Epoch p N}
variable {X : ℕ → Type} [∀ s, Finite (X s)]

def wind (P : Spool) (x : r.Clip X) :
    r.Clip (fun s => P.index s → X s) :=
  fun s => crowd (fun _ => x s)

lemma blank_wind (r : Epoch p N) (P : Spool) :
    (r.blank : r.Clip (fun s => P.index s → X s)) = wind P r.blank := by
  funext s
  simp only [blank, wind, crowd, Scene.pull_record, id_eq]
  exact (r.c s).D.record_pi_id _ _

lemma Curve.wind [∀ s, Nonempty (X s)] {x y : r.Clip X} {v : ℝ}
    (h : r.Curve (fun _ => 1) x y v) (P : Spool) :
    r.Curve norming (wind P x) (wind P y) (P.rate * v) where
  link s H hH := .crowd (fun _ => h.link s H hH)
  tends J hJ := (P.tends.mul (h.tends J hJ)).congr fun s => by
    have ht : 0 < height J s := mul_pos (scale_pos s) hJ
    let := Fintype.ofFinite (P.index s)
    unfold Epoch.wind norming
    rw [Link.bill_crowd (fun _ => h.link s _ ht)]
    simp only [div_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Nat.card_eq_fintype_card, div_mul_eq_mul_div]

lemma Tame.wind [∀ s, Nonempty (X s)] {x : r.Clip X}
    (h : r.Tame (fun _ => 1) x) (P : Spool) :
    r.Tame norming (wind P x) where
  mosaic := h.mosaic.mono fun _ hs => Patchwork.Mosaic.iSup (fun _ => hs.pull _)
  self := by simpa using h.self.wind P
  origin := by
    obtain ⟨_,h₁,h₂⟩ := h.origin
    rw [blank_wind]
    exact ⟨_, h₁.wind P, h₂.wind P⟩

variable {D : Type} [Finite D]

/-- Repeat in each drawer and pull to the sensor. -/
def belt (B : Belt D) (X : Lab finiteKit)
    (x : D → r.Clip (fun _ => X)) :
    r.Clip (B.register X).flat :=
  pull (B.plot X).see (family (fun d => wind (B.spool d) (x d)))

lemma Tame.belt (B : Belt D) (X : Lab finiteKit) {x : D → r.Clip (fun _ => X)}
    (h : ∀ d, r.Tame (fun _ => 1) (x d)) :
    r.Tame norming (belt B X x) :=
  .pull (.pi fun d => (h d).wind _) _

lemma Curve.belt (B : Belt D) (X : Lab finiteKit) {x y : D → r.Clip (fun _ => X)} {w : D → ℝ}
    (h : ∀ d, r.Curve (fun _ => 1) (x d) (y d) (w d)) :
    r.Curve norming (belt B X x) (belt B X y) (∑ᶠ d, (B.spool d).rate * w d) := by
  let := Fintype.ofFinite D
  rw [finsum_eq_sum_of_fintype]
  exact .pull (.pi fun d => (h d).wind _) _


variable (B : Belt D)

lemma belt_eq (X : Lab finiteKit) (x : D → r.Clip (fun _ => X)) (s) :
    belt B X x s = ⨆ d, ⨆ i, (x d s).pull (fun w => (B.plot X).see s w d i) := by
  simp only [belt, pull, family, wind, crowd, State.pull_iSup, ← State.pull_comp]
  rfl

lemma pull_belt (X : Lab finiteKit) (x : D → r.Clip (fun _ => X)) (s)
    {L : Type} [Finite L] (f : L → (B.register X).flat s) :
    (belt B X x s).pull f = ⨆ d, ⨆ i, (x d s).pull (fun w => (B.plot X).see s (f w) d i) := by
  simp only [belt_eq, State.pull_iSup, ← State.pull_comp]; rfl

open scoped SG in
lemma belt_pair (X Y : finiteKit.groupoid) (x : D → r.Clip (fun _ => Lab.carrier (X : Lab finiteKit)))
    (y : D → r.Clip (fun _ => Lab.carrier (Y : Lab finiteKit))) (s) :
    (belt B (X ⋄₉ Y) (fun d => bothClip (x d) (y d)) s).pull (B.zip X Y s) =
      bothClip (belt B X x) (belt B Y y) s := by
  simp only [pull_belt, bothClip, twin, B.see_zip, State.pull_sup, ← State.pull_comp, iSup_sup_eq]
  rfl


lemma pull_gate_belt (X Y : Lab finiteKit) (g : Lab.Gate X Y) (y : D → r.Clip (fun _ => Y)) :
    pull (B.wireRep g) (belt B Y y) =
      belt B X (fun d => pull (fun _ => g.toEquiv) (y d)) := by
  funext s
  unfold pull
  rw [pull_belt, belt_eq]
  simp only [B.see_wire, ← State.pull_comp]
  rfl

end Epoch

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.FloorBox
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Floor.FloorTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Echo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Double

/-!
# Splitting repeated lanes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Patchwork Measurements Epoch Floor Cuts Filter
open scoped SG
variable {rawFog : UFrame ℕ} [RawFree rawFog]

namespace Spool

variable (P : Spool) (X : Lab finiteKit) {I : Type} [Finite I] {n : ℕ} (e : Fin n ≃ I)

def split (s) :
    (P.roll (Power I X)).flat s ≃ (rack (fun _ : Fin n => P.roll X)).flat s :=
  (P.tape _ s).trans <|
    (Equiv.arrowCongr (.refl _) (Equiv.arrowCongr e.symm (.refl X))).trans <|
    (Equiv.piComm _).trans <|
    (Equiv.piCongrRight (fun _ => (P.tape X s).symm)).trans (unroll _ _).symm

def splitGate :
    GA (P.roll (Power I X)) (rack (fun _ : Fin n => P.roll X)) :=
  Specs.Gate.total (P.split X e) (fun _ => allows _ _ _ _)

lemma splitMark :
    ∀ᶠ s in haze.f, ∀ w i j,
      P.tape X s (unroll _ s ((P.splitGate X e).rep s w) i) j =
        P.tape (Power I X) s w j (e i) := by
  have h : (P.splitGate X e).Mark (fun s => P.split X e s) := rfl
  filter_upwards [h.ae] with s hs
  intro w i j
  simp [hs,split]
  rfl

variable {p : ℕ} [Fact p.Prime] {N : Type} {r : Epoch p N}
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {R : LabelCat C Floor} [R.Law] {w : Stand R r} {k : w.film.price.Recovery}

lemma emit_echo (sc : w.Scans k)
    {x : r.Clip (fun _ => X)} (hx : r.Tame (fun _ => 1) x) :
    k.S.act (R.sensorMap (P.splitGate X e)) (P.emit (Power I X) w k (echo I x)) =
      spoolUp k.S (fun _ : Fin n => P.roll X) (fun _ => P.emit X w k x) := by
  refine Eq.trans ?_ (bundle_mark sc _ _ (fun _ => P.tame_reel X hx))
  refine sc.gate _ (P.tame_reel _ (hx.echo I))
    (bundle_tame _ _ (fun _ => P.tame_reel X hx)) ?_
  filter_upwards [P.splitMark X e] with s hs
  simp only [bundle,pull,family,crowd,State.pull_iSup,← State.pull_comp,pull_reel,
    Function.comp_def,hs]
  conv_rhs => rw [← State.pull_id (P.reel _ _ s),pull_reel]
  rw [iSup_comm]
  apply iSup_congr
  intro j
  refine Eq.trans ?_ (pull_echo I x s (fun w => P.tape (Power I X) s w j)).symm
  rw [← e.iSup_comp (g := fun i => (x s).pull (fun w => P.tape (Power I X) s w j i))]

end Spool
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

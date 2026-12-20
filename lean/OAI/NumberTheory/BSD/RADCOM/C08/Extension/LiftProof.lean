module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Lift
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Right
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Vertical
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Invoice
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Arrow
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Display
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Witness
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.HereComp

/-!
# Spools give sound looms

Assembly, including the cap for intersections.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag OAI.NumberTheory.HeckeWeil.AR Filter Topology
universe u

section
variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W D : Coh} [W.Here]
variable {G : QGroup} {L : Joint U W D}
variable {p : Spool L.toUltra} {Φ : CoreAction W G} {c : ι → ℝ}
variable {S : D.C.Ob} {ρ : ℝ} {P : Profile G}
local notation "ℓ" => p.loom Φ c S ρ P
variable [D.Here] [FreeUl U] [Shifted L] [Φ.Optimal]
variable [BareTheory.{u}] [RightTheory.{u}]
variable (hp : p.Valid Φ c S ρ P)
include hp

theorem cap {A B X} (h : p.Lifts Φ c A B X) : (ℓ).Cap A B X := by
  obtain ⟨s,t,j,hr⟩ := h
  have pure := hr.hot.toPure
  unfold Loom.Cap
  dsimp only
  intro N H x y g hn hx hy rx _ e f k hg price
  simp only [mul_assoc] at f k price ⊢
  have vx := (hr.vertical hp hn hx (rx 1) e).right H hp (pure.toValid.right N)
  rw [Arena.right_assoc, mul_assoc] at vx
  have vy := pure.horizontal hp hy hr.eta
  have meet := vx.inf hp (pure.toValid.right _) vy f k
  exact meet.invoice hp pure hg price

theorem sound : (ℓ).Sound where
  slot := hp.bundle
  placed := Spool.Lifts.placed
  bundle := Spool.Lifts.bundle
  eta h := Spool.Lifts.eta h hp
  degree := Spool.Lifts.degree hp
  wire h k hf := Spool.Lifts.wire hp h k hf
  epi h k hf hg e a b := Spool.Lifts.epi hp h k hf hg e a b
  cap := cap hp

end

public theorem liftTheory [BareTheory.{u}] [RightTheory.{u}] :
    LiftTheory.{u} where
  sound := sound

end OAI.NumberTheory.BSD.RADCOM.Renew

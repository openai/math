module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Roll
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.LagAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Net

/-!
Calendar for recordings: packetwise Picard motions, clamped to
identity before the origin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications ArithmeticIntersections Compression EN

variable {E : GField} {J ι κ : Type}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype J]
variable {B : Base} {N : Sky finiteKit B.R} {M : Lab finiteKit}

structure Season (D : BandData ι κ J E) (S : Finset Nat.Primes)
    (P : PlaceTower) (mtr : Meter B N) (hor : Region N) (w : ℝ) (z : Msg ι Unit M) where
  suited : D.Suited S
  r : (J → IdeleClass E) → J → Idele E
  x : Scene ι E κ → State N.gen M
  prints : D.Prints r
  resp : Response N E P mtr hor w ((fun a => D.scene (r a)) '' {a | 0 ≤ ct ∘ a}) z x

variable {D : BandData ι κ J E} {S} {P : PlaceTower} {mtr : Meter B N}
    {hor : Region N} {w : ℝ} {z : Msg ι Unit M}

lemma LagAPI.hasSeason [ScalarAPI E] [Nonempty J] (h : LagAPI B N E P mtr hor w)
    (hs : D.Suited S) (hz : z.Valid) :
    Nonempty (Season D S P mtr hor w z) := by
  obtain ⟨r,hr⟩ := hs.prints
  obtain ⟨x,hx⟩ := h.response hr.fleet hz
  exact ⟨hs,r,x,hr,hx⟩

namespace Season

variable (m : Season D S P mtr hor w z)

/-- Positions before zero never important as they are clamped.
We make this choice separately for each axis so as not to affect hierarchy. -/
def clamp (a : IdeleClass E) : IdeleClass E := if 0 ≤ ct a then a else 1

lemma ct_clamp (a : IdeleClass E) : 0 ≤ ct (clamp a) := by
  unfold clamp; split
  · assumption
  · simp [ct]

def ticket (a : J → IdeleClass E) := m.r (clamp ∘ a)
def scene (a : J → IdeleClass E) := D.scene (m.ticket a)
def view (a : J → IdeleClass E) := m.x (m.scene a)

lemma ticket_rep (a) : classes (m.ticket a) = clamp ∘ a := m.prints.rep _

lemma ticket_class {a} (ha : 0 ≤ ct ∘ a) : classes (m.ticket a) = a := by
  rw [ticket_rep]
  funext j
  exact ite_eq_left (ha j)

lemma eligible (a) :
    m.scene a ∈ (fun a => D.scene (m.r a)) '' {a | 0 ≤ ct ∘ a} :=
  ⟨_,fun _ => ct_clamp _,rfl⟩

lemma view_hor (a) : hor M (m.view a) :=
  m.resp.horizontal _ (m.eligible _)

end Season
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

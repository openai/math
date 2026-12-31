module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Call
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.KiteAPI

/-! # From answers to flight -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open _root_.CategoryTheory DG LatticeModifications Lab Peak Sweep UpperHalfPlane
open PIT Supply Wall Rees Kiosk Cleaver

variable {r : Roster} {S : Wall.Shape r} {ι : Type} {B : Machine ι} {x y : Pod S B}
  {w : Kiosk B} {H : Heart} {A : Mint H} {K : Type} {b : Bourse x y H K}

namespace Call
variable {L : Call w A b}

open Probe ArithmeticGeometry.Langlands.Slot

variable {a : ℚ}

def Hint (L : Call w A b) (i : Peak.Side) (a z : ℚ)
    (D : Dial) (f : L.X.C.Obj → D.C.Obj) : Prop :=
  ∀ v, ∃ s fee, Answer L.q.K (fares L.X v) s i a (L.turn z) (L.amount a)
    (fares D (f v)) fee

variable [Price.Brody]

theorem Hint.clutches {i z D f} (hint : L.Hint i a z D f)
    (c : L.Clear) (ha : 0 < a) :
    (gear L.d L.q.K).Clutches L.X D f a
      ((z : ℝ) - (-L.sat : ℚ)) (L.amount a)⁻¹ := by
  intro ω δ small v
  rw [Rat.cast_neg, sub_neg_eq_add] at small
  obtain ⟨_, _, ans⟩ := hint v
  exact quote_drift c.key c.spin (by exact_mod_cast ha.le) (c.pos ha) ans small
    (fares_coe _ _ _)

variable [PricingAPI] [RoofLaw] [KiteAPI]

theorem fly (c : L.Clear) (ha : 0 < a)
    {M : Type} {d : ℕ} {k : Kite M L.X L.Y} (ready : k.Ready d)
    (p : k.x.Rod d) (n : Sonar d L.Y) (tn : n.TruePrice)
    (left : ∀ z, ∃ i, k.x.Tuned i z ∧
      L.Hint .Y a z L.Y (k.rack.SAt i).tgt.ob)
    (right : ∀ z, L.Hint .X a z (n.base.shell d)
      (fun v => (n.listen z).obj ((k.line p).tgt.ob v))) :
    k.Flies d (gear L.d L.q.K) (-L.sat) a (L.amount a)⁻¹ := by
  refine KiteAPI.suff ready p n tn ?_ fun z => (right z).clutches c ha
  intro z
  obtain ⟨i, h, hint⟩ := left z
  exact ⟨i, h, hint.clutches c ha⟩

end Call
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

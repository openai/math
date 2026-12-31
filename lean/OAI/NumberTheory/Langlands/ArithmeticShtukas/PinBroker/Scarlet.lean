module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arc.Awake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Link.Derby
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Ward

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.PinBroker

open LatticeModifications Supply Galley Podium _root_.CategoryTheory DG

/-! ## Finishing condition

For pod slot wages it suffices to suppress an identified
complex reading (at *some* price) allowed by all panel promises.
-/

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {S : Store} {r : S.Routes}
  {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W}
  {Λ : Type} [Finite Λ]
  (u : Arc e g) (p : SSP.Prize Λ g e.b.base (core r))

/-- Suppression at a slot. -/
@[expose] def Defused (F : Face) {W : Type}
    (wage : W → ((o.dock F (big r)).D.Obj → ℝ)) : Prop :=
  ∀ (w : u.Awake F (big r))
    (q : (o.dock F (big r)).D.Obj → ℂ) (_ : ∃ t, ∀ X, wage t X = (q X).re)
    (_ : ∃ t, ∀ X, wage t X = (q X).im) (z : Laureate.Zone F),
    ¬ Arch.Flint w p (squeeze_top r).symm z q


section Runway

open Arch

variable {F : Face} (R : Runway a.bow o.bow g e.scope)

@[expose] def aerial (adj : e.k.Adjusts a.street o.street) : Arc e g where
  adjusts := adj
  whole := R.whole
  closed := R.closed
  free v := R.issues ⊥ v bot_le
  carries := R.carries
  castor := R.k
  latch := R.latch

variable (adj : e.k.Adjusts a.street o.street)

/-- Suppression directly against panel promises, given mere crew wake
existence. Allows a fixed runway for fixed-link application. -/
theorem if_defused
    {W : Type} {wage : W → ((o.dock F (big r)).D.Obj → ℝ)}
    (d : Defused (aerial R adj) p F wage)
    (w : (aerial R adj).Awake F (big r))
    (q : (o.dock F (big r)).D.Obj → ℂ)
    (re : ∃ t, ∀ X, wage t X = (q X).re)
    (im : ∃ t, ∀ X, wage t X = (q X).im)
    (z : Laureate.Zone F)
    (pay : ∀ (perm : Permit a.port o.port e.k .direct F a.recd o.recd)
        (peg : AirPeg e.k .direct F a.recd o.recd),
      Flint (drift a.port o.port R perm peg) p (squeeze_top r).symm z q) :
    False := by
  exact d w q re im z
    (pay ⟨w.left,w.right,w.runs,(regular r).1⟩ ⟨w.admits,w.carry⟩)

end Runway


open Arch

/-- Eruption criterion (e.g. a sensor-column activation). -/
@[expose] def Erupts (e : Link a o) (F : Face)
    (q : (o.dock F (big r)).D.Obj → ℂ) : Prop :=
  e.scope.Whole →
  ∃ (g : SSP.Gate a.br.W o.br.W) (Λ : Type) (_ : Finite Λ)
    (p : SSP.Prize Λ g e.b.base (core r)) (z : Laureate.Zone F)
    (R : Runway a.bow o.bow g e.scope),
      ∀ (perm : Permit a.port o.port e.k .direct F a.recd o.recd)
        (peg : AirPeg e.k .direct F a.recd o.recd),
      Flint (drift a.port o.port R perm peg) p (squeeze_top r).symm z q

theorem cannot_erupt (adj : e.k.Adjusts a.street o.street)
    (wh : e.scope.Whole)
    {F : Face} {W : Type} {wage : W → ((o.dock F (big r)).D.Obj → ℝ)}
    {q : (o.dock F (big r)).D.Obj → ℂ}
    (re : ∃ t, ∀ X, wage t X = (q X).re)
    (im : ∃ t, ∀ X, wage t X = (q X).im)
    (d : ∀ g Λ [Finite Λ] (u : Arc e g) (p : SSP.Prize Λ g e.b.base (core r)),
      Nonempty (u.Awake F (big r)) ∧ Defused u p F wage) :
    ¬ Erupts e F q := by
  intro h
  obtain ⟨g,Λ,v,p,z,R,h⟩ := h wh
  obtain ⟨⟨w⟩,e⟩ := d g Λ (aerial R adj) p
  exact if_defused p R adj e w q re im z h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.PinBroker

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Foot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Watches
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Stage

/-!
# Portable cable earnings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch


open DG _root_.CategoryTheory LatticeModifications Sweep Replay ArithmeticGeometry.Langlands.Slot UpperHalfPlane

variable {G : Sweep.Grid} {n : ℕ} {X Y : Inn} {U V : RatSlot}

/-- Upper baggage. Each square may use its own iso. -/
structure Tied (c : Cable G.d X.dial Y.dial)
    (E : Edge G X.slot Y.slot n) (a : Bow X.slot.Act)
    (f : X.dial.C ⟶ X.dial.C) (g : Y.dial.C ⟶ Y.dial.C) : Prop where
  source : X.dial.Shows X.dial f c.r
  dest : Y.dial.Shows Y.dial g c.r
  box (v) : IsoArrow (X.enter.map (a.β.app v))
    (f.h.map (c.α.app (X.enter.obj v)))
  badge (v) : IsoArrow (Y.enter.map (E.β.app v))
    (g.h.map ((tap G.d Y.dial.C c.t).map (c.β (X.enter.obj v))))
  label : c.t = G.label n
  taps (u : ℚ) : |(u:ℝ)| ≤ 1 → ∀ v,
    Nonempty (Y.enter.obj (E.L.obj ((X.slot.Γ u).obj v)) ≅
      g.obj ((tap G.d Y.dial.C u).obj (c.A (X.enter.obj v))))
  exact : TriCat.Exact E.S
  exactL : TriCat.Exact E.L
  pure (u : ℚ) : c.y ≤ u → ∀ v, X.slot.Q.Icc 0 0 v →
    Y.slot.Q.Icc 0 0 ((Y.slot.Γ u).obj (E.L.obj v))
  bounded : ∃ m, ∀ v, X.slot.Q.Icc 0 0 v →
    (Y.slot.P I).mass (E.L.obj v) ≤ m * X.slot.Q.mass v
  lands (v) : X.slot.Q.Icc 0 0 v →
    ∃ u ∈ Y.home (G.label n), Nonempty (Y.enter.obj (E.L.obj v) ≅ u)

structure TiedFoot
    (x : Foot G U X.slot) (y : Foot G V Y.slot)
    (E : Edge G X.slot Y.slot n) (a : Bow X.slot.Act)
    (D : Edge G U V n) (b : Bow U.Act) : Prop where
  exact : TriCat.Exact D.L
  integral : U.Q.IsIntegral
  box (v) : IsoArrow (x.active.map (b.β.app v)) (a.β.app (x.active.obj v))
  badge (v) : IsoArrow (y.active.map (D.β.app v)) (E.β.app (x.active.obj v))
  seed (v) : Nonempty (y.active.obj (D.L.obj v) ≅ E.L.obj (x.coef.obj v))

def Wind {U V : RatSlot} (m : Meter) (a b : ℝ) (f : U.Act ⥤ V.Act) : Prop :=
  ∀ {z δ}, m.Small z a b δ → ∀ v, Drift (U.P z) (V.P z) 1 δ v (f.obj v)

/-- Verdict at the foot. -/
structure Freight (p : Port U) (q : Port V)
    (D : Edge G U V n) (b : Bow U.Act)
    (C ε : ℝ) : Prop where
  launch : ∃ K : ℝ, 0 < K ∧ Launch G n q C K D.S (bowMiss U b)
  advance : ∃ K : ℝ, 0 < K ∧ Advance G n p q C K ε D.β ∧
    ∀ v, (V.P I).mass (D.L.obj v) ≤ K * U.Q.mass v
  gap (j : ℕ) : j ≤ n → U.Q.Sends (V.P (G.gap j)) D.L (1/1024)

variable [Probe.PricingAPI]

def Managed (X : Inn) (G : Sweep.Grid) (σ : Sonar G.d X.dial) : Prop :=
  X.slot.Q.IsIntegral ∧ X.Reporting σ

def AirFare (G : Sweep.Grid) (r : Rigging) (w : Watch) (N : ℕ) (C : ℝ) : Prop :=
  ∀ n, n < N → ∀ ε : ℝ, 0 < ε → ∃ δ > 0,
    ∀ {X Y : Inn} {s t}, Managed X G s → Managed Y G t →
    ∀ {U V : RatSlot} {x : Foot G U X.slot} {y : Foot G V Y.slot}
      {c : Cable G.d X.dial Y.dial}
      {E : Edge G X.slot Y.slot n} {a} {f g}
      {D : Edge G U V n} {b} {ξ},
      c.Taut t r X.home ξ →
      Tied (X := X) (Y := Y) c E a f g →
      TiedFoot (X := X) (Y := Y) x y E a D b →
      c.a ≤ δ → c.offset ≤ δ → ξ ≤ δ →
      Freight (x.port (port X G w (n+1))) (y.port (port Y G w n)) D b C ε

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

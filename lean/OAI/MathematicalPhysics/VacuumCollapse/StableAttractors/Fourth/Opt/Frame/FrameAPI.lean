module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame.Frame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame.Make.Output

-- internal

/-!
# Optical frames and coefficient estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame

set_option autoImplicit false

public section
noncomputable section

open Axial Rough ER

/-- A bound for low host quantities at the point, with boundedness
characterized by the `Mild` API. -/
def charge (_p : Pack) (_x : X 4) : ℝ := /-impl-/
  Make.charge _p _x

theorem mild_iff (G : Gauge) (P : ℋ Pack) (hb : Ev (Base P))
    (x : ℋ (X 4)) (hx : Ev (x ∈ P.dom)) :
    Mild G P x ↔ G.Dom (charge P x) 1 := /-impl-/
  Make.mild_iff hb hx

/-- Frame in the host box, determined by the host and transverse lengths. -/
def host (_p : Pack) : Fin 4 → X 4 → X 4 := /-impl-/
  (Make.install _p _p.host).fr

/-- Frame in the actual box, using also the host cut geometry. -/
def act (_p : Pack) : Fin 4 → X 4 → X 4 := /-impl-/
  (Make.install _p _p.act).fr

/-- Far cutoff for the `Table` output. -/
def far (_p : Pack) : X 4 → ℝ := /-impl-/
  Make.far _p

/-- Install these in both boxes; no other changes. -/
@[expose] def deck (p : Pack) : Deck :=
  { p.toDeck with
    host := { p.host with fr := host p }
    act := { p.act with fr := act p }
    farCut := far p }

theorem deck_same (p : Pack) (h : p.act = p.host) : (deck p).act = (deck p).host := /-impl-/
  Make.deck_same p h

variable {K : Scale} {P : ℋ Pack} {loss cost : ℋ ℝ}

/-- Through-ribbon (short-chart) estimates — EOpt.4. -/
theorem Short.table (h : Short K P loss cost) : Table K (deck P) loss cost := /-impl-/
  Make.Cruise.table h

theorem Short.macroBounds (h : Short K P loss cost) (t : ℋ ℝ)
    (hn : Ev (∀ x ∈ P.dom, P.host.depth x = 1 ∧
      P.host.y x 0 = x 1 + t ∧ P.act.y x 0 = x 1 + t)) :
    MacroBounds K (deck P) loss t := /-impl-/
  Make.Cruise.macroBounds h t hn

variable {k : ℕ∞} {x : ℋ (X 4)}

theorem Input.valid (h : Input K P k) (hk : 25 ≤ k) :
    Ev ((deck P).host.Valid ∧ (deck P).act.Valid ∧
      ∀ x ∈ P.dom, (deck P).host.D x = axis (X 4) 1) := /-impl-/
  Make.Study.valid ⟨h, hk⟩

/-- Pointwise control of both frames and difference in box units. -/
theorem Input.frame (h : Input K P k) (hk : 25 ≤ k)
    (hx : Ev (x ∈ P.dom)) (i j : Fin 4) :
    K.g.Dom ((deck P).host.fr i x j) (Frame.unit P j x) ∧
    K.g.Dom ((deck P).act.fr i x j) (Frame.unit P j x) ∧
    K.g.Dom ((deck P).act.fr i x j - (deck P).host.fr i x j)
      (Frame.unit P j x * (P.d x ^ 2 * Real.sqrt P.ℓ)) := /-impl-/
  Make.Study.frame ⟨h, hk⟩ hx i j

/-- Coarse high-order estimate for any fixed derivative word. -/
theorem Input.coarse (h : Input K P k) (hk : 25 ≤ k) {R : ℋ ℝ}
    (hx : Ev (x ∈ P.dom)) (hb : Big K P x R)
    (w : List (Fin 4)) :
    Ev (CoarseAt (deck P).act x w (R ^ (1000 * (w.length + 1)))) := /-impl-/
  Make.Large.Site.coarse ⟨⟨h, hk⟩, hx, hb⟩ w

/-- Low-price output with uniform cost depending only on a low host bound
at the point. -/
theorem low (ps : List Rough.Probe) (c : ℝ) :
    ∃ A₀ : ℝ, ∀ {K : Scale} {P : ℋ Pack} {k : ℕ∞}, Input K P k → 25 ≤ k →
      ∀ x : ℋ (X 4), Ev (x ∈ P.dom ∧ |charge P x| ≤ c) →
      (∀ i, K.g.Dom (P.χ i * P.T (x 1) i) P.R) →
      Ev (∀ A ≥ A₀, LowAt ps (deck P).act (radius P) A x) := /-impl-/
  Make.low ps c

/-- Additional host low estimates for short through-crossings
at points with small shifts. -/
theorem mild_shift (hb : Ev (Base P)) (ht : Ev (P.T = 1)) (hx : Ev (x ∈ P.dom))
    (h : Mild ordinary P x) (s : ℋ ℝ)
    (h₀ : ordinary.Sym 4 (m P P.host 0 0) x 1 s tang)
    (h₁ : ∀ i, ordinary.Sym 4 (m P P.host 0 (screen i)) x 1 s tang) :
    ordinary.Sym 4 (deck P).host.lapse x 1 1 tang ∧
    ordinary.Sym 4 (deck P).host.lapse⁻¹ x 1 1 tang ∧
    (∀ i j, ordinary.Sym 4 ((deck P).host.gamma i j) x 1 1 tang) ∧
    (∀ i, ordinary.Sym 4 ((deck P).host.shift i) x 1 s tang) ∧
    ordinary.Sym 4 (deck P).host.v x 1 s tang := /-impl-/
  Make.Point.shift_est ⟨hb, hx, h⟩ ht h₀ h₁

theorem mild_ell (hb : Ev (Base P)) (ht : Ev (P.T = 1))
    (h : ∀ y : ℋ (X 4), Ev (y ∈ P.dom) → Mild ordinary P y) :
    Elliptic ordinary (deck P).host := /-impl-/
  Make.elliptic_host hb ht h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame

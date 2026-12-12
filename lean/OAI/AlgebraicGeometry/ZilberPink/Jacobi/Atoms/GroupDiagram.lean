module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PointedDomain

/-!
# Group diagram for an atom

Isolates inputs from `Boundary`. In either the pure atom (constant
degeneration) or the Jacobi atom, we use:

* A big pure system B into which the target embeds, with sl₂.
* Weight cocharacter and scaling of the central n direction.
* A small pure system S for the weightCondition obstruction.
* An intermediary D for weight detection (see `Domains.Purity`).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG Matrix Set Filter _root_.Topology

structure Score (J S B : PointedDomain) where
  I : J.P.Hom B.P
  p : J.P.Hom S.P
  inj : Function.Injective I
  centerless : J.P.Centerless
  w : ℂˣ →* J.P
  w_reg : Regular w
  w_gal (σ t) : w (twist σ t) = J.P.gal σ (w t)
  realize : ∃ x, ∀ t, w t = J.h x (t,t)
  m : J.P →* ℂˣ
  m_reg : Regular m
  m_gal (σ g) : m (J.P.gal σ g) = twist σ (m g)

  n : ℂ → J.P
  n_reg : Regular n
  n_gal (σ z) : n (σ z) = J.P.gal σ (n z)
  n_zero : n 0 = 1
  n_add (x y) : n (x+y) = n x * n y
  conj_n (g z) : g * n z * g⁻¹ = n (m g * z)
  m_h : n ≠ 1 → ∀ x u, m (J.h x u) = u.1 * u.2
  n_inj : n ≠ 1 → Function.Injective n
  normalizer (b : B.P) (a : ℂˣ) :
    (∀ z, b * I (n z) * b⁻¹ = I (n (a*z))) → b ∈ range I
  normal (H : Subgroup J.P) : H.Normal → H ≠ ⊥ → ∀ z, n z ∈ H
  opp : ℂ → B.P
  opp_reg : Regular opp
  opp_zero : opp 0 = 1
  opp_add (x y) : opp (x+y) = opp x * opp y
  conj_opp (t z) : I (w t) * opp z * (I (w t))⁻¹ = opp (z / (t:ℂ)^2)
  cell (x y) (t : ℂˣ) : (t:ℂ) = 1+x*y →
    I (n x) * opp y = opp (y/t) * I (w t) * I (n (x/t))

  D : QGrp
  j : D.Hom J.P
  red : D.Red
  finite : ((p.comp j).hom.ker : Set D).Finite
  split (g : J.P) (z : ℂˣ) : (n ≠ 1 → m g = z^2) →
    ∃ d, p (j d) = p g ∧
    ∃ f : ℂ → J.P, Regular f ∧ f 0 = w z * j d ∧
      ∀ t : ℂˣ, f t = w t * g * (w t)⁻¹

end OAI.AlgebraicGeometry.ZilberPink.Jacobi

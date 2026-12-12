module

public import OAI.AlgebraicGeometry.ZilberPink.Pink
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalGroup

/-!
# Pointed domains and their standard quotient components

* PointedDomain m: datum with a point, selecting a connected domain m.dom.
* m.Base: corresponding connected component in the variety, for the
identity adelic coordinate.
* m.moves ≤ m.P: plus-elements stabilizing m.dom.
* m.act: the action (on m.moves; arbitrary off).
* m.Gamma: level-dependent rational subgroup.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Analytic AG Set Topology

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A datum with a point. -/
structure PointedDomain where
  D : Datum
  p : D.X

namespace PointedDomain

variable (m : PointedDomain)

abbrev P := m.D.P
abbrev Level := m.D.Level

/-- Connected domain. -/
abbrev dom := ↥(connectedComponent m.p)

abbrev pt : m.dom := ⟨m.p,mem_connectedComponent⟩

abbrev h (x : m.dom) := m.D.h x.val

/-- Base variety at a level. -/
abbrev Base (s : System) (K : m.Level) :=
  ↥(connectedComponent ((s.S m.D K).proj 1 m.p))

lemma continuous_proj {D : Datum} {K : D.Level} (s : Space D K) (a : D.P.af) :
    Continuous (s.proj a) :=
  s.quotient.continuous.comp (continuous_const.prodMk continuous_id)

/-- Projection to the base. -/
def proj (s : System) (K : m.Level) : m.dom → m.Base s K :=
  fun x => ⟨(s.S m.D K).proj 1 x.val,
    (continuous_proj _ _).mapsTo_connectedComponent _ x.property⟩

/-- Points lifted from a torus point on the domain. -/
def CM {s : System} {K : m.Level} (y : m.Base s K) : Prop :=
  ∃ x, m.proj s K x = y ∧ (m.h x).Toric

def fixers : Subgroup m.D.plus where
  carrier := {g | ∀ x, g • x ∈ connectedComponent m.p ↔ x ∈ connectedComponent m.p}
  one_mem' _ := by rw [one_smul]
  mul_mem' := by
    intro g h hg hh x
    rw [mul_smul, hg, hh]
  inv_mem' := by
    intro g hg x
    rw [← hg, smul_inv_smul]

/-- Elements stabilizing the domain component. -/
def moves : Subgroup m.P := m.fixers.map m.D.plus.subtype

theorem moves_le : m.moves ≤ m.D.plus :=
  Subgroup.map_subtype_le _

/-- Action of m.moves, extended arbitrarily by identity on nonmembers. -/
def act (g : m.P) (x : m.dom) : m.dom :=
  open scoped Classical in
  if hg : g ∈ m.moves then
    ⟨(⟨g,m.moves_le hg⟩ : m.D.plus) • x.val, by
      rcases hg with ⟨g,hg,rfl⟩
      exact (hg _).mpr x.property⟩
  else x

/-- Arithmetic subgroup for the base component. -/
def Gamma (K : m.Level) : Subgroup m.P :=
  m.moves ⊓ (K.val.comap m.P.diag).map ((m.P.pts ℚ).subtype)

/-- Good situation guaranteeing smoothness of the base, covering space,
etc. -/
structure IntegralNeat (K : m.Level) : Prop where
  centerless : m.P.Centerless
  neat : Neat (m.Gamma K)
  integral : m.Gamma K ≤ m.P.pts ℤ

/-- Datum hom mapping the chosen connected domain into the other
(not necessarily preserving the point). -/
structure Hom (m n : PointedDomain) extends m.D.Hom n.D where
  connected : MapsTo map (connectedComponent m.p) (connectedComponent n.p)

def Hom.onDom {m n : PointedDomain} (f : m.Hom n) : m.dom → n.dom :=
  f.connected.restrict _ _ _

end PointedDomain

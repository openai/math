module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.MinimalSubdatum
public import OAI.AlgebraicGeometry.ZilberPink.Pink.DerivedAction

/-!
# Torus criterion for the distinguished leaf
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PointedDomain
variable {m : PointedDomain}

lemma subsingleton_tor (t : m.P.Tor) : Subsingleton m.dom := by
  constructor
  intro x y
  obtain ⟨g,h,rfl⟩ := m.spring_transitive x y
  have e : commutator m.P = ⊥ :=
    (commutator_eq_bot_iff _).mpr ⟨⟨fun a b => (Torus.comm t a b).eq⟩⟩
  have z : g ∈ commutator m.P := h.2
  rw [e,Subgroup.mem_bot] at z
  change x = m.act g x
  rw [z,act_one]

lemma toric_tor (t : m.P.Tor) (x : m.dom) : (m.h x).Toric :=
  Torus.sub t _ (m.h x).conn_pigment

lemma shoot_toric {x : m.dom} (t : (m.h x).Toric) :
    ∃ (b : PointedDomain) (f : b.Hom m), f.Emb ∧ b.P.Tor ∧ f.onDom b.pt = x := by
  obtain ⟨b,f,h,e,p⟩ := shoot x
  exact ⟨b,f,h,f.φ.tor_of_im h.1 (by rw [e]; exact t),p⟩

lemma spot_toric {x : m.dom} (t : (m.h x).Toric) :
    spot x = {x} := by
  obtain ⟨b,f,-,h,rfl⟩ := shoot_toric t
  have := subsingleton_tor h
  apply subset_antisymm _ (singleton_subset_iff.mpr (trail_self _ _))
  refine (f.spot_subset_range b.pt).trans ?_
  rintro _ ⟨x,rfl⟩
  rw [Subsingleton.elim x b.pt]
  rfl

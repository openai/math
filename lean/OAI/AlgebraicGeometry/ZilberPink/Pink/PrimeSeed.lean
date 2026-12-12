module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.DatumLaws
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureSeed
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Orbit
import OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.Faithful

/-!
# From a pure seed to a prime seat

Uses the absolutely irreducible faithful representation of AdjointTensor.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Hodge
variable {G : QGrp} {U : G.QSub} {h : Hodge G}

lemma HodgeLaws.input (s : h.HodgeLaws U) : Orbit.Input h U.sub :=
  ⟨s.varnish.conn,U.closed,U.rational,s.varnish.drop.normal,s.varnish.drop.leW,
    s.good,s.throughU,s.throughV⟩

lemma PureSeed.prime (s : h.PureSeed) :
    ∃ (m : PointedDomain) (f : G.Hom m.P), m.Prime ∧ Function.Bijective f ∧ m.h m.pt = h.map f := by
  obtain ⟨H,f,hf,r⟩ := AdjointTensor.exists_faithfulTensor G s.conn s.red s.centerless
  have t : (h.map f).PureSeed := s.iso f (fun _ => rfl) hf
  have i := (t.silver.stock t.frost).input
  exact ⟨i.seat, f, ⟨t.red,t.minimal,t.centerless,t.nontriv,r.span,i.inj⟩,hf,rfl⟩

lemma WeightReality.detect_prime (v : h.WeightReality U) (fr : h.Frost)
    {i} (hi : i ≠ (0,0)) {X} (hX : X ∈ h.adj.piece i) (hn : X ∉ G.unipRad.skin) :
    ∃ (m : PointedDomain) (p : G.Hom m.P), m.Prime ∧ m.h m.pt = h.map p ∧ p.d X ≠ 0 := by
  obtain ⟨_,p,-,s,hx⟩ := v.detect fr hi hX hn
  obtain ⟨m,f,hm,hf,e⟩ := s.prime
  refine ⟨m,f.comp p,hm,e,?_⟩
  rw [QGrp.Hom.d_comp]
  exact fun he => hx (f.inj_d hf.1 (by rw [he,map_zero]))

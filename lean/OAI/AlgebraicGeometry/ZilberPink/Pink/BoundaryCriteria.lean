module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PrimeSeed
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.InitialConditions

/-!
# Seed criteria for Boundary
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G R : QGrp}

lemma prime_of_nice (h : Hodge G)
    (hc : G.Conn) (hr : G.Red) (hb : h.Real) (ht : h.Types)
    (hd : ∀ t, h (t,t) ∈ Subgroup.center G) (hn : Boundary.AdjointCondition h) :
    ∃ (m : PointedDomain) (f : G.Hom m.P), m.Prime ∧ f.Adjoint ∧ m.h m.pt = h.map f := by
  have s : h.PureWeights := ⟨hc,hr,hb,hd,ht⟩
  obtain ⟨A,a,ha⟩ := G.exists_adjoint
  obtain ⟨hm,hk,hp⟩ := hn _ a ha
  have w : (h.map a).PureWeights := s.push a (fun _ => rfl) ha.1
  obtain ⟨m,f,hp',hf,e⟩ := (w.pureSeed (ha.crest hc hr).centerless hm hk hp).prime
  refine ⟨m,f.comp a,hp',⟨hf.2.comp ha.1,fun x => ?_⟩,e⟩
  rw [Hom.comp_apply, ← map_one f.hom,hf.1.eq_iff,ha.2]

lemma input_of_seeds {h : Hodge G} {U} (q : G.Hom R)
    (s : Boundary.Seeds h U q) : Orbit.Input h U := by
  have sh : h.Shape U := by
    refine h.shape_of_test s.normalU fun i X hX hn => ?_
    obtain ⟨a,b,c,d,e⟩ := s.types i.1 i.2 X.val X.property (fun he => hn (Subtype.ext he))
      (fun t => by
        rw [← G.ad_val,h.adj_mem_piece.mp hX]; rfl)
    exact ⟨a,b,c,e.trans (by omega),d.trans (by omega)⟩
  let V : G.QSub := ⟨U,s.closedU,s.ratU,s.leU.trans G.unipRad.le⟩
  have v : h.WeightReality V :=
    ⟨s.conn,⟨s.normalU,(QSub.le_iff ..).mpr s.leU⟩,sh,
      fun t => by rw [s.real,inv_mul_cancel]; exact one_mem _⟩
  have fr : h.Frost := by
    obtain ⟨A,a,ha⟩ := R.exists_adjoint
    rw [Hodge.frost_iff s.conn s.quot ha]
    obtain ⟨hm,hk,hp⟩ := s.nice _ a ha
    exact ⟨hk,(ha.crest (q.conn s.quot.1 s.conn) s.quot.red).noCompact_of_minimal hm hp⟩
  suffices R.core.group.SplitTorus from
    (Hodge.HodgeLaws.of_core v fr s.quot this.mixed).input
  let f := ofCochar (h.hom.comp onWeight)
    (h.regular.comp (regular_id.prodMk regular_id)) s.diag_gal
  let a := (q.comp f).into R.core (fun x => by
    change q (h (scalar x,scalar x)) ∈ R.core.inside
    rw [core_inside]
    change _ ∈ (Subgroup.center R : Set R)
    rw [← s.center]
    exact ⟨scalar x,rfl⟩)
  refine split_gm.map a (fun z => ?_)
  have hz := R.core.inc_mem z
  rw [core_inside] at hz
  obtain ⟨t,ht⟩ := s.center.ge hz
  obtain ⟨x,rfl⟩ := scalar.surjective t
  exact ⟨x,R.core.injective ht⟩

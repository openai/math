module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AdjointQuotient
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureWeights
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureAtoms

/-!
# Pure inputs and detecting a reductive direction
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix DirectSum QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G H : QGrp}

lemma QGrp.nontrivial_of_lie {X : G.lie} (hX : X ≠ 0) : Nontrivial G := by
  rcases subsingleton_or_nontrivial G with h | h
  swap; · exact h
  exfalso; apply hX
  apply Subtype.ext
  have he := G.api.lieOf_bot_iff.mpr (by infer_instance)
  exact he.le X.property

lemma QGrp.nontrivial_of_noncompact (h : ¬ G.CompactType) : Nontrivial G := by
  rcases subsingleton_or_nontrivial G with h' | h'
  · exact (h (Set.toFinite _).isCompact).elim
  · exact h'

namespace Hodge
variable {h : Hodge G} {k : Hodge H} {U : G.QSub}

lemma PureSeed.silver (s : h.PureSeed) : h.PureWeights :=
  ⟨s.conn,s.red,s.real, fun z => by rw [s.weight]; exact one_mem _, s.types⟩

lemma PureSeed.crest (s : h.PureSeed) : G.AdjointReductive :=
  ⟨s.conn,s.red,s.centerless⟩

lemma PureSeed.frost (s : h.PureSeed) : h.Frost :=
  (frost_crest s.crest).mpr
    ⟨s.cartan,s.crest.noCompact_of_minimal s.minimal s.noncompact⟩

lemma PureWeights.pureSeed (s : h.PureWeights) (hc : G.Centerless) (hm : G.Minimal)
    (ct : G.Cartan (h iDel)) (hn : ¬ G.CompactType) : h.PureSeed :=
  ⟨s.conn,s.red,hm,hc,nontrivial_of_noncompact hn,s.bright,s.weight_trivial hc,s.types,ct,hn⟩

lemma WeightReality.pureSeed (v : h.WeightReality U) (fr : h.Frost)
    (cg : G.AdjointReductive) (hm : G.Minimal) (hn : Nontrivial G) : h.PureSeed := by
  obtain ⟨ct,n⟩ := (frost_crest cg).mp fr
  refine (v.silver cg.red).pureSeed cg.centerless hm ct (fun hk => ?_)
  have ss := cg.noCompact_iff.mp n G G.id (fun x => ⟨x,rfl⟩) hk
  obtain ⟨x,y,hne⟩ := hn.1
  exact hne (ss.1 x y)

lemma PureSeed.iso (s : h.PureSeed) (f : G.Hom H) (e : ∀ t, k t = f (h t))
    (hf : Function.Bijective f) : k.PureSeed :=
  have := s.nontriv
  (s.silver.varnish.push f e hf.2).pureSeed (s.frost.push s.conn f e hf.2)
    (s.crest.quotient f hf.2) (s.crest.minimal_quotient s.minimal f hf.2)
    hf.1.nontrivial

lemma of_prime (m : PointedDomain) (hp : m.Prime) (x : m.dom) : (m.h x).PureSeed :=
  (m.D.varnish x.val).pureSeed (m.D.frost x.val)
    ⟨m.D.conn,hp.red,hp.centerless⟩ hp.minimal hp.nontriv

lemma WeightReality.detect (v : h.WeightReality U) (fr : h.Frost)
    {i} (hi : i ≠ (0,0)) {X} (hX : X ∈ h.adj.piece i) (hn : X ∉ G.unipRad.skin) :
    ∃ (J : QGrp) (p : G.Hom J), Function.Surjective p ∧ (h.map p).PureSeed ∧ p.d X ≠ 0 := by
  obtain ⟨R,q,hq⟩ := G.rind_drop.normal.quotient
  obtain ⟨A,a,ha⟩ := R.exists_adjoint
  have hx : a.d (q.d X) ≠ 0 := by
    intro he
    let l := h.map q
    have h1 : q.d X ∈ l.adj.piece i :=
      h.map_adj_piece q l (fun _ => rfl) i ⟨_,hX,rfl⟩
    have h2 : q.d X ∈ l.adj.piece (0,0) := l.adj_mem_piece.mpr fun t => by
      rw [(ha.d_eq_zero _).mp he (l t)]
      simp [char]
    exact hn ((hq.d_eq_zero X).mp
      ((l.adj.internal.proj_same h1).symm.trans (l.adj.internal.proj_ne hi h2)))
  have ca := ha.crest (q.conn hq.1 v.conn) hq.red
  obtain ⟨J,f,hf,hx',hm⟩ := ca.exists_minimal_factor _ hx
  let p := f.comp (a.comp q)
  have hs := hf.comp (ha.1.comp hq.1)
  refine ⟨J,p,hs,(v.push p (fun _ => rfl) hs).pureSeed
    (fr.push v.conn p (fun _ => rfl) hs) (ca.quotient f hf) hm
    (nontrivial_of_lie hx'), ?_⟩
  unfold p; rw [Hom.d_comp,Hom.d_comp]; exact hx'

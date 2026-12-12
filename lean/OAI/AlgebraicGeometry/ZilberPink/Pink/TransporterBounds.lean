module

import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
public import OAI.AlgebraicGeometry.ZilberPink.Pink.StabilizerBounds
public import OAI.AlgebraicGeometry.ZilberPink.Pink.DerivedAction

/-!
# Transporters bounded modulo center
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set QGrp Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped Matrix.Norms.Operator in
lemma QGrp.locCompact (G : QGrp) : LocallyCompactSpace G :=
  have : LocallyCompactSpace (GL G.n ℂ) := Units.isOpenEmbedding_val.locallyCompactSpace
  G.closedEmbedding_std.locallyCompactSpace

lemma QGrp.QSub.Drop.closed_plus {G : QGrp} {U : G.QSub} (d : U.Drop) :
    IsClosed (SetLike.coe U.plus) := by
  rw [show SetLike.coe U.plus = (fun g => (G.gal cc g)⁻¹ * g) ⁻¹' SetLike.coe U.inside
    from Set.ext fun g => d.mem_plus g]
  exact (U.closed.isClosed_euclidean.preimage continuous_subtype_val).preimage
    ((Boundary.gal_cc_cont G).inv.mul continuous_id)

open scoped Pointwise PointedDomain
namespace PointedDomain
variable (m : PointedDomain)

lemma closed_moves : IsClosed (SetLike.coe m.moves) := by
  have := m.D.continuous_act
  rw [show SetLike.coe m.moves = Subtype.val '' ((fun g : m.D.plus => g • m.p) ⁻¹' connectedComponent m.p)
    from Set.ext fun g => ⟨fun h => ⟨⟨g,m.moves_le h⟩,(m.moves_iff _ m.pt).mp h,rfl⟩,
      by rintro ⟨x,h,rfl⟩; exact (m.moves_iff _ m.pt).mpr h⟩]
  exact (m.D.varnish m.p).drop.closed_plus.isClosedEmbedding_subtypeVal.isClosedMap _
    (isClosed_connectedComponent.preimage (show Continuous (fun g : m.D.plus => g • m.p) from continuous_id.smul continuous_const))

lemma cont_act (g) : Continuous (m.act g) := by
  have := m.continuous_act
  by_cases h : g ∈ m.moves
  · exact continuous_const.smul (M := m.moves) (f := fun _ => ⟨g,h⟩) continuous_id
  · rw [show m.act g = fun x => x from funext fun x => dite_eq_right h]
    exact continuous_id

lemma compact_near (x : m.dom) : ∃ K, IsCompact K ∧ K ∈ 𝓝 x := by
  have := m.P.locCompact
  have : LocallyCompactSpace m.moves := m.closed_moves.locallyCompactSpace
  have := m.continuous_act
  let f (y : m.dom) : m.moves := ⟨stride x y,m.warm_moves (stride_warm ..)⟩
  have h : Tendsto f (𝓝 x) (𝓝 1) := tendsto_subtype_rng.mpr (stride_tendsto x)
  obtain ⟨K,k,hk⟩ := exists_compact_mem_nhds (1 : m.moves)
  exact ⟨_,k.image (continuous_id.smul continuous_const : Continuous (fun g => g • x)),
    ((h.eventually hk).and (stride_act x)).mono fun y a => ⟨f y,a.1,a.2⟩⟩

lemma locCompact : LocallyCompactSpace m.dom := by
  have := m.t2
  have : WeaklyLocallyCompactSpace m.dom := ⟨m.compact_near⟩
  infer_instance

lemma spring_lift (x : m.dom) {K} (k : IsCompact K) :
    ∃ C, IsCompact C ∧ ∀ y ∈ K, ∃ g ∈ m.spring, g ∈ C ∧ m.act g x = y := by
  refine k.induction_on ⟨∅,isCompact_empty,by simp⟩
    (by rintro _ _ h ⟨C,c,t⟩; exact ⟨C,c,fun y hy => t y (h hy)⟩) ?_ ?_
  · rintro _ _ ⟨_,c,t⟩ ⟨_,d,u⟩
    refine ⟨_,c.union d,?_⟩
    rintro y (h|h)
    · obtain ⟨g,a,b,e⟩ := t y h; exact ⟨_,a,.inl b,e⟩
    · obtain ⟨g,a,b,e⟩ := u y h; exact ⟨_,a,.inr b,e⟩
  · intro y _
    have := m.P.locCompact
    obtain ⟨g,hg,rfl⟩ := m.spring_transitive x y
    let y := m.act g x
    obtain ⟨C,c,hc⟩ := exists_compact_mem_nhds (1 : m.P)
    refine ⟨_,mem_nhdsWithin_of_mem_nhds (((stride_tendsto y).eventually hc).and (stride_act y)),
      _, c.image (continuous_id.mul (continuous_const (y := g))), ?_⟩
    rintro z ⟨a,e⟩
    exact ⟨_,mul_mem (m.stride_spring y z) hg,⟨_,a,rfl⟩,
      (act_mul (m.spring_moves (m.stride_spring y z)) (m.spring_moves hg) x).trans e⟩

theorem transporter (p : m.P.Full) {K L : Set m.dom} (k : IsCompact K) (l : IsCompact L) :
    ∃ C, IsCompact C ∧ ∀ g ∈ m.moves, g ∈ m.P.charter.inside →
      ∀ x ∈ K, m.act g x ∈ L → p.rep g ∈ C := by
  obtain ⟨_,c,t⟩ := m.spring_lift m.pt k
  obtain ⟨_,d,u⟩ := m.spring_lift m.pt l
  obtain ⟨_,e,v⟩ := (m.D.stock m.pt.val).guard_plate p
  refine ⟨_,((d.image p.rep.continuous).mul e).mul (c.image p.rep.continuous).inv,
    fun g hg hc x hx hy => ?_⟩
  obtain ⟨a,ha,hak,rfl⟩ := t x hx
  obtain ⟨b,hb,hbl,he⟩ := u _ hy
  let z := b⁻¹ * (g * a)
  have hm := mul_mem (inv_mem (m.spring_moves hb)) (mul_mem hg (m.spring_moves ha))
  have hz : m.act z m.pt = m.pt := by
    rw [act_mul (inv_mem (m.spring_moves hb)) (mul_mem hg (m.spring_moves ha)),act_mul hg (m.spring_moves ha),
      ← he,act_inv (m.spring_moves hb)]
  have f := v z ⟨m.moves_le hm,
    mul_mem (inv_mem (m.spring_charter hb)) (mul_mem hc (m.spring_charter ha)), fun s => by
      have h := h_act hm m.pt s
      rw [hz] at h
      exact mul_inv_eq_iff_eq_mul.mp h.symm⟩
  exact ⟨_,⟨_,⟨_,hbl,rfl⟩,_,f,rfl⟩,(p.rep a)⁻¹,by rw [Set.mem_inv,inv_inv]; exact ⟨_,hak,rfl⟩,
    by simp [z]⟩

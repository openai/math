module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geometry
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo.GeoPoint
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic
import OAI.NumberTheory.Langlands.AG.NoetherianConnected
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.T0

/-! # Smooth connected proper schemes -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo

open NumberTheory.Langlands
open _root_.CategoryTheory AG Space QIdeal

variable {K : Type} [Field K] {X Y : Over (spec K)}

private lemma normal (hx : SP X) : NormalP X.left := by
  let : Field (CommAlgCat.of ℤ K) := (inferInstance : Field K)
  exact (NormalP.spec (.of ℤ K)).smooth hx.smooth

lemma irreducible (hx : CSP X) : IrreducibleSpace X.left.Pt :=
  (normal hx.toSP).irreducible hx.conn

lemma reduced (hx : SP X) : Reduced X.left :=
  (normal hx).reduced

lemma integral (hx : CSP X) {d : ℕ} (hd : dim X.left = d) : IntegralProper X d :=
  ⟨hx.proper, reduced hx.toSP, irreducible hx, hd⟩

lemma scheme (hx : SP X) : IsScheme X.left := hx.smooth.representable.scheme

private lemma eta (hx : CSP X) :
    ∃ (x : X.left.Pt) (d : ℕ), (∀ y, x ≤ y) ∧ dimCl x = d ∧ dim X.left = d := by
  have := irreducible hx
  have := scheme hx.toSP
  have := pt_quasiSober X.left
  obtain ⟨x, h⟩ := QuasiSober.sober (IrreducibleSpace.isIrreducible_univ X.left.Pt) isClosed_univ
  have le (y) : x ≤ y := pt_le_iff.mpr (by rw [h.def]; trivial)
  have ft := hx.proper.finiteType.locallyFiniteType.locallyFiniteExpansion
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ft.dimCl_lt_top' (Field.toIsField K) x).ne
  refine ⟨x, d, le, hd.symm, ?_⟩
  rw [← dimSet_univ, ← h.def, dimSet_closure_singleton, ← hd]
  rfl

lemma pure (hx : CSP X) {d : ℕ} (h : dim X.left = d) : PureDim X.left d := by
  intro x xmin
  have := scheme hx.toSP
  obtain ⟨y, n, hy, e, hn⟩ := eta hx
  obtain rfl : n = d := Nat.cast_injective (R := WithBot ℕ∞) (hn.symm.trans h)
  rwa [le_antisymm (xmin (hy x)) (hy x)]

lemma zero (hx : CSP X) (hd : dim X.left = 0) (x : basePt K ⟶ X) :
    IsIso (toBase X) := by
  have := scheme hx.toSP
  obtain ⟨t, d, h, e, ed⟩ := eta hx
  have max : IsMax t := dimCl_eq_zero.mp (by simpa [e] using ed.symm.trans hd)
  have : IsIso (raw x) := (point_closed hx.proper.separated x).isIso_of_reduced
    (reduced hx.toSP) fun y => ⟨origin K,
      (le_antisymm (max (h _)) (h _)).trans (le_antisymm (h y) (max (h y)))⟩
  refine ⟨x, Over.OverMorphism.ext ?_, Over.OverMorphism.ext (raw_w x)⟩
  change X.hom ≫ raw x = 𝟙 _
  rw [← cancel_epi (raw x), ← Category.assoc, raw_w, Category.id_comp, Category.comp_id]

lemma square [IsAlgClosed K] (hx : CSP X) : ∃ d, Nonempty (Square X d) := by
  have := hx.conn
  obtain ⟨_, d, _, _, hd⟩ := eta hx
  obtain ⟨x⟩ := point hx.proper.finiteType.locallyFiniteType inferInstance
  let Y := Over.mk (pb.fst X.hom X.hom ≫ X.hom)
  have sq := pb.isPullback X.hom X.hom
  exact ⟨d, ⟨⟨hx, hd, x, Y, Over.homMk _ rfl, Over.homMk _ sq.w.symm, sq,
    ⟨(hx.smooth.pb_fst _).comp hx.smooth, (hx.proper.pb_fst _).comp hx.proper⟩,
    fun e => zero hx (by simpa [e] using hd) x⟩⟩⟩

lemma etale_id (U : Space ℤ) : Etale (𝟙 U) :=
  (OpenImm.of_isIso _).etale

lemma spPoint : SP (basePt K) :=
  ⟨(etale_id _).smooth, Proper.of_isIso (𝟙 _)⟩

private lemma noetherian (hx : SP X) : NoetherianScheme X.left := by
  let : IsNoetherianRing (CommAlgCat.of ℤ K) := inferInstanceAs (IsNoetherianRing K)
  exact hx.proper.finiteType.noetherian

private lemma clopen {j : Y ⟶ X} (hx : SP X) (hj : OpenImm j.left)
    (hc : IsClosed (Set.range (ptMap j.left)))
    (hconn : _root_.IsConnected (Set.range (ptMap j.left))) : CSP Y := by
  have := noetherian hx
  have := hj.noetherian
  have p : Proper j.left := by
    refine ⟨⟨hj.locally _, quasiCompact_of_noetherian _⟩, hj.separated, ?_⟩
    intro _ _ _ _ a sq
    refine Topology.IsClosedEmbedding.isClosedMap ⟨(hj.base sq).pt.isEmbedding, ?_⟩
    rw [sq.flip.range_ptMap]
    exact hc.preimage (continuous_ptMap a)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← Over.w j]; exact (hj.locally _).comp hx.smooth
  · rw [← Over.w j]; exact p.comp hx.proper
  · obtain ⟨_, y, _⟩ := hconn.nonempty
    exact { toNonempty := ⟨y⟩,
            isPreconnected_univ := hj.pt.isInducing.isPreconnected_image.mp
              (by simpa using hconn.isPreconnected) }

lemma components (hx : SP X) : Nonempty (Components X) := by
  have := noetherian hx
  have : Finite (ConnectedComponents X.left.Pt) := finite_of_compact_of_discrete
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents X.left.Pt)
  let s (i : Fin n) := ConnectedComponents.mk ⁻¹' {e.symm i}
  let Y i := Over.mk ((X.left.onSet (s i)).ι ≫ X.hom)
  let j (i : Fin n) : Y i ⟶ X := Over.homMk _ rfl
  have r (i) : Set.range (ptMap (j i).left) = s i := range_ptMap_onSet _
  have o (i) : OpenImm (j i).left :=
    openImm_onSet ((isOpen_discrete _).preimage ConnectedComponents.continuous_coe)
  refine ⟨⟨Fin n, Y, j, ⟨o, ?_, ?_⟩, ?_, hx⟩⟩
  · intro a b h
    rw [r, r]
    exact Set.disjoint_left.mpr fun x (ha : ConnectedComponents.mk x = _) hb =>
      h (e.symm.injective (ha.symm.trans hb))
  · exact fun x => ⟨e (ConnectedComponents.mk x), by simp [r, s]⟩
  · intro a
    apply clopen hx (o a)
    · rw [r]
      exact (isClosed_discrete _).preimage ConnectedComponents.continuous_coe
    · obtain ⟨x, he⟩ := ConnectedComponents.surjective_coe (e.symm a)
      rw [r]
      unfold s
      rw [← he, connectedComponents_preimage_singleton]
      exact isConnected_connectedComponent

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo

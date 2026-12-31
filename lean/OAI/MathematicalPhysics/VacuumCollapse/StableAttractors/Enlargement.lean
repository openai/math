module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MaximalDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueOpen
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGlueRigidity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTConnection
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTCurvature
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWhitneyShort
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBG

/-!
# Maximal extension at the given level

Zorn argument as in Paper V. For a fixed spacetime we take a
maximal chain of marked extensions (strict order). Embeddings
respecting the marking are unique. Small chains have a direct union,
using VC's open gluing, second countability propagation, and transfer
of level regularity through isometries. And the chain is indeed small:
each nonempty Type-sized subfamily injects into the opens of such a
union, so it's at most continuum sized.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Enlargement

set_option autoImplicit false

open Set Filter Topology

namespace Zorn

variable {Λ : ℝ} {J : ℕ} {S : ST} {s : Solution Λ J S}

/-- Solutions marked from `S`. -/
structure Ext (s : Solution Λ J S) extends ST where
  h : Solution Λ J toST
  m : S → toST
  mark : S.OpenPiece toST 40 m

instance : CoeSort (Ext s) Type := ⟨fun A => A.Pt⟩

structure Hom (A B : Ext s) (f : A → B) : Prop where
  piece : A.OpenPiece B.toST 40 f
  eq : ∀ p ∈ S.pts, f (A.m p) = B.m p

variable {A B C : Ext s}

lemma pos : (1 : ℕ∞) ≤ 40 := by decide

lemma Ext.reg2 (X : Ext s) : X.Regular 2 :=
  X.h.regular.of_le (by decide)

lemma Ext.int {p : A} (hp : p ∈ A.pts) : A.Interior p :=
  A.h.op.interior A.h.regular.good hp

lemma Hom.id (X : Ext s) : Hom X X id :=
  ⟨X.h.regular.openPiece_id pos, fun _ _ => rfl⟩

lemma Hom.comp {f : A → B} {g : B → C} (hg : Hom B C g) (hf : Hom A B f) :
    Hom A C (g ∘ f) where
  piece := hg.piece.comp hf.piece A.h.regular B.h.regular C.h.regular pos
  eq p hp := (congrArg g (hf.eq p hp)).trans (hg.eq p hp)

lemma Hom.unique {f g : A → B} (hf : Hom A B f) (hg : Hom A B g) :
    EqOn f g A.pts := by
  let P p := f =ᶠ[𝓝[A.pts] p] g
  obtain ⟨z, hz⟩ := s.conn.nonempty
  have seed : P (A.m z) := by
    filter_upwards [A.mark.relOpen.2 _ ⟨_, hz, rfl⟩]
    rintro _ ⟨w, hw, rfl⟩
    exact (hf.eq w hw).trans (hg.eq w hw).symm
  have clopen p (hp : p ∈ A.pts) : ∀ᶠ q in 𝓝[A.pts] p, P p ↔ P q := by
    by_cases h : P p
    · exact (eventually_eventually_nhdsWithin.mpr h).mono fun _ => iff_of_true h
    · have no : ¬ ∃ᶠ q in 𝓝[A.pts] p, P q := fun hy =>
        h ((hf.piece.isoAt hp).rigid_frequently (hg.piece.isoAt hp)
          A.reg2 B.reg2 hp (Ext.int hp).roundAt hy)
      exact (not_frequently.mp no).mono fun _ => iff_of_false h
  intro q hq
  have ev := (A.h.conn.isPreconnected.induction₂ (fun p q => P p ↔ P q) clopen
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (A.mark.reg.maps hz) hq).mp seed
  exact (show f =ᶠ[𝓝[A.pts] q] g from ev).eq_of_nhdsWithin hq

/-! ## Union of a chain -/

def Below (A B : Ext s) : Prop := ∃ f, Hom A B f

/-- Identification in a common extension. Used on a chain. -/
def Meet (A B : Ext s) (x : A) (y : B) : Prop :=
  x ∈ A.pts ∧ y ∈ B.pts ∧ ∃ C : Ext s, ∃ f g, Hom A C f ∧ Hom B C g ∧ f x = g y

namespace Meet

variable {x : A} {y : B}

lemma symm : Meet A B x y → Meet B A y x := by
  rintro ⟨hx, hy, D, h, k, hh, hk, e⟩
  exact ⟨hy, hx, D, k, h, hk, hh, e.symm⟩

lemma maps_le (a : Below A B) {f g} (hf : Hom A C f) (hg : Hom B C g) :
    Meet A B x y → f x = g y := by
  obtain ⟨p, hp⟩ := a
  rintro ⟨hx, hy, D, h, k, hh, hk, e⟩
  have he : p x = y :=
    hk.piece.emb.inj (hp.piece.reg.maps hx) hy (((hk.comp hp).unique hh hx).trans e)
  exact (hf.unique (hg.comp hp) hx).trans (congrArg g he)

lemma maps (a : Below A B ∨ Below B A) {f g} (hf : Hom A C f) (hg : Hom B C g)
    (h : Meet A B x y) : f x = g y :=
  a.elim (fun l => h.maps_le l hf hg) (fun l => (h.symm.maps_le l hg hf).symm)

lemma closed (a : Below A B ∨ Below B A) {f g} (hf : Hom A C f) (hg : Hom B C g)
    (hx : x ∈ A.pts) (hy : y ∈ B.pts)
    (h : (x, y) ∈ closure {p | Meet A B p.1 p.2}) :
    Meet A B x y := by
  refine ⟨hx, hy, C, f, g, hf, hg, ?_⟩
  let R := {p : A × B | Meet A B p.1 p.2}
  have : (𝓝[R] (x, y)).NeBot := mem_closure_iff_clusterPt.mp h
  have hu : Tendsto Prod.fst (𝓝[R] (x, y)) (𝓝[A.pts] x) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hp => hp.1)
  have hv : Tendsto Prod.snd (𝓝[R] (x, y)) (𝓝[B.pts] y) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin (fun _ hp => hp.2.1)
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hf.piece.reg.cont x hx).tendsto.comp hu) ((hg.piece.reg.cont y hy).tendsto.comp hv)
    (eventually_mem_nhdsWithin.mono fun _ => maps a hf hg)

lemma germ (h : Meet A B x y) :
    ∃ f, A.OpenPieceAt B.toST 40 f x ∧
      ∀ᶠ p in 𝓝[A.pts] x, Meet A B p (f p) := by
  obtain ⟨hx, hy, D, f, g, hf, hg, e⟩ := h
  obtain ⟨i, hi, -, hi'⟩ := (hg.piece.openPieceAt hy).exists_inverse
    B.h.regular D.h.regular pos hy
  rw [← e] at hi hi'
  have hp := hf.piece.openPieceAt hx
  refine ⟨i ∘ f, hi.comp hp A.h.regular D.h.regular B.h.regular pos hx, ?_⟩
  rw [← hp.map_nhdsWithin] at hi'
  filter_upwards [eventually_mem_nhdsWithin, eventually_map.mp hi',
    (hi.comp hp A.h.regular D.h.regular B.h.regular pos hx).reg.tendsto self_mem_nhdsWithin]
    with p h₁ h₂ h₃
  exact ⟨h₁, h₃, D, f, g, hf, hg, h₂.symm⟩

end Meet

variable {I : Type} {X : I → Ext s}
  (h : ∀ i j, Below (X i) (X j) ∨ Below (X j) (X i))
include h

lemma pair (i j : I) : ∃ k, Below (X i) (X k) ∧ Below (X j) (X k) :=
  (h i j).elim
    (fun l => ⟨j, l, _, Hom.id _⟩)
    (fun l => ⟨i, ⟨_, Hom.id _⟩, l⟩)

lemma compatible :
    ST.Compatible (fun i => (X i).toST) 40 (fun i j => Meet (X i) (X j)) where
  mem _ _ _ _ m := m.1
  refl i _ hp := ⟨hp, hp, X i, id, id, Hom.id _, Hom.id _, rfl⟩
  diag i _ _ m := Meet.maps (h i i) (Hom.id _) (Hom.id _) m
  symm _ _ _ _ := Meet.symm
  trans := by
    intro i j l x y z m n
    obtain ⟨k, ⟨_, hf⟩, ⟨_, hg⟩⟩ := pair h i j
    obtain ⟨k', ⟨_, he⟩, ⟨_, hb⟩⟩ := pair h k l
    refine ⟨m.1, n.2.1, _, _, _, he.comp hf, hb, ?_⟩
    exact (Meet.maps (h i j) (he.comp hf) (he.comp hg) m).trans
      (Meet.maps (h j l) (he.comp hg) hb n)
  closed := by
    intro i j
    obtain ⟨k, ⟨_, hf⟩, ⟨_, hg⟩⟩ := pair h i j
    exact fun _ _ => Meet.closed (h i j) hf hg
  germ _ _ _ _ := Meet.germ

lemma small_bound (hJ : 100 ≤ J) [Nonempty I] :
    ∃ A, ∀ i, Below (X i) A := by
  obtain ⟨W, e, g⟩ := ST.glue pos (fun i => (X i).h.regular) (compatible h)
  have wo := g.open_ (fun i => (X i).h.op)
  have r2 : W.Regular 2 := g.regular.of_le (by decide)
  have vac : W.Vacuum Λ := by
    intro p hp
    obtain ⟨i, q, hq, rfl⟩ := g.cover _ hp
    exact (((g.piece i).isoAt hq).vacuum_iff (X i).reg2 r2 hq).mp ((X i).h.vac _ hq)
  have level : W.Level J := by
    refine ST.Level.of_cover (by exact_mod_cast hJ) g.regular ?_
    intro p hp
    obtain ⟨i, q, hq, rfl⟩ := g.cover _ hp
    exact (ST.levelAt_iff_of_isoAt (X i).h.regular g.regular (Ext.int hq)
      ((g.piece i).isoAt hq)).mp ((X i).h.level.cover _ hq)
  obtain ⟨o⟩ := ‹Nonempty I›
  let m : S → W := e o ∘ (X o).m
  have hm := (g.piece o).comp (X o).mark s.regular (X o).h.regular g.regular pos
  have eq i p (hp : p ∈ S.pts) : e i ((X i).m p) = m p := by
    have a := (X i).mark.reg.maps hp
    have b := (X o).mark.reg.maps hp
    obtain ⟨k, ⟨_, hf⟩, ⟨_, hg⟩⟩ := pair h i o
    exact (g.eq a b).mpr ⟨a, b, _, _, _, hf, hg, (hf.eq p hp).trans (hg.eq p hp).symm⟩
  obtain ⟨z, hz⟩ := s.conn.nonempty
  have wm : m z ∈ W.pts := hm.reg.maps hz
  have con : IsConnected W.pts := by
    refine ⟨⟨_, wm⟩, isPreconnected_of_forall (m z) ?_⟩
    intro p hp
    obtain ⟨i, pi⟩ := g.cover _ hp
    exact ⟨_, (g.piece i).reg.maps.image_subset,
      ⟨_, (X i).mark.reg.maps hz, eq i z hz⟩, pi,
      (X i).h.conn.isPreconnected.image _ (g.piece i).reg.cont⟩
  have sc : W.SC := CBG.propagate_sc r2
    ⟨{m z}, singleton_subset_iff.mpr wm, isLindelof_singleton⟩
    (fun _ hp _ => wo.interior r2.good hp)
    (fun _ hp => ⟨_, Subset.rfl, con.isPreconnected, hp, _, rfl, wm⟩)
  exact ⟨⟨W, ⟨g.regular, wo, sc, con, level, vac⟩, m, hm⟩,
    fun i => ⟨_, g.piece i, eq i⟩⟩

omit h

/-! ## Bounding a maximal chain -/

def Strict (A B : Ext s) : Prop := ∃ f, Hom A B f ∧ ¬ SurjOn f A.pts B.pts

lemma Strict.below : Strict A B → Below A B :=
  fun ⟨_, h, _⟩ => ⟨_, h⟩

/-- After mapping to a common upper bound, a strict comparison really
means the first open fails to contain the second. -/
lemma Strict.not_subset (h : Strict A B) {f g} (hf : Hom A C f) (hg : Hom B C g) :
    ¬ g '' B.pts ⊆ f '' A.pts := by
  intro sub
  obtain ⟨_, hi, hn⟩ := h
  apply hn
  intro p hp
  obtain ⟨q, hq, he⟩ := sub ⟨_, hp, rfl⟩
  exact ⟨_, hq, hg.piece.emb.inj (hi.piece.reg.maps hq) hp
    (((hg.comp hi).unique hf hq).trans he)⟩

variable {L : Set (Ext s)}

lemma total (hl : IsChain Strict L) (x y : L) :
    Below x.1 y.1 ∨ Below y.1 x.1 := by
  by_cases h : x.1 = y.1
  · rw [h]; exact Or.inl ⟨_, Hom.id _⟩
  exact (hl x.2 y.2 h).imp Strict.below Strict.below

lemma bound (hJ : 100 ≤ J) (hl : IsChain Strict L) (hne : L.Nonempty) :
    ∃ A, ∀ B ∈ L, Below B A := by
  let D := Set (Set ℕ)
  rcases Function.Embedding.total L D with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · -- Small.
    let p := Equiv.ofInjective _ e.injective
    have : Nonempty (range e) := hne.to_subtype.map p
    obtain ⟨A, hA⟩ := small_bound
      (X := fun x => (p.symm x).val) (fun _ _ => total hl _ _) hJ
    refine ⟨A, fun B hB => ?_⟩
    simpa only [Equiv.symm_apply_apply] using hA (p ⟨B, hB⟩)
  -- Otherwise bound the subchain on D; its members can be
  -- coded by opens of the common extension. Contradiction.
  let Y i := (e i).val
  obtain ⟨A, hA⟩ := small_bound (X := Y) (fun _ _ => total hl _ _) hJ
  choose f hf using hA
  have := A.h.sc
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_seq_basis A.pts
  let U i := f i '' (Y i).pts
  let code i : Set ℕ := {n | b n ⊆ Subtype.val ⁻¹' U i}
  have mono {i j} (l : code i ⊆ code j) : U i ⊆ U j := by
    intro p hp
    have ho := (hf i).piece.relOpen
    let x : A.pts := ⟨p, ho.mem hp⟩
    have hn : Subtype.val ⁻¹' U i ∈ 𝓝 x :=
      (show Tendsto Subtype.val (𝓝 x) (𝓝[A.pts] p) from
        tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
          Eventually.of_forall Subtype.property⟩) (ho.nhds hp)
    obtain ⟨_, ⟨n, rfl⟩, hx, hsub⟩ := hb.mem_nhds_iff.mp hn
    exact (@l n hsub) hx
  exfalso
  apply Function.cantor_injective code
  intro i j eq
  apply e.injective
  apply Subtype.ext
  by_contra ne
  rcases hl (e i).2 (e j).2 ne with h | h
  · exact h.not_subset (hf i) (hf j) (mono eq.ge)
  · exact h.not_subset (hf j) (hf i) (mono eq.le)

end Zorn

open Zorn

/-- Existence of maximal enlargements at the given level. -/
public theorem exists_maximalSolution {Λ : ℝ} {J : ℕ} (hJ : 100 ≤ J) {S : ST} (s : Solution Λ J S) :
    ∃ T : ST, MaximalSolution Λ J T ∧ ∃ f, S.IsoEmb T f := by
  let root : Ext s := ⟨S, s, id, s.regular.openPiece_id pos⟩
  obtain ⟨L, hL, hsub⟩ :=
    (show IsChain Strict {root} from .singleton).exists_maxChain
  obtain ⟨A, hab⟩ := bound hJ hL.1 ⟨root, hsub rfl⟩
  refine ⟨_, ⟨A.h, ?_⟩, _, A.mark.toIsoEmb⟩
  -- This bound is already maximal: any proper extension
  -- could be inserted in the chain.
  intro T hT f hf
  by_contra hn
  have hi := ST.Piece.openPiece
    ⟨hf, hf.metric.reg_open hf.emb.toMap A.h.regular hT.regular A.h.op⟩
    A.h.regular hT.regular pos A.h.op
  let B : Ext s :=
    ⟨T, hT, f ∘ A.m, hi.comp A.mark s.regular A.h.regular hT.regular pos⟩
  have h : Hom A B f := ⟨hi, fun _ _ => rfl⟩
  have larger X (hX : X ∈ L) : Strict X B := by
    obtain ⟨g, hg⟩ := hab X hX
    refine ⟨_, h.comp hg, fun sur => hn ?_⟩
    rintro y hy
    obtain ⟨x, hx, rfl⟩ := sur hy
    exact ⟨_, hg.piece.reg.maps hx, rfl⟩
  have more := hL.1.insert (fun X hx _ => Or.inr (larger X hx))
  have mem : B ∈ L := by rw [hL.2 more (subset_insert _ _)]; exact mem_insert ..
  exact (larger _ mem).not_subset (Hom.id B) (Hom.id B) Subset.rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Enlargement

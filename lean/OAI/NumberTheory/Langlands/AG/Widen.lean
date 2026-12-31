module

public import OAI.NumberTheory.Langlands.AG.FiniteRoot
public import OAI.NumberTheory.Langlands.AG.ZMT
public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.Formula
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Local dimension lemmas on charted spaces

For a morphism locally of finite expansion with fibers pure dimension `d`:
an upper bound on dimensions, with equality at some generization in the
fiber. Also, a morphism with an isolated closed point in a fiber universally has
degree-zero dimensional behavior near it.

For isolation, pass to étale charts both sides and work on affines, using
a root presentation relative to target; the Spec of the presentation ring
has the same topology, with Zariski main theorem available.
-/



open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space

variable {k : Type} [Field k]
variable {X Y Z : Space k} {d : ℕ}

private lemma room_lfe {f : X ⟶ Y} (hf : LocallyFiniteExpansion f)
    (hd : FibersPureDim f d) (hy : LocallyFiniteExpansion (toPt Y)) (x : X.Pt) :
    ∃ z, z ⤳ x ∧ ptMap f z = ptMap f x ∧ dimCl z = dimCl (ptMap f x) + d := by
  have := hy.representable.scheme
  have := hf.representable.scheme
  have : IsScheme (fiber f (ptMap f x)) := hf.representable (pb.isPullback ..)
  obtain ⟨u, hu⟩ := fiber.exists_pt f _ x rfl
  obtain ⟨v, hv, h⟩ := pt_exists_isMin_scheme u
  refine ⟨_, (Specializes.map h (continuous_ptMap (fiber.ι f _))).trans (by rw [hu]),
    fiber.maps .., ?_⟩
  rw [hf.dimCl_formula (hf.comp hy) hy, hd.fiber _ v hv]

variable [ChartDimAPI k]

public lemma Charted.widen (hx : Charted X) (hy : Charted Y) {f : X ⟶ Y}
    (hf : LocallyFiniteExpansion f) (hd : FibersPureDim f d) (x : X.Pt) :
    ∃ z, z ⤳ x ∧ ptMap f z = ptMap f x ∧ dimCl z = dimCl (ptMap f x) + d := by
  obtain ⟨B, a, ha, hs⟩ := hy.atlas
  have sq := pb.isPullback f a
  obtain ⟨u, rfl⟩ : x ∈ Set.range (ptMap (pb.fst f a)) := by rw [sq.range_ptMap]; exact hs _
  obtain ⟨z, hz, e, dim⟩ := room_lfe (hf.base sq) (hd.base sq) ha.domain.locallyFiniteExpansion u
  refine ⟨_, hz.map (continuous_ptMap (pb.fst f a)), ?_, ?_⟩
  · rw [← ptMap_comp, ← ptMap_comp, sq.w, ptMap_comp, e, ptMap_comp]
  · rw [(hx.pb ha.charted hy ..).dimCl_etale hx (ha.etale.base sq.flip),
      ← ptMap_comp, sq.w, ptMap_comp, ha.charted.dimCl_etale hy ha.etale, dim]

namespace Widen

private structure Small (f : X ⟶ Y) : Prop where
  lfe : LocallyFiniteExpansion f
  zero : FibersPureDim f 0

omit [ChartDimAPI k] in
private lemma Small.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Small f) (hg : Small g) :
    Small (f ≫ g) := by
  refine ⟨hf.lfe.comp hg.lfe, ?_⟩
  intro K hk S u v t sq
  let p := pb.lift (u ≫ f) v ((Category.assoc ..).trans sq.w)
  have sq' : IsPullback u p f (pb.fst g t) := .of_bot sq rfl (pb.isPullback ..)
  have := (hg.lfe.pb_snd t).representable.scheme
  intro z _
  rw [← (hf.zero.base sq').dimCl_spec (hf.lfe.base sq') (hg.lfe.pb_snd t) hk,
    PureDim.zero_iff.mp (hg.zero hk (pb.isPullback ..)), Nat.cast_zero]

omit [ChartDimAPI k] in
private lemma of_etale {f : X ⟶ Y} (hf : Etale f) : Small f :=
  ⟨hf.locallyFiniteExpansion, hf.fibersPureDim⟩

omit [ChartDimAPI k] in
private lemma of_integral {f : X ⟶ Y} (hf : IntegralMap f) : Small f :=
  ⟨hf.locallyFiniteExpansion, hf.fibersPureDim⟩

variable {A B : CommAlgCat.{0} k}

omit [ChartDimAPI k] in
private lemma affine [FiniteRoot k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (hb : Charted (Spec B)) {f : Spec B ⟶ Spec A} {x : (Spec B).Pt}
    (h : ThinAt f x) :
    ∃ (U : Space k) (j : U ⟶ Spec B),
      OpenImm j ∧ x ∈ Set.range (ptMap j) ∧ Small (j ≫ f) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = f := ⟨f.app (𝟙 _), ext_spec rfl⟩
  obtain ⟨C, a, b, rfl, ha, hb⟩ := FiniteRoot.factor p hb φ
  rw [Spec.map_comp] at h ⊢
  have hi : IntegralMap (Spec.map b) := by
    refine UniversallyClosed.integralMap ?_ (affine_spec _)
    intro _ _ _ _ _ sq
    exact (hb.perfectEquiv.base sq).isHomeomorph.isClosedMap
  obtain ⟨D, g, i, r, rfl, hg, cl, nr⟩ :=
    (h.image hb.perfectEquiv.isHomeomorph.isOpenMap).zmt ha
  let j := Spec.map (toAway (i.hom r))
  have sq := pb.isPullback (Spec.map b) j
  refine ⟨_, _, (openImm_toAway _).base sq.flip, ?_, ?_⟩
  · rw [sq.range_ptMap, Set.mem_preimage]
    exact in_awayRange nr
  · rw [← Category.assoc, sq.w, Spec.map_comp, Category.assoc, ← Category.assoc j]
    have ig := ((proper_spec _).mpr hg).universallyClosed.integralMap (affine_spec _)
    exact (of_integral (hi.base sq)).comp ((of_etale cl.openImm.etale).comp
      (of_integral ig))

private lemma thin (hx : Charted X) (hy : Charted Y) {f : X ⟶ Y} (hf : Etale f)
    {x : X.Pt} (h : dimCl (ptMap f x) = 0) : ThinAt f x := by
  have := hx.t0
  have := hy.t0
  let S := ptMap f ⁻¹' {ptMap f x}
  have hs : IsClosed S := (isMax_iff_closed.mp (dimCl_eq_zero.mp h)).preimage
    (continuous_ptMap _)
  obtain ⟨T, ht, e⟩ := hx.hasDimAtlas.finite_dense hs
  have c (z : X.Pt) (hz : z ∈ S) : IsClosed {z} := by
    change ptMap f z = _ at hz
    rwa [← isMax_iff_closed, ← dimCl_eq_zero, ← hx.dimCl_etale hy hf z, hz]
  have ct : IsClosed T := by
    rw [← Set.biUnion_of_singleton T]
    exact ht.isClosed_biUnion (fun i hi => c i (by rw [e]; exact subset_closure hi))
  rw [ct.closure_eq] at e
  subst T
  have h' : IsClosed (S \ {x}) := by
    rw [← Set.biUnion_of_singleton (S \ {x})]
    exact (ht.subset Set.sdiff_subset).isClosed_biUnion (fun i hi => c i hi.1)
  exact ⟨_, h'.isOpen_compl, fun ne => ne.2 rfl, fun z nz hz =>
    by_contra fun ne => nz ⟨hz, ne⟩⟩

private lemma chart (hx : Charted X) (x : X.Pt) :
    ∃ (A : CommAlgCat.{0} k) (a : Spec A ⟶ X),
      Charted (Spec A) ∧ Etale a ∧ x ∈ Set.range (ptMap a) := by
  obtain ⟨U, u, hu, hs⟩ := hx.atlas
  obtain ⟨z, rfl⟩ := hs x
  have := hu.domain.qcSepScheme
  obtain ⟨c, hc⟩ := Chart.cover z
  rw [← c.range_ptMap] at hc
  obtain ⟨y, rfl⟩ := hc
  exact ⟨_, _, hu.charted.openImm c.openImm, c.openImm.etale.comp hu.etale,
    y, ptMap_comp ..⟩

private lemma localize [FiniteRoot k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (hx : Charted X) (hy : Charted Y) {f : X ⟶ Y} {x : X.Pt}
    (dx : dimCl x = 0) (h : ThinAt f x) :
    ∃ (U : Space k) (j : U ⟶ X),
      Charted U ∧ Etale j ∧ x ∈ Set.range (ptMap j) ∧ Small (j ≫ f) := by
  obtain ⟨A, a, ha, ea, mem⟩ := chart hy (ptMap f x)
  have sq := pb.isPullback f a
  obtain ⟨z, rfl⟩ : x ∈ Set.range (ptMap (pb.fst f a)) := by rw [sq.range_ptMap]; exact mem
  obtain ⟨B, b, hb, eb, y, rfl⟩ := chart (hx.pb ha hy ..) z
  have e := eb.comp (ea.base sq.flip)
  rw [← ptMap_comp] at dx h
  have th := (thin hb hx e dx).comp h
  rw [Category.assoc, sq.w, ← Category.assoc] at th
  obtain ⟨U, i, hi, ⟨w, rfl⟩, sm⟩ := affine p hb th.of_comp
  refine ⟨_, _, hb.openImm hi, hi.etale.comp e, ⟨w, by simp⟩, ?_⟩
  rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc b, ← Category.assoc i]
  exact sm.comp (of_etale ea)

end Widen

public lemma Charted.local_qf [FiniteRoot k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (hx : Charted X) (hy : Charted Y) {f : X ⟶ Y} {x : X.Pt}
    (dx : dimCl x = 0) (h : ThinAt f x) :
    ∃ s, IsOpen s ∧ x ∈ s ∧
      ∀ {Z W : Space k} (_ : Charted Z)
        {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z},
        IsPullback a b f g →
        ∀ w : W.Pt, ptMap a w ∈ s → dimCl w ≤ dimCl (ptMap b w) := by
  obtain ⟨U, j, hu, hj, mem, sm⟩ := Widen.localize p hx hy dx h
  refine ⟨_, (hj.smooth.flat.isOpenMap hj.smooth.locallyFinitePresentation).isOpen_range,
    mem, ?_⟩
  intro Z W hz g a b q w hw
  have sq := pb.isPullback j a
  obtain ⟨u, rfl⟩ : w ∈ Set.range (ptMap (pb.snd j a)) := by rw [sq.flip.range_ptMap]; exact hw
  have cw := hx.pullback hz hy q
  have cu := hu.pb cw hx j a
  have q' := sq.paste_vert q
  obtain ⟨v, h, -, d⟩ := cu.widen hz (sm.lfe.base q') (sm.zero.base q') u
  rw [cu.dimCl_etale cw (hj.base sq), ← ptMap_comp]
  exact (dimCl_le h).trans (by rw [d, Nat.cast_zero, add_zero])

end OAI.NumberTheory.Langlands.AG

module

public import OAI.NumberTheory.Langlands.AG.Bev.Conormal
public import OAI.NumberTheory.Langlands.AG.Bev.Exceptional
public import OAI.NumberTheory.Langlands.AG.Ample
import OAI.NumberTheory.Langlands.AG.Bev.Projective
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.RingTheory.Langlands.IsRegularLocalRing.Local

/-! # Smoothness and purity of a blowup

Exceptional locus E known smooth by conormal theorem.
Cut by line, so tangent-dimension bound on B as expected.
For regularity it remains to show every point specializes from some
full-dimensional generic. In every fiber at least one point works by
properness. Hence there is a unique generic specializing to such a point.
Now use that points in a fiber have a common generization.
-/

namespace OAI.NumberTheory.Langlands.AG.Bev

open Langlands RingTheory.Langlands
open _root_.CategoryTheory Space QC

variable {k : Type} [Field k] {X Y B C Z E U : Space k} {d : ℕ}

public structure Clean (X : Space k) (d : ℕ) : Prop where
  smooth : Smooth (toPt X)
  dim : FibersPureDim (toPt X) d

public lemma lft (X : Space k) [QP X] : LocallyFiniteType (toPt X) :=
  (QP.finiteType X).locallyFiniteType

public lemma Clean.pure [QP X] (h : Clean X d) : PureDim X d :=
  (fibersPureDim_toPt_iff (lft X).locallyFiniteExpansion d).mp h.dim

public lemma Clean.le [QP X] (h : Clean X d) (x : X.Pt) : dimCl x ≤ d := by
  have := pt_quasiSober X
  exact h.pure.dimCl_le x

public lemma dim_mono [QP X] [QP Y] (f : X ⟶ Y) [Mono f] (x : X.Pt) :
    dimCl (ptMap f x) = dimCl x :=
  (lft X).locallyFiniteExpansion.dimCl_mono (lft Y).locallyFiniteExpansion f x

private lemma noeth [QP X] (x : X.Pt) : IsNoetherianRing (stalk x) := by
  obtain ⟨A,s,hs,p,rfl⟩ := IsScheme.exists_chart x
  have := (lft X).finiteType_chart hs
  have := Algebra.FiniteType.isNoetherianRing k A
  exact isNoetherianRing_of_ringEquiv (Localization.AtPrime p.asIdeal)
    (CommAlgCat.algEquivOfIso (hs.stalkIso p)).symm.toRingEquiv

private lemma principal {L : Line B} (χ : L.sheaf ⟶ unit B)
    {A : CommAlgCat.{0} k} [IsLocalRing A] (x : B A) :
    ((imageIdeal χ).val x).spanFinrank ≤ 1 := by
  obtain ⟨e⟩ := Line.Frame.nonempty L x
  have hd : (imageIdeal χ).val x = Ideal.span {χ.app x e.vec} := by
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ⟨_,rfl⟩)
    rintro _ ⟨v,rfl⟩
    rw [← e.coeff_smul_vec v, map_smul]
    exact Submodule.smul_mem _ _ (Ideal.subset_span rfl)
  rw [hd]
  exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton _)).trans
    (Set.ncard_singleton _).le

private def Full (d : ℕ) (x : B.Pt) : Prop := ∃ y ≤ x, d ≤ dimCl y

private lemma reg_exceptional [QP B] [QP E] {j : E ⟶ B} {L : Line B}
    {χ : L.sheaf ⟶ unit B} (hj : (imageIdeal χ).Defines j) (he : Clean E d)
    (y : E.Pt) (hf : Full (d+1) (ptMap j y)) :
    IsRegularLocalRing (stalk (ptMap j y)) := by
  let x := ptMap j y
  have := hj.mono
  have := noeth x
  have := he.smooth.regular y
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le (stalk x)
  refine le_trans (Nat.cast_le.mpr (gen_le _ (stalk_surj hj.closedImm y))) ?_
  have hk := principal χ (stalkPoint x)
  rw [hj.val_ker _ (stalk_pb hj.closedImm y)] at hk
  rw [Nat.cast_add, IsRegularLocalRing.spanFinrank_maximalIdeal]
  refine le_trans (add_le_add le_rfl (Nat.cast_le.mpr hk)) ?_
  have can : AddLECancellable (dimCl y : WithBot ℕ∞) := by
    obtain ⟨n,e⟩ := ENat.ne_top_iff_exists.mp
      ((lft E).locallyFiniteExpansion.dimCl_lt_top y).ne
    exact e ▸ (ENat.addLECancellable_natCast n).withBot
  obtain ⟨z,le,hz⟩ := hf
  apply can.add_le_add_iff_right.mp
  rw [add_right_comm, dim_eq_stalk (lft E) he.pure, ← Nat.cast_add, ← dim_mono j y]
  exact le_trans (by exact_mod_cast hz) (dim_le_stalk (lft B) le)

private lemma propagate [PerfectField k] [QP B] [QP Z] {π : B ⟶ Z}
    (hp : Proper π) (hz : Clean Z d)
    (lift : ∀ z : Z.Pt, dimCl z = d → z ∈ Set.range (ptMap π))
    (meet : ∀ x y, ptMap π x = ptMap π y → ∃ w, w ≤ x ∧ w ≤ y)
    (local_info : ∀ x : B.Pt, dimCl x ≤ d ∧ (Full d x → IsRegularLocalRing (stalk x))) :
    Clean B d := by
  have full (x : B.Pt) : Full d x := by
    have := pt_quasiSober Z
    obtain ⟨z,hmin,le⟩ := pt_exists_isMin (ptMap π x)
    obtain ⟨w,rfl⟩ := lift z (hz.pure z hmin)
    have hdim : d ≤ dimCl w := by
      rw [← hz.pure _ hmin]
      exact (lft B).locallyFiniteExpansion.dimCl_image_le (lft Z).locallyFiniteExpansion π w
    obtain ⟨y, hy, e⟩ := (show ptMap π w ⤳ ptMap π x from le).mem_closed
      (hp.universallyClosed.isClosedMap (closure {w}) isClosed_closure)
      ⟨_, subset_closure rfl, rfl⟩
    have le' : w ≤ y := specializes_iff_mem_closure.mpr hy
    have := (local_info y).2 ⟨w,le',hdim⟩
    have := IsRegularLocalRing.isDomain (stalk y)
    obtain ⟨g,_,hg⟩ := least_of_domain y
    obtain ⟨t,hy,hx⟩ := meet _ _ e
    exact ⟨g, le_trans (hg _ hy) hx, hdim.trans (dimCl_le (hg _ le'))⟩
  refine ⟨(smooth_iff_regular (lft B)).mpr (fun x ↦ (local_info x).2 (full x)),
    (fibersPureDim_toPt_iff (lft B).locallyFiniteExpansion d).mpr fun x hx ↦ ?_⟩
  obtain ⟨y, le, h⟩ := full x
  exact le_antisymm (local_info x).1 (h.trans (dimCl_le (hx le)))

private lemma reg_away [QP B] [QP Z] {u : U ⟶ Z} {v : U ⟶ B}
    (hu : OpenImm u) (hv : OpenImm v) (hz : Clean Z d) (x : U.Pt) :
    dimCl (ptMap v x) ≤ d ∧ IsRegularLocalRing (stalk (ptMap v x)) := by
  have s : Smooth (toPt U) := hu.etale.smooth.comp hz.smooth
  have l := s.locallyFinitePresentation.locallyFiniteType
  have := hu.mono
  have := hv.mono
  have := hu.representable.scheme
  constructor
  · rw [l.locallyFiniteExpansion.dimCl_mono (lft B).locallyFiniteExpansion,
      ← l.locallyFiniteExpansion.dimCl_mono (lft Z).locallyFiniteExpansion u]
    exact hz.le _
  · have := hv.stalkMap_isIso x _ rfl
    have := s.regular x
    exact .of_ringEquiv
      (CommAlgCat.algEquivOfIso (asIso (stalkMap v x _ le_rfl))).symm.toRingEquiv

public lemma not_in_range [QP C] [QP Z] {c : ℕ} (hc : Clean C c)
    (h : c < d) (i : C ⟶ Z) {z : Z.Pt} (hz : dimCl z = d) :
    z ∉ Set.range (ptMap i) := by
  rintro ⟨x,rfl⟩
  exact ((Nat.cast_lt (α := ℕ∞)).mpr h).not_ge
    (hz.ge.trans (((lft C).locallyFiniteExpansion.dimCl_image_le
      (lft Z).locallyFiniteExpansion i x).trans (hc.le x)))

public lemma clean_proj [Grass.API] [QP X] (hx : Clean X d)
    {N : QC X} {r : ℕ} (hn : N.HasRank (r+1)) :
    Clean (ProjB N) (d+r) := by
  have hs := Grass.smooth_π hn.isBundle 1
  refine ⟨hs.comp hx.smooth, ?_⟩
  have hd : FibersPureDim (Grass.π N 1) r := by simpa using Grass.fibersPureDim_π hn 1
  rw [Nat.add_comm]
  exact hd.comp hx.dim
    hs.locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion
    (lft X).locallyFiniteExpansion hs.flat

public lemma qp_proj [Grass.API] [AmpleAPI] [QP X] {N : QC X} (hn : N.IsFinite) :
    QP (ProjB N) := by
  have p := Grass.projMap hn 1
  obtain ⟨_, hl⟩ := p.exists_relAmple
  obtain ⟨_, ha⟩ := QP.exists_ample X
  obtain ⟨_, hb⟩ := (hl.eventually_ample ha).exists
  exact QuasiProjMap.qp ⟨p.finiteType.comp (QP.finiteType X),
    _, hb.relAmple (Separated.of_mono (𝟙 _))⟩

variable {c r : ℕ} [QP C] [QP Z] {i : C ⟶ Z} {Q : QC Z} {m : Q ⟶ unit Z}

public lemma Cuts.rk (h : Cuts i m) (hc : Clean C c) (hz : Clean Z (c+r)) :
    ((QC.pull i).obj Q).HasRank r :=
  h.rank hc.smooth hz.smooth hc.pure hz.pure

public lemma Cuts.clean [Grass.API] [AmpleAPI] [PerfectField k]
    (h : Cuts i m) (hc : Clean C c) (hz : Clean Z (c+r)) (hr : 0 < r) :
    Clean (ProjB Q) (c+r) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨U,u,v,hu,e,sq⟩ := h.away
  have fin := h.finite (lft Z)
  have := qp_proj fin
  have := qp_proj (fin.pull i)
  have he := clean_proj hc (h.rk hc hz)
  apply propagate (Grass.proper_π fin 1) hz _ common_generization
  · intro x
    by_cases hx : ptMap (Grass.π Q 1) x ∈ Set.range (ptMap i)
    · obtain ⟨y,rfl⟩ := (Grass.isPullback i Q 1).range_ptMap.symm.subset hx
      obtain ⟨χ, hj⟩ := h.exceptional
      have := hj.mono
      refine ⟨?_, reg_exceptional (L := ⟨_,Grass.hasRank_Q Q 1⟩) hj he y⟩
      rw [dim_mono]
      exact (he.le y).trans (Nat.cast_le.mpr (by omega))
    · obtain ⟨y,rfl⟩ := sq.range_ptMap.symm.subset (e.symm.subset hx)
      obtain ⟨a,b⟩ := reg_away hu (hu.base sq.flip) hz y
      exact ⟨a, fun _ ↦ b⟩
  · intro z hd
    obtain ⟨y,rfl⟩ := e.symm.subset (not_in_range hc (by omega) i hd)
    exact ⟨ptMap v y, by rw [← ptMap_comp, sq.w, Category.id_comp]⟩

end OAI.NumberTheory.Langlands.AG.Bev

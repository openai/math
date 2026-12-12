module

public import OAI.NumberTheory.Transcendence.Geo.Point.RatPt
public import OAI.AlgebraicGeometry.ZilberPink.AG.QSch

/-!
# Algebraic points, density, descent of components
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y : Type} [Var X] [QForm X] [Var Y] [QForm Y]
  {x : X} {s t : Set X}

def ofRat (x : (qmodel X).ratPt) : X :=
  (qpoints X).symm ((qmodel X).ratMap _ x)

@[simp] lemma qpoints_ofRat (x : (qmodel X).ratPt) :
    qpoints X (ofRat x) = (qmodel X).ratMap _ x :=
  (qpoints X).apply_symm_apply _

@[simp] lemma qsupp_ofRat (x : (qmodel X).ratPt) :
    qsupp (ofRat x) = x.val.support := by
  rw [qsupp,qpoints_ofRat,SFT.val_ratMap,Scheme.pt.support_map]

lemma ofRat_injective : Function.Injective (ofRat (X := X)) :=
  fun _ _ h => (qmodel X).support_injective (by simpa using congrArg qsupp h)

lemma qpt_ofRat (x : (qmodel X).ratPt) : QPt (ofRat x) := by
  intro σ
  apply (qpoints X).injective
  apply Subtype.ext
  rw [qpoints_qconj,qpoints_ofRat,SFT.val_ratMap,Scheme.pt.map_map,Sp.toRingHom_pt]
  congr 1
  exact RingHom.ext (fun a => σ.commutes a)

lemma QPt.qsupp_closed (h : QPt x) : IsClosed {qsupp x} := by
  simpa [qsch] using zc_singleton.qsch_closed (defined_singleton.mpr h)

lemma ofRat_of_qsupp_closed (h : IsClosed {qsupp x}) : x ∈ range ofRat := by
  obtain ⟨y,hy⟩ := SFT.exists_ratPt h
  exact ⟨y,(qpt_ofRat y).qsupp_eq (by rwa [qsupp_ofRat])⟩

lemma qpt_iff_ofRat : QPt x ↔ x ∈ range ofRat :=
  ⟨fun h => ofRat_of_qsupp_closed h.qsupp_closed, by rintro ⟨_,rfl⟩; exact qpt_ofRat _⟩

lemma qpt_iff_closed : QPt x ↔ IsClosed {qsupp x} :=
  ⟨QPt.qsupp_closed, fun h => qpt_iff_ofRat.mpr (ofRat_of_qsupp_closed h)⟩

def QPt.rat (h : QPt x) : (qmodel X).ratPt := (qpt_iff_ofRat.mp h).choose

@[simp] lemma QPt.ofRat_rat (h : QPt x) : ofRat h.rat = x := (qpt_iff_ofRat.mp h).choose_spec

@[simp] lemma QPt.rat_qpoints (h : QPt x) :
    (qmodel X).ratMap (Sp.pt (algebraMap qbar ℂ)) h.rat = qpoints X x := by
  rw [← qpoints_ofRat,QPt.ofRat_rat]

lemma QMorph.ofRat_arrow {f : X → Y} (hf : QMorph f) (x : (qmodel X).ratPt) :
    ofRat (hf.arrow.pt x) = f (ofRat x) := by
  apply (qpoints Y).injective
  rw [← hf.arrow_qpoints,qpoints_ofRat,qpoints_ofRat,SFT.pt_ratMap]

lemma defined_of_qpt (h : ∀ x ∈ s, QPt x) : Defined s :=
  fun σ x hx => (h x hx σ).symm ▸ hx

lemma exists_qpt (hs : ZK s) (h : Defined s) (hu : ZO t)
    (hne : (s ∩ t).Nonempty) : ∃ x ∈ s ∩ t, QPt x := by
  obtain ⟨x,hx,hxt⟩ := hne
  have := LocallyOfFiniteType.jacobsonSpace (qmodel X).π
  have o : IsOpen (qsch t) := qsupp_isOpenMap _ hu
  obtain ⟨_,⟨hs,⟨x,hx,rfl⟩⟩,hc⟩ := nonempty_closedPoints
    ((hs.qsch_constr h).inter (constr_open o))
    ⟨qsupp x,h.mem_qsch.mpr hx, x,hxt,rfl⟩
  exact ⟨x, ⟨h.mem_qsch.mp hs,hx⟩, qpt_iff_closed.mpr hc⟩

section
attribute [local instance high] zar

omit [QForm X] in
lemma zc_finite (h : s.Finite) : ZC s := h.isClosed

lemma subset_zcl_qpt (hs : ZK s) (h : Defined s) (ht : ZO t) :
    s ∩ t ⊆ zcl (s ∩ t ∩ {x | QPt x}) := by
  intro x hx
  refine mem_closure_iff.mpr (fun u hu hxu => ?_)
  obtain ⟨y,⟨hy,hyt,hyu⟩,hyp⟩ := exists_qpt hs h (ht.inter hu) ⟨x,hx.1,hx.2,hxu⟩
  exact ⟨y,hyu,⟨hy,hyt⟩,hyp⟩

end

lemma zcl_qpt (hs : ZK s) (h : Defined s) : zcl (s ∩ {x | QPt x}) = zcl s :=
  (zcl_mono inter_subset_left).antisymm
    (zcl_minimal (by simpa using subset_zcl_qpt hs h zo_univ) zc_zcl)

lemma Comp.defined_zcl (k : Comp s t) (hs : ZK s) (h : Defined s) : Defined (AG.zcl t) := by
  obtain ⟨u,hu,hn,hsu⟩ := k.exists_open
  rw [← k.zi.zcl_inter hu hn,
    show t ∩ u = s ∩ u from Subset.antisymm (inter_subset_inter_left _ k.subset)
      (subset_inter hsu inter_subset_right),
    show AG.zcl (s ∩ u) = AG.zcl (s ∩ u ∩ {x | QPt x}) from
      (zcl_minimal (subset_zcl_qpt hs h hu) zc_zcl).antisymm (zcl_mono inter_subset_left)]
  exact (defined_of_qpt (fun _ hx => hx.2)).zcl

lemma Comp.defined (k : Comp s t) (h : Defined s) : Defined t := by
  have g := k.zcl.defined_zcl zc_zcl.zk h.zcl
  rw [zcl_zcl] at g
  exact k.inter_zcl ▸ h.inter g

lemma qpt_of_countable (hs : ZK s) (h : Defined s) (hc : s.Countable) (hx : x ∈ s) : QPt x := by
  have hf := hs.finite_of_countable hc
  have hz := zcl_qpt hs h
  rw [(zc_finite (hf.inter_of_left _)).zcl_eq, (zc_finite hf).zcl_eq] at hz
  exact (show x ∈ s ∩ {x | QPt x} from hz.symm ▸ hx).2

lemma qpt_countable [Countable X] (x : X) : QPt x :=
  qpt_of_countable zk_univ defined_univ countable_univ (mem_univ x)

lemma defined_clopen (hs : ZC s) (ho : ZO s) : Defined s := by
  have k := subset_zcl_qpt zk_univ defined_univ ho
  rw [univ_inter] at k
  rw [k.antisymm (zcl_minimal inter_subset_left hs)]
  exact (defined_of_qpt (fun _ hx => hx.2)).zcl

lemma defined_connectedComponent (x : X) : Defined (connectedComponent x) :=
  defined_clopen (zc_connectedComponent _) (zo_connectedComponent _)

instance (x : X) : Fact (Defined (connectedComponent x)) :=
  ⟨defined_connectedComponent _⟩

attribute [local instance high] zar

lemma Defined.zi_iff (h : Defined s) : ZI s ↔ IsIrreducible (qsch s) := by
  refine ⟨fun k => IsIrreducible.image k _ zcontinuous_qsupp.continuousOn, ?_⟩
  rw [← zi_zcl, ← isIrreducible_iff_closure, ← h.qsch_zcl]
  intro k
  have gen := k.isGenericPoint_genericPoint ((zc_zcl.qsch_closed h.zcl))
  obtain ⟨x,hx,eq⟩ := gen.mem
  obtain ⟨t,c,hxt⟩ := exists_mem_comp hx
  have d := c.defined h.zcl
  suffices ht : AG.zcl s ⊆ t from ht.antisymm c.subset ▸ c.zi
  intro y hy
  refine d.mem_qsch.mp ((gen.specializes (h.zcl.mem_qsch.mpr hy)).mem_closed
    ((c.zc zc_zcl).qsch_closed d) ?_)
  exact eq ▸ d.mem_qsch.mpr hxt

lemma zi_preimage_qsupp {A : Set (qmodel X).X} : ZI (qsupp ⁻¹' A) ↔ IsIrreducible A := by
  rw [(defined_preimage_qsupp _).zi_iff,qsch_preimage_qsupp]

lemma zi_qconj_orbit (x : X) : ZI (range (fun σ => qconj σ x)) := by
  rw [show range (fun σ => qconj σ x) = qsupp ⁻¹' {qsupp x} from
    Subset.antisymm (by rintro _ ⟨σ,rfl⟩; exact qsupp_qconj σ x)
      (fun _ (e : qsupp _ = _) => exists_qconj e.symm), zi_preimage_qsupp]
  exact isIrreducible_singleton

end OAI.AlgebraicGeometry.ZilberPink.AG

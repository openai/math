module

public import OAI.NumberTheory.Langlands.AG.NormalChartedAPI
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Normalized closure of an open

Existence sufficient for lifting by `IntegralMap.exists_lift`.
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k}

lemma IsoAbove.onSet_normal {f : X ⟶ Y} {u}
    (h : IsoAbove f u) (n : NormalP (Y.onSet u).space) :
    NormalP (X.onSet (ptMap f ⁻¹' u)).space := by
  have := IsoAbove.iff_isIso.mp h
  rw [onSet_preimage]
  exact NormalP.of_iso (asIso ((Y.onSet u).preimageMap f)) n

private lemma closes {s : Set X.Pt} (n : NormalP (X.onSet s).space) :
    IsoAbove (X.red (closure s)).ι s := by
  obtain ⟨j,e⟩ := n.reduced.exists_red_lift (T := closure s)
    (X.onSet s).ι (by rw [range_ptMap_onSet]; exact subset_closure)
  intro A x h
  have q : (X.red (closure s)).ι.app (j.app ⟨x,h⟩) = x :=
    congrArg (·.app ⟨x,h⟩) e
  exact ⟨_,q,fun _ a => Subtype.ext (a.trans q.symm)⟩

private lemma red_dense {s : Set X.Pt} (c : ClosedImm (X.red (closure s)).ι) :
    Dense (ptMap (X.red (closure s)).ι ⁻¹' s) := by
  intro x
  rw [c.pt.isInducing.closure_eq_preimage_closure_image,
    Set.image_preimage_eq_inter_range,range_red,Set.inter_eq_self_of_subset_left subset_closure]
  change ptMap _ _ ∈ closure s
  exact Set.ext_iff.mp (range_red _) _ |>.mp ⟨x,rfl⟩

variable [ChartedAPI k] [ChartedNormalizationAPI k]

lemma Charted.normalizeOpen (hx : Charted X) {s} (o : IsOpen s)
    (n : NormalP (X.onSet s).space) :
    ∃ (Z : Space k) (g : Z ⟶ X), Charted Z ∧ NormalP Z ∧
      IntegralMap g ∧ PQPProper g ∧ IsoAbove g s ∧ Dense (ptMap g ⁻¹' s) := by
  have c := isClosed_closure (s := s)
  obtain ⟨Z,g,hz,p,h⟩ := (hx.red c.isLocallyClosed).normalization
  have closed := hx.red_closed c
  have a := closes n
  have b := h.isoAbove (o.preimage (continuous_ptMap _)) (a.onSet_normal n)
  refine ⟨_,_,hz,h.normal,h.integral.comp closed.finiteMap.integralMap,
    p.comp (hx.red_proper c),b.comp a,?_⟩
  refine (h.birational.preimage (red_dense closed)).mono ?_
  intro x hx
  rw [Set.mem_preimage,ptMap_comp]
  exact hx

lemma IsoAbove.normalizePreimage {f : X ⟶ Y} {u} (h : IsoAbove f u)
    (hx : Charted X) (n : NormalP Y) (o : IsOpen u) :
    ∃ (Z : Space k) (g : Z ⟶ X), Charted Z ∧ NormalP Z ∧
      IntegralMap g ∧ PQPProper g ∧ IsoAbove g (ptMap f ⁻¹' u) ∧
        Dense (ptMap g ⁻¹' ptMap f ⁻¹' u) :=
  hx.normalizeOpen (o.preimage (continuous_ptMap _))
    (h.onSet_normal (n.openImm (openImm_onSet o)))

end OAI.NumberTheory.Langlands.AG

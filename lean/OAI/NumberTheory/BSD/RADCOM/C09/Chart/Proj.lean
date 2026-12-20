module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive

/-!
# Projectors and graph degrees

In a lawful chart, an idempotent is rational iff its image and kernel
are regular, and its pole is the degree defect of this splitting.
This follows from the integral change of coordinates sending the product
of image with kernel to the graph.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob

variable {G : Sheet} {p : G.Arr}

lemma Sheet.Arr.Proj.comap_graph {X : G.Ob} (hp : p.Proj X) :
    (X.plusSwap X ⊚ X.id.shear).comap p.graph = X.box X p.im p.ker := by
  have idX : X.id :ₒ X ⟶ X := by wt
  refine Cut.ext_zip (X := X) (Y := X) (by wt) (by wt) ?_
  intro x hx y hy
  rwₒ [mem_comap, and_iff_right (by wt), comp_apply, idX.shear_zip, id_apply hx, plusSwap_zip,
    hp.toOn.zip_mem_graph hx, zip_mem_box hx hy, hp.mem_im, mem_ker, hp.src, and_iff_right hy]
  constructor
  · intro h
    have e : p x = x := by rw [← h, hp.apply_apply]
    refine ⟨e, ?_⟩
    rwa [map_add, e, add_eq_left] at h
  · rintro ⟨e,f⟩
    rw [map_add, e, f, add_zero]

namespace Chart.Law

variable {S : Shell G} {c : Chart S ℝ} {A : S.F}
variable (hc : c.Law) (hp : p.Proj (S.η A))

include hc

private lemma swapShearMatch (h : S.Ok A) :
    c.Match (S.plus A A) (S.plus A A) ((S.η A).plusSwap (S.η A) ⊚ (S.η A).id.shear) :=
  (((hc.integral_id h).shear hc).toMatch hc).trans hc (hc.match_swap h h)

include hp

lemma rational_proj_iff :
    c.Rational A A p ↔ c.Reg A p.im ∧ c.Reg A p.ker := by
  refine ⟨fun h => ⟨h.im hc, h.ker hc⟩, ?_⟩
  rintro ⟨i,k⟩
  have h := hc.ok i
  refine ⟨h, h, hp.toOn, ((hc.swapShearMatch h).reg_comap_iff ?_).mp ?_⟩
  · rw [S.eta_plus]
    exact hp.toOn.graph_le_full
  · rw [hp.comap_graph]
    exact hc.box i k

lemma deg_graph_proj (hi : c.Reg A p.im) (hk : c.Reg A p.ker) :
    c.deg (S.plus A A) p.graph = c.deg A p.im + c.deg A p.ker := by
  rw [← (hc.swapShearMatch (hc.ok hi)).deg_comap hc ((hc.rational_proj_iff hp).mpr ⟨hi,hk⟩).reg,
    hp.comap_graph, hc.deg_box hi hk]

lemma integral_proj_of_eq (hi : c.Reg A p.im) (hk : c.Reg A p.ker)
    (h : c.d A = c.deg A p.im + c.deg A p.ker) : c.Integral A A p :=
  ⟨(hc.rational_proj_iff hp).mpr ⟨hi,hk⟩,
   by rw [pole, hc.deg_graph_proj hp hi hk, h, sub_self]⟩

end Chart.Law

end OAI.NumberTheory.BSD.RADCOM

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Read
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Raise
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Crop
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellFacets

/-!
# Layer improvement

Use the raw increment bound on a piece where both prices are affine.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace World

open Assembly Assembly.Model _root_.MeasureTheory Filter

variable [Engine] {p : ℕ} [Fact p.Prime] {N L : Type}
variable [Nontrivial N] [Finite L] {D : Stage p N (.fixed L)}
variable {u v w : World D} {a : Apt N} {c d : Cell Plane}
variable {x y : D.model.A w 0} {q : Plane} {b b' : ℝ}

open scoped RealInnerProductSpace

omit [Engine] in
private lemma facets (hc : ¬c.IsCentral) :
    ∃ s : Finset Price, (c : Set Plane) = region s ∧
      (∀ f ∈ s, f.1 ≠ 0) ∧ ∃ f ∈ s, 0 < f.2 := by
  classical
  obtain ⟨s,hc',hs,h⟩ := c.exists_facets
  obtain ⟨f,hf,hf'⟩ := h hc
  refine ⟨s.image (fun f => (f.1,-f.2)),?_,?_,_,Finset.mem_image_of_mem _ hf,neg_pos.mpr hf'⟩
  · ext q
    rw [region,Set.mem_ofPred_eq,Finset.forall_mem_image]
    simp [hc',eval,← sub_eq_add_neg]
  · rw [Finset.forall_mem_image]
    exact hs

variable {F G : Plane → ℝ} {f g : Price} {r : ℝ}

omit [Engine] in
private lemma llen (hi : IntegrableOn (fun q => (F q - G q)⁺) c (Λ Plane))
    (hf : Set.EqOn F (eval f) c) (hg : Set.EqOn G (eval g) c)
    (hr : (∫ q in c, (F q - G q)⁺ ∂(Λ Plane)) < r) :
    (∫⁻ q in c, ENNReal.ofReal (eval f q - eval g q) ∂(Λ Plane)) < ENNReal.ofReal r := by
  have hn : 0 ≤ ∫ q in c, (F q - G q)⁺ ∂(Λ Plane) := integral_nonneg fun _ => posPart_nonneg _
  refine lt_of_eq_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff (hn.trans_lt hr)).mpr hr)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => posPart_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem c.measurableSet] with q hq
  simp [hf hq,hg hq,posPart_def]

private lemma affine (hc : ¬c.IsCentral) (hv : c.CompactVert)
    (hi : IntegrableOn (fun q => (F q - G q)⁺) c (Λ Plane))
    (hf : Set.EqOn F (eval f) c) (hg : Set.EqOn G (eval g) c) :
    Raise D F G c := by
  intro w a x hx r hr
  obtain ⟨v,hv',X,hX,hcX⟩ := represent_compact hv ((D.model.cuts w 0 a).on_proj c x)
  rw [Good.map_cuts] at hX
  have ho := (D.model.cuts v 0 a).on_proj c (D.model.map hv'.le x)
  have hrX : D.rawData.Secured v a X g := by
    apply hX.read_on hcX hc ho
    filter_upwards [hx.map hv'.le] with q hx hq
    simpa [hg hq,eval] using (hx hq).proj (c := c)
  rw [← hX.eq] at ho
  obtain ⟨s,he,hs,hgap⟩ := facets hc
  have rays := (Good.on_val hcX 0 a c s hs he (.inr hgap)).mp ho
  obtain ⟨k,hk,hpos⟩ := hgap
  obtain ⟨j,hj⟩ := rays k hk
  let t := max ((f.2-j.2) / k.2) 0
  have hle : f.2 ≤ (j + t • k).2 := by
    change f.2 ≤ j.2 + t * k.2
    have : f.2 - j.2 ≤ t * k.2 := (div_le_iff₀ hpos).mp (le_max_left ..)
    linarith
  have len := llen hi hf hg hr
  rw [he] at len
  obtain ⟨u,hu,hfX⟩ := CoreLaw.increment hX.data_live hs rays f hrX
    ⟨_,hj t (le_max_right ..),hle⟩ len
  refine ⟨u,Data.Cost.free_trans hv' hu, Eventually.of_forall fun q hq => ?_⟩
  rw [hf hq,← layer_proj_iff hq]
  have hX := hX.extend hu.le
  rw [Good.map_cuts,Good.map_trans] at hX
  exact hX.layer (Data.Compact.extend hcX hu.le) hfX q

lemma raise (hc : ¬c.IsCentral) (hv : c.CompactVert)
    (hi : IntegrableOn (fun q => (F q - G q)⁺) c (Λ Plane))
    (hF : PiecewisePrice F) (hG : PiecewisePrice G) :
    Raise D F G c := by
  obtain ⟨r,hr⟩ := hv
  exact Raise.by_pieces hc hi hF hG fun _ hd _ _ =>
    affine (fun h => hc (h.mono hd)) ⟨r,fun _ hq => hr _ (hd hq)⟩ (hi.mono_set hd)

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Layer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Means
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis

/-!
# Layer grades for compact raw readings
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

lemma grade_glue (hc : ¬c.IsCentral)
    (h : ∀ᵐ q ∂volume, q ∈ c → Layer a x q b) :
    Grade ((D.model.cuts w 0 a).proj c x) b := by
  refine grade_of_lt fun d hd => SpectrumLaw.glue hc ?_
  filter_upwards [h] with q h hq
  exact h hq d hd

variable {X : FixedRaw p L} {f : Plane}

open scoped RealInnerProductSpace

namespace Means

lemma read_iff (h : w.Means 0 X x) (hc : w.Compact X) :
    w.Read (a.site f) X b ↔
      ∀ (c : Cell Plane) r, (∀ z ∈ c, r ≤ ⟪f,z⟫ + b) →
        Grade ((D.model.cuts w 0 a).proj c x) r := by
  rw [← h.eq,← Good.read_iff hc]
  simp [Apt.atTime, Apt.site]

lemma layer (h : w.Means 0 X x) (hc : w.Compact X) (hr : w.Read (a.site f) X b) (q) :
    Layer a x q (⟪f,q⟫ + b) := by
  intro d hd
  have op : IsOpen {z | d < ⟪f,z⟫ + b} := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨c,hq,hs⟩ := Cell.exists_mem_subset (op.mem_nhds hd)
  exact ⟨c,hq,(h.read_iff hc).mp hr _ _ fun _ hz => le_of_lt (hs hz)⟩

lemma read (h : w.Means 0 X x) (hc : w.Compact X) (hx : Grade x b)
    (ha : ∀ᵐ q ∂volume, Layer a x q (⟪f,q⟫ + b)) : w.Read (a.site f) X b := by
  refine (h.read_iff hc).mpr fun c r hr => ?_
  by_cases hc : c.IsCentral
  · exact grade_proj (hx.mono (by simpa using hr 0 hc))
  · apply grade_glue hc
    filter_upwards [ha] with q ha hq
    exact ha.mono (hr q hq)

lemma read_on (h : w.Means 0 X x) (hs : w.Compact X) (hc : ¬c.IsCentral)
    (ho : (D.model.cuts w 0 a).On c x)
    (ha : ∀ᵐ q ∂volume, q ∈ c → Layer a x q (⟪f,q⟫ + b)) :
    w.Read (a.site f) X b := by
  refine (h.read_iff hs).mpr fun d r hr => ?_
  rw [← ho.proj_eq,CellCuts.proj_proj]
  refine grade_glue (fun hd => hc hd.2) ?_
  filter_upwards [ha] with q ha hq
  exact (ha hq.2).mono (hr q hq.1)

end Means

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

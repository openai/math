module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Read
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Raise
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis

/-!
# Global thresholds on raw signals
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

lemma layer_off (h : (D.model.cuts w 0 a).On c x) :
    ∀ᵐ q ∂volume, q ∉ c → ∀ b, Layer a x q b := by
  filter_upwards [c.closure_ae_eq] with q he hq b
  have hn : q ∉ closure (c : Set Plane) := fun h => hq (he.mp h)
  obtain ⟨d,hd,hs⟩ := Cell.exists_mem_subset (isClosed_closure.isOpen_compl.mem_nhds hn)
  rw [← layer_proj_iff hd, h.disjoint]
  · exact layer_zero
  · exact Cell.disjoint_iff_notMem.mpr fun _ hc hd => hs hd (subset_closure hc)

/-- Evaluation at zero time. -/
abbrev el (w : World D) (X : FixedRaw p L) := D.model.val w 0 X

/-- Global layer lower bound. -/
def High (w : World D) (a : Apt N) (X : FixedRaw p L) (F : Plane → ℝ) : Prop :=
  ∀ᵐ q ∂volume, Layer a (w.el X) q (F q)

variable {X : FixedRaw p L} {F G : Plane → ℝ}

lemma High.layers (h : w.High a X F) {s} : Layers a (w.el X) s F := h.mono fun _ h _ => h

lemma High.extend (h : w.High a X F) (hx : w.Compact X) (hs : w ≤ v) :
    v.High a X F := by
  filter_upwards [h] with q h
  simpa only [el, Good.map_val hs (hx.live 0)] using h.map hs

lemma High.le (h : w.High a X F) (hle : ∀ q, G q ≤ F q) : w.High a X G :=
  h.mono fun _ h => h.mono (hle _)

lemma Layers.extend {s} (h : Layers a (w.el X) s F) (hx : w.Compact X) (hs : w ≤ v) :
    Layers a (v.el X) s F := by simpa only [el, Good.map_val hs (hx.live 0)] using h.map hs

lemma high_of_layers (ho : (D.model.cuts w 0 a).On c (w.el X))
    (h : Layers a (w.el X) c F) : w.High a X F := by
  filter_upwards [layer_off ho,h] with q ho h
  classical
  exact if hq : q ∈ c then h hq else ho hq _

open scoped RealInnerProductSpace

variable {z : Plane}

lemma el_means (hx : w.Compact X) : w.Means 0 X (w.el X) := ⟨hx.live 0,rfl⟩

lemma high_read (hx : w.Compact X) (hr : w.Read (a.site z) X b) :
    w.High a X (fun q => ⟪z,q⟫ + b) :=
  .of_forall ((el_means hx).layer hx hr)

lemma High.read (h : w.High a X (fun q => ⟪z,q⟫ + b)) (hx : w.Compact X)
    (hg : Grade (w.el X) b) : w.Read (a.site z) X b :=
  (el_means hx).read hx hg h

lemma High.read_on (h : w.High a X (fun q => ⟪z,q⟫ + b)) (hx : w.Compact X)
    (hc : ¬c.IsCentral) (ho : (D.model.cuts w 0 a).On c (w.el X)) :
    w.Read (a.site z) X b :=
  (el_means hx).read_on hx hc ho h.layers

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

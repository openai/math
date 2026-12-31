module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Chart
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Parcel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fanout

/-!
# Chart angles and flat offsets
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {I : Batch}

open scoped Studio.Slices

variable (S : Finset (Place ℚ)) (p : Panel G) (x y z : ℕ)

theorem bay_laid : Laid I.all (bay S x : HD I G) := by
  unfold bay pike
  ultra
  simp

theorem purse_laid : Laid I.all (purse S z : HD I G) := by
  unfold purse pike
  ultra
  simp

theorem cellar_laid (w : ℕ) : Laid I.all (portBoth S x w : HD I G) := by
  unfold portBoth low pike
  ultra
  simp

theorem toll_laid : Laid I.all (toll S x : HD I G) := by
  unfold toll pike
  ultra
  simp

theorem coin_laid : Laid I.all (coin S z : HD I G) := by
  unfold coin pike
  ultra
  simp

theorem tab_laid : Laid I.all (tab S x : HD I G) := by
  unfold tab pike
  ultra
  simp

theorem cube_laid : Laid I.all (pike S x HB.cubeFee : HD I G) := by
  unfold pike
  ultra
  simp

theorem night_laid : Laid I.all (night p y : HD I G) := by
  simp only [night, leap, Jump.price, pike, Panel.bed, Packets.hbed_b]
  ultra
  simp

theorem float_laid (a b : ℝ) : Laid I.all (Arc.float S x a b : HD I G) := by
  unfold Arc.float Arc.stock
  ultra
  simp

variable {S p x y} {T : Finset ℕ} {d : HD I G} {W : HB I}

theorem Chart.angle (h : Chart p y (insert x T) W d) (ok : p.OK) (ld : Laid I.all d) :
    Angle p x y W T (d + night p y) where
  laid := ld.add (night_laid ..)
  unary := by simp [h.unary,night_unary]
  cool := h.cool
  bound := h.cool_bound ok
  watch hx hy out := by
    rw [night_off hy]
    exact (h.solid ok (by simp [hx,out])).nonneg

theorem float_chart (ne : x ≠ y) (a b : ℝ) :
    Chart p y (insert x T) 1 (Arc.float S x a b : HD I G) := by
  have small (r : ℝ) : |HB.const I r| ≪ₙ 1 :=
    (HB.const_nano_one r).abs (by rw [← map_neg]; exact HB.const_nano_one _)
  exact ((Chart.pike_in _ ne (Finset.mem_insert_self ..) le_rfl (small a)).neg).sub
    (Chart.pike_in _ ne (Finset.mem_insert_self ..) le_rfl (small b))

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon

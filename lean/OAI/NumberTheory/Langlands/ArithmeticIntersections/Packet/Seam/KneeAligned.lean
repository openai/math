module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.KneeLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
import OAI.NumberTheory.Langlands.MPMore

/-!
# Aligned knees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {α ι : Type} {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}

namespace Seam

open Langlands

variable {d e : ℝ} {X Y : α → MP G ι} {X₀ Y₀ : MP G ι}

namespace Aligned

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem smul_mono {a b : ℝ≥0} (h : a ≤ b) (U : MP G ι) : a • U ≤ b • U := by
  intro i x
  simpa using mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ b by exact_mod_cast h)
    ((U i).nonneg_apply x)

theorem const (hx : X₀.Jordan) : Aligned l (fun _ => X₀) X₀ where
  jordan := hx
  le c hc := .of_forall fun _ => by simpa using smul_mono hc.le X₀

theorem add (hx : Aligned l X X₀) (hy : Aligned l Y Y₀) :
    Aligned l (fun a => X a + Y a) (X₀ + Y₀) where
  jordan := hx.jordan.add hy.jordan
  le c hc := by
    filter_upwards [hx.le c hc, hy.le c hc] with a h k
    simpa [smul_add] using add_le_add h k

theorem vary {r : α → ℝ≥0} {r₀} (hr : Tendsto r l (𝓝 r₀)) (hx : X₀.Jordan) :
    Aligned l (fun a => r a • X₀) (r₀ • X₀) where
  jordan := hx.smul _
  le c hc := by
    have : ∀ᶠ a in l, c * r₀ ≤ r a := by
      rcases eq_zero_or_pos r₀ with h|h
      · simp [h]
      · exact hr.eventually (le_mem_nhds (mul_lt_of_lt_one_left h hc))
    filter_upwards [this] with a ha
    simpa only [← mul_smul] using smul_mono ha X₀

end Aligned

namespace Bend

variable {p : Prop}

theorem free (k : Knee l z m d e X Y X₀ Y₀) :
    Bend False l z m d e X Y X₀ Y₀ :=
  ⟨k, False.elim, False.elim⟩

theorem const (b : Band l z f m)
    (hx : X₀.mass < d) (hy : Y₀.mass < e)
    (jx : p → X₀.Jordan) (jy : p → Y₀.Jordan) :
    Bend p l z m d e (fun _ => X₀) (fun _ => Y₀) X₀ Y₀ :=
  ⟨.const b hx hy, fun hp => .const (jx hp), fun hp => .const (jy hp)⟩

theorem zero (b : Band l z f m) (hd : 0 < d) (he : 0 < e) :
    Bend p l z m d e (fun _ => (0 : MP G ι)) (fun _ => 0) 0 0 :=
  const b (by simpa) (by simpa) (fun _ => .zero) (fun _ => .zero)

theorem add_left {U V : MP G ι}
    (k : Bend p l z m (d - U.mass) (e - V.mass) X Y X₀ Y₀)
    (hu : p → U.Jordan) (hv : p → V.Jordan) :
    Bend p l z m d e (fun a => U + X a) (fun a => V + Y a) (U + X₀) (V + Y₀) :=
  ⟨k.toKnee.add_left, fun hp => (Aligned.const (hu hp)).add (k.ax hp),
    fun hp => (Aligned.const (hv hp)).add (k.ay hp)⟩

end Bend

theorem exists_model {U : MP G ι} (hu : U.Jordan) (hu1 : U.mass = 1)
    (k : Knee l z m d e X Y X₀ Y₀) :
    ∃ X' Y' X₁ Y₁, Bend (ι := ι) True l z m d e X' Y' X₁ Y₁ ∧
      (∀ a, (X a).mass = (X' a).mass) ∧
      (∀ a, (Y a).mass = (Y' a).mass) ∧
      X₀.mass = X₁.mass ∧ Y₀.mass = Y₁.mass ∧
      (∀ a, (X' a).support ⊆ U.support) ∧ (∀ a, (Y' a).support ⊆ U.support) := by
  let sc (Z : MP G ι) := Z.mass.toNNReal • U
  have eq (Z) : (sc Z).mass = Z.mass := by
    simp [sc, MP.mass_smul, hu1, Real.coe_toNNReal _ (MP.mass_nonneg _)]
  have supp (Z) : (sc Z).support ⊆ U.support := Finsupp.support_smul
  refine ⟨fun a => sc (X a), fun a => sc (Y a), sc X₀, sc Y₀,
    ?_, fun _ => (eq _).symm, fun _ => (eq _).symm, (eq _).symm, (eq _).symm,
    fun _ => supp _, fun _ => supp _⟩
  have hx := tendsto_real_toNNReal k.left_mass
  have hy := tendsto_real_toNNReal k.right_mass
  exact ⟨⟨hx.smul_const U, hy.smul_const U, by simpa [eq] using k.left,
    by simpa [eq] using k.right⟩, fun _ => .vary hx hu, fun _ => .vary hy hu⟩

end Seam

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

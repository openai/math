module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Album
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.RankHomScore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn

/-!
# Proximity and elementary properties of modelable flags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith Filter
open scoped Ac _root_.Topology NNReal

section
variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  {x y z : C} {i : IsoA x y} {j : IsoA y z}
  {F : Score (Sb x)} {G : Score (Sb y)} {H : Score (Sb z)}
  {a b : ℝ}

theorem Near.refl (F : Score (Sb x)) : Near (.refl x) F F 0 :=
  ⟨Mor.aid_scoreCost _, Mor.aid_scoreCost _⟩

theorem Near.symm (h : Near i F G a) : Near i.symm G F a := ⟨h.2,h.1⟩

theorem Near.trans (h : Near i F G a) (k : Near j G H b) :
    Near (i.trans j) F H (a+b) :=
  ⟨h.1.seq k.1, by rw [add_comm]; exact k.2.seq h.2⟩

theorem Near.mono (h : Near i F G a) (k : a ≤ b) : Near i F G b :=
  ⟨h.1.mono k,h.2.mono k⟩

theorem Near.tensor [Tensor C] [TensorMeasured C] {w : C} {e : IsoA z w} {K}
    (h : Near i F G a) (k : Near e H K b) :
    Near (i.tensor e) (F.tensor H) (G.tensor K) (a+b) :=
  ⟨h.1.tensor k.1, h.2.tensor k.2⟩

theorem Near.scale (h : Near i F G a) (k : 0 ≤ b) :
    Near i (F.scale b) (G.scale b) (b*a) :=
  ⟨h.1.scale k,h.2.scale k⟩

theorem scaled_tensor [Tensor C] [TensorMeasured C] (F : Score (Sb x))
    (G : Score (Sb y)) (a : ℝ) :
    (F.tensor G).scale a = (F.scale a).tensor (G.scale a) := by
  simp [Score.tensor_def,Score.cyl,Score.lcyl,Score.add_scale]

theorem Near.next {H} (h : Near i F G a) (k : Near (.refl y) G H b) :
    Near i F H (a+b) := by
  have eq : i.trans (.refl _) = i := IsoA.ext (Mor.seq_aid _)
  exact eq ▸ h.trans k

theorem no_marks (i : IsoA x y) : Near i 0 0 0 :=
  ⟨Mor.scoreCost_zero _, Mor.scoreCost_zero _⟩

private theorem pay_zero :
    (aid x).ScoreCost F 0 a ↔ F ≤ Score.constant a := by
  simp [Mor.ScoreCost,Score.zero_def,Score.ge_constant,Score.le_def]

private theorem zero_pay :
    (aid x).ScoreCost 0 F a ↔ Score.constant (-a) ≤ F := by
  simp [Mor.ScoreCost,Score.zero_def,Score.ge_constant,Score.le_def]
  constructor
  · intro h t
    have e : t + a ≤ 0 ↔ t ≤ -a := by constructor <;> intro <;> linarith
    simpa only [e, add_sub_cancel_right] using h (t+a)
  · intro h s
    have e : s - a ≤ -a ↔ s ≤ 0 := by constructor <;> intro <;> linarith
    simpa only [e] using h (s-a)

theorem bounded_iff : F.Bounded ↔ ∃ d, Near (.refl x) F 0 d := by
  constructor
  · rintro ⟨a,b,l,u⟩
    exact ⟨max (-a) b, (pay_zero.mpr u).mono (le_max_right ..),
      (zero_pay (a := -a) |>.mpr (by simpa)).mono (le_max_left ..)⟩
  · rintro ⟨d,l,u⟩
    exact ⟨-d,d,zero_pay.mp u,pay_zero.mp l⟩

theorem Near.bounded (h : Near i F G a) (k : G.Bounded) : F.Bounded := by
  obtain ⟨d,w⟩ := bounded_iff.mp k
  have n := (h.next w).trans (no_marks i.symm)
  have eq : i.trans i.symm = .refl x := IsoA.ext i.hom_inv
  rw [eq] at n
  exact bounded_iff.mpr ⟨_,n⟩

theorem bounded_scale (h : F.Bounded) (k : 0 ≤ b) : (F.scale b).Bounded := by
  obtain ⟨d,w⟩ := bounded_iff.mp h
  exact bounded_iff.mpr ⟨b*d, by simpa using w.scale k⟩

end

variable {R : Arith} [Compatible R] {W : Set R.Place}
variable {x y : R.Bundle} {F : Badge x} {G : Badge y} {m : ℕ → Facsimile W x}

theorem bounded_hue (h : x.BoundedSlopes) (c) : (hue x c).Bounded :=
  bounded_scale (Bundle.boundedSlopes_iff_bounded.mp h) c.coe_nonneg

theorem hue_scale (x : R.Bundle) (c d : ℝ≥0) :
    (hue x c).scale d = hue x (c*d) := by
  rw [mul_comm]
  exact Score.scale_scale _ c.coe_nonneg d.coe_nonneg

theorem hue_zero (x : R.Bundle) : hue x 0 = 0 := Score.scale_zero _

theorem hue_one (x : R.Bundle) : hue x 1 = x.hn := Score.scale_one _

theorem Converges.bounded (h : Converges m F) (n) : Bundle.BoundedSlopes (m n).obj := by
  obtain ⟨_,_,k⟩ := h
  exact (k n).bounded

theorem Converges.flagBound (h : Converges m F) : F.Bounded := by
  obtain ⟨_,_,k⟩ := h
  exact (k 0).near.symm.bounded (bounded_hue (k 0).bounded _)

theorem Modelable.bounded (h : Modelable W F) : F.Bounded := h.choose_spec.flagBound

theorem Good.bounded {u : library W} (h : Good u) (c) : (accent u c).Bounded :=
  bounded_scale h.2.bounded c.coe_nonneg

theorem shrink_limit : Tendsto (fun n => (shrink n : ℝ)) atTop (𝓝 0) := by
  simp only [shrink, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem Converges.refl (hx : x.BoundedSlopes) :
    Converges (W := W) (x := x) (fun _ => Model.refl _) 0 := by
  obtain ⟨d,w⟩ := bounded_iff.mp (Bundle.boundedSlopes_iff_bounded.mp hx)
  refine ⟨fun n => shrink n * d, by simpa using shrink_limit.mul_const d,
    fun n => ⟨hx,?_⟩⟩
  have e := w.scale (shrink n).coe_nonneg
  rw [Score.zero_scale] at e
  exact e

theorem Modelable.zero (hx : x.BoundedSlopes) : Modelable W (x := x) 0 :=
  ⟨_,.refl hx⟩

theorem Good.unit : Good (tUnit (library W)) := by
  have h : R.unit.BoundedSlopes := NeutralTensor.unit.boundedSlopes
  exact ⟨h,.zero h⟩

/-- Bridge hypothesis for the interim theorems; supplied by the slope tensor theorem. -/
class ProductHN (R : Arith) [Compatible R] : Prop where
  eq : ∀ x y : R.Bundle, (x.tensor y).hn = x.hn.tensor y.hn

variable [ProductHN R]

theorem hue_tensor (x y : R.Bundle) (c) :
    hue (x.tensor y) c = (hue x c).tensor (hue y c) := by
  rw [hue,ProductHN.eq,scaled_tensor]

theorem Converges.tensor {m' : ℕ → Facsimile W y}
    (h : Converges m F) (k : Converges m' G) :
    Converges (x := x.tensor y) (fun n => (m n).tensor (m' n)) (F.tensor G) := by
  obtain ⟨d,ld,fd⟩ := h
  obtain ⟨e,le,fe⟩ := k
  refine ⟨fun n => d n + e n, by simpa using ld.add le,
    fun n => ⟨(fd n).bounded.tensor (fe n).bounded, ?_⟩⟩
  change Near _ (hue (Bundle.tensor (m n).obj (m' n).obj) _) _ _
  erw [hue_tensor]
  exact (fd n).near.tensor (fe n).near

theorem Modelable.tensor (h : Modelable W F) (k : Modelable W G) :
    Modelable W (x := x.tensor y) (F.tensor G) :=
  ⟨_, h.choose_spec.tensor k.choose_spec⟩

theorem Good.tensor {u v : library W} (h : Good u) (k : Good v) :
    Good (u ⊗ₒ v) :=
  ⟨h.1.tensor k.1,h.2.tensor k.2⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

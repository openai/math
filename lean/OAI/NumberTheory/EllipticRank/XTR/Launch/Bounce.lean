module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Rack

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

open Dither

namespace Stock

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C} {V : C.Obj}
variable {T : NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
    {pos : 0 < V.dim} (z : Stock T pos)

variable (U W : (room T pos).Ray)

/-- Ray → graded ray (per sample, clamp cuts to sector). -/
def bounce : z.tray.lab.Ray :=
  ⟨fun w => (z.piece w).see (U (ifst w)), by legal⟩

@[legal] theorem legal_bounce : Legal z.bounce := by unfold bounce; legal

@[labEval] theorem bounce_val (w) :
    z.bounce U w = (z.piece w).see (U (ifst w)) := rfl

@[simp] theorem bounce_zero : z.bounce 0 = 0 := by
  pilot z.tray.lab; intro; exact Sector.see_zero _

theorem bounce_smoke (b) : smoke (z.bounce U) b ≤ smoke U b := by
  refine le_trans (le_of_eq (z.pay_tray_const (fun t i j =>
    ((z.part t i j).see (U t)).excess 0 (G.res b)))) ?_
  unfold smoke
  pilot (room T pos); intro t; focus_sum; intro i
  simpa only [Sector.see_zero] using
    ((bins G).slices i (z.X full t)).excess (U t) 0 (G.res b)

def loss := U.d2 W - (z.bounce U).d2 (z.bounce W)

theorem loss_formula :
    z.loss U W = (room T pos).stat (fun t => (bins G).loss (U t) (W t) (z.X full t)) := by
  have h := z.pay_tray_const (fun t i j =>
    ((z.part t i j).see (U t)).d ((z.part t i j).see (W t)) ^ 2)
  change (z.bounce U).d2 (z.bounce W) = _ at h
  rw [loss,h]
  pilot (room T pos); intro t
  unfold Bins.loss; focus_sum; intro; rfl

@[scoped trop_trigger loss] theorem loss_nn : 0 ≤ z.loss U W := by
  rw [z.loss_formula]
  pilot (room T pos); intro; exact Bins.loss_nonneg ..

theorem bounce_d2 : (z.bounce U).d2 (z.bounce W) ≤ U.d2 W :=
  sub_nonneg.mp (z.loss_nn ..)

theorem bounce_near {p} {U W} (e : U ≈ᵣ[p] W) :
    z.bounce U ≈ᵣ[p] z.bounce W := by trop only [z.bounce_d2 U W,e]

theorem loss_edge (X Y : (room T pos).Ray) :
    z.loss U W ≤ gap U W X Y + z.loss U X + z.loss W Y := by
  rw [gap_eq,z.loss_formula,z.loss_formula,z.loss_formula]
  pilot (room T pos); intro; exact Bins.loss_edge ..

/-- Grading hinge estimate; tails at `spark`, error bill uses cube quad gap
(comparison zero). -/
theorem loss_price :
    z.loss U W ≤
      (16 * G.res spark / (bins G).ht) *
      (1/4 * gap U (z.X full) W 0 +
        (bins G).err * ((U.energy + 1) + (W.energy + 1))) +
      2 * smoke U spark + 2 * smoke W spark := by
  rw [z.loss_formula, gap_eq]
  unfold smoke
  pilot (room T pos); intro t
  apply ((bins G).loss_zero_bound (U t) (W t) (z.X full t) 0 (by rtrop)
    (show 0 ≤ G.res spark by rtrop)).trans
  rw [← mul_div_assoc, ← div_mul_eq_mul_div, Bins.bill]
  have d (F : (room T pos).Ray) : (F t).d₁ 0 ≤ (F t).pair (F t) + V.dim := by
    stage (F t) (F t); intro x; intros
    rw [sub_zero]; exact abs_le.mpr ⟨by nlinarith [sq_nonneg (2*x+1)],by nlinarith [sq_nonneg (2*x-1)]⟩
  rw [div_eq_inv_mul _ (4:G.R), one_div]
  gcongr
  · rtrop
  · rtrop
  · exact d U
  · exact d W

/-- Preserve distances through ruby between antipodes. -/
theorem light_pair (a) :
    z.loss (z.X a) (z.X (oppSet a)) ≺ₐ[ruby G] 1 := by
  have r : Rect a full (oppSet a) ∅ := by simpa [full] using rect_oppSet a full
  have h := (z.thin r).cheap
  rw [z.empty] at h
  xrtrop only [h,z.mild a,z.mild (oppSet a),z.smoke_spark a,z.smoke_spark (oppSet a),
    z.loss_price (z.X a) (z.X (oppSet a))]

abbrev cast (r : Reads) := z.bounce (z.X r)

@[legal] theorem legal_cast : Legal z.cast := by unfold cast; legal
@[simp] theorem cast_empty : z.cast ∅ = 0 := by simp [cast]

/-- Preserve distances through ruby between arbitrary vertices,
since edge loss costs at most quad gap plus diagonal losses. -/
theorem cast_pair (a b) : (z.cast a).d2 (z.cast b) =ₐ[ruby G] (z.X a).d2 (z.X b) := by
  have h := (z.thin (rect_oppSet a b)).cheap
  have g : z.loss (z.X a) (z.X b) ≺ₐ[ruby G] 1 := by
    rtrop only [z.loss_edge (z.X a) (z.X b) (z.X (oppSet a)) (z.X (oppSet b)),
      h,z.light_pair a,z.light_pair b]
  unfold loss at g; unfold cast; trop

theorem cast_energy (a) : (z.cast a).energy =ₐ[ruby G] (z.X a).energy := by
  simpa using z.cast_pair a ∅

theorem cast_thin {a b c d} (r : Rect a b c d) :
    Thin (pearl G) (z.cast a) (z.cast b) (z.cast c) (z.cast d) := by
  have h := (z.thin r).cheap
  constructor; unfold gap at *
  rtrop only [h,z.cast_pair a b,z.cast_pair b c,z.cast_pair c d,
    z.cast_pair d a,z.cast_pair a c,z.cast_pair b d]

theorem cast_mild (a) : (z.cast a).Mild (nGoal G) := by rtrop only [z.cast_energy a,z.mild a]

/-- Trim raw total. -/
def trim : (room T pos).Ray :=
  ⟨fun t => (bins G).trim (z.X full t), by legal⟩
@[labEval] theorem trim_val (t) : z.trim t = (bins G).trim (z.X full t) := rfl

theorem trim_near : z.X full ≈ᵣ[ruby G] z.trim := by
  have h : (z.X full).d2 z.trim ≤ smoke (z.X full) spark := by
    unfold smoke; pilot (room T pos); intro t
    unfold Bins.trim Flag.excess
    rw [show G.res spark = G.res' spark (by trop) from rfl]
    stage (z.X full t) (z.X full t); intro x; intros
    rw [right_edge]
    xtrop
  trop only [h,z.smoke_spark full]

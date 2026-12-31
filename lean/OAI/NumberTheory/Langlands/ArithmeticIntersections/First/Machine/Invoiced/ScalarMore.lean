module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Invoiced.Invoice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.ClusterTools
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Laws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.AlbumHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Upper

/-!
# Further scalar claims

* Grouping estimate on the first tape.
  For cluster crossings see `Price.ClusterTools`.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace First.Machine

open Price Mixed

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {F K : GField} {L : ℝ}

/-- First-tape upper bound for any subset of colors. -/
lemma Invoiced.colored_upper (h : M.Invoiced) (m : o.Axes) (W : o.Width)
    (B : Box L) (s : Set F.G) (hl : B.band.len ≤ 1) :
    M.h (M.slot F m W (B.colored s)) ≤
      ((m.r F * (B.colored s).moment * (W.w + B.age * rate F B.band.len) : ℝ) : EReal) := by
  have eq : B.colored s = Profile.colored B.band.lo (B.band.lo + B.band.len) s B.age := by
    rw [FBand.len, add_sub_cancel]
    rfl
  rw [eq]
  exact colored_height_upper s _ B.band.len_pos hl B.pos.le (m.r_nonneg _)
    W.nonneg (fun _ _ => h.arch _) (d := fun f => M.h (M.slot F m W f))
    (h.height F m W) (fun _ hs hw => (h.full F m W _ hs hw).le)

/-- Grouped first-tape bound. Uses the log root discriminant of the
**smaller** Galois field. -/
lemma Invoiced.subfield (h : M.Invoiced) (hv : M.Slots) (hFK : F ≤ K)
    (m : o.Axes) (W : o.Width) (B : Box L) (s : Set F.G) (hl : B.band.len ≤ 1) :
    M.h (M.slot K m W (refineSlot hFK (B.colored s))) ≤
      ((m.r K * (B.colored s).moment * (W.w + B.age * rate F B.band.len) : ℝ) : EReal) := by
  obtain ⟨a⟩ := hv.amp hFK
  rw [a.height (show (B.colored s).Step from Profile.step_bar ..), a.r_eq, mul_assoc _ (m.r F),
    mul_assoc, ← nsmul_eq_mul, EReal.coe_nsmul]
  exact nsmul_le_nsmul_right (h.colored_upper m W B s hl) _

end First.Machine

end OAI.NumberTheory.Langlands.ArithmeticIntersections

module
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.NetDefs
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross

/-!
# Star algebra
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.KNet
open Sheet Cut Ob Arr

variable {W : Coh} {G : QGroup} {ι : Type*}
variable (N : KNet W G ι) (T : Kernel W G)

/-- Lifted arrow in diagonal and window constraints. -/
@[expose] def ar (i : ι) : W.G.Arr := (W.η.ob T.obj).id * N.arrow i

/-- Window: using rectangles instead of diagonals. -/
@[expose] def win (L : W.G.Cut) (F : Profile G) (P : ι → Profile G) (z : Z G) : W.G.Cut :=
  meets (L * N.mask) fun i =>
    (N.ar T i).comap (T.rect (N.tape i) F ((P i).rt z) * (W.η.ob (N.side i)).full)

variable (L : W.G.Cut) (F : Profile G) (P : ι → Profile G) (z : Z G)

theorem diag_eq :
    N.diag T L P = meets (L * N.mask) fun i =>
      (N.ar T i).comap (T.diag (N.tape i) (P i) * (W.η.ob (N.side i)).full) := rfl

variable [W.Metric]

theorem win_le : N.win T L F P z ≤ L * N.mask := meets_le_self ..

theorem diag_le_win {Q : ι → Profile G}
    (h : ∀ i, T.diag (N.tape i) (P i) ≤ T.rect (N.tape i) F ((Q i).rt z)) :
    N.diag T L P ≤ N.win T L F Q z :=
  meets_mono le_rfl fun i => comap_mono _ (mul_le_mul_left (h i) _)

open Filter Topology in
theorem tendsto_diag {α : Type*} [Finite ι] {l : Filter α} {p : α → ι → Profile G}
    (h : ∀ i, Tendsto (fun t => T.diag (N.tape i) (p t i)) l (𝓝 (T.diag (N.tape i) (P i)))) :
    Tendsto (fun t => N.diag T L (p t)) l (𝓝 (N.diag T L P)) :=
  tendsto_const_nhds.meets fun i =>
    ((continuous_comap _).tendsto _).comp ((h i).mul tendsto_const_nhds)

namespace Basic

variable {N T} (h : N.Basic)
include h

theorem kernel_full : N.kernel P z ≤ (W.η.ob N.obj).full :=
  (N.kernel_le ..).trans h.mask.le

variable [W.Strict]

omit [W.Metric] in
theorem ar (hb : W.Bundle T.obj) (i : ι) :
    W.Integral (T.obj * N.obj) (T.obj * (N.tape i).obj * N.side i) (N.ar T i) := by
  rw [mul_assoc]
  exact (W.integral_id hb).mul (h.arrow i)

omit [W.Metric] in
private theorem pull_rect (ht : T.Basic) (i : ι) (Q : Profile G) :
    (N.ar T i).comap (T.rect (N.tape i) F Q * (W.η.ob (N.side i)).full) =
      (W.η.ob T.obj).cross (W.η.ob N.obj) (T.ker F)
        ((N.arrow i).comap ((N.tape i).ker Q * (W.η.ob (N.side i)).full)) := by
  have tgt : (N.arrow i).tgt = W.η.ob (N.tape i).obj * W.η.ob (N.side i) := by
    rw [(h.arrow i).on.tgt, W.η.ob_mulT]
  rw [KNet.ar, Kernel.rect, Coh.cyl,
    ← cross_bot_right (_ * _) _ (Ob.cross ..),
    cross_assoc, cross_bot_right, ← tgt,
    comap_id_mul_cross (ht.ker_le F) _, (h.arrow i).on.src]
  rw [tgt]
  exact mul_le_full ((h.tape i).ker_le Q) le_rfl

/-- Window is a two-step rectangular sum. -/
theorem win_eq (ht : T.Basic) (hl : L ≤ (W.η.ob T.obj).full) :
    N.win T L F P z =
      (L ⊓ T.ker F) * N.mask ⊔ L * N.kernel P z := by
  suffices N.win T L F P z =
      L * N.mask ⊓ (W.η.ob T.obj).cross (W.η.ob N.obj) (T.ker F) (N.kernel P z) by
    rw [this, mul_inf_cross hl (ht.ker_le F) h.mask.le (h.kernel_full P z),
      inf_eq_right.mpr (N.kernel_le P z)]
  rw [kernel, cross_meets_right (ht.ker_le F) h.mask.le,
      ← meets_inf_left, inf_eq_left.mpr]
  · simp only [win, h.pull_rect F ht]
  · exact (mul_le_mul_left hl _).trans le_sup_right
  · intro i
    rw [← (h.arrow i).on.src]
    exact comap_le_full ..

end Basic
end OAI.NumberTheory.BSD.RADCOM.KNet

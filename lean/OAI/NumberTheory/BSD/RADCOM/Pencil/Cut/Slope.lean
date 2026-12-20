module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BundleDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.KernelCall
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTail

/-!
# Slopes and calls on pencil modules

* Separated: one-sided stochastic domination (and so call monotonicity)
  along all positive steps. Via high-slope stable cuts.
* Lex: second difference of call is row call defect, hence nonnegative.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} [T.Laws] {W : Coh} [W.Metric]
variable {F : Pen T W.C}

variable {u v d : HMat ℕ}

omit [T.Laws] in
theorem Bun.stable_hi (b : F.Bun) (t) :
    F.gen.Stable (fun u => W.hi (F.obj u) t) where
  le hu := (b hu).hi_le_full t
  action hu hv _ := (W.integral_eta (b hu) (b hv) (F.map_on ..)).map_hi t

omit [T.Laws] in
theorem Bun.stable_lo (b : F.Bun) (t) :
    F.gen.Stable (fun u => W.lo (F.obj u) t) where
  le hu := (b hu).lo_le_full t
  action hu hv _ := (W.integral_eta (b hu) (b hv) (F.map_on ..)).map_lo t

namespace Separated

variable [Steps] (h : F.Separated) (b : F.Bun)
include h b

theorem tailLE (hu : u ∈ F.dom) (hv : v ∈ F.dom) (le : u ≤ v) :
    (W.slope (F.obj u)).TailLE (W.slope (F.obj v)) := by
  intro t
  rw [(b hu).slope_Ici, (b hv).slope_Ici]
  exact (b.stable_hi t).rank_mono h.gen F.gen.isLocal_loc hu hv le

theorem call_mono (t : ℝ) :
    MonotoneOn (fun u => (W.slope (F.obj u)).call t) F.dom :=
  fun _ hu _ hv le => (h.tailLE b hu hv le).callLE t

theorem d_le (hu : u ∈ F.dom) (hv : v ∈ F.dom) (le : u ≤ v)
    (eq : W.r (F.obj u) = W.r (F.obj v)) :
    W.d (F.obj u) ≤ W.d (F.obj v) := by
  rw [← (b hu).slope_moment, ← (b hv).slope_moment]
  exact (h.tailLE b hu hv le).moment (by rw [(b hu).slope_mass, (b hv).slope_mass, eq])

theorem put_anti (hu : u ∈ F.dom) (hv : v ∈ F.dom) (le : u ≤ v)
    (eq : W.r (F.obj u) = W.r (F.obj v)) (t : ℝ) :
    (W.slope (F.obj v)).put t ≤ (W.slope (F.obj u)).put t :=
  (h.tailLE b hu hv le).putLE (by rw [(b hu).slope_mass, (b hv).slope_mass, eq]) t

theorem call_sub_le (hu : u ∈ F.dom) (hv : v ∈ F.dom) (le : u ≤ v)
    (eq : W.r (F.obj u) = W.r (F.obj v)) (t : ℝ) :
    (W.slope (F.obj v)).call t - (W.slope (F.obj u)).call t ≤
      W.d (F.obj v) - W.d (F.obj u) := by
  have k := h.put_anti b hu hv le eq t
  rw [(b hu).slope_put, (b hv).slope_put, eq] at k
  rw [(b hu).slope_call, (b hv).slope_call]
  linarith only [k]

end Separated

namespace Lex

variable [W.Strict] (h : F.Lex) (b : F.Bun)
include h b

omit [T.Laws] in
theorem callDefect_row (hu : u ∈ F.dom) (hon : d.On F.supp) (hd : d.Step)
    {s t} (p : T.Pencil d s t) (r : ℝ) :
    W.callDefect (F.row u d s t) r =
      (W.slope (F.obj u)).call r + (W.slope (F.obj (u+d+d))).call r -
        2 * (W.slope (F.obj (u+d))).call r := by
  have z := h.lexAt hu hon hd p
  have bv := b (h.add_step hu hon hd)
  rw [W.callDefect_eq_of_exact (b hu) (F.col_on ..) (F.row_on ..) z.mono z.exact,
    W.slope_plus bv bv, SLaw.call_add, two_mul]

theorem call_convex (hu : u ∈ F.dom) (hon : d.On F.supp) (hd : d.Step) (r : ℝ) :
    2 * (W.slope (F.obj (u+d))).call r ≤
      (W.slope (F.obj u)).call r + (W.slope (F.obj (u+d+d))).call r := by
  obtain ⟨s,t,p⟩ := T.exists_pencil hd
  rw [← sub_nonneg, ← h.callDefect_row b hu hon hd p r]
  have hv := h.add_step hu hon hd
  exact W.callDefect_nonneg ((b hv).plus (b hv)) (b (h.add_step hv hon hd))
    (F.row_on ..) r

end Lex

end OAI.NumberTheory.BSD.RADCOM.Pen

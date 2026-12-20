module

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI.Tape
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI.Lower

/-!
# Kernel proposals on a limit tape

Lift generic evaluation kernel limits and bound quotient degrees.
No slot links required.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
open Sheet Filter Topology

variable {ι : Type*} {U : Ultrafilter ι}
  {W : ι → Coh} [∀ i, (W i).Here] {V : Coh} [V.Here]
  {P : GoodSet} {X : ∀ i, (W i).C.RF} {R : V.C.RF} {c : ℝ}

variable [Small.{1} ι] [UPTheory] {L : Limit U W V}

variable (h : TestRF U P X R c)

variable {T : V.C.Radial} (a : L.Cover (fun i => (X i).tape) T)

open OAI.NumberTheory.HeckeWeil.AR

set_option linter.unusedSectionVars false

def K (B : Box) (w : ℝ) : V.G.Cut :=
  (a.pt w).g.cut (fun i => (X i).evalKer B w)

include h

theorem integral_eval (B : Box) (w : ℝ) :
    ∀ᶠ i in U, (W i).Integral ((X i).T w) ((X i).S B w) ((W i).η.arr ((X i).eval B w)) := by
  filter_upwards [h.bundle_T w,h.bundle_S B w,h.valid] with i t s hi
  exact (W i).integral_eta t s (hi.eval ..)

theorem reg_evalKer (B : Box) (w : ℝ) :
    ∀ᶠ i in U, (W i).Reg ((X i).T w) ((X i).evalKer B w) := by
  filter_upwards [h.bundle_T w,h.valid] with i t hi
  exact t.reg_ker (hi.eval ..).src

theorem cut_K (B : Box) (w : ℝ) :
    (a.pt w).g.Cut (fun i => (X i).evalKer B w) (K a B w) :=
  (a.pt w).g.cut_self ((h.reg_evalKer B w).mono fun _ b => b.le)

theorem mono_K {B A : Box} (l : A ≤ B) (w : ℝ) :
    K a B w ≤ K a A w := by
  refine (h.cut_K ..).mono (h.cut_K ..) ?_
  filter_upwards [h.laws] with i hi
  unfold Table.evalKer
  rwₒ [← hi.res_eval l, Map.arr_compT]
  exact Arr.ker_le_ker_comp ..

theorem radix_K (B : Box) (p : Nat.Primes) (u v : ℝ) :
    (V.η.arr (T.rad p u v)).map (K a B u) ≤ K a B v := by
  refine ((a.rad p u v).eta.map (h.cut_K ..)).mono (h.cut_K ..) ?_
  filter_upwards [h.laws] with i hi
  unfold Table.evalKer
  rwₒ [Arr.map_le_iff_le_comap,← Arr.ker_comp,← Map.arr_compT,(hi.eval_hom B).rad,Map.arr_compT]
  exact Arr.ker_le_ker_comp ..

variable {p : Nat.Primes} (hp : p ∈ P) {B : Box} {w : ℝ}
    (hw : B.h * logPrime p ≤ w)
include hp hw

theorem codim_K : (V.η.ob (T.obj w)).codim (K a B w) = c * R.ρ * B.mass :=
  tendsto_nhds_unique ((a.pt w).g.rk.sub (h.cut_K a B w).len) (h.eval_codim hp hw)

theorem bound'_K {Y : ∀ i, (W i).G.Cut}
    (hy : ∀ᶠ i in U, (W i).Reg ((X i).S B w) (Y i))
    (small : Tendsto (fun i => len (Y i)) U (𝓝 0))
    {δ : ℝ} (large : ∀ᶠ i in U, δ ≤ (W i).deg ((X i).S B w) (Y i)) :
    V.Reg (T.obj w) (K a B w) ∧ V.qdeg (T.obj w) (K a B w) ≤ c * V.d (R.S B w) - δ :=
  Ultra.BLink.qdeg_ker_le (a := a.pt w) (h.integral_eval B w) (h.cut_K ..)
    (by simpa only [sub_self] using (h.rank_S B w).sub (h.eval_len hp hw))
    (h.degree B w) (h.ui B w) hy small large

theorem bound_K :
    V.Reg (T.obj w) (K a B w) ∧ V.qdeg (T.obj w) (K a B w) ≤ c * V.d (R.S B w) := by
  rw [← sub_zero (c * _)]
  exact h.bound'_K a hp hw ((h.bundle_S B w).mono fun _ b => b.reg_bot)
    (by simp) ((h.bundle_S B w).mono fun _ b => b.deg_bot.ge)

end OAI.NumberTheory.BSD.RADCOM.Coh.TestRF

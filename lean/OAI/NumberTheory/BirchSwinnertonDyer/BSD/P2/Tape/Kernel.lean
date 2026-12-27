module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.KernelDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Extend.Extend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Lattice

/-!
# Kernel cuts on a tape

These are the purely rank-continuous consequences of the Tape.Base laws,
for nonnegative profiles (compactly supported or with tails).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter Topology

namespace BSD.P2.Tape
open H SharedCat

variable {A : Arith} (T : Tape A) [T.Base] {p q : Profile}

theorem kernel_eq_cut (w : ℝ) (hp : 0 ≤ p) {P : Pole}
    (hP : 0 ≤ P) (ha : P.IsAnchor) (he : p.toFun =ᵐ[volume] fun z => P (.inr z)) :
    T.kernel w p = T.cut w P := by
  exact Extend.kernel_eq_cut T w hp hP ha he

@[simp] theorem kernel_zero (w : ℝ) : T.kernel w 0 = ⊤ := by
  exact Extend.kernel_zero T w

theorem size_kernel (w : ℝ) (hp : 0 ≤ p) :
    size (T.kernel w p) = (w - p.mu)⁺ := by
  exact Extend.size_kernel T w hp

theorem kernel_sup (w : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    T.kernel w (p ⊔ q) = T.kernel w p ⊓ T.kernel w q := by
  exact Extend.kernel_sup T w hp hq

theorem dist_kernel_le (w : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    dist (T.kernel w p) (T.kernel w q) ≤ |p - q|.mu := by
  exact Extend.dist_kernel_le T w hp hq

theorem kernel_inf {w : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : (p ⊔ q).mu ≤ w) :
    T.kernel w (p ⊓ q) = T.kernel w p ⊔ T.kernel w q := by
  exact Extend.kernel_inf T hp hq hw

theorem pull_incl_kernel {w v : ℝ} {P : Pole} (hP : 0 ≤ P) (ha : P.IsPin)
    (hv : v = w + P.width) (hp : 0 ≤ p) :
    pullCut (T.incl w v P) (T.kernel v p) = T.kernel w p := by
  exact Extend.pull_incl_kernel T hP ha hv hp

theorem pull_radix_kernel {w v : ℝ} (r : Nat.Primes) (h : w ≤ v) (hp : 0 ≤ p) :
    pullCut (T.radix r w v) (T.kernel v p) = T.kernel w p := by
  exact Extend.pull_radix_kernel T r h hp

theorem kernel_eq_bot_iff (w : ℝ) (hp : 0 ≤ p) :
    T.kernel w p = ⊥ ↔ w ≤ p.mu := by
  rw [← size_eq_zero, T.size_kernel w hp, posPart_eq_zero, sub_nonpos]

theorem kernel_antitone (w : ℝ) (hp : 0 ≤ p) (hle : p ≤ q) : T.kernel w q ≤ T.kernel w p := by
  simpa only [sup_eq_right.mpr hle] using
    (T.kernel_sup w hp (hp.trans hle)).trans_le inf_le_left

theorem kernel_congr (w : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p =ᵐ[volume] q) :
    T.kernel w p = T.kernel w q := by
  rw [← dist_le_zero]
  refine (T.dist_kernel_le w hp hq).trans (integral_eq_zero_of_ae ?_).le
  filter_upwards [he] with z hz
  simp [hz]

theorem kernel_anti_ae (w : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p ≤ᵐ[volume] q) :
    T.kernel w q ≤ T.kernel w p := by
  refine le_trans ?_ (T.kernel_antitone w hp (le_sup_left (b := q)))
  refine (T.kernel_congr w hq (hp.trans le_sup_left) ?_).le
  filter_upwards [he] with z hz
  simp [hz]

theorem dirDist_kernel_le (w : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    dirDist (T.kernel w p) (T.kernel w q) ≤ (q - p)⁺.mu := by
  calc
    _ ≤ dirDist (T.kernel w p) (T.kernel w (p ⊔ q)) :=
      dirDist_mono le_rfl (T.kernel_antitone w hq le_sup_right)
    _ ≤ dist (T.kernel w (p ⊔ q)) (T.kernel w p) := by
      rw [dist_comm]; exact dirDist_le_dist ..
    _ ≤ _ := by
      refine (T.dist_kernel_le w (hp.trans le_sup_left) hp).trans_eq ?_
      rw [abs_of_nonneg (sub_nonneg.mpr le_sup_left), sup_sub, sub_self, sup_comm]
      rfl

theorem tendsto_kernel (w : ℝ) {ι : Type*} {l : Filter ι} {f : ι → Profile}
    (hp : 0 ≤ p) (hf : ∀ᶠ i in l, 0 ≤ f i)
    (h : Tendsto (fun i => |f i - p|.mu) l (𝓝 0)) :
    Tendsto (fun i => T.kernel w (f i)) l (𝓝 (T.kernel w p)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (hf.mono fun _ hi => T.dist_kernel_le w hi hp) h

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer

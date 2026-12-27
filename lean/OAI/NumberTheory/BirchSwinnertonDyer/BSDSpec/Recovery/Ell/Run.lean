module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Decode.Decode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel.Run
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Run
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Median

/-!
Bit solver: assemble the readings within the FP approximation calculus,
then all-discrete certification.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Complex
open scoped Real Topology

namespace BSDSpec.Recovery.Ell
open Kernel

open FP
variable {α : Type} [Code α]

namespace Detector
open Contour
variable {Y τ : α → ℝ} {b n i j : α → ℕ}

/-- Entries on all natural indices, skipping finiteness checks at the
computation layer. -/
def delayAt (b n i j : ℕ) := Real.log n + shift b i - shift b j

def spectral (b n : ℕ) (d τ : ℝ) :=
  expI (d*τ) * kernel b (Kernel.lift b n (2*n)) τ

def taper (Y : ℝ) (b : ℕ) (v : ℝ) := max 0 (min 1 (radius Y b - |v|))

def background (Y : ℝ) (b n i j : ℕ) :=
  archTerm (row b (Kernel.lift b n (2*n)) (delayAt b n i j)) Y

def entry (Y : ℝ) (b : ℕ) (obs : List (ℚ × ℚ)) (n i j : ℕ) :=
  let g := expI (Y * Real.log n)
  (obs.map fun p =>
    let v := (p.1:ℝ) - Y
    (p.2:ℂ) * (taper Y b v * (g * spectral b n (delayAt b n i j) v))).sum -
  g * background Y b n i j

private theorem phase (x y : ℝ) :
    expI (x*y) = exp (I*x*y) := by
  rw [expI, ofReal_mul]
  ring_nf

theorem read_eq (Y : ℝ) (b : ℕ) (obs : List (ℚ × ℚ)) (n : ℕ) :
    read Y b (asReal obs) n = medAt (slots b (2*n)) (entry Y b obs n) := by
  unfold read medAt
  refine congrArg median ?_
  ext i j : 1
  simp only [Matrix.sub_apply, measure_apply, Sweep.sample_apply, Sweep.arch, asReal,
    Matrix.of_apply, List.map_map, Function.comp_def, ofReal_ratCast, entry, spectral, phase]
  rfl

@[local fun_prop] theorem delay_AR
    (hb : F b) (hn : F n) (hi : F i) (hj : F j) :
    AR (fun x => delayAt (b x) (n x) (i x) (j x)) := by
  unfold delayAt
  with_reducible_and_instances fun_prop

private theorem size (b n i j : ℕ) :
    |delayAt b n i j| ≤ n + i*512 + j*512 := by
  have ub (k : ℕ) : shift b k ≤ k*512 := by
    by_cases hb : b = 0
    · simp [shift, hb]
    exact div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb)
  have l : Real.log n ≤ n := by
    by_cases hn : n = 0
    · simp [hn]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<n by positivity)]
  have hi : (0:ℝ) ≤ i := by positivity
  have hj : (0:ℝ) ≤ j := by positivity
  rw [delayAt, abs_le]
  constructor
  · linarith [Sweep.logNat_nonneg n, shift_nonneg b i, ub j]
  · linarith [ub i, shift_nonneg b j]

@[local fun_prop] theorem spectral_AC {d : α → ℝ}
    (hb : F b) (hn : F n) (hd : AR d) (ht : AR τ) :
    AC (fun x => spectral (b x) (n x) (d x) (τ x)) := by
  unfold spectral
  refine AF.mul (by with_reducible_and_instances fun_prop)
    (kernel_AC (by with_reducible_and_instances fun_prop) ⟨b,hb,by simp⟩
      (@fast _ _ b n (fun x => 2*n x) hb hn (by with_reducible_and_instances fun_prop)) ht)

@[local fun_prop] theorem background_AC
    (hy : AR Y) (hb : F b) (hn : F n) (hi : F i) (hj : F j) :
    AC (fun x => background (Y x) (b x) (n x) (i x) (j x)) := by
  unfold background
  refine arch_AC (by with_reducible_and_instances fun_prop) ⟨b,hb,by simp⟩
    (@fast _ _ b n (fun x => 2*n x) hb hn (by with_reducible_and_instances fun_prop))
    (fun _ => enhance ..) (delay_AR hb hn hi hj) ?_ hy
  refine ⟨fun x => n x + i x*512 + j x*512, by with_reducible_and_instances fun_prop,
    fun x => ?_⟩
  push_cast
  exact size ..

@[local fun_prop] theorem radius_AR {B : α → ℝ} (hy : AR Y) (hb : AR B) :
    AR (fun x => radius (Y x) (B x)) := by
  have h : AR (fun x => Real.log (Real.log (Real.log (20 + |Y x|)))) := by
    refine AF.logPos (AF.logPos (AF.logPos (by with_reducible_and_instances fun_prop)
      (F.const 1) ?_) (F.const 1) ?_) (F.const 1) ?_
    · intro x
      norm_num [ulp]
      linarith [abs_nonneg (Y x)]
    · intro x
      norm_num [ulp]
      linarith [logHeight_lower (Y x)]
    · intro x
      norm_num [ulp]
      linarith [loglog_lower (Y x)]
  exact (h.div (by with_reducible_and_instances fun_prop)).add hb

@[local fun_prop] theorem taper_AR (hy : AR Y) (hb : F b) (ht : AR τ) :
    AR (fun x => taper (Y x) (b x) (τ x)) := by
  unfold taper
  with_reducible_and_instances fun_prop

variable {obs : α → List (ℚ × ℚ)}

@[local fun_prop] theorem entry_AC
    (hy : AR Y) (hb : F b) (ho : F obs) (hn : F n) (hi : F i) (hj : F j) :
    AC (fun x => entry (Y x) (b x) (obs x) (n x) (i x) (j x)) := by
  dsimp only [entry]
  with_reducible_and_instances fun_prop

@[local fun_prop] theorem factor_AR (hn : F n) :
    AR (fun x => factor (n x)) := by
  have h : AR (fun x => if n x = 1 then (1:ℝ)
      else -(n x : ℝ) * invClipR 1 (Real.log (n x))) := by
    with_reducible_and_instances fun_prop
  refine h.congr fun x => ?_
  by_cases ho : n x = 1
  · simp [ho, factor]
  by_cases hz : n x = 0
  · simp [hz, factor]
  rw [invClipR_eq, factor, div_eq_mul_inv]
  refine le_trans ?_ (le_abs_self _)
  norm_num [ulp]
  exact log_lower (by norm_cast; omega)

theorem reading_AR (hy : AR Y) (hb : F b) (ho : F obs) (hn : F n) :
    AR (fun x => reading (Y x) (b x) (asReal (obs x)) (n x)) := by
  simp only [reading, read_eq]
  with_reducible_and_instances fun_prop

end Detector

namespace Decode

/-! ### Discrete part -/

variable {r : α → ℚ} {n : α → ℕ}

@[local fun_prop] private theorem center_F (hr : F r) : F (fun x => center (r x)) := by
  unfold center
  with_reducible_and_instances fun_prop

@[local fun_prop] private theorem allowance_F (hr : F r) : F (fun x => allowance (r x)) := by
  unfold allowance
  with_reducible_and_instances fun_prop

@[local fun_prop] private theorem capFloor_F (hn : F n) (hr : F r) :
    F (fun x => min (n x) ⌊r x⌋₊) := by
  simp only [← Int.floor_toNat]
  exact F.capN.comp (hn.pair (F.floorQ.comp hr))

@[local fun_prop] private theorem period_F (hr : F r) (hn : F n) :
    F (fun x => period (r x) (n x)) := by
  unfold period
  with_reducible_and_instances fun_prop

@[local fun_prop] private theorem digits_F (hn : F n) (hr : F r) :
    F (fun x => digits (n x) (r x)) := by
  unfold digits
  with_reducible_and_instances fun_prop

@[local fun_prop] private theorem limit_F (hn : F n) : F (fun x => limit (n x)) := by
  unfold limit
  with_reducible_and_instances fun_prop

theorem packet_F (hn : F n) (hr : F r)
    {e : α → ℕ → ℚ} (he : F (fun x : α × ℕ => e x.1 x.2)) :
    F (fun x => packet (n x) (r x) (e x)) := by
  dsimp only [packet, vector]
  with_reducible_and_instances fun_prop

private theorem approximate
    {y : α → ℝ} {b : α → ℕ} {obs : α → List (ℚ × ℚ)}
    (hy : AR y) (hb : F b) (ho : F obs) :
    ∃ e : α × ℕ → ℚ, F e ∧
      ∀ x, Accurate (y x) (b x) (asReal (obs x)) (fun n => e (x,n)) := by
  obtain ⟨g,hg,h⟩ := Detector.reading_AR
    (hy.comp F.first) (hb.comp F.first) (ho.comp F.first) F.second
  refine ⟨_, hg.comp (F.ident.pair (F.const 6)), fun x n => ?_⟩
  simpa [show ulp 6 = 1/64 by norm_num [ulp]] using h (x,n) 6

theorem bit [Contour.Reporter] (reg : Registry) : ∃ f, F f ∧ Solver f := by
  let y := fun x : Input => (center x.1 : ℝ)
  let obs := fun x : Input => x.2.2.2
  let b := fun x : Input => period x.2.1 (obs x).length
  let v := fun x : Input => allowance x.2.2.1
  have hy : AR y := by unfold y; with_reducible_and_instances fun_prop
  have ho : F obs := by unfold obs; with_reducible_and_instances fun_prop
  have hb : F b := by unfold b; with_reducible_and_instances fun_prop
  have hv : F v := by unfold v; with_reducible_and_instances fun_prop
  obtain ⟨g,hg,h⟩ := approximate hy hb ho
  let e := fun x n => g (x,n)
  refine ⟨_, packet_F hb hv (e := e) hg, ?_⟩
  intro Y B k β _ hk hβ z w s hz hw hs o T N c f
  have len : period w (asReal o).length = b (z,w,s,o) := by simp [b, obs, asReal]
  have a : Accurate (center z) (period w (asReal o).length) (asReal o) (e (z,w,s,o)) := by
    rw [len]
    exact h (z,w,s,o)
  have result := guarantee reg hk hβ hz hw hs a c f
  rw [len] at result
  exact result

end Decode
end BSDSpec.Recovery.Ell

end OAI.NumberTheory.BirchSwinnertonDyer

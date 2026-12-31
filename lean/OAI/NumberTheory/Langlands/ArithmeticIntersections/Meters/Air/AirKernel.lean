module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirShell

/-!
# The physical kernel conditions at full row depths, up to rank-zero boundary
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Air

open Real Set MeasureTheory Filter
open scoped Topology
open Measurements Digit

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D]
variable {Z : Type} {r : Range}
variable (xs : List (Note p D Z r)) (z : Z)

/-- The manuscript positive-slit kernel, at log-frequency `u`. -/
def kernel (u : ℝ) : DRaw p D :=
  shift (r.base * exp (-u)) (std p _) ⊓
  ⨅ x ∈ xs, (shift (x.w.full (exp (-u))) (std p _)).comap (locMap (x.row z))

lemma kernel_le (u) : kernel xs z u ≤ std p _ :=
  inf_le_left.trans (shift_le (mul_nonneg r.heat (exp_pos _).le))

private lemma back (u) :
    shift (-(r.base * exp (-u))) (kernel xs z u) ≤ rows (packet xs z).rows u := by
  intro y hy
  apply mem_rows_iff.mpr
  constructor
  · have h : kernel xs z u ≤ shift _ (std p _) := inf_le_left
    replace hy := shift_shift_le _ _ _ <| shift_mono h hy
    rwa [neg_add_cancel, shift_zero] at hy
  rintro x hx
  obtain ⟨x,hxs,rfl⟩ := List.mem_map.mp hx
  have h : kernel xs z u ≤
      (shift (x.w.full (exp (-u))) (std p _)).comap (locMap (x.row z)) :=
    inf_le_right.trans (iInf₂_le x hxs)
  replace hy := shift_mono h hy
  rw [← comap_shift, Submodule.mem_comap] at hy
  replace hy := shift_shift_le _ _ _ hy
  rw [Wave.full, posPart_of_nonneg (exp_pos _).le, neg_add_cancel_left] at hy
  exact hy

variable [Finite D] [PPower p D] [PeriodAPI]
variable {u : ℝ}

lemma periodic : FPeriodic (lattice xs z) :=
  (fPeriodic_periodize _ _).delta _

lemma under (hu : u ∈ Ioc r.start (r.start + logP p)) :
    lattice xs z u ≤ kernel xs z u := by
  unfold lattice DigitPacket.lattice delta
  rw [periodize_eq (a := (packet xs z).start) hu]
  refine le_inf (shift_mono fun _ hy => (mem_rows_iff.mp hy).1) ?_
  refine le_iInf₂ fun x hx => ?_
  have h : rows (packet xs z).rows u ≤
      (shift (x.w.h (exp (-u))) (std p _)).comap (locMap (x.row z)) :=
    fun _ hy => (mem_rows_iff.mp hy).2 _ (List.mem_map.mpr ⟨_,hx,rfl⟩)
  apply (shift_mono h).trans
  rw [← comap_shift, Wave.full, posPart_of_nonneg (exp_pos _).le]
  exact Submodule.comap_mono (shift_shift_le _ _ _)

lemma under_eps (hu : u ∈ Ioc r.start (r.start + logP p)) {e} (he : 0 < e) :
    shift e (kernel xs z u) ≤ lattice xs z u := by
  unfold lattice DigitPacket.lattice delta
  rw [periodize_eq (a := (packet xs z).start) hu]
  apply le_trans _ (shift_mono (back xs z u))
  exact le_shift_shift (by change r.base * _ + _ < _; rwa [add_neg_cancel])

end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

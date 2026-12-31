module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Split
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Bastion.Run.Trial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Bastion.Exact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCuts.Support

/-!
W:split, one root after free extension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

namespace Bastion

private lemma combine (C : Cell Plane) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {x y} (hx : x ∈ C.dilate s) (hy : y ∈ C.dilate t) :
    x+y ∈ C.dilate (s+t) := by
  rw [Cell.mem_dilate] at *
  have h := C.convex hx hy (a := (s+t)⁻¹*s) (b := (s+t)⁻¹*t)
    (by positivity) (by positivity) (by rw [← mul_add, inv_mul_cancel₀ (by positivity)])
  rw [mul_smul,mul_smul,smul_inv_smul₀ hs.ne',smul_inv_smul₀ ht.ne',
    ← smul_add] at h
  exact h

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {t b : ℝ}
variable [Engine] [Nontrivial N] [Good M]

private lemma healthy (G : Plot M w a t) : G.Healthy := by
  intro v hv y hy
  refine (hy.pow_dilate G.pos).add (CellCuts.on_sum (fun i hi => ?_))
  rw [Finset.mem_range] at hi
  have h := on_map hv (G.on_c i hi)
  rw [Good.map_val hv (G.val i hi).1] at h
  rcases i.eq_zero_or_pos with rfl|ip
  · simpa using h
  · refine h.mul (hy.pow_dilate ip) fun _ hx _ hy => ?_
    simpa using combine _ (sub_pos.mpr (Nat.cast_lt.mpr hi)) (Nat.cast_pos.mpr ip) hx hy

end Bastion

theorem split [Engine] [Nontrivial N] [Finite L] {D : Stage p N κ}
    (M : Model D.rawData) [Good M] : Split M :=
  Bastion.split_of_attempts fun _ _ _ G => Bastion.Run.attempts (Bastion.healthy G)

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

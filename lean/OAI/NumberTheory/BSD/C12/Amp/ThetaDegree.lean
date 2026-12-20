module
public import OAI.NumberTheory.BSD.C12.Amp.ThetaQuad
public import OAI.NumberTheory.BSD.C12.Amp.LineDegree
public import OAI.NumberTheory.BSD.C12.Amp.QuadPSD
import OAI.NumberTheory.BSD.AG.Pos.GeneratedTheta

/-! # Degree on theta lines

Nonnegative quadratic score, and translation-budget corollaries.
-/

public section
namespace OAI.NumberTheory.BSD.AG

open RankCircuits.EC (Geo)

variable {E : Geo} {S : Space}

namespace Line.IsDegree

open Curve Amp

variable {d : Line S → ℝ} (h : Line.IsDegree d)
include h

theorem θ_nonneg (x : Hom S (Curve E)) :
    0 ≤ d ((θ E).pull x) := by
  have := h.nonneg ((generated_two E).pull x)
  rw [nsmul_pull, h.nsmul, two_smul] at this
  linarith

theorem isQuad [CubeAPI] (E : Geo) :
    IsQuad (fun x : Hom S (Curve E) => d ((θ E).pull x)) :=
  (isQuad_θ E S).postcomp h.pic

variable {r : Line S → ℝ}
  (hb : ∀ L : Line S, L.Generated → Budget r L (d L))
include hb

theorem θ_budget (x : Hom S (Curve E)) :
    Budget r ((θ E).pull x) (6 * d ((θ E).pull x)) := by
  have H := (hb _ ((generated_three E).pull x)).sub (hb _ ((generated_two E).pull x))
  rw [nsmul_pull, nsmul_pull, h.nsmul, h.nsmul] at H
  let L := (θ E).pull x
  rw [show (3:ℕ) • L - (2:ℕ) • L = L by abel] at H
  apply H.mono
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  linarith only [h.θ_nonneg x]

private theorem class_invariant (L M : Line S) (hLM : Pic.cl L = Pic.cl M) : r L = r M := by
  obtain ⟨e⟩ := Pic.cl_zero.mp
    (show Pic.cl (L-M) = 0 from by rw [map_sub, hLM, sub_self])
  have H := hb _ (Line.Generated.zero.iso e.symm)
  rw [h.iso e, h.zero] at H
  simpa using H.vanishes M

variable [CubeAPI]

theorem secant_budget (x y : Hom S (Curve E)) {m : ℤ} (hm : 0 < m) :
    Budget r ((θ E).pull x - m^2 • (θ E).pull y)
      (18 * m * (d ((θ E).pull (x - m • y)) + d ((θ E).pull y))) :=
  Budget.secant (h.isQuad E) h.θ_nonneg Pic.cl (isQuad_θ E S)
    (h.class_invariant hb) (h.θ_budget hb) x y hm

theorem zero_budget (x y : Hom S (Curve E))
    (hxy : d ((θ E).pull (x-y)) = 0)
    (hy : ∀ m : ℤ, 0 < m → ∃ z : Hom S (Curve E), m • z = y) :
    Budget r ((θ E).pull x - (θ E).pull y) 0 :=
  Budget.zero_of_divisible (h.isQuad E) h.θ_nonneg Pic.cl (isQuad_θ E S)
    (h.class_invariant hb) (h.θ_budget hb) x y hxy hy

end Line.IsDegree

end OAI.NumberTheory.BSD.AG

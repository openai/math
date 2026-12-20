module

public import OAI.NumberTheory.BSD.C07.Profile.Masks
public import OAI.NumberTheory.BSD.C08.Rot

/-!
# Mask axioms

Building on the pre-rotation definitions:

* `M.Raw R`: extends `Special`. Crossing alignment according to
  right phase translation, at every evaluation, by inclusion up to
  zero evaluated length.
* `M.Candidate R`: also low-cost separators.
* `M.Good R`: also equidistribution of rotation law.

All three allow multiplier zero (then phase mass law isn't pinned
down). None assumes fullness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {x : RDiag A pr}
    {V : PlaceEnv A pr} {G : PhaseGroup}

namespace Rot

variable (R : Rot V G) (p : pr)

/-- Local rotation with log frequency shift. -/
def α (e : (V.place p).Eval) : Z G := Z.mk (logp p) (R.h p e)

@[simp] theorem t_α (e) : (R.α p e).t = logp p := rfl
@[simp] theorem g_α (e) : (R.α p e).g = R.h p e := rfl

@[fun_prop] theorem measurable_α : Measurable (R.α p) :=
  Z.measurable_mk measurable_const (R.meas p)

theorem θ_zero (e) : R.θ 0 p e = R.α p e := by rw [θ, sub_zero]; rfl

theorem θ_eq (n : ℝ) (e) : R.θ n p e = Z.e (-n) * R.α p e := by
  ext <;> simp [sub_eq_add_neg, add_comm]

end Rot

namespace Masks

variable (M : Masks x G)

section
variable (v : A.Place) (d : ℝ) (B : Box) (w : ℝ)

abbrev specPart (F : Set (Z G)) : (v.R d (x.slot B w)).Cut :=
  v.spec d (x.slot B w) (M.part B w F)

abbrev specMask (F : Set (Z G)) : (v.R d (x.slot B w)).Cut :=
  v.spec d (x.slot B w) (M.mask B w F)

abbrev specKer (P : Profile G) : (v.R d (x.slot B w)).Cut :=
  v.spec d (x.slot B w) (M.slotKer B w P)

end

variable (R : Rot V G)

structure Raw : Prop extends M.Special V where
  align (p : pr) {i : ℤ} {d : ℝ} {B C : Box}
    (hc : CrossAt p i d B C) (w : ℝ) (e : (V.place p).Eval)
    {F : Set (Z G)} (hF : MeasurableSet F) :
    e.slice.gap
      ((x.cross (V.place p) d B C w).map
        (M.specMask (V.place p) d B w ((· * R.α p e ^ i) ⁻¹' F)))
      (M.specMask (V.place p) d C w F) = 0

structure Candidate : Prop extends M.Raw R where
  sep : M.Sep

structure Good : Prop extends M.Candidate R where
  eqDist : R.EqDist

end Masks
end OAI.NumberTheory.BSD

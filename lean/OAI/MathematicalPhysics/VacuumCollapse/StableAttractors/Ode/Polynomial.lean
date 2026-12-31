module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.PolyAt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymIter -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFiniteDifference -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds

-- internal

/-!
# Polynomial boosts and lines

Transfer between polynomial bounds and symbol bounds by boosting
the scale. Also: recovering `PolyAt` from one-dimensional tests by
the finite difference criterion. Used to transport ODE symbol results
to the polynomial setting despite non-axis parameter spaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Polynomial

open scoped Accelerate FastAdditive

public noncomputable section

set_option autoImplicit false

open Set
open Gauge Scale

variable {K L : Scale} {k : ℕ∞}

lemma boost {X : Type*} [Norm X] {x : ℋ X}
    (hL : L.Bd 0 K.val) (hx : K.Modt x) : L.g.Dom x 1 := /-impl-/
  Bd.zero_iff.mp (hx.boost hL)

section
variable {X Y ι : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Axes X ι]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : ℋ (X → Y)} {x : ℋ X}

lemma poly_sym (hL : L.Bd 0 K.val) (h : K.PolyAt k f x) :
    L.g.Sym k f x (fun _ => 1) 1 := /-impl-/
  .of_iter_one h.uc (fun _ hm => boost hL (h.iter _ hm))

lemma poly_of_boost [Fintype ι]
    (h : ∀ y : ℋ X, K.Negl (y - x) → ∀ L : Scale, L.Bd 0 K.val →
      L.g.Sym k f y (fun _ => 1) 1) :
    K.PolyAt k f x := /-impl-/ by
  intro y hy m hm
  refine ⟨?_, modt_iff.mpr (fun L hL => Bd.zero_iff.mpr
    ((h y hy L hL).iter_one m hm))⟩
  obtain ⟨L, hL, _⟩ := K.exists_bigger_negl (fun _ : Unit => (0 : ℋ ℝ))
    (fun _ => .zero)
  exact (h y hy L hL).uc m hm

end

section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma quotient_line (f : X → Y) (y v : X) (t : ℝ) (m : ℕ) (a : ℝ) :
    (fun g : ℝ → Y => fun z => t⁻¹ • (g (z + t • (1 : ℝ)) - g z))^[m]
        (fun b => f (y + b • v)) a =
      (fun g : X → Y => fun z => t⁻¹ • (g (z + t • v) - g z))^[m] f (y + a • v) := /-impl-/ by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih, ih, smul_eq_mul, mul_one, add_smul, ← add_assoc]

lemma poly_of_line [CompleteSpace Y] {f : ℋ (X → Y)} {x : ℋ X}
    (h : ∀ y : ℋ X, K.Negl (y - x) → ∀ v : ℋ X, K.Modt v →
      K.PolyAt (k + 1) (fun a : ℝ => f (y + a • v)) 0) :
    K.PolyAt k f x := /-impl-/ by
  apply polyAt_of_fd
  intro m hm y hy t ht _ v hv
  have hv' := (K.const_bd (1 : ℝ)).modt.mono_norm hv
  apply ((h y hy v hv').fd hm (.refl) ht (K.const_bd (1 : ℝ)).modt).congr
  evt []
  rw [quotient_line, zero_smul, add_zero]

lemma precomp_inc {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : ℋ (X → Y)} {g : ℋ (Y → Z)} {x : ℋ X}
    (hk : 1 ≤ k) (hg : K.PolyAt k g (f x))
    (hf : K.PolyAt k (fun z => f z - f x) x) :
    K.PolyAt k (fun z => g (f z)) x := /-impl-/ by
  have hs : K.PolyAt k (fun y => g (y + f x)) (f x - f x) := by
    intro y hy m hm
    have he : K.Negl (y + f x - f x) := by simpa using hy
    obtain ⟨hc, hb⟩ := hg _ he m hm
    refine ⟨?_, hb.congr (.all (iteratedFDeriv_comp_add_right ..).symm)⟩
    evt [hc]
    exact hc.comp (f := fun z => z + f x) y (contDiffAt_id.add contDiffAt_const)
  simpa using hf.thenPost hs hk

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Polynomial

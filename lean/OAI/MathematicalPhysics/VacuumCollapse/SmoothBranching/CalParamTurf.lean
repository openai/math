module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabTurf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalParam

/-!
# Numerical assumptions in finite parameters

`Turf.Valid` allows ordinary arguments with parameters of the size
we need. Holds for the calibration choices `Param.turf`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Ultra

structure Turf.Valid (θ : Turf) : Prop where
  tower : TowerValid [θ.μ, θ.S, θ.L, θ.J, θ.B, θ.Λ, θ.a, θ.M, θ.G, θ.W]
  oddS : Odd θ.S

namespace Param

/-- The geometry parameter. We use this, **not** `Param.G`, in
`Turf.G`. -/
@[upar_def] def graphG : Hy ℕ := giant 15

@[upar_def] def momentL : Hy ℕ := giant 1900

@[upar_def] def momentMu : Hy ℕ := giant 2500

@[upar_def] def turf : Hy Turf where
  W := W
  M := M
  G := graphG
  a := invHalf
  Λ := Λ
  B := B
  J := J
  L := momentL
  S := S
  μ := momentMu

private def chain (k : ℕ) (xs : Hy (List ℝ)) : Prop :=
  Std k xs ∧ Ev (TowerValid xs)

private lemma chain.nil : chain 0 [] := ⟨.const _, TowerValid.ev_nil⟩

private lemma chain.stepF {k : ℕ} {xs : Hy (List ℝ)} (h : chain k xs)
    (l : ℕ) (hlt : k < l) (f : ℕ → ℕ) (hf : ∀ n, n ≤ f n) :
    chain l ((f (giant l) : ℝ) :: xs) := by
  refine ⟨((std_giant (Nat.zero_le k |>.trans_lt hlt)).map₂ (h.1.mono hlt.le)
      (fun n xs => (f n : ℝ) :: xs)), TowerValid.ev_cons h.2 h.1 (fun a ha => ?_)⟩
  filter_upwards [ha.lt_giant_real hlt] with i hi
  exact hi.trans_le (Nat.cast_le.mpr (hf _))

private lemma chain.step {k : ℕ} {xs : Hy (List ℝ)} (h : chain k xs)
    (l : ℕ) (hlt : k < l := by decide) : chain l ((giant l : ℝ) :: xs) :=
  h.stepF l hlt id (fun _ => le_rfl)

lemma turf_valid : Ev turf.Valid := by
  have ht := chain.nil.step 10 |>.step 15 |>.step 20
    |>.stepF 1000 (by decide) (fun n => 75 * n + 37) (by omega)
    |>.step 1120 |>.step 1500 |>.step 1800 |>.step 1900
    |>.stepF 2000 (by decide) (· + 1) (fun _ => Nat.le_succ _)
    |>.step 2500
  have hd := (Std.const 2).dvd_giant (show 0 < 2000 from by decide)
    (.of_forall (Nat.succ_pos _))
  filter_upwards [ht.2, hd] with i hi hdi
  exact ⟨hi, (even_iff_two_dvd.mpr hdi).add_one⟩

end Param

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

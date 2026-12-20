module

public import OAI.NumberTheory.BSD.C09.Center.API
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace OAI.NumberTheory.BSD.C09.Numerics

open QHerm (rankOne)

class Varies (N : Numerics) : Prop where
  V_mono (N) {ι : Type} [Fintype ι] (B : WGraph ι) : Monotone (N.V B)
  Rt_mono_mat (N) {ι : Type} [Fintype ι] (B : WGraph ι) (x : QCol ι) {t : ℝ}
    (ht : 0 ≤ t) : Monotone (fun D => N.Rt B D x t)
  R_mono (N) {ι : Type} [Fintype ι] (B : WGraph ι) (x : QCol ι) :
    Monotone (fun D => N.R B D x)
  R_secant (N) {ι : Type} [Fintype ι] (B : WGraph ι) (D : QHerm ι) (x : QCol ι)
    {t : ℝ} (ht : 0 ≤ t) :
    N.V B (D + t • rankOne x) - N.V B D ∈
      Set.Icc (t * N.R B D x) (t * N.R B (D + t • rankOne x) x)
  V_deriv (N) {ι : Type} [Fintype ι] (B : WGraph ι) (D : QHerm ι) (x : QCol ι) (t : ℝ) :
    HasDerivWithinAt (fun s : ℝ => N.V B (D + s • rankOne x))
      (N.R B (D + t • rankOne x) x) (Set.Iic t) t
  V_convex (N) {ι : Type} [Fintype ι] (B : WGraph ι) (D : QHerm ι) (x : QCol ι) :
    ConvexOn ℝ Set.univ (fun s : ℝ => N.V B (D + s • rankOne x))

export Varies (V_mono Rt_mono_mat R_mono R_secant V_deriv V_convex)

end OAI.NumberTheory.BSD.C09.Numerics

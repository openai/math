module

public import OAI.NumberTheory.Langlands.Fr.Pickup.Kit.Precision
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.Digit.API
import OAI.NumberTheory.Langlands.Fr.TwinBasic
import OAI.NumberTheory.Langlands.Fr.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.Digit.Geometry.RayGeometry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalEmit

/-! Emission and overlap formulas before observation. -/

public section
namespace OAI.NumberTheory.Langlands.Fr.Pickup

open EN Lab LatticeModifications Period ArithmeticShtukas.Pulse

variable {p : Nat.Primes} {G : Geo finiteKit} {A : Lab finiteKit}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Pickup p G A ι}
    {M N K : ℝ → Fr p ι} {w s t : ℝ}
    {b c : GL ι ℚ_[p.val]}


namespace Kit

open Digit

local instance ppower (P : Pickup p G A ι) (b : GL ι ℚ_[p.val]) :
    PPower p (P.D b) :=
  inferInstanceAs (PPower p (Rel P.g b))

variable (k : Kit P w) [Digit.API] [Fr.API p]
include k

lemma emits (ht : 0 ≤ t) (hst : t ≤ s)
    (hm : Bounds P.g b M s) (hn : Bounds P.g b N t)
    (sub : SubTo t M N) :
    Emits (P.D b) (P.X M b s) (P.X N b t) := by
  have vx := ((path_ray hm).window ⟨ht.trans hst, le_rfl⟩).valid
  have vy := ((path_ray hn).window ⟨ht, le_rfl⟩).valid
  exact ((k.play.model.emulates (P.D b)).emit vx vy).mpr
    (gapOn_of_le vx vy fun u hu => (path_anti _ _ _ hst u).trans (sub.path_le _ _ hu))

lemma pairing_X (ht : 0 ≤ t) (hst : t ≤ s)
    (hm : Bounds P.g b M s) (hn : Bounds P.g b N t) :
    pairing (P.X M b s) (P.X N b t) = w * P.overlap M N s t := by
  have hs := ht.trans hst
  have vx := ((path_ray hm).window ⟨hs, le_rfl⟩).valid
  have vy := ((path_ray hn).window ⟨ht, le_rfl⟩).valid
  let L := physical p (Rel P.g b)
  let c (u : ℝ) := L.cost (path P.g b M u ⊔ path P.g b N u)
  have eint : ∫ u in 0..t, twin P.g M N u = ∫ u in 0..t, c u := by
    refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le ht]
    exact fun _ h => twin_cost (hm.mono (h.2.trans hst)) (hn.mono h.2) h.1
  have d : dist (P.X M b s) (P.X N b t) ^ 2 =
      w * L.dSq (path P.g b M s) (path P.g b N t) :=
    (k.play.model.laws (P.D b)).dSq vx vy
  rw [pairing, k.norm hs hm, k.norm ht hn, d, overlap, eint,
    twin_cost (hm.mono hst) hn ht]
  linear_combination w * ((path_ray hm).overlap (path_ray hn) ht hst le_rfl)

end Kit
end OAI.NumberTheory.Langlands.Fr.Pickup

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Backstage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Moderate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Gamble
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.RBill

/-!
# Estimates required of the linear Gaussian field coefficients

This file specifies the interface between launching the waves and using
them to generate the corrections in V.D. It describes deterministic
requirements (there are no probabilities here). Individual tensor slots
have the regularity and propagation defect bounds. The two-slot *mean*
passes suitable estimates accounting for propagation of wave stress.
Entire batches have open-parameter estimates on the tensor slots and
on their derivatives in metric directions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Troupe

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Freq]

local notation "N" => Freq.N

structure Small (δ : ℝ) (u : Hy Seed) : Prop where
  metric : CNice subpow (knee N) (radius N δ) u.1
  launch : LightCost subpow u.2 (radius N δ)

structure Slow (ag δ : ℝ) (u : Hy Seed) : Prop extends Small δ u where
  metric_slow : CNice subpow (N ^ ag) (radius N δ) u.1

structure Strong (δ : ℝ) (u : Hy Seed) : Prop extends Small δ u where
  gradient (i : Fin 4) : CSlice subpow (Cyl.rpd i u.1) (radius N δ)

/-- Each seed in the batch is small, and its metric part has a
multiscale decomposition paying Bernstein factors. -/
structure Batch {T : Hy Type} (δ : ℝ) (u : Family (T → Seed)) : Prop where
  small (t : Family T) : Small δ (u t)
  parts : ∃ p : Family (T → Parts),
    Ev (∀ t, (u t).1 = Parts.w N (p t)) ∧
    ∀ (t : Family T) (i : Hy ℕ), Ev (i ∈ blocks N) →
      CLow (dyFreq i) ((p t).1 i) ∧
      CSlice subpow ((p t).1 i) (radius N δ * dyFreq i ^ (-1 - sExp))

/-- The extra Bernstein factor for the insertion. The vertex sees
orientations `s, !y, z` at frequencies `N, q, N`. Pay the large
factor only when `s = z`. Applied only in proper orientations. -/
def insertionFactor (n q : ℝ) (s z : Bool) : ℝ :=
  (if s = z then n else q) ^ (1.5 : ℝ)

/-- Batch bounds for a specific family of seeds. -/
structure OpenEst {T : Hy Type} (δ : ℝ) (t : Family (Troupe NoiseSlot))
    (u : Family (T → Seed)) : Prop where
  cost (k : PartRole) (s : Bool) :
    MBill (mask s) (!s) True N
      (fun i => t.field k (u i))
      (noiseWeight N / N)
  jump (k : PartRole) (s : Bool) :
    MBill (mask s) (!s) True N
      (fun i => t.field k (u i) - t.field k 0)
      (noiseWeight N / N * N ^ (-δ))
  insertion (k : PartRole) {J L C : Hy Type}
      [∀ [UIdx], Nonempty J] [∀ [UIdx], Nonempty L] [∀ [UIdx], Nonempty C]
      [∀ [UIdx], Fintype J] [∀ [UIdx], Fintype L] [∀ [UIdx], Fintype C]
      (hJ : ↑(Fintype.card J) ≲[poly] 1)
      (hL : ↑(Fintype.card L) ≲[poly] 1)
      (hC : ↑(Fintype.card C) ≲[poly] 1)
      {q A : Hy ℝ} {r : Family (T → J → Tensor)}
      {β : Family (Mask J)} {γ : Family (Mask L)} {s y z : Bool}
      {w : Family (Wire NoiseSlot J L C)} :
    Ev (w.Oriented (mask s) β γ (!s) y) →
    (s ≠ z ∨ (!y) ≠ z) →
    MBill β y False q r A → q ≲ₛ knee N →
    MBill γ z True N
      (fun i => w.run fun h j =>
        linDiff (fun v => t.field k v h) (u i) (r i j, 0))
      (noiseWeight N * A * insertionFactor N q s z)

structure GoodOne (d : Hy Core) (ag δ : ℝ) (t : Family (Troupe NoiseSlot)) : Prop where
  packet (k : PartRole) {u : Hy Seed} (hu : Small δ u) (s : Family NoiseSlot) :
    CPacket N (t.field k u s)
  defect {u : Hy Seed} (hu : Small δ u) (s : Family NoiseSlot) :
    CNice subpow N (N ^ (-500 : ℝ)) (t.defect d u s)
  rough {u : Hy Seed} (hu : Strong δ u) {v : Hy Tensor}
      (hv : Ev (v = u.1) ∨ Ev (v = 0))
      {B : Hy ℝ} (hB : Ev (N ≤ B)) (π : Penalty d B) :
    π.Cost (t.mean d v u - t.mean d 0 0) (radius N δ)
  smooth {u : Hy Seed} (hu : Slow ag δ u) (x : Hy (V 4)) :
    ‖t.mean d u.1 u x + mist d u.1 u.2 x‖ ≲ₛ N ^ (-1.8 : ℝ)
  batch {T : Hy Type} [∀ [UIdx], Nonempty T]
      {u : Family (T → Seed)} (hu : Batch δ u) :
    OpenEst δ t u

/-- Estimates abstracting the launching construction, for use in
generating corrections in V.D. -/
structure Good (K : Hy (Set Core)) (P : Hy ℕ) (ag δ : ℝ)
    (cast : Family (Core → Troupe NoiseSlot)) : Prop where
  exact : ∃ n : ℕ, Ev (∀ d ∈ K, Exact P n (cast d))
  reserve : Ev (∀ d ∈ K, ∀ k u s, s.1 = true → (cast d).field k u s = 0)
  one ⦃d : Hy Core⦄ : Ev (d ∈ K) → GoodOne d ag δ (cast d)
  near ⦃d d' : Hy Core⦄ ⦃u u' : Hy Seed⦄ :
    Ev (d ∈ K) → Ev (d' ∈ K) → Nudge d d' →
    Small δ u → Small δ u' → Fuzz u.1 u'.1 → Ev (u.2 = u'.2) →
    ∀ (k : PartRole) (s : Family NoiseSlot),
      Fuzz ((cast d).field k u s) ((cast d').field k u' s)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Troupe

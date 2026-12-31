module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Coordinates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Wave.SymbolAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap

/-!
# Packed background

A smooth extension to the whole periodic spacetime (not as a solution)
plus auxiliary frame data. `e` is a coframe for the background; `F` is
its spatial part at time 0, taken as a fixed auxiliary coframe in each
chart. On overlaps, they transform using the *same* time-independent
rotation. This avoids needing a global trivialization theorem.

Also specify here the goal of a local result matching the background.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Pack
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix

open SmoothBranching.Micro Reduction

structure Auxiliary (Y : Mfd 3) [Pack Y] where
  G : V 4 → Mat 4 4
  e : V 4 → Mat 4 4
  f : V 4 → V 3 → ℝ
  F : V 3 → Mat 3 3
  /-- Rotation *from* j *to* i, function of the i-coordinates. -/
  rot : Disk Y → Disk Y → V 3 → Mat 3 3

  G_cd : ContDiff ℝ ∞ G
  e_cd : ContDiff ℝ ∞ e
  f_cd : ContDiff ℝ ∞ (Function.uncurry f)
  F_cd : ContDiff ℝ ∞ F
  rot_cd (i j) : ContDiff ℝ ∞ (rot i j)
  G_per (t) : TPer fun x => G (tx t x)
  e_per (t) : TPer fun x => e (tx t x)
  f_per (t) : TPer fun x => f (tx t x)
  F_per : TPer F
  rot_per (i j) : TPer (rot i j)
  e_tail {t} : 2 < |t| → ∀ x, e (tx t x) = e (tx 3 x)
  f_tail {t} : 2 < |t| → ∀ x, f (tx t x) = f (tx 3 x)

  sliced (z) : Sliced (G z)
  metric (z) : pull (eta 4) (e z) = G z
  adapt (z) : CEFE.Wave.Adapt (e z)
  e_pos (z) : 0 < (e z).det
  e_init (x) : sliceMetric (e (tx 0 x)) = F x
  F_chol (x) : F x = cholesky (sliceMetric (G (tx 0 x)))
  F_pos (x) : 0 < (F x).det

  G_cross {i j : Disk Y} {z} : cross i j (sp z) →
    pull (G (trip i j z)) (block (jmat i j (sp z))) = G z
  e_cross {i j : Disk Y} {z} : cross i j (sp z) →
    block (rot i j (sp z)) * e (trip i j z) * block (jmat i j (sp z)) = e z
  f_cross {i j : Disk Y} {z} : cross i j (sp z) →
    ∀ p, f z ((jmat i j (sp z))ᵀ *ᵥ p) = f (trip i j z) p

  /-- For auxiliary coframes the change of basis formula holds
  everywhere (the extension of the rotation is defined this way). -/
  F_cross (i j x) : rot i j x * F (move i j x) * jmat i j x = F x
  rot_turn {i j x} : cross i j x → IsTurn (rot i j x)
  rot_self (i x) : rot i i x = 1
  rot_swap {i j x} : cross i j x →
    (rot i j x)ᵀ = rot j i (move i j x)
  rot_comp {i j k x} : cross i j x → cross i k x →
    rot i j x * rot j k (move i j x) = rot i k x

  band : ∃ b B : ℝ, 0 < b ∧ ∀ (z p), f z p ≠ 0 → ‖p‖ ∈ Icc b B
  nonneg {z : V 4} : z 0 ∈ Icc 0 1 → ∀ p, 0 ≤ f z p
  carries {i z} : z ∈ box (Y := Y) i → Carries G f z
  einstein {i z} : z ∈ box (Y := Y) i →
    Coord.einstein G z = stress (G z) (f z)

variable {Y : Mfd 3} [Pack Y]

def Auxiliary.fuel (a : Auxiliary Y) : Set Y :=
  closure {x : Y | ∃ i, x ∈ (patch i).source ∧ ∃ p, a.f (tx 0 (patch i x)) p ≠ 0}

open Filter SmoothBranching.Bichar

/-- The packed background correctly reads the given metric. -/
def Matches (g : MetricField Y) (a : Auxiliary Y) : Prop :=
  ∀ ⦃i z⦄, z ∈ box i → formula g i =ᶠ[𝓝 z] a.G

/-- A field we can stitch into a vacuum metric. -/
structure LocalResult (a : Auxiliary Y) (D : Set Y) (H : Met) : Prop where
  cd : ContDiff ℝ ∞ H
  symm (z) : (H z).IsSymm
  cross {i j : Disk Y} {z} : sp z ∈ precinct i → move i j (sp z) ∈ precinct j →
    pull (H (trip i j z)) (block (jmat i j (sp z))) = H z
  sliced {i : Disk Y} {z} : z ∈ plank (precinct i) → Sliced (H z)
  zero {i : Disk Y} {z} : z ∈ plank (precinct i) → Coord.ricci H z = 0
  initial {i : Disk Y} {x} : x ∈ precinct i → (patch i).symm x ∉ D →
    Coord.sliceData H 0 x = Coord.sliceData a.G 0 x

/-! ## Slice data on overlaps -/

open SmoothBranching.Coord

variable {i j : Disk Y} {t : ℝ} {x : V 3}

lemma Auxiliary.G_regular (a : Auxiliary Y) (z) : IsMetricAt ∞ a.G z :=
  ⟨a.G_cd.contDiffAt, Eventually.of_forall (fun _ => (a.sliced _).isSymm), (a.sliced z).det_ne⟩

lemma Auxiliary.G_trip (a : Auxiliary Y) {z} (h : cross i j (sp z)) :
    pullback (trip i j) a.G =ᶠ[𝓝 z] a.G := by
  refine h.near.mono fun w hw => ?_
  rw [pullback, trip_jac, a.G_cross hw]

variable [SecondAPI]

lemma slice_trip {G : Met}
    (hm : IsMetricAt 1 G (tx t (move i j x))) (hs : Sliced (G (tx t (move i j x)))) :
    sliceData (pullback (trip i j) G) t x =
      (pull (sliceData G t (move i j x)).1 (jmat i j x),
       pull (sliceData G t (move i j x)).2 (jmat i j x)) :=
  sliceData_pullback' hm hs ((trip_cd i j).contDiffAt.of_le (by decide))
    (Eventually.of_forall (fun _ => trip_tx ..)) (trip_det_ne i j _)
    (by rw [trip_jac, block_tt]; exact zero_lt_one)

lemma Auxiliary.data_cross (a : Auxiliary Y) (h : cross i j x) (t) :
    sliceData a.G t x =
      (pull (sliceData a.G t (move i j x)).1 (jmat i j x),
       pull (sliceData a.G t (move i j x)).2 (jmat i j x)) :=
  (sliceData_congr (a.G_trip (i := i) (j := j) (by rw [sp_tx]; exact h))).symm.trans
    (slice_trip ((a.G_regular _).of_le (by decide)) (a.sliced _))

omit [SecondAPI] in
private lemma jac_shift {n : ℕ} (v z : V n) : jacmat (fun y => y + v) z = 1 := by
  convert jacmat_id (z := z) using 1
  ext i j
  simp [jacmat, pd, fderiv_add_const]

lemma Auxiliary.data_per (a : Auxiliary Y) (t) : TPer (sliceData a.G t) := by
  intro x k
  have eq := sliceData_pullback' (ψ := (· + grid k)) (f := (· + tx 0 (grid k)))
    (t := t) (t' := t) (x := x)
    ((a.G_regular _).of_le (by decide)) (a.sliced _)
    (contDiffAt_id.add contDiffAt_const)
    (Eventually.of_forall (fun y => by simp [← tx_add]))
    (by rw [jac_shift, Matrix.det_one]; exact one_ne_zero) (by simp [jac_shift])
  have he : pullback (· + tx 0 (grid k)) a.G = a.G := by
    funext z
    rw [pullback, jac_shift, pull_one, ← tx_sp z, ← tx_add, add_zero]
    exact a.G_per _ _ _
  rw [he, Data.pullback, pullback, pullback, jac_shift, pull_one, pull_one] at eq
  exact eq.symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

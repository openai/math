module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.MaxwellAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.DivAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSymAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic

/-!
# Deterministic reduction

First-order symmetrizable system with causal energy for split
conformal equations (Zc2). The state is `SplitSp`, containing
I, spatial U, spatial b and spatial a. Gauge quantities are
prescribed for the time direction along a timelike threading
T=(1,v). Thus the full fields can be read pointwise. The
evolution consists in setting the following to zero:

* Time components (along T) of E,F,G.
* Maxwell extraction on H.

See `reduced`. This normalizes the last row by applying
`timeSolve`, so the result is in solved form: time derivative
coefficient identity. Principal parts are transport along T on
the first three and Maxwell on the last variable.

With source-free equations (or appropriate conservation), and
imposing constraints on data, solutions of this system are
solutions of the full equations in domains of dependence.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE

set_option autoImplicit false

noncomputable section
open scoped FastInstances FastInstances.Normed ContDiff Topology
open Filter
open SmoothBranching.Extensions
open scoped VRing

def Driver := V 3 × Gauge
cefe_inst Driver as V 3 × Gauge

def Driver.v (d : Driver) := d.1
def Driver.g (d : Driver) := d.2

def Split.driver (u : Split) (v : V 3) : Driver :=
  (v, applyT v u.U, u.b.1 - cross3 v u.b.2, applyT v u.a)

def SplitSp.decode (u : SplitSp) (d : Driver) :=
  u.build (d.g.U - contract3 d.v u.U,
    d.g.b + cross3 d.v u.b, d.g.a - contract3 d.v u.a)

lemma decode_spatial (u : SplitSp) (d : Driver) : (u.decode d).spatial = u :=
  u.build_spatial _

lemma decode_driver (u : SplitSp) (d : Driver) : (u.decode d).driver d.v = d := by vring

lemma driver_decode (u : Split) (v : V 3) : u.spatial.decode (u.driver v) = u := by
  apply Eq.trans _ u.spatial_build
  unfold SplitSp.decode
  apply congrArg (SplitSp.build u.spatial)
  vring

def EParam := Driver × Frm Driver × Current
cefe_inst EParam as Driver × Frm Driver × Current

def eparam (d : V 4 → Driver) (Y : V 4 → Current) (z : V 4) : EParam :=
  (d z, parts d z, Y z)

def decode (u : V 4 → SplitSp) (d : V 4 → Driver) (z : V 4) :=
  (u z).decode (d z)

def Split.metric (u : Split) := pull (eta 4) u.cof

def reduced (m : Mat 4 4) (v : V 3) (r : Res) : SplitSp :=
  (applyT v r.E, r.F.1 - cross3 v r.F.2, long3 v (r.G 0) - tail r.G,
    timeSolve m (readAt m r.H))

def redAt (u : V 4 → Split) (z : V 4) (v : V 3) (Y : Current) :=
  reduced (u z).cof v (resAt u z Y)

structure IsReduction (S : PDE.VarSymSystem EParam SplitSp) : Prop where
  dom (p : EParam) (x : SplitSp) :
    (p,x) ∈ S.dom ↔ Thread (x.decode p.1).cof p.1.v
  causal (p : EParam) (x : SplitSp) (h : (p,x) ∈ S.dom) (w : SplitSp) :
    (Cone.ofSlice (x.decode p.1).metric).causal
      (tx (S.B (p,x) w w) (fun i => -S.B (p,x) (S.A i (p,x) w) w))
  resid {u : V 4 → SplitSp} {d : V 4 → Driver} {z : V 4}
      (hu : DifferentiableAt ℝ u z) (hd : DifferentiableAt ℝ d z)
      (hg : Thread (decode u d z).cof (d z).v)
      (Y : V 4 → Current) :
    S.resid (eparam d Y) u z = redAt (decode u d) z (d z).v (Y z)

class EvolutionAPI : Prop where
  reduction : ∃ S, IsReduction S

  reduced_zero (m : Mat 4 4) (v : V 3) : reduced m v 0 = 0

  /-- Restoration of full residual in domains of dependence. -/
  restore {K B : Set (V 4)} {u : V 4 → Split} {v : V 4 → V 3} {Y : V 4 → Current}
      (hdep : PDE.Depends (fun z => (u z).metric) K B)
      (hu : ∀ z ∈ K, ContDiffAt ℝ 2 u z)
      (hv : ∀ z ∈ K, ContDiffAt ℝ 1 v z)
      (hy : ∀ z ∈ K, ContDiffAt ℝ 1 Y z)
      (ht : ∀ z ∈ K, Thread (u z).cof (v z))
      (hr : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, redAt u y (v y) (Y y) = 0)
      (hs : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, ∃ c, srcErrAt (u y).I (u y).A Y y c = 0)
      (hb : ∀ z ∈ K ∩ B, (resAt u z (Y z)).spatial = 0) :
    ∀ z ∈ K, resAt u z (Y z) = 0

  /-- Tractor norm then propagates as well. -/
  restore_norm {K B : Set (V 4)} {u : V 4 → Split} {Y : V 4 → Current} {κ : ℝ}
      (hdep : PDE.Depends (fun z => (u z).metric) K B)
      (hu : ∀ z ∈ K, ContDiffAt ℝ 1 u z)
      (ht : ∀ z ∈ K, TimeFrame (u z).cof)
      (hr : ∀ z ∈ K, resAt u z (Y z) = 0)
      (hb : ∀ z ∈ K ∩ B, (u z).I.dot (u z).I = κ) :
    ∀ z ∈ K, (u z).I.dot (u z).I = κ

  /-- Calculus for unsplit and drivings -/
  cd_raw {k : ℕ∞ω} {u : V 4 → Split} {z : V 4}
      (hu : ContDiffAt ℝ (k+1) u z) :
    ContDiffAt ℝ k (raw u) z

  cd_driver (k : ℕ∞ω) :
    ContDiff ℝ k (fun x : Split × V 3 => x.1.driver x.2)

  cd_decode (k : ℕ∞ω) :
    ContDiff ℝ k (fun x : SplitSp × Driver => x.1.decode x.2)

/-! ## Unsplit consequences -/

def Split.spatialCL : Split →L[ℝ] SplitSp :=
  LinearMap.toContinuousLinearMap {
    toFun := Split.spatial
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

def Raw.toSplitCL : Raw →L[ℝ] Split :=
  LinearMap.toContinuousLinearMap {
    toFun := Raw.toSplit
    map_add' := by intros; exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (add_zero _).symm))
    map_smul' := by intros; exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (smul_zero _).symm))
  }

def RawSp.toSplitCL : RawSp →L[ℝ] SplitSp :=
  LinearMap.toContinuousLinearMap {
    toFun := RawSp.toSplit
    map_add' := by intros; exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (add_zero _).symm))
    map_smul' := by intros; exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (smul_zero _).symm))
  }

lemma toSplit_spatial (x : Raw) :
    x.toSplit.spatial = x.spatial.toSplit := rfl

lemma unsplitAt_congr_gen {X X' : V 4 → Raw} {z : V 4} (e : X =ᶠ[𝓝 z] X') (Y : Current) :
    unsplitAt X z Y = unsplitAt X' z Y := by
  have hp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Raw → E) :
      parts (fun y => f (X y)) z = parts (fun y => f (X' y)) z :=
    funext fun _ => (e.fun_comp f).pd_eq
  rw [unsplitAt, unsplitAt, hp, hp, hp, e.self_of_nhds]

lemma srcErrAt_zero (I : Tcr) (A : Frm TAlg) (z : V 4) :
    srcErrAt I A (fun _ => 0) z 0 = 0 := by
  have h : parts (fun _ => (0 : Current)) z = 0 := funext fun _ => pd_const _
  rw [srcErrAt, h]
  exact (show srcErr I A 0 0 (d₃ 0) = 0 from by vring)

variable [DivAPI]

theorem res_zero_toSplit {X : V 4 → Raw} {z : V 4} {Y : Current}
    (hX : ContDiffAt ℝ 1 X z) (he : unsplitAt X z Y = 0) :
    resAt (fun y => (X y).toSplit) z Y = 0 := by
  have hu : ContDiffAt ℝ 1 (fun y => (X y).toSplit) z :=
    Raw.toSplitCL.contDiff.comp_contDiffAt z hX
  have congr : raw (fun y => (X y).toSplit) =ᶠ[𝓝 z] X :=
    (hX.eventually (by decide)).mono fun _ h => raw_toSplit (h.differentiableAt one_ne_zero)
  apply (unsplit_zero hu contDiffAt_const _).mp
  rwa [unsplitAt_congr_gen congr]

/-- Conservation automatic off conformal infinity. -/
theorem consError_zero {X : V 4 → Raw} {Y : V 4 → Current} {z : V 4} (c : ℝ)
    (hX : ContDiffAt ℝ 2 X z) (hY : DifferentiableAt ℝ Y z)
    (hΩ : (X z).I.Ω ≠ 0)
    (hasy : asymSource (legs (X z).A) (Y z) = 0)
    (htr : traceSource (legs (X z).A) (Y z) = (X z).I.Ω * c)
    (h : ∀ᶠ y in 𝓝 z, unsplitAt X y (Y y) = 0) :
    consError (X z).I (X z).A (Y z) c (d₃ (parts Y z)) = 0 := by
  have hp : parts (fun y => unsplitAt X y (Y y)) z = 0 := funext fun _ =>
    (Filter.EventuallyEq.pd_eq (g := fun _ => 0) h).trans (pd_const _)
  have idiv := congrArg (fun d => d.dH.2) (DivAPI.div_raw hX hY c).symm
  rw [divRes, hp, h.self_of_nhds, srcErrAt, srcErr, hasy, htr, sub_self] at idiv
  have slot (I U m T v) :
      (divModel I U m T 0 (0, 0, v)).dH.2 = (-I.Ω) • v := by vring
  rw [Raw.div, slot, show (divOf 0).dH.2 = 0 from by vring] at idiv
  exact (smul_eq_zero.mp idiv).resolve_left (neg_ne_zero.mpr hΩ)

open EvolutionAPI
variable [EvolutionAPI]

theorem red_zero_toSplit {X : V 4 → Raw} {z : V 4} {Y : Current}
    (hX : ContDiffAt ℝ 1 X z) (he : unsplitAt X z Y = 0) (v : V 3) :
    redAt (fun y => (X y).toSplit) z v Y = 0 := by
  rw [redAt, res_zero_toSplit hX he, reduced_zero]

theorem res_sp_zero_iff {u : V 4 → Split} {t : ℝ} {x : V 3}
    (hu : ContDiffAt ℝ 2 u (tx t x)) (Y : Current) :
    (resAt u (tx t x) Y).spatial = 0 ↔
      SliceCons (fun y => (raw u (tx t y)).spatial) x (Y 0) := by
  rw [sliceCons_iff ((cd_raw (k := 1) hu).differentiableAt one_ne_zero)]
  exact (unsplit_spatial_zero (hu.of_le (by decide)) hu.snd.snd.snd Y).symm

/-- Example use of the reduction, in vacuum. Here we take
constraints as hypotheses on horizontal slices. -/
theorem restore_vacuum {K B : Set (V 4)} {u : V 4 → Split} {v : V 4 → V 3}
    (hdep : PDE.Depends (fun z => (u z).metric) K B)
    (hu : ∀ z ∈ K, ContDiffAt ℝ 2 u z)
    (hv : ∀ z ∈ K, ContDiffAt ℝ 1 v z)
    (ht : ∀ z ∈ K, Thread (u z).cof (v z))
    (hr : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, redAt u y (v y) 0 = 0)
    (hb : ∀ t x, tx t x ∈ K ∩ B → SliceCons (fun y => (raw u (tx t y)).spatial) x 0)
    {κ : ℝ} (hκ : ∀ z ∈ K ∩ B, (u z).I.dot (u z).I = κ) :
    ∀ z ∈ K, unsplitAt (raw u) z 0 = 0 ∧ (u z).I.dot (u z).I = κ := by
  have r : ∀ z ∈ K, resAt u z 0 = 0 := by
    refine restore (Y := fun _ => 0) hdep hu hv (fun _ _ => contDiffAt_const) ht hr
      (fun _ _ => Eventually.of_forall fun _ => ⟨_, srcErrAt_zero ..⟩) ?_
    rintro z
    rw [← tx_sp z]
    intro hz
    exact (res_sp_zero_iff (hu _ hz.1) _).mpr (hb _ _ hz)
  have h (z) (hz : z ∈ K) : ContDiffAt ℝ 1 u z := (hu z hz).of_le (by decide)
  intro z hz
  exact ⟨(unsplit_zero (h z hz) (hu z hz).snd.snd.snd _).mpr (r z hz),
    restore_norm (Y := fun _ => 0) hdep h (fun _ hz => (ht _ hz).toTimeFrame) r hκ z hz⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE

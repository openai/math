module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Return
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Tread

/-!
# Outward and return propagation along a flight

Qualitative part of the wave response through single-angle apertures
(Paper III RF.e2). For the cost estimates and the construction of an
RF trial, see `Fare`.

* `SingleAngleGeometry.Station.carry_child` converts the variation of a single frozen
  step into a test for a stress via the stroke rules.
* `Flight.Ready`: center properties (including determinant);
  variation through all slots (outward wave);
  returning a stress back through prefinal slots (late wave).

## Single stroke test
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer Set Matrix
open scoped FastCol Matrix Matrix.Norms.Elementwise
set_option autoImplicit false

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {w : World I}

/-- Linearized metric in terms of the relative deformation variation. -/
theorem relative_gram {B : Dom I} (p : Pt I) (F D : DifferentialLayer.Defo (A B))
    (h : (A.mat p F.1).det = 1) :
    let f := A.mat p F.1
    let M := A.mat p (D.1 * F.1.adjugate)
    M * f = A.mat p D.1 ∧ A.mat p (Cell.linGram F D) = fᵀ * (M + Mᵀ) * f := by
  intro f M
  have e : M * f = A.mat p D.1 := by
    dsimp only [M, f]
    rw [A.mat_mul, A.mat_adjugate, Matrix.mul_assoc, adj_mul_cancel h, mul_one]
  refine ⟨e, ?_⟩
  rw [Cell.linGram, A.mat_add,
    A.mat_mul, A.mat_transpose, A.mat_mul, A.mat_transpose,
    ← e, transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc _ M, add_comm]

namespace SingleAngleGeometry
variable {u : SingleAngleGeometry w} {s : Score w J} {i : Slot J}

namespace Station

variable (h : u.Station s i)
include h

variable (z : u.small = 0)
variable {a m : DifferentialLayer.Vec w.Sym} {D : DifferentialLayer.Defo w.Sym} {x : Venue I} {t : 𝓡}
variable (hx : x.1 ∈ w.W)
include z hx

local notation "σ" => u.stroke m x
local notation "M" => w.pathM x (D.fst * u.F.fst.adjugate)

/-- Intrinsic instantaneous formula even on blanks for a tone. -/
theorem intrinsic (ha : Tones s i a) (ht : t ∈ w.U) :
    w.pathV x (u.tangent a) t = (σ).L t *ᵥ w.pathV x a t := by
  rw [instant z]
  have e : w.pathV x (u.L *ᵥ a) t = w.pathM x u.L t *ᵥ w.pathV x a t :=
    A.vec_mulVec ..
  rw [e]
  by_cases hc : s.Active i x
  · rw [h.L_eq hx hc m ht]
  · rw [h.blankV ha hx hc ht, mulVec_zero, mulVec_zero]

variable (good : (u.stroke m x).Good w.U)
include good

variable (hd : DifferentialLayer.DPred (s.stack.pref i.castSucc) D) (hm : Tones s i m)
include hd hm

theorem dl (ht : t ∈ w.U) :
    w.pathV x (A.prim ∘ u.bend D (u.n m)) t = (σ).dl w.start M t := by
  rw [h.ok.world.path_prim hx ht]
  apply intervalIntegral_congr
  intro r hr
  have ru := h.ok.world.ord.uIcc_subset h.ok.world.start ht hr
  rw [SingleAngleGeometry.bend, h.intrinsic (m := m) z hx (h.bendRHS hd (h.n hm.pref)) ru,
    World.pathV, A.vec_neg, A.vec_mulVec, mulVec_neg,
    (relative_gram (w.here (r, x)) u.F D (good.det r ru)).2,
    ← mulVec_mulVec, ← mulVec_mulVec]
  rfl

theorem carry_child (ht : t ∈ w.U) :
    w.pathM x ((s.cell i).linChild u.F (u.v m) D (u.bend D (u.v m))).1 t =
      (σ).carry w.start M t * (σ).child w.start t := by
  have test : M t * (σ).F t = w.pathM x D.1 t :=
    (relative_gram (w.here (t, x)) u.F D (good.det t ht)).1
  rw [good.carry_mul_child h.ok.world.start ht, test, h.lin_child hm hd]
  have k : (σ).k = w.pathV x u.k t := (h.k_const hx ht).symm
  have l : (σ).l w.start t = w.pathV x (A.prim ∘ u.n m) t :=
    (h.ok.world.path_prim hx ht _).symm
  rw [Stroke.H, k, l, ← h.dl z hx good hd hm ht]
  simp [DB.tangent, DB.child, DB.shear, SingleAngleGeometry.stroke, World.pathM, World.pathV]

end Station
end SingleAngleGeometry

/-! ## Recurrences -/

namespace Flight
open FirstVariation
variable {b : Flight w J} {s : Score w J} {probe : I}

-- Keep the large cell expressions packed during defeq.
attribute [local irreducible] Cell.lin SingleAngleGeometry.undo

def step (b : Flight w J) (s : Score w J) (i : Slot J) (D : DifferentialLayer.Defo w.Sym) :=
  (s.cell i).linChild (b.F i.castSucc) (b.v i) D (b.variation s i D).1

section
variable (b s) (D : DifferentialLayer.Defo w.Sym)

theorem early_zero : (b.early s D).F 0 = D := by simp [early]

theorem early_step (i : Slot J) :
    (b.early s D).F i.succ = b.step s i ((b.early s D).F i.castSucc) := by simp [early, step]

end

section
variable (b s) (lX : DifferentialLayer.State w.Sym) (lS : DifferentialLayer.Mat3 w.Sym)

theorem X_last : (b.late s lX lS).X (Fin.last J) = lX := by simp [late]

theorem S_last : (b.late s lX lS).S (Fin.last J) = lS := by simp [late]

theorem X_return (j : Fin J) :
    (b.late s lX lS).X j.castSucc = b.respond s j.castSucc ((b.late s lX lS).S j.succ) := by
  simp [late]

theorem S_return (j : Fin J) :
    (b.late s lX lS).S j.castSucc = b.send s j.castSucc ((b.late s lX lS).S j.succ) := by
  simp [late]

def replay := SingleAngleGeometry.reel b.cup b.m (Fin.last J) lS

theorem replay_last : b.replay lS (Fin.last J).castSucc = lS :=
  SingleAngleGeometry.spool

theorem replay_step (j : Fin J) :
    b.replay lS j.castSucc.castSucc =
      (b.cup j.castSucc).via (b.m j.castSucc) (b.replay lS j.succ.castSucc) :=
  SingleAngleGeometry.play (Fin.castSucc_lt_last _)

end

/-!
## Single-angle center of a flight
-/

private theorem widen {i : Slot J} {D}
    (hd : DifferentialLayer.DPred (s.stack.pref i.castSucc) D) :
      DifferentialLayer.DPred (s.stack.pref i.succ) D :=
  DPred.mono hd fun _ hf => Score.pref_mono hf (Nat.le_succ _)

theorem next_pref {u : SingleAngleGeometry w} {i m} (h : u.Station s i)
    (l : SingleAngleGeometry.Launch s i m) :
    DifferentialLayer.DPred (s.stack.pref i.succ) (u.F + u.offset m) :=
  h.inv.addD (widen h.F) (h.pref.offset (VPred.pref l.loc))

variable [Params]

theorem Solo.indep (h : Solo s probe) {n f} (hf : s.stack.pref n f) : A.Indep probe f := by
  refine h.ok.world.indep_iff.mpr fun p hp t => ?_
  have e := hf.2 p hp _ _ (h.quiet _ hp.2.1 t)
  rcases p with ⟨_, _, _⟩
  simpa [ea, ← Pi.single_smul] using e

namespace Ready

variable (h : b.Ready s probe)
include h

variable {i : Slot J}
local notation "post" => s.stack.pref i.succ
local notation "u" => b.cup i
local notation "m" => b.m i

theorem station : (u).Station s i :=
  h.path.station h.solo.ok i

theorem eq : b.F i.castSucc = (u).F := (h.actual i).symm

theorem link : b.F i.succ = (u).F + (u).offset m := by rw [h.path.link, h.eq]

theorem F (j) : DifferentialLayer.DPred (s.stack.pref j) (b.F j) :=
  h.path.pref h.solo.ok j

theorem tone : SingleAngleGeometry.Tones s i m := (h.path.launch i).tones

theorem facts : (u).SlotFacts s i m := h.path.slot h.solo.ok i

theorem fits : (u).Fits s i m (b.F i.castSucc) := h.facts.fits (h.path.suits i)

theorem X : DifferentialLayer.SPred post (b.X i) := SPred.pref h.facts.X

theorem v : DifferentialLayer.VPred post (b.v i) := h.X.1

variable {x : Venue I}

theorem tread (hx : x.1 ∈ w.W) : (u).Tread s i m (u).F (b.F i.succ) x :=
  h.station.tread (h.path.launch i) h.station.self h.link hx

theorem child (hx : x.1 ∈ w.W) :
    EqOn (w.pathM x (b.F i.succ).1) ((b.stroke i x).child w.start) w.U :=
  (h.tread hx).child

theorem det_point (hx : x.1 ∈ w.W) (j) :
    ∀ t ∈ w.U, (w.pathM x (b.F j).1 t).det = 1 := by
  refine h.path.det_point h.solo.ok hx ?_ j
  intro t ht
  rw [World.pathM, ← A.det_apply, h.root.det]
  rfl

theorem det (j) : (b.F j).1.det = 1 := by
  apply h.solo.ok.world.ext
  intro p hp
  rw [A.det_apply]
  exact h.det_point hp.2.1 j _ hp.1

theorem good (hx : x.1 ∈ w.W) : (b.stroke i x).Good w.U :=
  (h.tread hx).good (by rw [← h.eq]; exact h.det_point hx _)

omit [Params] h [Scale] in
private theorem drive {A : Type} [CommRing A] [Algebra ℚ A]
    {z : DifferentialLayer.Cell A} {F v D T M X}
    (e : z.pivot F v X = -(z.lin F v D T M 0)) : z.lin F v D T M X = 0 := by
  rw [Cell.pivot, eq_neg_iff_add_eq_zero, ← Cell.lin_add] at e
  simpa using e

theorem steer {D T} (hd : DifferentialLayer.DPred post D) (ht : DifferentialLayer.MPred post T) :
    let X := (u).undo m (-((s.cell i).lin (b.F i.castSucc) (b.v i) D T 0 0))
    DifferentialLayer.SPred post X ∧ (s.cell i).lin (b.F i.castSucc) (b.v i) D T 0 X = 0 := by
  have l := h.station.inv (i := i)
  have t := l.negS (l.lin (widen (h.F i.castSucc)) h.v hd ht l.zeroV l.zeroS)
  exact ⟨h.facts.undo_pref t, drive (h.fits.right t)⟩

/-!
## Variation through a flight
-/

section
variable {D : DifferentialLayer.Defo w.Sym}

section
variable (d : b.Varies s i.castSucc D)
include d

theorem control :
    DifferentialLayer.SPred post (b.variation s i D) ∧
    (s.cell i).lin (b.F i.castSucc) (b.v i) D 0 0 (b.variation s i D) = 0 :=
  h.steer (widen d.pref) h.station.inv.zeroM

theorem beta : Cell.linBeta (u).F D = 0 := h.eq ▸ d.beta

theorem vel : (b.variation s i D).1 = (u).bend D ((u).v m) := by
  rw [variation, h.eq]
  exact h.station.dVel h.tone d.pref (h.beta d)

theorem step_eq :
    b.step s i D = (s.cell i).linChild (u).F ((u).v m) D ((u).bend D ((u).v m)) := by
  rw [step, h.eq, h.vel d]

variable {t : 𝓡}

theorem carry (hx : x.1 ∈ w.W) (ht : t ∈ w.U) :
    w.pathM x ((b.step s i D).1 * (b.F i.succ).1.adjugate) t =
      (b.stroke i x).carry w.start (w.pathM x (D.1 * (b.F i.castSucc).1.adjugate)) t := by
  rw [h.step_eq d, h.eq, World.pathM, A.mat_mul, A.mat_adjugate]
  change w.pathM x _ t * (w.pathM x _ t).adjugate = _
  rw [h.station.carry_child (h.path.zero i) hx (h.good hx) d.pref h.tone ht]

  rw [show (u).stroke m x = b.stroke i x from rfl, ← h.child hx ht,
    Matrix.mul_assoc, mul_adj_cancel (h.det_point hx _ _ ht), mul_one]

theorem step_varies : b.Varies s i.succ (b.step s i D) where
  pref := h.station.inv.linChild (widen (h.F _)) h.v (widen d.pref) (h.control d).1.1
  beta := by
    rw [h.link, h.step_eq d]
    exact h.station.lin_beta h.tone d.pref (h.beta d)
  trace := by
    apply h.solo.ok.world.ext
    rintro ⟨t, x⟩ hp
    rw [A.trace_apply]
    have hx : x.1 ∈ w.W := hp.2.1
    change (w.pathM x _ t).trace = 0
    rw [h.carry d hx hp.1, (h.good hx).trace_carry h.solo.ok.start
      (h.solo.ok.world.pathM hx _).ni hp.1, World.pathM, ← A.trace_apply, d.trace]
    rfl

end

variable (d : b.Varies s 0 D)
include d

theorem varies (j) : b.Varies s j ((b.early s D).F j) := by
  induction j using Fin.induction with
  | zero => rwa [early_zero]
  | succ i ih =>
    rw [early_step]
    exact h.step_varies ih

theorem early : b.EarlyFacts s probe (b.early s D) where
  varies := h.varies d
  X i := (h.control (h.varies d _)).1
  F_quiet j := DPred.mono (h.varies d j).pref fun _ => h.solo.indep
  X_quiet _ := SPred.mono (h.control (h.varies d _)).1 fun _ => h.solo.indep
  carry i x hx _ ht := by
    rw [test, early_step]
    exact h.carry (h.varies d _) hx ht

end

/-!
## Returning through prefinal slots
-/

theorem respond_step {T} (ht : DifferentialLayer.MPred post T) :
    DifferentialLayer.SPred post (b.respond s i T) ∧
    (s.cell i).lin (b.F i.castSucc) (b.v i) 0 T 0 (b.respond s i T) = 0 ∧
    (s.cell i).linStress (b.F i.castSucc) (b.v i) 0 T (b.respond s i T).1 = b.send s i T := by
  rw [← and_assoc]
  refine ⟨?_, h.fits.send ht⟩
  rw [respond, SingleAngleGeometry.Station.shift_eq]
  exact h.steer h.station.inv.zeroD ht

theorem respond_vel {T} (ht : DifferentialLayer.MPred post T) :
    (b.respond s i T).1 = -((u).d ∘ (u).echo T) :=
  h.station.shift (h.path.suits i) h.tone ht

variable (lX : DifferentialLayer.State w.Sym) {lS : DifferentialLayer.Mat3 w.Sym}
  (last : DifferentialLayer.MPred (s.stack.pref (Fin.last J).castSucc) lS)
include last

theorem delay {js : List I} (hall : ∀ k, k ∈ js) (i : Slot J) :
    SingleAngleGeometry.Delay s js i.castSucc ((b.late s lX lS).S i) (b.replay lS i.castSucc) := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [S_last, replay_last]
    exact SingleAngleGeometry.Delay.refl last
  | cast j ih =>
    rw [S_return, replay_step]
    exact (ih.via h.station h.tone.pref).avg h.solo.ok hall

theorem late_S (i : Slot J) : DifferentialLayer.MPred
    (s.stack.pref i.castSucc) ((b.late s lX lS).S i) :=
  (h.delay lX last (js := Finset.univ.toList) (by simp) i).1

theorem late : LateFacts s probe (b.late s lX lS) := by
  have hx (j : Fin J) : DifferentialLayer.SPred (s.stack.pref j.castSucc.succ)
    ((b.late s lX lS).X j.castSucc) := by
    rw [X_return]
    exact (h.respond_step (i := j.castSucc) (h.late_S lX last j.succ)).1
  exact ⟨hx, h.late_S lX last,
    fun j => SPred.mono (hx j) fun _ => h.solo.indep⟩

end Ready
end Flight
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes

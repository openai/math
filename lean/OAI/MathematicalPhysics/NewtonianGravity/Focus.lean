module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.PhysicalDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.ActionSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Wind

import OAI.MathematicalPhysics.NewtonianGravity.UltraJets
import OAI.MathematicalPhysics.NewtonianGravity.Hop

/-!
# Calibrated passage in space

Physical counterpart of `Cal`. Output of the calibration argument.
At this stage we use **forward** passages from port inlet to outlet. The
planar action label uses minus gradient at inlet and plus gradient at outlet.
The physical passage need only be given parametrically on its graph; we will
derive direct map estimates downstream.

Here also: some API for asserting existence of passages, keeping track
of the fee (time, yaw).
-/

@[expose] public section
noncomputable section

/-! ## Internal functions and continuity -/

namespace OAI.MathematicalPhysics.NewtonianGravity

open Ul
open scoped FastNormed

variable [World] {E F G : Type*} {x : Ul E}

namespace Two.F

variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]

/-- Internal and continuous at a point. -/
structure Cts (f : Ul E → Ul F) (x : Ul E) : Prop where
  internal : Internal f
  cont : std (ContinuousAt (X := E) (Y := F)) (pack f) x

lemma Cts.comp {g : Ul F → Ul G} {f : Ul E → Ul F}
    (hg : Cts g (f x)) (hf : Cts f x) :
    Cts (fun y => g (f y)) x := by
  obtain ⟨f, rfl⟩ := hf.internal
  obtain ⟨g, rfl⟩ := hg.internal
  refine ⟨by transfer; trivial, ?_⟩
  transfer [hg.cont, hf.cont]
  exact fun a b => a.comp b

lemma Cts.add [Add F] [ContinuousAdd F] {f g : Ul E → Ul F}
    (hf : Cts f x) (hg : Cts g x) :
    Cts (fun y => f y + g y) x := by
  obtain ⟨f, rfl⟩ := hf.internal
  obtain ⟨g, rfl⟩ := hg.internal
  refine ⟨by transfer; trivial, ?_⟩
  transfer [hf.cont, hg.cont]
  exact fun a b => a.add b

end Two.F

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma UCont.cts {f : Ul E → Ul F} {k} (h : UCont k f x) : Two.F.Cts f x := by
  refine ⟨h.internal, ?_⟩
  have hc := h.cont 0 (by simp)
  obtain ⟨f, rfl⟩ := h.internal
  transfer [hc]
  exact fun h => h.continuousAt

lemma Good.cts {g : Gauge (Ul ℝ)} {f : Ul E → Ul F} {k w}
    (h : Good g k f x w) : Two.F.Cts f x :=
  h.ucont.cts

end OAI.MathematicalPhysics.NewtonianGravity

/-! ## Physical fees -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F
open Triple
open scoped Pair Real

abbrev Dock := Port 3

def backDock : Dock →L[ℝ] Dock :=
  (Port.meridian 3).comp (Port.rev 3)

theorem backDock_apply (x : Dock) :
    backDock x = (((-x.1.1.1, x.1.1.2), (x.1.2.1, -x.1.2.2)), (x.2.1, -x.2.2)) := by
  conv_rhs => rw [←neg_neg x.1.1.2]
  rfl

@[simp] theorem backDock_backDock (x : Dock) : backDock (backDock x) = x := by
  simp only [backDock_apply, neg_neg]
  rfl

variable (T : Setup)

def windFee (p : ℝ × Dock) : Pair :=
  (T.main.duration 3 (T.m, T.h, T.spin p.1, p.2), 0)

/-- Positive Hop. -/
def Fare (x y : RPt 3) (δ : Pair) : Prop :=
  Hop T.m T.h x y δ ∧ 0 < δ.1

theorem Fare.trans {T} {x y z} {δ ε} (h : Fare T x y δ) (k : Fare T y z ε)
    (hT : T.Good) : Fare T x z (δ + ε) :=
  ⟨h.1.trans k.1 hT.pos (.inr rfl), add_pos h.2 k.2⟩

variable (u : ℝ)

def OpenDock (x : Dock) : Prop := T.main.safe 3 T.m T.h (T.spin u, x)
def moor (a : Side) (x : Dock) : RPt 3 := T.main.shore 3 a T.m T.h (T.spin u, x)

/-- Positive Hop between labels on the indicated shores. -/
def Sail (a b : Side) (x y : Dock) (δ : Pair) : Prop :=
  OpenDock T u x ∧ OpenDock T u y ∧ Fare T (moor T u a x) (moor T u b y) δ

section
variable {T u} {x y z : Dock} {a b c : Side} {δ ε : Pair}

theorem OpenDock.back (h : OpenDock T u x) : OpenDock T u (backDock x) := by
  simpa only [OpenDock, neg_neg] using! T.main.safe_meridian (T.main.safe_rev h)

theorem OpenDock.moor_back (h : OpenDock T u x) (a : Side) :
    moor T u a.flip (backDock x) =
      mapR (flipAxis 3 1) (revR 3 (moor T u a x)) := by
  have h' := T.main.shore_meridian (T.main.safe_rev h) a.flip
  rw [T.main.shore_rev h a] at h'
  simpa only [neg_neg] using! h'

namespace Sail

theorem trans (h : Sail T u a b x y δ) (k : Sail T u b c y z ε)
    (hT : T.Good) : Sail T u a c x z (δ + ε) :=
  ⟨h.1, k.2.1, h.2.2.trans k.2.2 hT⟩

theorem reverse (h : Sail T u a b x y δ) (hT : T.Good) :
    Sail T u b.flip a.flip (backDock y) (backDock x) δ := by
  refine ⟨h.2.1.back, h.1.back, ?_, h.2.2.2⟩
  rw [h.1.moor_back, h.2.1.moor_back]
  have hp := hT.pos
  simpa only [neg_neg] using (h.2.2.1.rev hp (.inr rfl)).meridian hp (.inr rfl)

theorem wind (hT : T.Good) (hx : OpenDock T u x) (hb : 0 < x.2.1) (k : ℤ) :
    Sail T u .future .past x
      (x.1, x.2.1, x.2.2 - Wind.phase T.par x.2.1 + 2 * π * k)
      (windFee T (u, x)) := by
  refine ⟨hx, hT.seam.safe_phase hx _, ?_, hT.seam.duration_pos hx hb⟩
  unfold moor
  rw [hT.seam.periodic (hT.seam.safe_phase hx _)]
  exact (hT.seam.wind hx hb).hop

end Sail

theorem continuousAt_windFee (hT : T.Good) (hx : OpenDock T u x) (hb : 0 < x.2.1) :
    ContinuousAt (windFee T) (u, x) := by
  have hc : ContinuousAt (fun p : ℝ × Dock => (T.m, T.h, T.spin p.1, p.2)) (u, x) := by
    unfold Setup.spin
    exact continuousAt_const.prodMk_nhds (continuousAt_const.prodMk_nhds
      ((continuousAt_const.mul continuous_fst.continuousAt).prodMk_nhds
        continuous_snd.continuousAt))
  exact ((hT.seam.continuousAt hx hb).comp (x := (u,x)) hc).prodMk_nhds continuousAt_const

theorem Sail.mesh (hT : T.Good) (hx : OpenDock T u x)
    {η} (hm : Wind.IsMesh η) (hs : Wind.Safe T.par η (y.2.2 - x.2.2))
    (hc : x.1 = y.1) (he : x.2.1 = y.2.1) (hw : x.2.1 = Wind.wb T.par η (y.2.2 - x.2.2)) :
    Sail T u .future .past x y (windFee T (u, x)) ∧ ContinuousAt (windFee T) (u, x) := by
  have hb := hw.symm ▸ hs.wb_pos hm.fst_pos
  obtain ⟨n, hn⟩ := hs.phase_wb_nat hm
  have hy : y = (x.1, x.2.1, x.2.2 - Wind.phase T.par x.2.1 + 2 * π * (n : ℤ)) := by
    refine Prod.ext hc.symm (Prod.ext he.symm ?_)
    dsimp only
    rw [hw, Int.cast_natCast, ← hn]
    abel
  rw [hy]
  exact ⟨Sail.wind hT hx hb _, continuousAt_windFee hT hx hb⟩

end

/-! ### Transfer -/

variable [World]
open Ul

@[ultra] def uback (x : Ul Dock) : Ul Dock :=
  uclm (std backDock) x

@[ultra] def AtDock (v : Ul ℝ) (x : Ul Dock) : Prop := std (OpenDock T) v x
@[ultra] def here (v : Ul ℝ) (a : Side) (x : Ul Dock) : Ul (RPt 3) :=
  std (fun u => moor T u a) v x
@[ultra] def Paid (x y : Ul (RPt 3)) (δ : Ul Pair) : Prop := std (Fare T) x y δ

-- Use a conjunction so ordinary elimination works.
@[ultra] def Sails (v : Ul ℝ) (a b : Side) (x y : Ul Dock) (δ : Ul Pair) : Prop :=
  AtDock T v x ∧ AtDock T v y ∧ Paid T (here T v a x) (here T v b y) δ

variable {T} {v : Ul ℝ} {a b c : Side} {x y z w : Ul Dock} {δ ε : Ul Pair}

theorem Paid.trans {x y z} (h : Paid T x y δ) (k : Paid T y z ε) (hT : T.Good) :
    Paid T x z (δ + ε) := by
  transfer [h,k]
  exact fun h k => h.trans k hT

theorem Sails.trans (h : Sails T v a b x y δ) (k : Sails T v b c y z ε) (hT : T.Good) :
    Sails T v a c x z (δ + ε) :=
  ⟨h.1, k.2.1, h.2.2.trans k.2.2 hT⟩

theorem Sails.reverse (h : Sails T v a b x y δ) (hT : T.Good) :
    Sails T v b.flip a.flip (uback y) (uback x) δ := by
  transfer [h]
  exact fun h => Sail.reverse h hT

theorem Sails.link (h : Sails T v .past .future x y δ) (k : Sails T v .past .future z w ε) (hT : T.Good)
    {η} (hm : std Wind.IsMesh η) (hs : std (Wind.Safe T.par) η (z.snd.snd - y.snd.snd))
    (hc : y.fst = z.fst) (he : y.snd.fst = z.snd.fst)
    (hw : y.snd.fst = std (Wind.wb T.par) η (z.snd.snd - y.snd.snd)) :
    Sails T v .past .future x w (δ + std (windFee T) (pair v y) + ε) ∧
      Cts (std (windFee T)) (pair v y) := by
  refine And.imp_right (Cts.mk (internal_app _)) ?_
  transfer [h,k,hm,hs,hc,he,hw]
  intro h k hm hs hc he hw
  obtain ⟨m, cont⟩ := Sail.mesh hT h.2.1 hm hs hc he hw
  exact ⟨(Sail.trans h m hT).trans k hT, cont⟩

theorem uback_apply (x : Ul Dock) :
    uback x = pair (pair (pair (-x.fst.fst.fst) x.fst.fst.snd)
      (pair x.fst.snd.fst (-x.fst.snd.snd))) (pair x.snd.fst (-x.snd.snd)) := by
  transfer
  exact backDock_apply _

@[simp] theorem uback_uback (x : Ul Dock) : uback (uback x) = x := by
  transfer
  exact backDock_backDock _

end OAI.MathematicalPhysics.NewtonianGravity.Two.F

/-! ## Calibrated passage -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F

open Ul
open scoped Gauge Pair

/-- Planar arguments (including relative spin), plus initial normal pair. -/
abbrev WindowN := Window × Pair

variable [World]

/-- Assemble base, fiber and normal pair. -/
@[ultra] def dock (x p : Ul Bed) (n : Ul Pair) : Ul Dock :=
  pair (pair (pair x.fst p.fst) n) (pair x.snd p.snd)

/-- Calibrated passage with spatial semantic data. -/
structure Focus extends Cal where
  src : Ul WindowN → Ul Dock
  dst : Ul WindowN → Ul Dock
  fee : Ul WindowN → Ul Pair
  mat : Ul Window → Ul Pair.End

namespace Focus

variable (c : Focus) (T : Setup) (α : Ul ℝ)

def point : Ul WindowN := pair c.base 0

/-- Logarithmic derivative matrix in the entrance-base direction. -/
def tangent : Ul Pair.End :=
  uclm (std Pair.adj) (c.mat c.base) * ud c.mat c.base Window.ey

/-- Angle accuracy exponent. -/
abbrev precision : ℚ := 1 / 10^10

/-- Calibration in space aiming at normal rotation angle `α`. -/
structure Valid : Prop extends Cal.Valid c.toCal where
  spin : c.σ = std T.σ
  par : c.p = std T.par
  src : Good c.g ⊤ c.src c.point 1
  dst : Good c.g ⊤ c.dst c.point 1
  mat : Good c.g ⊤ c.mat c.base 1
  wet {x} : un (x - c.point) ≺⟦c.g⟧ 1 →
    Sails T x.fst.fst .past .future (c.src x) (c.dst x) (c.fee x) ∧ Cts c.fee x
  center : c.Wz c.base ≺⟦⊥⟧ 1
  planar {x} : un (x - c.base) ≺⟦c.g⟧ 1 →
    c.src (pair x 0) = dock x.snd.fst (-c.inGrad x) 0 ∧
    c.dst (pair x 0) = dock x.snd.snd (c.outGrad x) 0
  normal {x} : un (x - c.base) ≺⟦c.g⟧ 1 → ∀ v,
    (ud c.src (pair x 0) (pair 0 v)).fst.snd = v ∧
    (ud c.dst (pair x 0) (pair 0 v)).fst.snd = uclm (c.mat x) v
  det {x} : un (x - c.base) ≺⟦c.g⟧ 1 →
    std (ContinuousLinearMap.det : Pair.End → ℝ) (c.mat x) = 1
  aim : un (c.mat c.base - std Pair.rot α) ≼⟦c.g⟧ c.s precision
  active : (uclm c.tangent (std Pair.e₁)).fst ≍⟦c.g⟧ 1

end Focus

/-- Spatial calibration is available at any large scale. -/
def CanFocus (T : Setup) : Prop :=
  ∀ [World] (K α : Ul ℝ), 0 < K → 1 ≺⟦⊥⟧ K →
    ∃ c : Focus, c.Valid T α ∧ c.s = Gauge.Scale.ofHeight K

end OAI.MathematicalPhysics.NewtonianGravity.Two.F

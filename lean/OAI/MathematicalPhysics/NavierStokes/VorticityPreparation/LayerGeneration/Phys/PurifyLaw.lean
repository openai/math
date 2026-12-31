module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.CommonVocabularyForEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.RiggingBasic
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.CompositionDistortion


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Phys

open Set Metric Filter
open Purify Purify.Executive
open scoped ContDiff FastVector

variable {K : Type} [RCLike K]

lemma Cargo.Box.relax {s : Cargo K} {t x a b c d} (h : s.Box t x a b) (ha : a ≤ c) (hb : b ≤ d) :
    s.Box t x c d := ⟨h.1.trans ha, h.2.trans hb⟩

namespace Bleaching

/-- Cell bounds at active sites, tail outside. As a predicate in terms of
just the placement; no geometry obligations here. -/
structure Active (d : Rigging) (a : Cargo K) (t : ℝ) (S : Set R3) (f : R3 → R3)
    (M ε : ℝ) : Prop where
  m (x : R3) (hx : x ∈ S) :
    ‖ofRealMat K (transp (fderiv ℝ f x)) (a.m t (f x))‖ ≤ (d.p.a * d.h ^ 3) * M
  w (x : R3) (hx : x ∈ S) :
    ‖ofRealMat K (fderiv ℝ f x).inverse (a.w t (f x))‖ ≤ d.p.a * M
  tail (x : R3) (hx : x ∈ perBox d.L) (h : x ∉ f '' S) : a.Box t x ε ε

/-- Amplitude cap at entrance. -/
def charge (p : TierBudgets) (c : Card) := if c.loading then p.E ^ 2 else p.D ^ (-0.073 : ℝ)

/-- Weak exterior accuracy needn't cover spectral losses. -/
def Floor (p : TierBudgets) (ε : ℝ) := ε ∈ Icc (p.bond 19900)⁻¹ (p.bond 15000)⁻¹

/-- Working spectator units. -/
def Ms (p : TierBudgets) := p.Ts ^ 133 * p.strength .spectator
def Ws (p : TierBudgets) := Ms p / p.hb .spectator

/-- Spectator data at absolute start. -/
structure Origin (d : Rigging) (s : Cargo K) : Prop where
  box (x : R3) :
    s.Box start x (Ms d.p / d.p.Ts) (Ws d.p / d.p.Ts)
  exact (x : R3) (hx : d.sfire start x ≤ 0.99) : s.Box start x 0 0

/-- Strong accuracy on parked passenger tails. -/
abbrev frost (p : TierBudgets) := (p.bond 155900)⁻¹

/-- Total velocity minus reference. -/
def overlay (d : Rigging) (v : VF K) (t : ℝ) :=
  v t - ofRealVec K ∘ d.H t

/-- Global through Purify, across all joins; includes coarse prices for
use in weak testing. -/
structure Storage (d : Rigging) (s : Cargo K) (v : VF K) (t : ℝ) : Prop where
  box (x : R3) : s.Box t x (Ms d.p) (Ws d.p)
  tail (x : R3) (hx : d.sfire t x ≤ 0.985) :
    s.Box t x (frost d.p) (frost d.p)
  sup (x : R3) : ‖overlay d v t x‖ ≤ d.p.T ^ (-0.9 : ℝ) / d.p.V
  grad (x : R3) : ‖fderiv ℝ (overlay d v t) x‖ ≤ d.p.T ^ (-0.9 : ℝ)
  parked (x : R3) (hx : 0 < d.sfire t x) :
    ‖fderiv ℝ (overlay d v t) x‖ ≤ d.p.V ^ (-0.4 : ℝ)

def Tray (d : Rigging) (p : Cargo K) (t : ℝ) (x : R3) (M : ℝ) : Prop :=
  p.Box t x (M * d.p.a * d.h ^ 2) (M * d.p.a * d.h)

/-- Pilot data at entrance to finish card. -/
structure Split (d : Rigging) (p : Cargo K) (t : ℝ) : Prop where
  tray (x : R3) : Tray d p t x (d.p.D ^ (-0.074 : ℝ))
  exact (x : R3) (hx : x ∈ perBox d.L)
      (h : x ∉ closedBall d.p.pilot (d.p.tierBudget 31600)) :
    p.Box t x 0 0

/-- Perturbing fields; `q` excludes the reference. -/
structure Mantle (d : Rigging) (I : Set ℝ) (q : VF K) : Prop where
  reg : CxRPer 4 d.L q I
  tight : ∀ t ∈ I, bcNorm 1 (q t) ≤ d.p.T ^ (-0.99 : ℝ) / d.p.V

/-- Extra real smoothness for spectral calculation. -/
def Shine (d : Rigging) (I : Set ℝ) (q : VF ℝ) : Prop :=
  ∃ b : VF ℝ, CxRPer 4 d.L b I ∧ ∀ t ∈ I,
    (∀ k, JetBoundOn k 2 d.p.geom⁻¹ (b t) univ (d.p.T ^ (-0.99 : ℝ) / d.p.V)) ∧
    JetBoundOn 2 1 1 (q t - b t) (closedBall 0 (6 * d.p.seat)) (frost d.p)

/-- Card settings and sites. -/
structure Slot (d : Rigging) where
  z : Setting d.p
  S : Screen
  c : Card
  A : Set R3
  B : Set R3
  ε : ℝ

namespace Slot

variable {d : Rigging} (r : Slot d)

abbrev a := r.c.a
abbrev b := r.c.z
abbrev F := r.c.F

structure Good : Prop where
  ok : d.OK
  legal : LegalPath r.z
  pitch : r.z.h = d.h
  card : r.c.Valid r.z r.S d.n.booth d.pur
  warm : Warm r.z r.S r.A r.B
  floor : Floor d.p r.ε
  velocity : EqOn r.F.velocity d.H r.c.I
  cart : r.c.o ≠ .finish → r.S = Purify.cart d.p r.z.h
  last : r.c.o = .finish → r.F r.a = id

def place (t : ℝ) := r.S.place r.F t

structure Enter (s : Stack K) (v : VF K) : Prop where
  active : Active d s.A r.a r.A (r.place r.a) (charge d.p r.c) r.ε
  origin : Origin d s.S
  prior : r.a = start ∨ ∀ t ∈ Icc start r.a, Storage d s.S v t
  pilot : r.c.o = .finish → Split d s.P r.a

/-- Stack relations on a prefix. -/
structure Runs (s : Stack K) (ν : K) (q v : VF K) (b : ℝ) : Prop where
  time : b ∈ r.c.I
  viscosity : ‖ν - ((d.p.V⁻¹ ^ 2 : ℝ) : K)‖ ≤ d.p.V⁻¹ ^ 2 / d.p.tierBudget 159000
  mantle : Mantle d (Icc r.a b) q
  velocity_reg : CxRPer 4 d.L v (Icc start b)
  velocity_div : ∀ t ∈ Icc start b, coordDivergence (v t) = 0
  velocity : ∀ t ∈ Icc r.a b,
    overlay d v t = q t + s.A.u d.L t + s.S.u d.L t + s.P.u d.L t
  reg : s.Reg 4 d.L (Icc r.a b)
  spec_reg : s.S.Reg 4 d.L (Icc start b)
  spec : s.S.Lie ν v (Icc start b)
  pilot : s.P.Lie ν v (Icc r.a b)
  active : s.A.Cartan ν v d.L (Icc r.a b)
  none : r.c.o ≠ .finish → ∀ t ∈ Icc r.a b, ∀ x, s.P.Box t x 0 0
  high (t : ℝ) (ht : t ∈ Icc r.a b) (h : ∀ u ∈ Icc r.a t, s.Low u 1) :
    s.High t 4 (d.p.tierBudget 296000) ∧
      ∀ u ∈ Icc start t, s.S.High u 4 (d.p.tierBudget 296000)

/-- Conclusions also needed on a prefix to secure continuation.
Entrance for next card by change of frames (including mid-shear). -/
structure Leave (s : Stack K) (v : VF K) (b : ℝ) : Prop where
  storage : Storage d s.S v b
  active : Active d s.A b r.B (r.place b) (temp d.p r.c.loading)
    (d.p.tierBudget 255000 * r.ε)
  mild : ∀ x, s.A.Box b x (d.p.E ^ (-20 : ℝ) / d.p.V) (d.p.E ^ (-20 : ℝ))
  self : ∀ x, ‖s.A.u d.L b x‖ ≤ d.p.T ^ (-0.9 : ℝ) / d.p.V
  pilot (x : R3) : Tray d s.P b x (d.p.D ^ (-0.08 : ℝ))
  parked (h : r.c.o = .finish) (hf : r.F b = id) (x : R3) :
    Tray d s.A b x (d.p.D ^ (-0.08 : ℝ)) ∧
    (x ∈ perBox d.L → x ∉ closedBall d.p.pilot (d.p.tierBudget 32000) →
      s.P.Box b x (frost d.p) (frost d.p))

end Slot

structure Law (p : TierBudgets) (K : Type) [RCLike K] : Prop where
  /-- Physical budgets. -/
  leave {d : Rigging} (he : d.p = p)
      {r : Slot d} (hr : r.Good)
      {s : Stack K} {ν q v b} :
    r.Enter s v → r.Runs s ν q v b → ∀ t ∈ Icc r.a b, r.Leave s v t

structure RealLaw (p : TierBudgets) : Prop where
  /-- Observation to feed spectral analysis. -/
  project {d : Rigging} (he : d.p = p) {r : Slot d} (hr : r.Good)
      {s : Stack ℝ} {ν q v} :
    r.Enter s v → r.Runs s ν q v r.b → Shine d r.c.I q →
    |d.p.V ^ 2 * ν - 1| ≤ d.p.V ^ (-0.001 : ℝ) →
    Observation (r.c.rig r.S d.L s.A.m) r.z r.c.o r.c.loading ∧
    (r.c.o ≠ .finish →
      PairBound (r.S.pair r.z r.F s.A.m r.b) (r.S.dom \ r.B) (cold d.p))


/-! ## Elementary geometry within the card -/

namespace Slot

abbrev D {d : Rigging} (r : Slot d) := r.S.D r.F

variable {d : Rigging}

abbrev band (r : Slot d) := r.c.o.seat d.p

lemma band_bounds (r : Slot d) :
    d.p.tierBudget 33000 ≤ r.band ∧ r.band ≤ d.p.tierBudget 45000 := by
  unfold band Op.seat
  split <;> constructor <;> payfund []

namespace Good

variable {r : Slot d} (h : r.Good)
    {x : R3} {t : ℝ}
include h

lemma hpos : 0 < d.h := by payfund [h.ok.pitch]

lemma lt : r.a < r.b :=
  sub_pos.mp (lt_of_lt_of_le (by pay []) h.card.time.1)

lemma left : r.a ∈ r.c.I := ⟨le_rfl, h.lt.le⟩
lemma right : r.b ∈ r.c.I := ⟨h.lt.le, le_rfl⟩

lemma sub : r.c.I ⊆ Icc start release :=
  Icc_subset_Icc h.card.start_le h.card.end_le

lemma grow : r.A ⊆ r.B :=
  (self_subset_thickening (by unfold width; pay []) _).trans h.warm.grow

lemma inside : r.A ⊆ r.S.dom := h.grow.trans h.warm.inside

lemma stage : StageSet d.p d.h (r.c.o.seat d.p) r.S := h.pitch ▸ h.card.screen

lemma label_mem (hx : x ∈ r.S.dom) : r.S.label x ∈ perBox d.L :=
  ball_subset_perBox _ (mem_ball_zero_iff.mpr
    (((h.stage.size hx).trans r.band_bounds.2).trans_lt (by payfund [h.ok.length_lower])))

lemma place_band (t) (hx : x ∈ r.S.dom) : ‖r.place t x‖ ≤ 2 * r.band := by
  have hi := h.card.radial (h.label_mem hx) t
  rw [max_eq_left (h.stage.size hx), h.ok.aperture.radial] at hi
  exact hi.trans (by payfund [r.band_bounds])

lemma place_size (t) (hx : x ∈ r.S.dom) : ‖r.place t x‖ ≤ d.p.tierBudget 45100 :=
  (h.place_band t hx).trans (by payfund [r.band_bounds])

lemma place_mem (t) (hx : x ∈ r.S.dom) : r.place t x ∈ perBox d.L :=
  ball_subset_perBox _ (mem_ball_zero_iff.mpr
    ((h.place_size t hx).trans_lt (by payfund [h.ok.length_lower])))

lemma D_eq (t) (hx : x ∈ r.S.dom) :
    r.D t x = r.F.D t (r.S.label x) * fderiv ℝ r.S.label x :=
  h.stage.D_eq r.F t hx

lemma det_ne (t) (hx : x ∈ r.S.dom) : (fderiv ℝ (r.place t) x).det ≠ 0 :=
  h.stage.det_ne _ _ hx

lemma view (ht : t ∈ r.c.I) :
    ∃ q, r.S.View d.p d.h r.F t q ∧ Cap d.p d.h q :=
  h.pitch ▸ h.card.view ht

lemma warp (ht : t ∈ r.c.I) (y : R3) :
    ∃ l n, r.F.Warp t y (geo d.p) l n ∧
      l ≤ d.p.tierBudget 251000 ∧ n ≤ d.p.tierBudget 251000 := by
  obtain ⟨q, hq, hc⟩ := h.view ht
  obtain ⟨l, n, hl, hn, _, hw, _⟩ := hq.global y
  have qm : q.m ≤ d.p.tierBudget 251000 := by payfund [hw.one_le_l, hl, hc.span, h.ok.pitch]
  exact ⟨l, n, hw, hl.trans qm, hn.trans qm⟩

lemma jac (ht : t ∈ r.c.I) (hx : x ∈ r.S.dom) :
    ‖fderiv ℝ (r.place t) x‖ ≤ d.p.tierBudget 252000 ∧
    ‖(fderiv ℝ (r.place t) x).inverse‖ ≤ d.p.tierBudget 252000 := by
  obtain ⟨l, n, hw, hl, hn⟩ := h.warp ht (r.S.label x)
  change ‖r.D t x‖ ≤ _ ∧ ‖(r.D t x).inverse‖ ≤ _
  rw [h.D_eq t hx, mat_inverse_mul_rev, Motion.inverse_D]
  constructor
  · exact (norm_mul_le ..).trans (by
      payfund [hw.norm_D, hl, h.stage.jac hx, h.ok.pitch])
  · exact (norm_mul_le ..).trans (by
      payfund [hw.norm_B, hn, h.stage.inv hx, h.ok.pitch])

lemma inj (hn : r.c.o ≠ .finish) (t) : Function.Injective (r.place t) := by
  rw [place, h.cart hn, h.pitch]
  intro x y e
  change r.F t (d.h • x) = r.F t (d.h • y) at e
  have i : Function.LeftInverse (r.F.symm t) (r.F t) := r.F.symm_apply_apply t
  exact smul_right_injective _ h.hpos.ne' (i.injective e)

end Good
end Slot
end Bleaching
end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes

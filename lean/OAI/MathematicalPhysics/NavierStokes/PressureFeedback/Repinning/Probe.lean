module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Beam
public import OAI.Analysis.AsymptoticField.MovingDomain.ChebyshevExchange
public import OAI.Analysis.AsymptoticField.MotionOperators
public import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.IncidentEstimates
public import Mathlib.Analysis.Calculus.Deriv.Prod

import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColAdjoint

/-! # Illuminating exterior probes

From exterior pairing calculus (`Beam`) to negative-price estimates:

* Tickets and assaying
* Truncated kernel illumination
* Probe and commutator estimates
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Repinning

open Analysis.AsymptoticField HarmonicTransfer Ports Set
open scoped FastCol

variable [Scale]

open MovingDomain Filter Metric
open scoped Topology Matrix Matrix.Norms.Elementwise

local notation "ST" => 𝓡 × AsymptoticVector3

/-! ## Assaying exterior pairings at negative price

The key estimate is `Spot.rate`: after integration by parts on
labels, the only price on test functions is a temporal ticket,
also on their physical partial derivatives. The integrand uses
the physical flux, not just the label flux. Thus the estimate uses
the prices *without differentiating the decomposition separately*:
in particular the test ticket already handles interaction with the
moving frame.
-/

section

/-! ### Tickets -/

/-- Scalar temporal ticket, including one physical-time derivative
(at fixed label) if `b`. -/
structure Ticket (c : MovingDomain.Clock) (S : Set ST) (b : Prop) (f : ST → 𝓡) (A : ℝ) : Prop where
  isOpen : IsOpen S
  reg : RegularOn f S
  price : MovingDomain.LineExtensionBound (screen c S) f A
  der : b → MovingDomain.LineExtensionBound (screen c S) (MovingDomain.dot f) A

variable {c : MovingDomain.Clock} {S K : Set ST}
  {Y : ST → AsymptoticVector3} {b : Prop} {f g : ST → 𝓡} {A B : ℝ}

namespace Ticket

theorem mono (hf : Ticket c S b f A) (h : A ≤ B) : Ticket c S b f B :=
  ⟨hf.isOpen, hf.reg, hf.price.mono h, fun hb => (hf.der hb).mono h⟩

theorem weaken (hf : Ticket c S True f A) : Ticket c S b f A :=
  ⟨hf.isOpen, hf.reg, hf.price, fun _ => hf.der trivial⟩

theorem congr (hf : Ticket c S b f A) (e : EqOn g f S) : Ticket c S b g A :=
  ⟨hf.isOpen, hf.reg.congr e, hf.price.congr e, fun hb =>
    (hf.der hb).congr fun _ hp => MovingDomain.dirDerivWithin_congr
      (e.eventuallyEq_of_mem (hf.isOpen.mem_nhds hp)) _⟩

theorem cdr (hf : Ticket c S b f A) {p} (hp : p ∈ S) : CDR f univ p :=
  (hf.reg.regAt (hf.isOpen.mem_nhds hp)).cdr

theorem neg (hf : Ticket c S b f A) : Ticket c S b (fun p => -f p) A :=
  ⟨hf.isOpen, hf.reg.neg, hf.price.neg, fun hb =>
    (hf.der hb).neg.congr fun _ hp => (hf.cdr hp).dirDerivWithin_neg _⟩

theorem add (hf : Ticket c S b f A) (hg : Ticket c S b g A) :
    Ticket c S b (fun p => f p + g p) A :=
  ⟨hf.isOpen, hf.reg.add hg.reg, hf.price.add_same hg.price,
    fun hb => ((hf.der hb).add_same (hg.der hb)).congr
      fun _ hp => (hf.cdr hp).dirDerivWithin_add (hg.cdr hp) _⟩

theorem sub (hf : Ticket c S b f A) (hg : Ticket c S b g A) :
    Ticket c S b (fun p => f p - g p) A :=
  (hf.add hg.neg).congr fun _ _ => sub_eq_add_neg ..

theorem mul (hf : Ticket c S b f A) (hg : Ticket c S b g B) :
    Ticket c S b (fun p => f p * g p) (A * B) :=
  ⟨hf.isOpen, hf.reg.mul hg.reg, hf.price.mul hg.price, fun hb =>
    (((hf.der hb).mul hg.price).add_same (hf.price.mul (hg.der hb))).congr
      fun _ hp => (hf.cdr hp).dirDerivWithin_mul (hg.cdr hp) _⟩

theorem sum {u : Fin 3 → ST → 𝓡} (h : ∀ i, Ticket c S b (u i) A) :
    Ticket c S b (fun p => ∑ i, u i p) A := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem vector {u : ST → AsymptoticVector3} (ho : IsOpen S) (hr : RegularOn u S)
    (hv : MovingDomain.LineExtensionBound (screen c S) u A)
      (hd : b → MovingDomain.LineExtensionBound (screen c S) (MovingDomain.dot u) A) (i) :
    Ticket c S b (fun p => u p i) A :=
  ⟨ho, hr.apply i, hv.apply i, fun hb =>
    ((hd hb).apply i).congr fun _ hp => (hr.regAt (ho.mem_nhds hp)).cdr.dirDerivWithin_apply i _⟩

theorem matrix {u : ST → AsymptoticMatrix3} (ho : IsOpen S) (hr : RegularOn u S)
    (hv : MovingDomain.LineExtensionBound (screen c S) u A)
      (hd : b → MovingDomain.LineExtensionBound (screen c S) (MovingDomain.dot u) A) (i j) :
    Ticket c S b (fun p => u p i j) A :=
  vector ho (hr.row i) (hv.row i) (fun hb =>
    ((hd hb).row i).congr fun _ hp => (hr.regAt (ho.mem_nhds hp)).cdr.dirDerivWithin_row i _) j

end Ticket

/-! ### Assays -/

/-- Direction for the physical partial derivative on labels. -/
def towards (Y : ST → AsymptoticVector3) (i : Fin 3) (p : ST) : AsymptoticVector3 :=
  (MovingDomain.frame Y p)⁻¹ *ᵥ asymptoticUnitVec i

def physical (Y : ST → AsymptoticVector3) (i : Fin 3) (f : ST → 𝓡) (p : ST) : 𝓡 :=
  dirDerivWithin univ (0, towards Y i p) f p

/-- Test function with tickets also on its spatial gradient. -/
structure Assay (c : MovingDomain.Clock) (S : Set ST)
    (Y : ST → AsymptoticVector3) (f : ST → 𝓡) (A : ℝ) : Prop where
  test : Ticket c S True f A
  gradient (i : Fin 3) : Ticket c S True (physical Y i f) A

namespace Assay

theorem mono (hf : Assay c S Y f A) (h : A ≤ B) : Assay c S Y f B :=
  ⟨hf.test.mono h, fun i => (hf.gradient i).mono h⟩

theorem add (hf : Assay c S Y f A) (hg : Assay c S Y g A) :
    Assay c S Y (fun p => f p + g p) A :=
  ⟨hf.test.add hg.test,
    fun i => ((hf.gradient i).add (hg.gradient i)).congr
      fun _ hp => (hf.test.cdr hp).dirDerivWithin_add (hg.test.cdr hp) _⟩

theorem mul (hf : Assay c S Y f A) (hg : Assay c S Y g B) :
    Assay c S Y (fun p => f p * g p) (A * B) :=
  ⟨hf.test.mul hg.test,
    fun i => (((hf.gradient i).mul hg.test).add (hf.test.mul (hg.gradient i))).congr
      fun _ hp => (hf.test.cdr hp).dirDerivWithin_mul (hg.test.cdr hp) _⟩

theorem sum {u : Fin 3 → ST → 𝓡} (h : ∀ i, Assay c S Y (u i) A) :
    Assay c S Y (fun p => ∑ i, u i p) A := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem congr (hf : Assay c S Y f A) (e : EqOn g f S) : Assay c S Y g A :=
  ⟨hf.test.congr e, fun i =>
    (hf.gradient i).congr fun _ hp =>
      MovingDomain.dirDerivWithin_congr (e.eventuallyEq_of_mem (hf.test.isOpen.mem_nhds hp)) _⟩

end Assay

/-! ### Label divergence -/

variable {r : ST → AsymptoticMatrix3} {p : ST}

/-- Expression with physical gradient and physical flux = derivative in label flux direction. -/
theorem physical_flux (hy : MovingDomain.Travel S Y) (hp : p ∈ S) (hf : RegularAt f p) (j) :
    ∑ i, physical Y i f p * flux Y r p j i = dirDerivWithin univ (0, r p j) f p := by
  have e : flux Y r p j = MovingDomain.frame Y p *ᵥ r p j :=
    funext fun i => dotProduct_comm (r p j) (MovingDomain.frame Y p i)
  unfold physical towards
  simp only [← MovingDomain.gradY_dotProduct hf, dotProduct_asymptoticUnitVec]
  change MovingDomain.gradY Y f p ⬝ᵥ flux Y r p j = _
  rw [MovingDomain.gradY_dotProduct hf, e, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hy.det _ hp)), Matrix.one_mulVec]

def labelDiv (v : ST → AsymptoticVector3) (p : ST) : 𝓡 :=
  cdiv univ (MovingDomain.freeze v p.1) p.2

section

variable {v w : ST → AsymptoticVector3} {U : Set 𝓡}

private theorem labelDiv_zero (p : ST) : labelDiv (fun _ => 0) p = 0 := cdiv_const ..

private theorem labelDiv_congr (e : v =ᶠ[𝓝 p] w) : labelDiv v p = labelDiv w p :=
  cdiv_congr (e.comp_tendsto (show Tendsto (Prod.mk p.1) _ _ from
    tendsto_const_nhds.prodMk_nhds tendsto_id))

theorem lading_labelDiv (hv : MovingDomain.Lading U S v) : MovingDomain.Lading U S (labelDiv v) := by
  obtain ⟨_, hk, hi, ho⟩ := hv.compact'
  exact hk.lading (hv.reg.frame hv.isOpen).trace
    (hi.of_local ho fun _ _ e => (labelDiv_congr e).trans (labelDiv_zero _))

theorem gather_labelDiv {t} (hv : MovingDomain.Lading U S v)
    (ht : t ∈ U) : gather S (labelDiv v) t = 0 := by
  rw [gather, ← freeze_through hv ht labelDiv labelDiv_congr labelDiv_zero]
  change spaceIntegral (cdiv univ (MovingDomain.freeze (S.indicator v) t)) = 0
  exact NearlyInternal.spaceIntegral_cdiv_bounded
    (hv.indicator.regFreeze ht) (hv.indicator.bounded ht)

theorem labelDiv_smul (hf : RegularAt f p) (hv : RegularAt v p) :
    labelDiv (fun q => f q • v q) p = dirDerivWithin univ (0, v p) f p + f p * labelDiv v p := by
  rw [← MovingDomain.dirDerivWithin_freeze hf]
  exact hf.freeze.cdiv_smul hv.freeze

end

/-! ### Assay estimate -/

namespace Spot

variable [a : Params] {G : ℝ} (h : Spot c S K Y G)
include h

theorem one : 1 ≤ G := (Real.one_lt_exp_iff.mpr (a.B_pos _)).le.trans h.geo

theorem pos : 0 < G := one_pos.trans_le h.one

theorem lineExtensionBound_gather (hf : MovingDomain.Lading c.dom S f)
    (hv : MovingDomain.LineExtensionBound (screen c S) f A) :
    MovingDomain.LineExtensionBound c (gather S f) (G ^ 3 * A) := by
  have hn := hf.indicator.reg.ni
  refine LineExtensionBound.spaceIntegral
    (f := MovingDomain.freeze (S.indicator f)) hn h.pos.le
    (fun t _ y hy => indicator_of_notMem (fun hp => hy.not_ge (h.labels (t, y) hp)) _)
    (fun y => LineExtensionBound.of_clock h.clock hv.nonneg ?_ (fun t ht w hw => ?_))
  · exact hn.comp (NearlyInternalOn.id.prod (.const y)) fun _ ht => ⟨ht, trivial⟩
  · by_cases hy : (t, y) ∈ S
    · have he := fun a ha => h.same hy (h.clock.same_slit ht hw (a := a) ha)
      exact (Loan.screen_fare hv hw he).congr fun _ ha => indicator_of_mem (he _ ha) _
    · exact ((LineExtensionBound.zero MovingDomain.solo).mono
        hv.nonneg).congr fun _ ha =>
        indicator_of_notMem (fun hp =>
          hy (h.same hp (h.clock.symm ht (h.clock.same_slit ht hw ha)))) _

theorem pathExtensionBound_gather (hf : MovingDomain.Lading c.dom S f)
    (hv : Ticket c S b f A) (hb : b) :
    MovingDomain.PathExtensionBound c (gather S f) (G ^ 3 * A) :=
  ⟨h.lineExtensionBound_gather hf hv.price,
    (h.lineExtensionBound_gather (hf.cd _) (hv.der hb)).congr fun _ ht => deriv_gather hf ht⟩

/-- Negative-price test estimate for moving densities. -/
theorem rate {m n : ST → AsymptoticVector3} (hm : Source S K m) (hw : Reservoir c S K Y m n r B)
    (hf : Assay c S Y f A) (j : Fin 3) :
    MovingDomain.LineExtensionBound c (weigh S f m j) (G ^ 3 * (A * B)) ∧
    (Reserve c S K Y m n r B → MovingDomain.PathExtensionBound c
      (weigh S f m j) (G ^ 3 * (A * B))) := by
  have hr (i : Fin 3) : MovingDomain.Lading c.dom S (fun p => r p i) :=
    h.inlage.lading (hw.reg.row i) (hw.inside.of_imp fun _ _ e => by rw [e]; rfl)
  have ho := hf.test.isOpen
  have eq {q} (hq : q ∈ S) (i) : m q i = n q i + labelDiv (fun p => r p i) q :=
    congrFun (hw.eqn hq) i
  have hn : RegularOn n S := RegularOn.pi fun i =>
    ((hm.reg.apply i).sub (lading_labelDiv (hr i)).reg).congr
      fun _ hq => eq_sub_of_add_eq (eq hq i).symm
  have hx : RegularOn (flux Y r) S := hw.reg.matMul h.travel.reg_frame.transpose
  -- Remove a compact divergence from the tested integral.
  let d := labelDiv (fun p => f p • r p j)
  let g (p : ST) := f p * m p j - d p
  have hl := (hr j).smul hf.test.reg
  have hl' := lading_test (hm.lading h.inlage) hf.test.reg j
  have hd : MovingDomain.Lading c.dom S d := lading_labelDiv hl
  have hg : MovingDomain.Lading c.dom S g := hl'.sub hd
  have e : EqOn (weigh S f m j) (gather S g) c.dom := by
    intro t ht
    unfold g d weigh
    rw [gather_sub hl' (lading_labelDiv hl) ht, gather_labelDiv hl ht, sub_zero]
  suffices hv : Ticket c S (Reserve c S K Y m n r B) g (A * B) from
    ⟨(h.lineExtensionBound_gather hg hv.price).congr e,
      fun hb => (h.pathExtensionBound_gather hg hv hb).congr h.clock e⟩
  -- Physical flux formula. The switch on tickets is set to `Reserve`;
  -- the weak estimate at Loan level traverses the very same expression.
  have low := Ticket.vector (b := Reserve c S K Y m n r B) ho hn hw.low Reserve.dot_low j
  have fluxTicket := Ticket.matrix (b := Reserve c S K Y m n r B) ho hx hw.flux Reserve.dot_flux j
  refine ((hf.test.weaken.mul low).sub (.sum fun i =>
    (hf.gradient i).weaken.mul (fluxTicket i))).congr fun q hq => ?_
  have un := ho.mem_nhds hq
  dsimp only [g, d]
  have reg := hf.test.reg.regAt un
  rw [physical_flux h.travel hq reg j, labelDiv_smul reg ((hr j).reg.regAt un),
    eq hq, mul_add, add_sub_add_right_eq_sub]

end Spot

end

/-! ## Illuminating a probe by truncated kernels

To assay at full clock, extend the exterior kernels through the origin
by a smooth cutoff at a smaller scale. Through temporal arcs relative
motion is small compared with this scale. We pay only speed (no
acceleration) for basic assays through a derivative.

For differentiating emissions with respect to flagged time but
charging the *original* source, test with the time derivative of the
kernel; write this as a gradient times relative speed. Assaying the
latter through one more derivative requires acceleration, physical
strain and its derivative.
-/

section

variable [p : Params]

open HarmonicTransfer.Return (fee)

omit [Scale] in
theorem leeway_pos : 0 < leeway := inv_pos.mpr (Real.exp_pos _)

structure WideTest (f : AsymptoticVector3 → 𝓡) (A : ℝ) : Prop where
  reg : Regular f
  jet (x) : JetBound (closedBall 0 leeway) f x A

namespace WideTest
variable {f : AsymptoticVector3 → 𝓡} {A B : ℝ}

theorem nonneg (h : WideTest f A) : 0 ≤ A := (h.jet 0).nonneg

theorem mono (h : WideTest f A) (he : A ≤ B) : WideTest f B :=
  ⟨h.reg, fun x => (h.jet x).mono he⟩

theorem cd (h : WideTest f A) (i) :
    WideTest (dirDerivWithin univ (asymptoticUnitVec i) f) (Return.fee 268 * A) := by
  refine ⟨h.reg.cds_univ isOpen_univ [asymptoticUnitVec i],
    fun x => ((h.jet x).dirDerivWithin_ball leeway_pos (asymptoticUnitVec i)).mono ?_⟩
  rw [leeway, norm_asymptoticUnitVec]
  exact le_of_eq (by simp; ring)

theorem illuminate (h : WideTest f A) {g : 𝓡 → AsymptoticVector3} {x}
    (hg : Fare (fun s => g s - x) B) (hb : B < leeway) :
    Fare (fun s => f (g s)) A := by
  let P : MovingDomain.Sheet AsymptoticVector3 := MovingDomain.plate univ (ball 0 leeway)
  have ok : P.OK := MovingDomain.plate_ok (ball_mem_nhds _ leeway_pos) (fun _ _ _ _ _ _ => trivial)
  have hf : MovingDomain.LineExtensionBound P f A := by
    refine MovingDomain.lineExtensionBound_plate_of_cjet ok ?_ h.nonneg h.reg (fun x _ => h.jet x)
    intro v hv
    obtain ⟨d, hd, hv⟩ := MovingDomain.exists_dilator (mem_ball_zero_iff.mp hv)
    exact ⟨d, hd, mem_closedBall_zero_iff.mpr ((norm_smul _ _).trans_le hv.le)⟩
  have base : MovingDomain.Carries MovingDomain.solo P (fun _ => x) :=
    ⟨fun _ _ => trivial, fun l => (LineExtensionBound.const MovingDomain.solo _).mono
      (l.bound (x := x) trivial)⟩
  let a := (cpowN (p.B 268))⁻¹
  have eq : ‖a‖ = leeway := by unfold a; rw [norm_inv, norm_cpowN]
  have ha : a ≠ 0 := norm_pos_iff.mp (eq.symm ▸ leeway_pos)
  have hs : ‖a⁻¹‖ * B < 1 := by rwa [norm_inv, eq, inv_mul_lt_iff₀ leeway_pos, mul_one]
  have lin : IsLinearMap 𝓡 (fun z : AsymptoticVector3 => a • z) := ⟨smul_add _, smul_comm _⟩
  have nu z (hz : ‖z‖ ≤ 1) : MovingDomain.Nudge P (a • z) := by
    refine ok.nudge fun c hc _ _ => mem_ball_zero_iff.mpr ?_
    rw [norm_smul, norm_smul, eq, ← mul_assoc]
    exact (mul_le_of_le_one_right (by have := leeway_pos; positivity) hz).trans_lt
      (mul_lt_of_lt_one_left leeway_pos hc)
  have k := (base.offset lin nu
    ((LineExtensionBound.const MovingDomain.solo _).smul hg) hs).carries base hs.le
  exact (k.pull hf).congr fun s _ => by simp [smul_inv_smul₀ ha]

end WideTest

/-! ### Steady sightlines -/

/-- Kernel argument for an observer trajectory. -/
def sightline (X : 𝓡 → AsymptoticVector3) (Y : ST → AsymptoticVector3)
    (p : ST) : AsymptoticVector3 := X p.1 - Y p

/-- Steady exterior probe. -/
structure Steady (X : 𝓡 → AsymptoticVector3) (v : AsymptoticVector3) (G : ℝ) : Prop where
  reg : Regular X
  slope (t) : deriv X t = v
  speed : ‖v‖ ≤ G

omit [Params] in
theorem Steady.const {G} (hg : 0 ≤ G) (x) : Steady (fun _ => x) 0 G :=
  ⟨.const _, fun _ => deriv_const .., norm_zero.trans_le hg⟩

namespace Spot

variable {c : MovingDomain.Clock} {S K : Set ST}
  {Y : ST → AsymptoticVector3} {G : ℝ} (h : Spot c S K Y G)
variable {X : 𝓡 → AsymptoticVector3} {v : AsymptoticVector3} (hx : Steady X v G)
include h

theorem reach [FarApart] : G⁻¹ < leeway :=
  inv_strictAnti₀ (Real.exp_pos _) (lt_of_lt_of_le (by tfast) h.geo)

theorem width_price {t} (ht : t ∈ c.dom) : c.span t * G ≤ G⁻¹ := by
  rw [← one_div, le_div_iff₀ h.pos, mul_assoc, ← sq]
  exact h.width t ht

private theorem ho : IsOpen S := h.inlage.op.isOpen

include hx

omit h p in
private theorem xreg : Regular (fun q : ST => X q.1) :=
  hx.reg.comp RegularOn.id.fst (mapsTo_univ ..)

theorem reg_sightline : RegularOn (sightline X Y) S :=
  ((xreg hx).mono (subset_univ _)).sub h.travel.reg

theorem speed_sightline : EqOn (MovingDomain.dot (sightline X Y))
    (fun q => v - MovingDomain.dot Y q) S := by
  intro q hq
  have r : RegularAt _ (q.1, q.2) := (xreg hx).regAt univ_mem
  refine (r.cdr.dirDerivWithin_sub (h.travel.reg.regAt (h.ho.mem_nhds hq)).cdr _).trans ?_
  rw [← r.dirDerivWithin_left, MovingDomain.dirDerivWithin_deriv, hx.slope]

private theorem speed_ticket :
    MovingDomain.LineExtensionBound (screen c S) (MovingDomain.dot (sightline X Y)) G :=
  (((LineExtensionBound.const _ v).mono hx.speed).sub_same h.speed).congr
    (h.speed_sightline hx)

theorem gradient_sightline (i) {q} (hq : q ∈ S) :
    dirDerivWithin univ (0, towards Y i q) (sightline X Y) q = -asymptoticUnitVec i := by
  have r : RegularAt _ (q.1, q.2) := (xreg hx).regAt univ_mem
  have s : RegularAt Y (q.1, q.2) := h.travel.reg.regAt (h.ho.mem_nhds hq)
  refine (r.cdr.dirDerivWithin_sub s.cdr _).trans ?_
  rw [← r.dirDerivWithin_right, dirDerivWithin_const (X q.1), ← MovingDomain.frame_mulVec s, towards]
  rw [show (q.1, q.2) = q from rfl, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.travel.det _ hq)),
    Matrix.one_mulVec, zero_sub]

theorem oscillation {t y} (hq : (t, y) ∈ S) {w} (hw : w ∈ c.width t) :
    Fare (fun a => sightline X Y (t + a * w, y) - sightline X Y (t, y)) G⁻¹ := by
  let z := sightline X Y
  have hz : RegularOn z S := h.reg_sightline hx
  have ht := h.inlage.time hq
  have stay := fun a ha => h.same hq (h.clock.same_slit ht hw (a := a) ha)
  have v := Loan.screen_fare (h.speed_ticket hx) hw stay
  have ni : NearlyInternalOn (fun s => z (s, y)) {s | (s, y) ∈ S} :=
    hz.ni.comp (by fun_prop) fun _ => id
  refine (v.fare_prim_width (f := fun s => MovingDomain.dot z (s, y))
    (ni.sub (.const (z (t, y)))) ?_ stay).mono ?_
  · intro s hs
    have r := hz.regAt (h.ho.mem_nhds hs)
    have d := r.holdRight.diff.hasDerivAt
    rw [← MovingDomain.dirDerivWithin_deriv, r.dirDerivWithin_left] at d
    exact d.sub_const _
  · rw [sub_self, norm_zero]
    exact max_le (inv_pos.mpr h.pos).le
      ((mul_le_mul_of_nonneg_right (h.clock.norm_le ht hw) h.pos.le).trans (h.width_price ht))

variable {f : AsymptoticVector3 → 𝓡} {A : ℝ}

theorem chain (hf : Regular f) :
    EqOn (MovingDomain.dot (f ∘ sightline X Y))
      (fun q => ∑ i, dirDerivWithin univ (asymptoticUnitVec i) f
        (sightline X Y q) * MovingDomain.dot (sightline X Y) q i) S := by
  intro q hq
  have r := (h.reg_sightline hx).regAt (h.ho.mem_nhds hq)
  exact ((hf.regAt univ_mem).cdr.dirDerivWithin_comp r.cdr (mapsTo_univ ..) _).trans
    (cgrad_dotProduct ..).symm

variable [FarApart]

omit hx in
theorem wide_dirDerivWithin (hf : WideTest f A) (i) :
    WideTest (dirDerivWithin univ (asymptoticUnitVec i) f) (G * A) :=
  (hf.cd i).mono (mul_le_mul_of_nonneg_right
    (le_trans (by tfast) h.geo) hf.nonneg)

/-! ### Illumination and assaying -/

theorem illuminate (hf : WideTest f A) :
    MovingDomain.LineExtensionBound (screen c S) (f ∘ sightline X Y) A :=
  Loan.of_screen h.clock (fun _ hp => h.inlage.time hp) hf.nonneg
    (hf.reg.ni.comp (h.reg_sightline hx).ni (mapsTo_univ ..))
    fun _ _ hp _ hw => hf.illuminate (h.oscillation hx hp hw) h.reach

theorem ticket (hf : WideTest f A) :
    Ticket c S True (f ∘ sightline X Y) (G ^ 2 * A) := by
  refine ⟨h.ho, hf.reg.comp (h.reg_sightline hx) (mapsTo_univ ..),
    (h.illuminate hx hf).mono (le_mul_of_one_le_left hf.nonneg (one_le_pow₀ h.one)),
    fun _ => ?_⟩
  rw [show G ^ 2 * A = G * A * G by ring]
  refine LineExtensionBound.congr ?_ (h.chain hx hf.reg)
  exact LineExtensionBound.sum (mul_nonneg (mul_nonneg h.pos.le hf.nonneg) h.pos.le)
    fun i _ => (h.illuminate hx (h.wide_dirDerivWithin hf i)).mul ((h.speed_ticket hx).apply i)

theorem assay (hf : WideTest f A) :
    Assay c S Y (f ∘ sightline X Y) (G ^ 3 * A) := by
  refine ⟨(h.ticket hx hf).mono (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.one (by decide)) hf.nonneg), fun i => ?_⟩
  rw [pow_succ, mul_assoc]
  refine (h.ticket hx (h.wide_dirDerivWithin hf i)).neg.congr fun q hq => ?_
  have r := (h.reg_sightline hx).regAt (h.ho.mem_nhds hq)
  refine ((hf.reg.regAt univ_mem).cdr.dirDerivWithin_comp r.cdr (mapsTo_univ ..) _).trans ?_
  rw [h.gradient_sightline hx i hq, dirDerivWithin_neg_dir]
  rfl

omit [FarApart] in
theorem assay_speed (hb : Brisk c S Y G) (i) :
    Assay c S Y (fun q => MovingDomain.dot (sightline X Y) q i) G := by
  have tv : Ticket c S True (fun _ => v i) G := by
    refine ⟨h.ho, RegularOn.const _, (LineExtensionBound.const _ _).mono
      ((norm_le_pi_norm _ i).trans hx.speed),
      fun _ => ((LineExtensionBound.zero _).mono h.pos.le).congr
        (fun _ _ => dirDerivWithin_const _ _)⟩
  have k := h.travel.reg_dot
  have ts : Ticket c S True (fun q => MovingDomain.dot Y q i) G :=
    .vector h.ho k h.speed (fun _ => hb.accel) i
  refine Assay.congr (f := fun q => v i - MovingDomain.dot Y q i) ⟨tv.sub ts, fun j => ?_⟩
    (fun _ hq => congrFun (h.speed_sightline hx hq) i)
  refine (Ticket.matrix (b := True) h.ho h.travel.reg_strainY hb.strain
    (fun _ => hb.strain_dot) i j).neg.congr fun q hq => ?_
  refine ((tv.cdr hq).dirDerivWithin_sub (ts.cdr hq) _).trans ?_
  have hr := k.regAt (h.ho.mem_nhds hq)
  rw [dirDerivWithin_const, zero_sub, hr.cdr.dirDerivWithin_apply,
    towards, ← MovingDomain.jacY_mulVec hr, asymptoticUnitVec,
    Matrix.mulVec_single_one]
  rfl

theorem assay_dot (hb : Brisk c S Y G) (hf : WideTest f A) :
    Assay c S Y (MovingDomain.dot (f ∘ sightline X Y)) (G ^ 5 * A) := by
  rw [show G ^ 5 * A = G ^ 3 * (G * A) * G by ring]
  exact (Assay.sum fun i => (h.assay hx (h.wide_dirDerivWithin hf i)).mul
    (h.assay_speed hx hb i)).congr
    (h.chain hx hf.reg)

end Spot

end

/-! ## Probe estimates

Assemble the matrix-valued kernel cutoff and test against a
moving density. The result agrees with the original observation
at any separated instant. Thus it serves also for through-rate
bounds when only part of a clock is observed. A separate lemma
gives the differentiated probe commutator at negative history
cost.
-/

section

variable [p : Params]

variable {c : MovingDomain.Clock} {S K : Set ST} {Y m n : ST → AsymptoticVector3}
    {r : ST → AsymptoticMatrix3} {G B : ℝ} {X : 𝓡 → AsymptoticVector3} {v : AsymptoticVector3}

-- Matrix of scalar tests against source components.
local notation "Tests" => Fin 3 → Fin 3 → ST → 𝓡

private def evaluate (S : Set ST) (f : Tests) (m : ST → AsymptoticVector3) (t : 𝓡) (i : Fin 3) : 𝓡 :=
  ∑ j, weigh S (f i j) m j t

private def differentiated (f : Tests) : Tests := fun i j => MovingDomain.dot (f i j)

namespace Spot

variable (h : Spot c S K Y G)

include h

section
variable {f : Tests}

private theorem d_eval (hm : Source S K m) (hf : ∀ i j, Assay c S Y (f i j) (G ^ 97))
    {t} (ht : t ∈ c.dom) :
    deriv (evaluate S f m) t = fun i => ∑ j, deriv (weigh S (f i j) m j) t := by
  refine HasDerivAt.deriv (hasDerivAt_pi.mpr fun i => ?_)
  unfold evaluate
  exact HasDerivAt.fun_sum fun j _ =>
    ((reg_weigh (hm.lading h.inlage) (hf i j).test.reg j).regAt
      (h.clock.openRep.isOpen.mem_nhds ht)).diff.hasDerivAt

private theorem comm_eval (hm : Source S K m) (hf : ∀ i j, Assay c S Y (f i j) (G ^ 97))
    {t} (ht : t ∈ c.dom) :
    deriv (evaluate S f m) t - evaluate S f (MovingDomain.dot m) t =
      evaluate S (differentiated f) m t := by
  rw [sub_eq_iff_eq_add, h.d_eval hm hf ht]
  funext i
  rw [Pi.add_apply, evaluate, evaluate, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => deriv_weigh (hm.lading h.inlage) (hf i j).test.reg ht j

private theorem eval_price (hm : Source S K m) (hw : Reservoir c S K Y m n r B)
    (hf : ∀ i j, Assay c S Y (f i j) (G ^ 97)) :
    MovingDomain.LineExtensionBound c (evaluate S f m) (tariff G * B) ∧
    (Reserve c S K Y m n r B → MovingDomain.PathExtensionBound c
      (evaluate S f m) (tariff G * B)) := by
  have k i j := h.rate hm hw (hf i j) j
  have ha := (k 0 0).1.nonneg
  have u : MovingDomain.LineExtensionBound c (evaluate S f m) _ :=
    LineExtensionBound.pi ha
      (fun i => LineExtensionBound.sum ha (fun j _ => (k i j).1))
  rw [show tariff G = G ^ 3 * G ^ 97 from pow_add _ 3 97, mul_assoc]
  refine ⟨u, fun hr => ⟨u, LineExtensionBound.congr ?_ (fun _ ht => h.d_eval hm hf ht)⟩⟩
  exact LineExtensionBound.pi ha
    (fun i => LineExtensionBound.sum ha (fun j _ => ((k i j).2 hr).dot))

variable [FarApart]
open Moments

private theorem extension {k} (hk : Polished k) :
    ∃ f, WideTest f (G ^ 3) ∧ (∀ x, pad ≤ ‖x‖ → f x = k x) := by
  have hr := leeway_pos (p := p)
  have eq : closedBall (0 : AsymptoticVector3) leeway =
    steps _ := Set.ext fun _ => mem_closedBall_zero_iff
  have ha : leeway⁻¹ ≤ G := (inv_le_of_inv_le₀ h.pos h.reach.le)
  have hpad : leeway < pad := by unfold leeway; tfast
  have j {x} (hx : leeway ≤ ‖x‖) : JetBound (steps leeway) k x (G ^ 3) := by
    rw [← eq]
    exact ((hk.jet hr (hpad.le.trans (by tfast)) hx).mono_set (closedBall_subset_closedBall hx)).mono
      (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) ha _)
  obtain ⟨f, hf, hj, he⟩ := cut_origin hr (pow_nonneg h.pos.le 3) hk.reg (fun _ => j)
  exact ⟨f, ⟨hf, eq.symm ▸ hj⟩, fun x hx => he x (hpad.trans_le hx)⟩

variable [NearlyInternal.ColKernelTheory]

private theorem tests (hx : Steady X v G) (L : Lens) :
    ∃ f : Tests,
      (∀ i j, Assay c S Y (f i j) (G ^ 97)) ∧
      (Brisk c S Y G → ∀ i j, Assay c S Y (differentiated f i j) (G ^ 97)) ∧
      (∀ u, MovingDomain.Lading c.dom S u → ∀ t ∈ c.dom, Separated S Y t (X t) pad →
        beam L S Y u t (X t) = evaluate S f u t) := by
  choose a ha he using fun i j => h.extension (L.polished i j)
  refine ⟨fun i j => a i j ∘ sightline X Y, fun i j => (h.assay hx (ha i j)).mono ?_,
    fun hb i j => (h.assay_dot hx hb (ha i j)).mono ?_, fun u hu t ht hs => ?_⟩
  · rw [← pow_add]
    exact pow_le_pow_right₀ h.one (by decide)
  · rw [← pow_add]
    exact pow_le_pow_right₀ h.one (by decide)
  · funext i
    rw [beam_kernel hu h.travel hs (by tfast) ht, evaluate]
    refine Finset.sum_congr rfl fun j _ => congrArg spaceIntegral ?_
    change _ = (MovingDomain.fibre S t).indicator (fun y => a i j (X t - Y (t, y)) * u (t, y) j)
    exact indicator_congr fun y hy => congrArg (· * _) (he i j _ (hs y hy)).symm

end

variable [FarApart] [NearlyInternal.ColKernelTheory]

/-- History extension agreeing with the probe at separated times. -/
theorem probe (hm : Source S K m) (hw : Reservoir c S K Y m n r B)
    (hx : Steady X v G) (L : Lens) :
    ∃ g : 𝓡 → AsymptoticVector3,
      MovingDomain.LineExtensionBound c g (tariff G * B) ∧
        (Reserve c S K Y m n r B → MovingDomain.PathExtensionBound c g (tariff G * B)) ∧
      (∀ t ∈ c.dom, Separated S Y t (X t) pad → beam L S Y m t (X t) = g t) := by
  obtain ⟨f, hf, _, he⟩ := h.tests hx L
  obtain ⟨ha, hb⟩ := h.eval_price hm hw hf
  exact ⟨_, ha, hb, he m (hm.lading h.inlage)⟩

/-- Differentiated-probe commutator for a trajectory separated
throughout observation. -/
theorem comm_probe (hm : Source S K m) (hw : Reserve c S K Y m n r B)
    (hb : Brisk c S Y G)
    (hx : Steady X v G) (hs : ∀ t ∈ c.dom, Separated S Y t (X t) pad) (L : Lens) :
    MovingDomain.PathExtensionBound c (deriv (fun t => beam L S Y m t (X t)) -
      fun t => beam L S Y (MovingDomain.dot m) t (X t)) (tariff G * B) := by
  obtain ⟨f, hf, hd, he⟩ := h.tests hx L
  refine ((h.eval_price hm hw.toReservoir (hd hb)).2 hw).congr h.clock ?_
  have hl := hm.lading h.inlage
  have e : EqOn _ _ c.dom := fun _ ht => he m hl _ ht (hs _ ht)
  intro t ht
  rw [Pi.sub_apply, (e.eventuallyEq_of_mem (h.clock.openRep.isOpen.mem_nhds ht)).deriv_eq,
    he (MovingDomain.dot m) (hl.cd _) t ht (hs _ ht)]
  exact h.comm_eval hm hf ht

end Spot

end

end PressureFeedback.Repinning

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitMarkedFibers
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.UpperDomain
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.NearbyMarking
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LineCoordinates
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize

/-!
# Complement of the collision slit
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CollisionLimit

open LineCohomology Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι} {G : Geometry B} {D : CollisionGeometry G}

open HodgeMetric
open scoped unitInterval

variable {b : NearbyMark B}

def heading (D : CollisionGeometry G) (x : (LimitFiber D).Mark) := (proj D).lift x

lemma continuous_heading : Continuous (heading D) := (proj D).lift.continuous

def offset (D : CollisionGeometry G) (x : (LimitFiber D).Mark) := (LimitFiber D).eval x D.cove.out.z

lemma continuous_offset : Continuous (offset D) :=
  (Sol.continuous_apply _).comp (LimitFiber D).loc.continuous

lemma offset_ne (x) : offset D x ≠ 0 := D.cove.zout_pt _

def scale (D : CollisionGeometry G) (x : (LimitFiber D).Mark) := center B (heading D x) G.u

lemma continuous_scale : Continuous (scale D) :=
  continuous_pi_iff.mp ((continuous_center B).comp continuous_heading) _

variable (D b)

def InSlitDomain (x : (LimitFiber D).Mark) (w : ℂ) : Prop :=
  ‖w‖ < 2 * b.rad (heading D x) ∧ ∀ i : I, offset D x ≠ scale D x * ((i:ℝ) * w)

def InLogDomain (x : (LimitFiber D).Mark) (τ : ℂ) : Prop :=
  InSlitDomain D b x (Puiseux.q τ)

def canopy : Set ((LimitFiber D).Mark × ℂ) :=
  {p | InLogDomain D b p.1 p.2}

lemma open_allows : IsOpen {p : (LimitFiber D).Mark × ℂ | InSlitDomain D b p.1 p.2} := by
  refine (isOpen_lt continuous_snd.norm
    (continuous_const.mul (b.continuous_rad.comp (continuous_heading.comp continuous_fst)))).inter ?_
  have h : IsClosed {p : ((LimitFiber D).Mark × ℂ) × I |
      offset D p.1.1 = scale D p.1.1 * ((p.2:ℝ) * p.1.2)} :=
    isClosed_eq (continuous_offset.comp continuous_fst.fst)
      ((continuous_scale.comp continuous_fst.fst).mul
        ((Complex.continuous_ofReal.comp continuous_snd.subtype_val).mul continuous_fst.snd))
  change IsOpen {p : (LimitFiber D).Mark × ℂ | ∀ i : I, offset D p.1 ≠ scale D p.1 * ((i:ℝ) * p.2)}
  convert (isClosedMap_fst_of_compactSpace _ h).isOpen_compl using 1
  ext p; simp

lemma open_canopy : IsOpen (canopy D b) :=
  (open_allows D b).preimage (continuous_fst.prodMk (Puiseux.continuous_q.comp continuous_snd))

def gauge (x : (LimitFiber D).Mark) : ℝ :=
  min (2 * b.rad (heading D x)) (‖offset D x‖ / (‖scale D x‖ + 1))

lemma gauge_pos (x) : 0 < gauge D b x := by
  have := norm_pos_iff.mpr (offset_ne x)
  have := b.pos (heading D x)
  unfold gauge; positivity

lemma continuous_gauge : Continuous (gauge D b) :=
  (continuous_const.mul (b.continuous_rad.comp continuous_heading)).min
    (continuous_offset.norm.div (continuous_scale.norm.add continuous_const)
      (fun _ => by positivity))

def high (x : (LimitFiber D).Mark) : ℂ :=
  (Puiseux.threshold (gauge D b x) + 1) * Complex.I

lemma continuous_high : Continuous (high D b) :=
  ((Complex.continuous_ofReal.comp
    (((continuous_gauge D b).log (fun x => (gauge_pos D b x).ne')).div_const _)).add
    continuous_const).mul continuous_const

private lemma shrink_norm (i : I) (w : ℂ) : ‖(i:ℝ)*w‖ ≤ ‖w‖ := by
  rw [norm_mul,Complex.norm_of_nonneg i.prop.1]
  exact mul_le_of_le_one_left (norm_nonneg _) i.prop.2

lemma small {x w} (h : ‖w‖ < gauge D b x) : InSlitDomain D b x w := by
  obtain ⟨h,k⟩ := lt_min_iff.mp h
  refine ⟨h,fun i => ne_of_apply_ne norm ?_⟩
  rw [norm_mul]
  rw [lt_div_iff₀ (by positivity),mul_comm] at k
  exact (lt_of_le_of_lt (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (shrink_norm i w) (norm_nonneg _) (by positivity)) k).ne'

variable {D b} {x y : (LimitFiber D).Mark} {w τ : ℂ}

lemma InSlitDomain.shrink (h : InSlitDomain D b x w) (i : I) : InSlitDomain D b x ((i:ℝ)*w) :=
  ⟨(shrink_norm i w).trans_lt h.1,fun j => by simpa [mul_assoc] using h.2 (j*i)⟩

lemma InSlitDomain.ne (h : InSlitDomain D b x w) : offset D x ≠ scale D x * w := by simpa using h.2 1

lemma InLogDomain.rotate (h : InLogDomain D b x τ) : InLogDomain D b x (τ+1) := by
  rw [InLogDomain,Puiseux.q_add_one]; exact h

lemma InLogDomain.ray (h : InLogDomain D b x τ) (i : I) (hi : 0 < i) :
    InLogDomain D b x (rayLog τ i) := by
  rw [InLogDomain,q_rayLog _ _ hi]; exact InSlitDomain.shrink h i

lemma InLogDomain.radius (h : InLogDomain D b x τ) :
    ‖Puiseux.q τ‖ ≤ 2 * b.rad (heading D x) := h.1.le

variable (D b)

open scoped Real

lemma draft : UpperDomain (InLogDomain D b) (high D b) where
  cont := continuous_high D b
  high {x τ} h :=
    small D b ((Puiseux.mem_sector_iff (gauge_pos D b x) _).mpr ((show
      Puiseux.threshold (gauge D b x) < (high D b x).im from by simp [high]).trans_le h))
  up {x τ} h r hr := by
    let i : I := ⟨Real.exp (- (2 * π * r)),(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
    have eq : Puiseux.q (r * Complex.I) = (i:ℝ) := by
      rw [Puiseux.q]
      dsimp [i]
      push_cast
      congr 1
      linear_combination 2 * (Real.pi : ℂ) * r * Complex.I_sq
    rw [InLogDomain,Puiseux.q_add,eq,mul_comm]
    exact InSlitDomain.shrink h i

lemma hot (x) : InLogDomain D b x (high D b x) := (draft D b).mem _

instance : SimplyConnectedSpace (canopy D b) := (draft D b).simply

instance : LocallyPathConnectedSpace (canopy D b) := by
  have := Analytic.CManifold.slc ℂ
  exact (open_canopy D b).locallyPathConnectedSpace

variable {D b}

lemma offset_eq (e : (LimitFiber D).loc x = (LimitFiber D).loc y) :
    offset D x = offset D y := congrArg (fun p => p D.cove.out.z) e

lemma scale_eq (e : (LimitFiber D).loc x = (LimitFiber D).loc y) : scale D x = scale D y := by
  have ep : B.D.loc (heading D x) = B.D.loc (heading D y) := (proj D).overlaps e
  rw [scale,scale,center,center,ep]

lemma high_eq (b : NearbyMark B) (e : (LimitFiber D).loc x = (LimitFiber D).loc y) :
    high D b x = high D b y := by
  have ep : B.D.loc (heading D x) = B.D.loc (heading D y) := (proj D).overlaps e
  rw [high,high,gauge,gauge,offset_eq e,scale_eq e,b.same_rad ep]

lemma InLogDomain.like (h : InLogDomain D b x τ) (e : (LimitFiber D).loc x = (LimitFiber D).loc y) :
    InLogDomain D b y τ := by
  have ep : B.D.loc (heading D x) = B.D.loc (heading D y) := (proj D).overlaps e
  rw [InLogDomain,InSlitDomain,← offset_eq e,← scale_eq e,← b.same_rad ep]; exact h

module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Seed
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.StripEstimate
import OAI.Analysis.AsymptoticField.MatrixNorm
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Estimate through one tilted stroke

Paper III §§RP.d, RQ.d; Fee calculus at a fixed label.

* A `River` gives depths, tilt scale b, time domain and widths.
* A pose has `Wear`: bounds through arcs, including a sector criterion.
  In addition to the overall allowance c, we keep a smaller horizontal
  price h which need never grow as shots are added.
* A `Shot` states a frequency covector and a strength, to launch a
  vertical covector. There are two cases:
  * strong signal: wave with triad, signal σ in tilt coordinates;
  * weak: no triad.
  Both use the tangential equation. A tiny skew remainder is allowed.
  Only the strong clearance uses it, for a nearly cleared two-form.
* A `Cast` is an actual shot making a step from one pose to the next.
* `StepAPI` includes single-trajectory and paired-trajectory estimates.
* At the end: auxiliary column pricing including for coarse-footprint
  comparison.

Weights throughout are sharp norms except the sector Euclidean length.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.LeadingFrame
open Analysis.AsymptoticField MovingDomain Set Matrix
open scoped FastCol Matrix.Norms.Elementwise

section
variable [Scale]

/-- Time geometry through one stack. -/
structure River where
  S : Sheet 𝓡
  a : 𝓡
  R : 𝓡 → ℝ
  /-- Tilt scale. -/
  b : ℝ
  /-- Sector error budget. -/
  η : ℝ

namespace River

variable (r : River)

abbrev D := r.S.dom

/-- Vertical allowance. -/
abbrev Y (t : 𝓡) := rise (r.b^2) (r.R t)

structure OK : Prop where
  one_lt : 1 < r.b
  error : r.b⁻¹ ≤ r.η
  error_lt : r.η < 1
  convex : r.D.OrdConnected
  raw : IsOpen r.D
  start : r.a ∈ r.D
  diameter (s) (hs : s ∈ r.D) (t) (ht : t ∈ r.D) : ‖t - s‖ ≤ 1
  one_le (t) (ht : t ∈ r.D) : 1 ≤ r.R t
  bounded : ∃ x, ∀ t ∈ r.D, r.R t ≤ x
  deep (t) (ht : t ∈ r.D) (large : r.b^5 < r.R t ^ 4) :
    ∀ s ∈ uIcc r.a t, r.R t ≤ r.R s
  zero (t) (ht : t ∈ r.D) : 0 ∈ r.S.dir t
  day (t) (ht : t ∈ r.D) (w) (hw : w ∈ r.S.dir t) :
    ‖w‖ ≤ 1 ∧ ∀ z ∈ slit, t + z * w ∈ r.D ∧ r.R (t + z * w) = r.R t

end River

/-- Shear criterion. If `open` for further strong strokes then
small strain on the scaled ray. -/
structure DayWear (p : Path) (w : 𝓡) (R h c η : ℝ) (flex : Prop) : Prop
    extends Air p c where
  horizontal (i : Fin 3) (hi : i ≠ 2) :
    Fare (fun z => (p z).2 *ᵥ asymptoticUnitVec i) (h / R)
  sector : ∃ J : AsymptoticMatrix3, RankOneShear.Shear J ∧ (flex → J = 0) ∧
    Fare (fun z => w • A (p z) - J) η

structure Wear (r : River) (p : Path) (h c : ℝ) (flex : Prop) : Prop
    extends Runs r.D p where
  one_le : 1 ≤ h
  h_le : h ≤ c
  size (t) (ht : t ∈ r.D) : Shape (r.R t) (r.Y t) h c (p t).1
  arcs (t) (ht : t ∈ r.D) (w) (hw : w ∈ r.S.dir t) :
    DayWear (ray p t w) w (r.R t) h c r.η flex

/-- The first leg of a flag is horizontal apart from its z entry. -/
structure Tilt (f : GramTriple) (b c : ℝ) : Prop where
  valid : f.Valid
  y : f.y = asymptoticUnitVec 2
  d : f.d 2 = 0
  x : ‖f.x 2‖ = (b^3)⁻¹
  size : ‖f‖ ≤ c

/-- In a strong shot the covector is normalized to the leg f's y-dual
up to a nonzero scalar. A probe can simply be treated as a weak shot. -/
structure Shot where
  k : AsymptoticVector3
  v : 𝓡
  beam : Option GramTriple

namespace Shot

variable (s : Shot)

def g := s.v • (asymptoticUnitVec 2 : AsymptoticVector3)

def σ := match s.beam with
  | none => 0
  | some f => Stroke.amp f s.k s.g

structure Aimed (b c e : ℝ) : Prop where
  strong {f} (beam : s.beam = some f) :
    Tilt f b c ∧ Stroke.Axis f s.k s.g
  weak : s.beam = none → ‖s.k‖ * ‖s.v‖ ≤ e

/-- Pair comparison need not track the covectors themselves;
for a dormant or very faint shot it need not even track flags. -/
def Near (s' : Shot) (ε : ℝ) : Prop :=
  (‖s.σ‖ ≤ ε ∧ ‖s'.σ‖ ≤ ε) ∨
  (‖s'.σ - s.σ‖ ≤ ε ∧ ∃ f f', s.beam = some f ∧ s'.beam = some f' ∧
    ‖f' - f‖ ≤ ε ∧ f'.x 2 = f.x 2)

/-- Clock calibration at each ray center. If wanting a flexible
post-state we must leave the window quiet enough. -/
def Ready (r : River) (p : Path) (flex : Prop) : Prop :=
  ∀ f, s.beam = some f → ∀ t ∈ r.D, ∀ w ∈ r.S.dir t,
    let gain := w * s.σ * (f.push (p t).1).D
    (∀ c : ℝ, 1 < c → |gain| ≤ fixed c) ∧ (flex → ‖gain‖ ≤ r.η)

end Shot

def Shot.stroke (s : Shot) (p : Path) (n : 𝓡 → AsymptoticVector3) : Stroke :=
  ⟨fun t => (p t).1, s.k, n⟩

/-- A paid step, before calibration. -/
structure Cast (r : River) (p p' : Path) (s : Shot) (n : 𝓡 → AsymptoticVector3)
    (h c e : ℝ) (flex : Prop) : Prop
    extends Wear r p h c flex, Shot.Aimed s r.b c e where
  /-- Headroom. -/
  gap : (max c ‖s.σ‖)^1000000 < r.b
  en : 0 ≤ e
  tiny : e ≤ (r.b^10000)⁻¹
  room : s.beam ≠ none → flex
  good : (s.stroke p n).Good r.D
  /-- The projected tangent equation. The matrix can be any proxy
  for the skew term on tangent pairs along this stroke. -/
  equation :
    ∃ B : AsymptoticMatrix3, ‖B‖ ≤ e ∧
      (∀ i j, i ≠ 2 → j ≠ 2 → B i j = 0) ∧
      ∀ t ∈ r.D,
        n t = (s.stroke p n).L t *ᵥ
          (s.g - B *ᵥ (s.stroke p n).l r.a t)
  filed (t) (ht : t ∈ r.D) (w) (hw : w ∈ r.S.dir t) :
    HasLineExtensionBound solo (fun z => n (t + z * w))
  step (t) (ht : t ∈ r.D) :
    p' t = ((s.stroke p n).child r.a t,
      (s.stroke p n).rate r.a (fun u => (p u).2) t)

/-! ## Output embellishments -/

def Shot.T (s : Shot) (n : 𝓡 → AsymptoticVector3) (t : 𝓡) :=
  vecMulVec (n t) s.k

def Shot.U (s : Shot) (r : River) (n : 𝓡 → AsymptoticVector3) (t : 𝓡) :=
  vecMulVec (intervalIntegral r.a t n) s.k

/-- Default toll. -/
abbrev tax (s : Shot) (c : ℝ) := (max c ‖s.σ‖)^10000

/-- Strain-increment rate, before dividing by depth. -/
abbrev signal (b : ℝ) (s : Shot) (c e : ℝ) :=
  max (c^1000 * ‖s.σ‖) (e * b^5000)

/-- Coarse size. -/
abbrev splash (b : ℝ) (s : Shot) (e : ℝ) :=
  if s.beam.isSome then b^4 else e * b^5000

structure Kick (r : River) (p p' : Path) (s : Shot) (n : 𝓡 → AsymptoticVector3) (c e : ℝ) : Prop where
  day (t) (ht : t ∈ r.D) (w) (hw : w ∈ r.S.dir t) :
    Fare (fun z => A (p' (t + z * w)) - A (p (t + z * w)))
      (signal r.b s c e / r.R t) ∧
    Fare (fun z => s.T n (t + z * w)) (splash r.b s e) ∧
    Fare (fun z => s.U r n (t + z * w)) (splash r.b s e) ∧
    Fare (fun z => s.T n (t + z * w) 2 2)
      (tax s c * r.R t ^ 2 / r.b^3)
  drift (t) (ht : t ∈ r.D) (u) (hu : u ∈ r.D) (gap : c * ‖u - t‖ < 1) :
    ‖(A (p' u) - A (p u)) - (A (p' t) - A (p t))‖ ≤
      max (c^1000 * ‖s.σ‖ * ‖u - t‖) (e * r.b^5000)
  /-- In particular at great depth, even a strong stroke has very
  little relative effect. -/
  deep (t) (ht : t ∈ r.D) (high : r.b^100 < r.R t) :
    ‖(p' t).1 * (p t).1⁻¹ - 1‖ ≤ r.b⁻¹

/-- The extra arc estimates implied by a wear certificate. -/
structure Film (p : Path) (w : 𝓡) (R Y h c η : ℝ) (flex : Prop) : Prop where
  ratio : ∃ J : AsymptoticMatrix3, RankOneShear.Shear J ∧ (flex → J = 0) ∧
    Fare (fun z => (p z).1 * (p 0).1⁻¹ - 1 - z • J) η ∧
    Fare (fun z => w • A (p z) - J) η
  pole (k : AsymptoticVector3) :
    let K := fun z => (p z).1⁻¹ᵀ *ᵥ k
    Fare K ‖K 0‖ ∧ Fare (fun z => (K z ⬝ᵥ K z)⁻¹) (‖K 0‖^2)⁻¹
  hor (i : Fin 3) (hi : i ≠ 2) : Fare (fun z => (p z).1 *ᵥ asymptoticUnitVec i) (h / R)
  ver : Fare (fun z => (p z).1 *ᵥ asymptoticUnitVec 2) (c * Y / R)

/-- Typical size of either tilted leg or projected leg is M / R
for the x leg, and 1 / R for d. -/
abbrev M (b R : ℝ) := max 1 ((R / b)^3)

end

class StepAPI : Prop where
  /-- Start with a flexible certificate. -/
  openWear [Scale] {r : River} {p : Path} {Y c : ℝ} :
    r.OK → Seed r.S r.R Y c p → Y ≤ r.b^2 → 1 ≤ c →
    (∀ t ∈ r.D, ∀ w ∈ r.S.dir t, ‖w‖ * c ≤ r.η) →
    Wear r p (c^2) (c^2) True

  film [Scale] {r : River} {p : Path} {h c : ℝ} {flex : Prop} :
    r.OK → Wear r p h c flex → ∀ t ∈ r.D, ∀ w ∈ r.S.dir t,
    Film (ray p t w) w (r.R t) (r.Y t) h c r.η flex

  step [Scale] {r : River} {p p' : Path} {s : Shot} {n h c e} {flex flex' : Prop} :
    r.OK → Cast r p p' s n h c e flex → s.Ready r p flex' → (flex' → flex) →
    Wear r p' h (tax s c) flex' ∧ Kick r p p' s n c e

  /-- A pair can even be followed when the comparison isn't available
  at earlier times of huge depth. -/
  pair [Scale] {r : River} {p p' q q' : Path} {s u : Shot}
      {n m h c e} {flex : Prop} {ε : ℝ} :
    r.OK → Cast r p p' s n h c e flex →
    Cast r q q' u m h c e flex →
    (r.b^3)⁻¹ ≤ ε → ε ≤ 1 → s.Near u ε →
    (∀ t ∈ r.D, r.R t ≤ r.b^100 → Close (r.R t) (r.Y t) ε (p t) (q t)) →
    ∀ t ∈ r.D, Close (r.R t) (r.Y t) ε (p t) (q t) →
    let δ := max (tax s c) (tax u c) * ε
    Close (r.R t) (r.Y t) δ (p' t) (q' t) ∧
      ‖s.U r n t 2 2 - u.U r m t 2 2‖ ≤ δ / r.b

/-! ## Column allowances
Pay for the inverse of an anisotropically priced frame,
by cross products.
-/

variable [Scale]

variable {b R c : ℝ}

/-- Column allowance (apart from /R). -/
def liftCost (Y : ℝ) (i : Fin 3) := if i = 2 then Y else 1

omit [Scale] in
lemma liftCost_range {Y} (hy : 1 ≤ Y) (i) : 1 ≤ liftCost Y i ∧ liftCost Y i ≤ Y := by
  unfold liftCost; split <;> simp [hy]

abbrev colFee (b R C : ℝ) (i : Fin 3) :=
  C * liftCost (rise (b^2) R) i / R

lemma bill_col {F} : Bill R (rise (b^2) R) c c F ↔ ∀ i,
    ‖F *ᵥ asymptoticUnitVec i‖ ≤ colFee b R c i := by
  unfold colFee liftCost
  constructor
  · intro h i
    split
    · subst i; exact h.ver
    · simpa using h.hor i ‹_›
  · intro h
    exact ⟨fun i hi => by simpa [hi] using h i, by simpa using h 2⟩

omit [Scale] in
lemma fee_range (hR : 1 ≤ R) (i) : 1 ≤ liftCost (rise (b^2) R) i ∧
    liftCost (rise (b^2) R) i ≤ rise (b^2) R :=
  liftCost_range (by trop) i

namespace Crate

omit [Scale] in
private lemma liftCost_cycle (Y i) :
    liftCost Y i * liftCost Y (i + 1) * liftCost Y (i + 2) = Y := by
  fin_cases i <;> simp +decide [liftCost]

variable {F : AsymptoticMatrix3} (hb : 1 ≤ b) (hR : 1 ≤ R) (h : Bill R (rise (b^2) R) c c F)
  (hd : F.det = 1) (hc : 0 ≤ c)
include hb hR h hd hc

lemma row (i) :
    ‖F⁻¹ᵀ *ᵥ asymptoticUnitVec i‖ ≤ R * (b^2 * c^2) / liftCost (rise (b^2) R) i := by
  rw [inv_of_det_one hd, cofactor_col]
  refine (norm_crossProduct_le ..).trans ?_
  have w := fee_range (b := b) hR
  trop [hb, hR, hc, (w i).1, (w (i + 1)).1, (w (i + 2)).1, bill_col.mp h (i + 1),
    bill_col.mp h (i + 2), liftCost_cycle (rise (b^2) R) i]

lemma raw : ‖F⁻¹‖ ≤ R * (b^2 * c^2) := by
  rw [← norm_transpose]
  exact norm_matrix_le_iff_asymptoticUnitVec.mpr fun i => (row hb hR h hd hc i).trans
    (div_le_self (by positivity) (fee_range hR i).1)

lemma relative {δ : ℝ} {G : AsymptoticMatrix3} (j : Bill R (rise (b^2) R) δ δ G) (hδ : 0 ≤ δ) :
    ‖G * F⁻¹‖ ≤ δ * (b^2 * c^2) := by
  rw [show G * F⁻¹ = ∑ k, vecMulVec (G *ᵥ asymptoticUnitVec k) (F⁻¹ᵀ *ᵥ asymptoticUnitVec k) by
    ext; simp [Matrix.sum_apply, mul_apply, vecMulVec_apply, mulVec_asymptoticUnitVec]]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  refine (norm_vecMulVec_le ..).trans ?_
  trop [hb, hc, hR, hδ, bill_col.mp j k, row hb hR h hd hc k, (fee_range (b := b) hR k).1]

end Crate

end PressureFeedback.LeadingFrame

end

end OAI.MathematicalPhysics.NavierStokes

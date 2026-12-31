module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonRMicroCapsHomPW
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIExterior
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStage

/-!
# Retarded de Rham homotopies

Physical-side contract for the operators of `Hom.Defs`, including

* retardation and gain estimates with smooth transmission on both
  sides (ADS);
* more detailed control at short lags: a Gronwall-type sup bound,
  and an integration formula in spatial exponential coordinates;
* Cartan identities away from the equator. For these identities on
  piecewise smooth inputs it is important that tangential traces match:
  then the exterior derivative has no distributional boundary term.

Gauges use these operators on histories. Wall
conditions/trace matching will be available on a slab, not necessarily
globally; thus here we only require them over the last unit of time.
The piecewise-smooth fields (`PW`) themselves are taken extended globally.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set MeasureTheory
open CEFE Reflection Action
open scoped ContDiff FastInstances FastInstances.Normed

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Last unit of time. -/
def lagPast (p : ESU) := Icc (p.1 - 1) p.1

/-- Retardation and transmission properties. -/
structure Retarded (T : PhysicalOp E F) : Prop where
  memory_half {f g p} (h : EqOn f g (splitSlab (Icc (p.1 - 1/2) p.1))) :
    T f p = T g p
  pw {f} : PW univ f → PW univ (T f)
  continuous {f} : PW univ f → Continuous (T f)
  smooth {f} : Cm ESU ∞ f → Cm ESU ∞ (T f)
  shift {f} (hf : PW univ f) (s p) :
    T (fun x => f (ESU.shift s x)) p = T f (ESU.shift s p)
  deriv {f} (hf : PW univ f) {p} (hp : ESU.z p ≠ 0) :
    Ederiv 0 (T f) p = T (Ederiv 0 f) p

  gain (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {a b : ℝ}, a ≤ b → b ≤ a + 1 → ∀ {f}, PW univ f →
      dNorm (k+1) (slabVol (Icc a b)) (T f) ≤
        C * dNorm k (slabVol (Icc (a-1) b)) f

  /-- Top derivatives of the input only enter through the integral term. -/
  sup (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {p}, ESU.z p ≠ 0 → ∀ {f}, PW univ f →
    ∀ {A : ℝ} {B : ℝ → ℝ}, 0 ≤ A → IntegrableOn B (lagPast p) →
    (∀ w : List (Fin 4), w.length < k → ∀ x ∈ splitSlab (lagPast p), ‖Ederivs w f x‖ ≤ A) →
    (∀ w : List (Fin 4), w.length = k → ∀ x ∈ splitSlab (lagPast p), ‖Ederivs w f x‖ ≤ B x.1) →
    ∀ w : List (Fin 4), w.length = k →
      ‖Ederivs w (T f) p‖ ≤ C * (A + ∫ t in lagPast p, B t)

  /-- Finite speed at short lags; formulated using the radial coordinate. -/
  speed : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ {l}, 0 < l → l ≤ δ →
    ∀ {p : ESU} {f}, PW univ f →
    EqOn f 0 (splitSlab (Icc (p.1 - 1) (p.1 - l))) →
    (∀ x ∈ splitSlab (Icc (p.1 - l) p.1), |ESU.chi x - ESU.chi p| ≤ C * l → f x = 0) →
    T f p = 0

  /-- Straight line integration near the spatial center, at short lag. -/
  kernel : ∃ δ : ℝ, 0 < δ ∧ ∃ K : V 4 × V 3 × ℝ → E →L[ℝ] F,
    ContDiff ℝ ∞ K ∧ (∀ x v s, 1/2 < rad v → K (x, v, s) = 0) ∧
    ∀ {l}, 0 < l → l ≤ δ →
    ∀ {x : V 4}, rad (space x) ≤ δ → ∀ {f}, PW univ f →
    EqOn f 0 (splitSlab (Icc (x 0 - 1) (x 0 - l))) →
    T f (ESU.exp x) = ∫ v, ∫ s in Ioc 0 l, K (x, v, s) (f (ESU.exp (x - s • vecT 1 v)))

theorem Retarded.memory {T : PhysicalOp E F} (h : Retarded T)
    {f g p} (he : EqOn f g (splitSlab (lagPast p))) :
    T f p = T g p := by
  refine h.memory_half (fun x hx => he ⟨⟨?_, hx.1.2⟩, hx.2⟩)
  exact le_trans (by linarith only) hx.1.1

theorem Retarded.per [Period] {T : PhysicalOp E F} (h : Retarded T)
    {f} (hf : PW univ f) (hp : Per f) : Per (T f) := by
  intro p
  rw [← h.shift hf, show (fun x => _) = f from funext hp]

/-- Compatibility with reflections (both the wall reflection
and inversion). -/
def Reflects (T : PhysicalOp E F) (A : S3 → E → E) (B : S3 → F → F) : Prop :=
  ∀ {f}, PW univ f → ∀ r : Reflection, T (pull r A f) = pull r B (T f)

/-! ## Trace language -/

/-- Piecewise smooth, with traces matching on the indicated time set. -/
def Mends (tr : ESU → E → E) (I : Set ℝ) (f : ESU → E) : Prop :=
  ∃ a b, Twin univ f a b ∧ ∀ p : ESU, p.1 ∈ I → ESU.z p = 0 → tr p (a p) = tr p (b p)

theorem Mends.pw {tr : ESU → E → E} {I f} (h : Mends tr I f) : PW univ f := by
  obtain ⟨_, _, ht, _⟩ := h
  exact ht.pw

/-- All components match. -/
abbrev Mends₀ (I : Set ℝ) (f : ESU → E) := Mends (fun _ => id) I f

/-- Tangential traces match. -/
abbrev Mends₁ (I : Set ℝ) (f : ESU → Frm E) :=
  Mends (fun p => pull₁ (tangent p)) I f

/-- Tangential traces match. -/
abbrev Mends₂ (I : Set ℝ) (f : ESU → Two E) :=
  Mends (fun p => pull₂ (tangent p)) I f

def fixes₀ (p : ESU) (x : TAlg) : Prop := x.act (ESU.I₀ p) = 0

def fixes₁ (p : ESU) (x : Frm TAlg) : Prop := ∀ i, fixes₀ p (x i)

/-! ## Main contract -/

class PrimitivePhysical [Primitive] : Prop where
  retarded_ha₁ : Retarded ha₁
  retarded_ha₂ : Retarded ha₂
  retarded_ha₃ : Retarded ha₃
  retarded_hc₁ : Retarded hc₁
  retarded_hc₂ : Retarded hc₂
  retarded_hc₃ : Retarded hc₃
  retarded_rc₁ : Retarded rc₁
  retarded_rc₂ : Retarded rc₂
  retarded_lrGrad : Retarded lrGrad
  retarded_lrVal : Retarded lrVal

  reflects_ha₁ : Reflects ha₁ (turnOne turnAlg) turnAlg
  reflects_ha₂ : Reflects ha₂ (turnTwo turnAlg) (turnOne turnAlg)
  reflects_ha₃ : Reflects ha₃ (turnTri turnAlg) (turnTwo turnAlg)
  reflects_hc₁ : Reflects hc₁ (turnOne turnLor) turnLor
  reflects_hc₂ : Reflects hc₂ (turnTwo turnLor) (turnOne turnLor)
  reflects_hc₃ : Reflects hc₃ (turnTri turnLor) (turnTwo turnLor)
  reflects_rc₁ : Reflects rc₁ (turnOne turnLor) (turnOne turnLor)
  reflects_rc₂ : Reflects rc₂ (turnTwo turnLor) (turnTwo turnLor)
  reflects_lrGrad : Reflects lrGrad (turnOne (turnOne turnAlg)) (turnOne turnAlg)
  reflects_lrVal : Reflects lrVal (turnOne turnAlg) (turnOne turnAlg)

  ha₁_fixes {x} (hx : PW univ x) (p)
    (hf : ∀ q ∈ splitSlab (lagPast p), fixes₁ q (x q)) :
    fixes₀ p (ha₁ x p)

  /-- Flat homotopy identities in degrees 0 and 1, for wall-odd
  stabilizer-valued data. No parity restriction in degree 2. -/
  ha_exact₀ {p} (hp : ESU.z p ≠ 0) {x} (hm : Mends₀ (lagPast p) x)
    (hf : ∀ q ∈ splitSlab (lagPast p), fixes₀ q (x q))
    (ho : EqOn (pull .wall turnAlg x) (-x) (splitSlab (lagPast p))) :
    ha₁ (connDiff₀ x) p = x p

  ha_exact₁ {p} (hp : ESU.z p ≠ 0) {x} (hm : Mends₁ (lagPast p) x)
    (hf : ∀ q ∈ splitSlab (lagPast p), fixes₁ q (x q))
    (ho : EqOn (pull .wall (turnOne turnAlg) x) (-x) (splitSlab (lagPast p))) :
    connDiff₀ (ha₁ x) p + ha₂ (connDiff x) p = x p

  ha_exact₂ {p} (hp : ESU.z p ≠ 0) {x} (hm : Mends₂ (lagPast p) x) :
    connDiff (ha₂ x) p + ha₃ (connDiff₂ x) p = x p

  hc_exact₁ {p} (hp : ESU.z p ≠ 0) {x} (hm : Mends₁ (lagPast p) x) :
    highDiff₀ (hc₁ x) p + hc₂ (highDiff x) p = x p + rc₁ x p

  hc_exact₂ {p} (hp : ESU.z p ≠ 0) {x} (hm : Mends₂ (lagPast p) x) :
    highDiff (hc₂ x) p + hc₃ (highDiff₂ x) p = x p + rc₂ x p

  lr_exact {p} (hp : ESU.z p ≠ 0) {x} (hm : Mends₀ (lagPast p) x) :
    lrGrad (connGrad x) p + lrVal x p = x p

export PrimitivePhysical
  (retarded_ha₁ retarded_ha₂ retarded_ha₃ retarded_hc₁ retarded_hc₂ retarded_hc₃
   retarded_rc₁ retarded_rc₂ retarded_lrGrad retarded_lrVal
   reflects_ha₁ reflects_ha₂ reflects_ha₃ reflects_hc₁ reflects_hc₂ reflects_hc₃
   reflects_rc₁ reflects_rc₂ reflects_lrGrad reflects_lrVal ha₁_fixes
   ha_exact₀ ha_exact₁ ha_exact₂ hc_exact₁ hc_exact₂ lr_exact)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

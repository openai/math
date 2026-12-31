module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.BoxTheory
public import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.Calculus.JetBounds.VectorCalculus

/-!
# Fixed prices through usable apertures

We use the same proxy through a wide range of deletion radii. At
the costs here there is no need to distinguish the ranges. Evaluate
anywhere. Need a bound on vorticity only within the footprint.

The prices cover all orders used to report the tapes.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.CavityDisplay

open Set Filter Topology Metric
open scoped FastVector ContDiff

open Analysis.AsymptoticField PhysicalCascade

variable [Scale] [p : Params] {i : ℕ}

@[expose] public section

abbrev reachL := cash 218
abbrev reachBall (i : ℕ) (x : R3) := closedBall x (3 * reachL i / 8)

lemma reach_pos (i) : 0 < reachL i := scalePower_pos ..
lemma post_pos (i) : 0 < postRad i := inv_pos.mpr (scalePower_pos ..)

lemma usable (i) : Usable i (postRad i) :=
  ⟨le_rfl, inv_le_one_of_one_le₀ (one_le_scalePower (p.B_pos _).le _)⟩

lemma Usable.pos {r} (h : Usable i r) : 0 < r := (post_pos i).trans_le h.1

lemma Usable.small {r} (h : Usable i r) : r ≤ reachL i :=
  h.2.trans (one_le_scalePower (p.S_pos _).le _)

variable {r : ℝ} {u w : VF} {x : R3} {A B : ℝ}

lemma Usable.box_curl [KernelTheory] (hr : Usable i r) (hu : ContDiff ℝ 1 u) :
    box (reachL i) r (curl u) = curl (box (reachL i) r u) := by
  unfold box
  have diff {r} (hr : 0 < r) := (contDiff_biotSavart (k := 1) hu (.inl hr)).differentiable (by decide)
  rw [biotSavart_curl hu (.inl (reach_pos i)), biotSavart_curl hu (.inl hr.pos)]
  exact funext fun y => (curl_op.sub_pi (diff (reach_pos i) y) (diff hr.pos y)).symm

abbrev FineAt (i : ℕ) (r : ℝ) (w : VF) (x : R3) :=
  JetBoundAt 1000200 1 1 (box (reachL i) r w) x

structure Vantage (i : ℕ) : Prop where
  jet {r : ℝ} : Usable i r → ∀ {w : VF}, Continuous w → ∀ {x A},
    (∀ y ∈ reachBall i x, ‖w y‖ ≤ A) → FineAt i r w x (big 355 i * A)
  swirl {r : ℝ} : Usable i r → ∀ {u : VF}, ContDiff ℝ 1 u → ∀ {x A},
    (∀ y ∈ reachBall i x, ‖u y‖ ≤ A) → FineAt i r (curl u) x (big 355 i * A)

abbrev Fine (i : ℕ) (r : ℝ) (w : VF) :=
  JetBoundOn 1000200 1 1 (box (reachL i) r w) univ

namespace Vantage

lemma whole (h : Vantage i) (hr : Usable i r) (hw : Continuous w)
    (ha : ∀ y, ‖w y‖ ≤ A) : Fine i r w (big 355 i * A) :=
  fun _ _ => h.jet hr hw fun _ _ => ha _

variable [KernelTheory]

lemma gap (h : Vantage i) (hr : Usable i r) (hw : Continuous w) (hu : ContDiff ℝ 1 u)
    (ha : ∀ y ∈ reachBall i x, ‖w y - curl u y‖ ≤ A) :
    JetBoundAt 1000200 1 1 (box (reachL i) r w - box (reachL i) r (curl u)) x (big 355 i * A) := by
  have c := (contDiff_curl hu (k := 0) (by decide)).continuous
  rw [← BoxTheory.box_sub hr.pos (reach_pos i) hw c]
  exact h.jet hr (hw.sub c) ha

lemma colored (h : Vantage i) (hr : Usable i r) (hw : Continuous w) (hu : ContDiff ℝ 1 u)
    (hb : ∀ y ∈ reachBall i x, ‖u y‖ ≤ B)
    (ha : ∀ y ∈ reachBall i x, ‖w y - curl u y‖ ≤ A) :
    FineAt i r w x (big 355 i * A + big 355 i * B) := by
  unfold FineAt
  rw [← sub_add_cancel (box (reachL i) r w) (box (reachL i) r (curl u))]
  exact (h.gap hr hw hu ha).add (h.swirl hr hu hb)

end Vantage

/-- Convert moderate-width Gevrey estimates back to ordinary jets. -/
lemma convert_jet [Separated p] [Funded i] {r : ℝ} {k : ℕ} {A : ℝ} {f : VF} {x : R3}
    (hf : JetBoundAt k 2 r f x A) (hk : k ≤ 1000201) (hr : (big 351 i)⁻¹ ≤ r) :
    JetBoundAt k 1 1 f x (big 353 i * A) := by
  let n := big 352 i
  have hn : 1 ≤ n := by bank
  apply ((hf.lower 1).scale hn |>.shrink _).weaken
  · apply mul_le_mul_of_nonneg_right _ hf.nonneg
    exact (pow_le_pow_right₀ hn hk).trans (by bank)
  · have hcast : (k : ℝ) ≤ 1000201 := by exact_mod_cast hk
    bank [hcast, hr, Nat.cast_nonneg (α := ℝ) k]

lemma vantage [KernelTheory] [Separated p] : Ev i, Vantage i := by
  have c := BoxTheory.one_le_boxC
  have pdc := pdCost_pos 1000200 1 (show (0 : ℝ) < 1 from zero_lt_one)
  filter_upwards [eventually_funded, holds_le_scalePower (p.S_pos 220) boxC,
    holds_le_scalePower (p.S_pos 220) (pdCost 1000200 1 1)] with i _ bc pd
  have high {r} (hr : Usable i r) {w : VF} (hw : Continuous w) {x A}
      (ha : ∀ y ∈ reachBall i x, ‖w y‖ ≤ A) :=
    convert_jet (i := i) (BoxTheory.jet_box hr.pos hr.small hw ha _) le_rfl
      (by bank [hr.1, c, bc])
  have self x : x ∈ reachBall i x := mem_closedBall_self (by bank)
  constructor
  · intro r hr w hw x A ha
    have nn := (norm_nonneg _).trans (ha x (self x))
    exact ((high hr hw ha).order (by decide)).weaken (by bank [nn, bc])
  · intro r hr u hu x A ha
    have nn := (norm_nonneg _).trans (ha x (self x))
    unfold FineAt
    rw [hr.box_curl hu]
    exact ((high hr hu.continuous ha).curl zero_lt_one).weaken (by bank [nn, c, bc, pdc, pd])

end

end StableCascade.CavityDisplay

end

end OAI.MathematicalPhysics.NavierStokes

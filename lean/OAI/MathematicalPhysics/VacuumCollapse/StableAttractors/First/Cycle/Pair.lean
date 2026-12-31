module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Frost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPersist
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false

/-!
# Freezing the metric pair

Frost in punctured coordinates implies metric comparison in both cylinders;
if this holds around all scales with good limits we also get goodness.
-/

open Gear (scale)
open Red Cyl Filter Topology

public theorem pairEcho (g : Met) (s : Side) (L : ℝ) (x : X 4) :
    toPair g s (echo s L x) = toPair (scale (Real.exp (-L)) g) s x := by
  unfold toPair pullMetric
  rw [(ell_good 0 L).shift, one_mul, pun_echo, jac_pun_echo]
  unfold Mat.pull
  rw [Mat.tp_smul, Mat.mm_smul, Mat.smul_mm, smul_smul, Mat.mm_smul, smul_smul,
    ← Real.exp_add, ← Real.exp_add]
  rw [show -2 * (ell s x - L) + -L + -L = -2 * ell s x by ring]; rfl

variable {r : ℕ∞} {x : ℋ (X 4)} {x₀ : X 4} {a : ℋ Met} {a₀ : Met}

public theorem pairFrost (ha : Frost r a a₀) (hx : Cv x x₀) (s : Side) :
    CvJet r (toPair a s) x (toPair a₀ s) x₀ := by
  have w : CAt r (fun x => Real.exp (-2 * ell s x)) x₀ :=
    (contDiffAt_const.mul (ell_cAt s x₀)).exp
  have j := CvJet.fixed (pun_cAt s r _) hx
  have k := CvJet.fixed (jac_reg (pun_cAt s (r+1) _)) hx
  have m := (ha _ (pun_ne_zero s x₀) _ j.val).comp j
  exact (CvJet.fixed w hx).smul
    ((m.prodMk k).smooth (CAt.lower Mat.smooth_pull.contDiffAt le_top))

private theorem pairScaled {L : ℋ ℝ} (ha : Frost r (scale (Real.exp (-L)) a) a₀)
    (s : Side) (hx : Cv (x - X.cons (-s.sign * L) 0) x₀) :
    CvJet r (toPair a s) x (toPair a₀ s) x₀ := by
  have e (a : Met) (L : ℝ) :
      toPair (scale (Real.exp (-L)) a) s =
        fun x => toPair a s (x + X.cons (-s.sign*L) 0) :=
    funext fun x => by rw [← echo_eq, pairEcho]
  have h := pairFrost ha hx s
  simp only [e] at h
  refine (CvJet.translate_iff ?_).mp h
  evt []; exact sub_add_cancel ..

/-- Frost convergence after scaling in punctured space implies cylinder metric
comparison, centered at the corresponding time. -/
public theorem cmpScaled {L : ℋ ℝ} (ha : Frost r (scale (Real.exp (-L)) a) a₀) (s : Side) :
    MetCmp r (toPair a s) (-s.sign * L) (toPair a₀ s) := by
  intro t t₀ u u₀ ht hu _
  refine pairScaled ha s ?_
  simp only [← X.cons_sub, sub_zero]
  exact Tendsto.comp (X.continuous_cons.tendsto _) (ht.prodMk_nhds hu)

public theorem cmpFrost (ha : Frost r a a₀) (s : Side) :
    MetCmp r (toPair a s) 0 (toPair a₀ s) := by
  intro t t₀ u u₀ ht hu _
  simp only [sub_zero] at ht
  exact pairFrost ha (Tendsto.comp (X.continuous_cons.tendsto _) (ht.prodMk_nhds hu)) s

private theorem pairSymm {g : Met} (hg : g.Symm) (s : Side) (x : X 4) :
    (toPair g s x).Symm :=
  fun i j => congrArg (Real.exp (-2 * ell s x) * ·) ((hg (pun s x)).pull _ i j)

public theorem goodFrost (ha : Ev (COn r a {0}ᶜ)) (hs : Ev a.Symm)
    (hf : ∀ L : ℋ ℝ, ∃ g : Met,
      Frost 0 (scale (Real.exp (-L)) a) g ∧ Good 0 (toPair g)) :
    Ev (Good r (toPair a)) := by
  refine Good.persist ?_ ?_ ?_ ?_
  · evt [ha]; exact fun s x _ => toPair_cAt s x (ha _ (pun_ne_zero s x))
  · evt [hs]; exact fun s _ _ => Eventually.of_forall (pairSymm hs s)
  · evt []; exact fun _ => toPair_agree _
  · intro s t
    let L : ℋ ℝ := -s.sign * t
    obtain ⟨g, fg, gz⟩ := hf L
    refine ⟨-s.sign * L, ⟨0, ?_⟩, _, gz, fun hx _ => (pairScaled fg s hx).val⟩
    cases s <;> simp [L, Side.sign]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

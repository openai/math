module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Pulse
public import OAI.NumberTheory.Langlands.Concave.Perturb
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Concavity after averaging the activation

Taking the mean of the main degree increments in input pulses. We can
also correct by a concave function (in practice, affine) for a shift of
score origin in the activation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open FinLaw

variable {X : Type*} [PseudoMetricSpace X] {h f : Concave X} {s e : X → ℝ}

theorem Increment.continuous (g : Increment X) : Continuous g :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_,g.nonneg⟩) (by
    intro x y
    rw [Real.dist_eq, abs_le']
    exact ⟨g.lip x y, by rw [neg_sub,dist_comm]; exact g.lip y x⟩)).continuous

theorem Adds.ineq (a : Adds h s f) : GeoConcaveOn h.dom (fun x => h x + s x) := by
  rw [← a.dom]
  refine ⟨f.concave.1,?_⟩
  intro x hx y hy t ht ht'
  dsimp only
  rw [← a.val _ hx, ← a.val _ hy, ← a.val _ (f.concave.1 hx hy ht ht')]
  exact f.concave.2 hx hy ht ht'

theorem Adds.of_concave (cs : Continuous s)
    (hs : GeoConcaveOn h.dom (fun x => h x + s x)) :
    Adds h s (h.perturb s) :=
  ⟨rfl, fun _ _ => h.perturb_apply cs hs _⟩

theorem Adds.adjust (a : Adds h s f) (c : Continuous e)
    (he : GeoConcaveOn Set.univ e) :
    Adds h (fun x => s x + e x) (f.perturb e) := by
  have p : GeoConcaveOn f.dom (fun x => f x + e x) := by
    refine ⟨f.concave.1,?_⟩
    intro x hx y hy t ht ht'
    linear_combination f.concave.2 hx hy ht ht' +
      he.2 (Set.mem_univ x) (Set.mem_univ y) ht ht'
  refine ⟨a.dom,fun x hx => ?_⟩
  rw [f.perturb_apply c p, a.val _ hx, add_assoc]

private theorem expect_continuous {ι : Type*} (p : FinLaw ι) {g : ι → X → ℝ}
    (c : ∀ i, Continuous (g i)) :
    Continuous fun x => p.expect (fun i => g i x) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (c i))

theorem Adds.average {ι : Type*} (p : FinLaw ι) {g : ι → X → ℝ}
    (c : ∀ i, Continuous (g i)) (a : ∀ i, ∃ f, Adds h (g i) f) :
    let s x := p.expect (fun i => g i x)
    Adds h s (h.perturb s) := by
  refine Adds.of_concave (expect_continuous p c) ⟨h.concave.1,?_⟩
  intro x hx y hy t ht ht'
  simpa only [expect_const_mul,expect_add,expect_const] using
    p.expect_mono (fun i _ => (a i).choose_spec.ineq.2 hx hy ht ht')

namespace Pulse

theorem continuous_signal (P : Pulse X) : Continuous P.signal :=
  expect_continuous P.sample (fun i => (P.main i).continuous)

theorem average [Zero X] {ι : Type*} (p : FinLaw ι) {I : ι → Pulse X} {L B : ℝ}
    (t : ∀ a, Test (I a) h L B) :
    let s x := p.expect (fun a => (I a).signal x)
    Adds h s (h.perturb s) :=
  Adds.average p (fun _ => continuous_signal _) fun a =>
    ⟨_, Adds.average _ (fun i => ((I a).main i).continuous) (t a).adds⟩

end Pulse

/-- The unpenalized objective after correction. For `A` the unactivated
pair, and `p` the desired pairing term. -/
structure Spring (A : DegreePair X) (p : X → ℝ) (t : ℝ) (F : Concave X) : Prop where
  dom : F.dom = A.dom
  val : ∀ x ∈ F.dom, F x = (A.h x + A.v x) / t + p x

variable {A : DegreePair X} {p : X → ℝ} {t : ℝ}

/-- If the activation at intensity t yields the desired signal up to a
concave correction (typically just an affine shift), the objective is
indeed proper closed concave. -/
theorem Adds.spring (a : Adds A.h s f) (ht : 0 < t) (c : Continuous e)
    (he : GeoConcaveOn Set.univ e)
    (w : ∀ x, s x + e x = t * p x) :
    ∃ F, Spring A p t F := by
  have b := a.adjust c he
  have hne : ((f.perturb e).dom ∩ A.v.dom).Nonempty := by
    rw [b.dom]; exact A.nonempty
  refine ⟨((f.perturb e).add A.v hne).scale _ (inv_pos.mpr ht), ?_, ?_⟩
  · change (f.perturb e).dom ∩ A.v.dom = _
    rw [b.dom]; rfl
  intro x hx
  change t⁻¹ * (f.perturb e x + _) = _
  rw [b.val _ hx.1,w]
  field_simp
  ring

end OAI.NumberTheory.Langlands.BlochKato.Pump

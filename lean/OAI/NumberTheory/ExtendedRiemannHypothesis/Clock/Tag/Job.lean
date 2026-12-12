module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobTag
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Scene
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Integer.Run
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.API
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Compare
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Spectral
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.RigidSupport

/-!
# A clock correction job in a tag test

Job tag verification: transport the integral trace through the test map and
apply `Clock.Tag.Speed.trace_tag`.
-/

public section

open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open Tag
open Fan (Bin)

variable {K : Type} [Field K] [NumberField K] {p : Params} {γ : 𝓞 K} {E : Type}

/-- The tag postcondition holds for any trace, assuming holdings,
geometry bounds and correction formula conditions. -/
theorem Job.tag (j : Job p γ E)
    {n : ℕ} {fan : Fan n} {time : Bin n → ℝ} {ends : Finset (Bin n)} {walls : Bin n → Cell}
    {f : Expr (Bin n) (Letter p.B)} {T : View Plane E} {r : E → 𝓞 K}
    (w : Speed p (j.toPitch.scene fan time ends walls))
    (hf : IsCorrection p time f) (held : j.Held T)
    (trace : Trace (fun i ↦ T.center.HoldsOn (walls i)) j.letter j.y f ends r) :
    j.Tag T r := by
  intro k _ A t havail hγ i hlow
  let s := j.toPitch.scene fan time ends walls
  obtain ⟨proj, hsum, hspec⟩ := fan.decompose A
  let D : Cuts A s.cone := ⟨proj, hsum, hspec⟩
  have h : LetterConditions p s (t.red γ) (fun l ↦ t.eval (j.letter l)) := {
    letter_spec := fun l _ hp ↦ havail.eventually_support_le (held.2 l) hp
    bit_mul := by
      change t.eval j.bit * t.eval j.bit = t.eval j.bit
      rw [← map_mul, show j.bit * j.bit = j.bit from funext j.bit_idem]
    low_sub_pad := fun c ↦ by
      change t.eval (γ • j.bit + j.pad c) - t.eval (j.pad c) = t.red γ • t.eval j.bit
      rw [map_add, add_sub_cancel_right, t.eval_smul]
    low_pass := ⟨i, hlow⟩
  }
  have hy : A.spec p.m (t.eval j.y) ⊆ s.anchor :=
    fun _ hp ↦ havail.eventually_support_le held.1 hp
  obtain ⟨hagrees, hrest⟩ := w.trace_tag D hγ h hy hf
    (trace.map t.eval fun _ _ hx _ hp ↦ havail.eventually_support_le hx hp)
  constructor
  · intro P hP
    change A.Pass p.m (t.eval (γ ^ p.d • (j.bit * j.y) - r)) P
    rw [map_sub, t.eval_smul, map_pow, map_mul]
    exact fun hp ↦ hagrees hp hP
  · exact fun _ hh he hp ↦ hrest hp ⟨hh, he⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

module

public import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegStep
public import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegFlow
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Flow

/-!
# Finite chart itineraries

Internal file for passage continuations (`RegPass`, `RegNC`).
We prove that any passage can be made by chart steps, with
**rational step durations** save for the final step. Thus we
can continue it analytically, and in NC if we include this
final step duration as an input. To reach an ordinary point
at specified physical time, we need only use an ordinary final
step and compute the time difference.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter Symp
open scoped RealInnerProductSpace Topology

variable {ι Z : Type} {d : ℕ}
open scoped FastNormed

namespace RegSys

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype ι]
variable {R : RegSys ι d Z} {c : Option ι}
variable {x y z : ExtPt ι Z} {σ h t : ℝ}
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {F : A → RegSys ι d Z} {s : Set A} {a : A}

theorem ExtPass.shell_left (hp : R.ExtPass x y) : R.Shell x := hp.2.good_left

theorem ExtPass.refl (hx : R.Shell x) : R.ExtPass x x :=
  ⟨rfl, by rw [sub_self]; exact Pass.refl hx⟩

theorem ExtPass.symm (hp : R.ExtPass x y) : R.ExtPass y x :=
  ⟨hp.1.symm, by rw [hp.1, ← neg_sub]; exact hp.2.symm⟩

theorem extPass_iff {u v : RegPoint ι Z} :
    R.ExtPass (u, h, 0) (v, h, t) ↔ R.Pass h u v t := by simp [ExtPass]

variable [FiniteDimensional ℝ Z]

theorem ExtPass.trans (hp : R.ExtPass x y) (hp' : R.ExtPass y z) (hR : R.Valid) :
    R.ExtPass x z := by
  refine ⟨hp'.1.trans hp.1, ?_⟩
  rw [← sub_add_sub_cancel z.2.2 y.2.2 x.2.2, add_comm]
  refine hp.2.trans ?_ hR
  rw [← hp.1]
  exact hp'.2

theorem ExtPass.unique (hp : R.ExtPass x y) (hp' : R.ExtPass x z) (hR : R.Valid)
    (he : y.2.2 = z.2.2) : y = z :=
  Prod.ext (hp.2.unique (by rw [he]; exact hp'.2) hR) (Prod.ext (hp.1.trans hp'.1.symm) he)

/-! ## Rational itinerary -/

abbrev Itinerary (ι : Type) := List (Option ι × ℚ)

/-- Evaluate the itinerary (last step is at the head). -/
def run (R : RegSys ι d Z) (L : Itinerary ι) (x : ExtPt ι Z) : ExtPt ι Z :=
  L.foldr (fun p => R.step p.1 p.2) x

def RunOK (R : RegSys ι d Z) : Itinerary ι → ExtPt ι Z → Prop
  | [], _ => True
  | p :: L, x => R.RunOK L x ∧ R.StepOK p.1 p.2 (R.run L x)

variable {L : Itinerary ι}

theorem RunOK.pass (hr : R.RunOK L x) (hx : R.Shell x) (hR : R.Valid) :
    R.ExtPass x (R.run L x) := by
  induction L with
  | nil => exact .refl hx
  | cons p L ih =>
    obtain ⟨hr, hs⟩ := hr
    have hp := ih hr
    exact hp.trans (hs.pass hp.shell_right) hR

namespace FamilyOn

variable [FiniteDimensional ℝ A] (hF : FamilyOn F s)
include hF

theorem analyticAt_run (ha : a ∈ s) (hr : (F a).RunOK L x) :
    AnalyticAt ℝ (fun p : A × ExtPt ι Z => (F p.1).run L p.2) (a, x) := by
  induction L with
  | nil => exact analyticAt_snd
  | cons q L ih =>
    obtain ⟨hr, hs⟩ := hr
    exact (hF.analyticAt_step ha hs).comp
      (f := fun p : A × ExtPt ι Z => (p.1, (q.2 : ℝ), (F p.1).run L p.2))
      (analyticAt_fst.prod (analyticAt_const.prod (ih hr)))

theorem eventually_runOK (ha : a ∈ s) (hr : (F a).RunOK L x) :
    ∀ᶠ p in 𝓝 (a, x), (F p.1).RunOK L p.2 := by
  induction L with
  | nil => exact Eventually.of_forall fun _ => trivial
  | cons q L ih =>
    obtain ⟨hr, hs⟩ := hr
    have hc : ContinuousAt (fun p => (p.1, (q.2 : ℝ), (F p.1).run L p.2)) (a, x) :=
      continuousAt_fst.prodMk (continuousAt_const.prodMk (hF.analyticAt_run ha hr).continuousAt)
    exact (ih hr).and (hc.tendsto.eventually (hF.eventually_stepOK ha hs))

end FamilyOn

/-! ## Existence

The closure of the (absolute) times reached by rational itinerary is relatively open
among passage times. Indeed, given such a time with endpoint y, travel a small amount
(forward or backward) to a time known to be reached by rational itinerary. Reversing
that step gives y from the itinerary. And varying that last step gives an interval
in the closure.
-/

private def reached (R : RegSys ι d Z) (x : ExtPt ι Z) : Set ℝ :=
  {t | ∃ L, R.RunOK L x ∧ (R.run L x).2.2 = t}

private theorem itinerary_of_closure (hp : R.ExtPass x y) (hR : R.Valid) (hc : y.1.Has c)
    (ht : y.2.2 ∈ closure (R.reached x)) :
    ∃ L σ, R.RunOK L x ∧ R.StepOK c σ (R.run L x) ∧ R.step c σ (R.run L x) = y := by
  obtain ⟨_, ⟨L, hr, rfl⟩, σ, _, hs, he⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually
    (hp.shell_right.hits hR hc univ_mem)).exists
  have hp' := hp.trans (hs.pass hp.shell_right) hR
  have heq := hp'.unique (hr.pass hp.shell_left hR) hR he
  refine ⟨L, -σ, hr, ?_⟩
  rw [← heq]
  exact ⟨hs.neg, hs.step_neg hp.shell_right⟩

private theorem closure_reached_step (hr : R.RunOK L x) (hs : R.StepOK c σ (R.run L x)) :
    (R.step c σ (R.run L x)).2.2 ∈ closure (R.reached x) := by
  have hc : ContinuousAt (fun u => (u, R.run L x)) σ :=
    continuousAt_id.prodMk continuousAt_const
  have ht : ContinuousAt (fun u => (R.step c u (R.run L x)).2.2) σ :=
    hs.analytic.continuousAt.snd.snd.comp (f := fun u => (u, R.run L x)) hc
  rw [mem_closure_iff_frequently]
  apply ht.tendsto.frequently
  have hd := mem_closure_iff_frequently.mp (Rat.denseRange_cast σ)
  refine (hd.and_eventually (hc.tendsto.eventually hs.eventually)).mono ?_
  rintro _ ⟨⟨q, rfl⟩, hs⟩
  exact ⟨(c, q) :: L, ⟨hr, hs⟩, rfl⟩

theorem ExtPass.itinerary (hp : R.ExtPass x y) (hR : R.Valid) (hc : y.1.Has c) :
    ∃ L σ, R.RunOK L x ∧ R.StepOK c σ (R.run L x) ∧ R.step c σ (R.run L x) = y := by
  apply itinerary_of_closure hp hR hc
  rw [← sub_add_cancel y.2.2 x.2.2]
  refine propagate (R.ordConnected_times _ _)
    (P := fun t => t + x.2.2 ∈ closure (R.reached x))
    (zero_mem_times.mpr hp.2.good_left) ?_ ?_ ?_ hp.2.mem_times
  · rw [zero_add]
    exact subset_closure ⟨[], trivial, rfl⟩
  · exact fun _ _ hf => isClosed_closure.mem_of_frequently_of_tendsto hf
      (continuousWithinAt_id.add continuousWithinAt_const)
  · rintro t ⟨z, hz⟩ ht
    obtain ⟨c', hc'⟩ := hz.good_right.exists_has hR
    have hp' : R.ExtPass x (z, x.2.1, t + x.2.2) :=
      ⟨rfl, by simpa only [add_sub_cancel_right]⟩
    obtain ⟨L, σ, hr, hs, he⟩ := itinerary_of_closure hp' hR hc' ht
    have hh := hs.hits univ_mem
    rw [he] at hh
    filter_upwards [(continuousWithinAt_id.add continuousWithinAt_const).tendsto.eventually hh]
    rintro u ⟨τ, _, hs, he⟩
    change _ = u + x.2.2 at he
    exact he ▸ closure_reached_step hr hs

/-! ## Continuation with free final step -/

variable {u v : RegPoint ι Z}

def contFun (F : A → RegSys ι d Z) (L : Itinerary ι) (c : Option ι)
    (p : (A × ℝ × RegPoint ι Z) × ℝ) : RegPoint ι Z × ℝ :=
  let R := F p.1.1
  let y := R.step c p.2 (R.run L (p.1.2.2, p.1.2.1, 0))
  (y.1, y.2.2)

theorem FamilyOn.continues [FiniteDimensional ℝ A] (hF : FamilyOn F s) (ha : a ∈ s)
    (hx : (F a).Good h u) (hr : (F a).RunOK L (u, h, 0))
    (hs : (F a).StepOK c σ ((F a).run L (u, h, 0)))
    (he : (F a).step c σ ((F a).run L (u, h, 0)) = (v, h, t)) :
    Continues F a h u v t c σ (contFun F L c) := by
  have han : AnalyticAt ℝ (contFun F L c) ((a, h, u), σ) := by
    unfold contFun
    cd [hF.analyticAt_step ha hs, hF.analyticAt_run ha hr]
  have hv : contFun F L c ((a, h, u), σ) = (v, t) := by simp only [contFun, he]
  have hh := hs.has
  rw [he] at hh
  have hc : ContinuousAt (fun p => (p.1.1, p.1.2.2, p.1.2.1, (0 : ℝ))) ((a, h, u), σ) :=
    continuousAt_fst.fst.prodMk (continuousAt_fst.snd.snd.prodMk
      (continuousAt_fst.snd.fst.prodMk continuousAt_const))
  have hevent := (hc.fst.prodMk (continuousAt_snd.prodMk
    ((hF.analyticAt_run ha hr).continuousAt.tendsto.comp hc.tendsto))).tendsto.eventually
      (hF.eventually_stepOK ha hs)
  refine ⟨han, hv, hh, ?_, ?_, ?_⟩
  · have hd := hs.deriv
    rw [he, (hr.pass hx (hF.valid a ha)).1] at hd
    exact hd
  · filter_upwards [hc.tendsto.eventually (hF.eventually_runOK ha hr), hevent] with p hr hs hx
    have hp := hr.pass hx hs.valid
    have h := (hp.trans (hs.pass hp.shell_right) hs.valid).2
    dsimp only at h
    rw [sub_zero] at h
    exact h
  · intro U hU
    have hu : ∀ᶠ p in 𝓝 ((a, h, u), σ), p.2 ∈ U := continuousAt_snd hU
    have hcov := covers_of_strictMonoOn (f := fun p => (contFun F L c p).2)
      (hevent.and (han.eventually_analyticAt.and hu))
      (fun _ hp => hp.2.1.continuousAt.snd)
      (hs.strictMonoOn.mono fun _ hx => hx.1.2)
    rw [hv] at hcov
    filter_upwards [hcov]
    rintro _ ⟨r, hp, he⟩
    exact ⟨r, hp.2.2, he⟩

/-! ## Reaching an ordinary point in specified physical time -/

def advance (R : RegSys ι d Z) (L : Itinerary ι) (t : ℝ) (x : ExtPt ι Z) :=
  R.step none (t - (R.run L x).2.2) (R.run L x)

def AdvanceOK (R : RegSys ι d Z) (L : Itinerary ι) (t : ℝ) (x : ExtPt ι Z) : Prop :=
  R.RunOK L x ∧ R.StepOK none (t - (R.run L x).2.2) (R.run L x)

theorem AdvanceOK.time (hs : R.AdvanceOK L t x) : (R.advance L t x).2.2 = t :=
  hs.2.time_none.trans (sub_add_cancel _ _)

theorem AdvanceOK.pass (hs : R.AdvanceOK L t x) (hx : R.Shell x) :
    R.ExtPass x (R.advance L t x) := by
  have hp := hs.1.pass hx hs.2.valid
  exact hp.trans (hs.2.pass hp.shell_right) hs.2.valid

theorem ExtPass.exists_advance (hp : R.ExtPass x y) (hR : R.Valid) (ho : y.1.Ordinary) :
    ∃ L, R.AdvanceOK L y.2.2 x ∧ R.advance L y.2.2 x = y := by
  obtain ⟨L, σ, hr, hs, rfl⟩ := hp.itinerary hR ho
  refine ⟨L, ?_⟩
  rw [AdvanceOK, advance, hs.time_none, add_sub_cancel_right]
  exact ⟨⟨hr, hs⟩, rfl⟩

def extFun (F : A → RegSys ι d Z) (L : Itinerary ι) (p : A × ℝ × ℝ × RegPoint ι Z) :=
  ((F p.1).advance L p.2.2.1 (p.2.2.2, p.2.1, 0)).1

namespace FamilyOn

variable [FiniteDimensional ℝ A] (hF : FamilyOn F s)
include hF

theorem eventually_advanceOK (ha : a ∈ s) (hs : (F a).AdvanceOK L t x) :
    ∀ᶠ p in 𝓝 (a, t, x), (F p.1).AdvanceOK L p.2.1 p.2.2 := by
  have hc : ContinuousAt (fun p => (p.1, p.2.2)) (a, t, x) :=
    continuousAt_fst.prodMk continuousAt_snd.snd
  have hr := (hF.analyticAt_run ha hs.1).continuousAt.comp
    (f := fun p : A × ℝ × ExtPt ι Z => (p.1, p.2.2)) (x := (a, t, x)) hc
  exact (hc.tendsto.eventually (hF.eventually_runOK ha hs.1)).and
    ((hc.fst.prodMk ((continuousAt_snd.fst.sub hr.snd.snd).prodMk hr)).tendsto.eventually
      (hF.eventually_stepOK ha hs.2))

theorem analyticAt_extFun (ha : a ∈ s) (hs : (F a).AdvanceOK L t (u, h, 0)) :
    AnalyticAt ℝ (extFun F L) (a, h, t, u) := by
  unfold extFun advance
  cd [hF.analyticAt_run ha hs.1, hF.analyticAt_step ha hs.2]

theorem pass_extFun (ha : a ∈ s) (hs : (F a).AdvanceOK L t (u, h, 0)) :
    ∀ᶠ p in 𝓝 (a, h, t, u), (F p.1).Good p.2.1 p.2.2.2 →
      (F p.1).Pass p.2.1 p.2.2.2 (extFun F L p) p.2.2.1 := by
  have hc : ContinuousAt (fun p => (p.1, p.2.2.1, p.2.2.2, p.2.1, (0 : ℝ))) (a, h, t, u) :=
    continuousAt_fst.prodMk (continuousAt_snd.snd.fst.prodMk
      (continuousAt_snd.snd.snd.prodMk (continuousAt_snd.fst.prodMk continuousAt_const)))
  filter_upwards [hc.tendsto.eventually (hF.eventually_advanceOK ha hs)] with p hs hx
  have hp := (hs.pass hx).2
  rw [hs.time] at hp
  simpa only [sub_zero] using! hp

end FamilyOn

/-! ## Symplecticity -/

namespace Valid

variable {Ω : Bil Z} (hR : R.Valid) (hΩ : R.Compatible Ω)
variable {f g : A → ExtPt ι Z}
include hR hΩ

private theorem pull_run (hf : DifferentiableAt ℝ f a) (hx : ∀ᶠ b in 𝓝 a, R.Shell (f b))
    (hr : R.RunOK L (f a)) :
    let g b := R.run L (f b)
    DifferentiableAt ℝ g a ∧ (∀ᶠ b in 𝓝 a, R.Shell (g b)) ∧
      pull2 (extForm Ω) g a = pull2 (extForm Ω) f a := by
  induction L with
  | nil => exact ⟨hf, hx, rfl⟩
  | cons p L ih =>
    obtain ⟨hr, hs⟩ := hr
    obtain ⟨hd, hy, he⟩ := ih hr
    refine ⟨?_, ?_, (hR.pull_step hΩ hd hy (differentiableAt_const _) hs).trans he⟩
    · exact hs.analytic.differentiableAt.comp (f := fun b => ((p.2 : ℝ), R.run L (f b))) a
        ((differentiableAt_const _).prodMk hd)
    · filter_upwards [hy, (continuousAt_const.prodMk hd.continuousAt).tendsto.eventually
        hs.eventually] with _ hy hs
      exact (hs.pass hy).shell_right

/-- Continue to a fixed time, preserving the extended form. -/
private theorem carry (hf : DifferentiableAt ℝ f a) (hx : ∀ᶠ b in 𝓝 a, R.Shell (f b))
    (hp : R.ExtPass (f a) y) (ho : y.1.Ordinary) :
    ∃ k : A → ExtPt ι Z, pull2 (extForm Ω) k a = pull2 (extForm Ω) f a ∧
      ∀ᶠ b in 𝓝 a, R.ExtPass (f b) (k b) ∧ (k b).2.2 = y.2.2 := by
  obtain ⟨L, hs, _⟩ := hp.exists_advance hR ho
  obtain ⟨hd, hy, he⟩ := hR.pull_run hΩ hf hx hs.1
  refine ⟨fun b => R.advance L y.2.2 (f b), ?_, ?_⟩
  · exact (hR.pull_step hΩ hd hy ((differentiableAt_const _).sub hd.snd.snd) hs.2).trans he
  · have hc : ContinuousAt (fun b => ((0 : ℝ), y.2.2, f b)) a :=
      continuousAt_const.prodMk (continuousAt_const.prodMk hf.continuousAt)
    filter_upwards [hx, hc.tendsto.eventually
      (hR.familyOn.eventually_advanceOK (mem_univ _) hs)] with _ hx hs
    exact ⟨hs.pass hx, hs.time⟩

/-- For both sides of the passage, use an itinerary to a common ordinary point.
Continue to hit its time; the two continuations still agree by uniqueness. -/
theorem pull_extPass (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a)
    (hp : ∀ᶠ b in 𝓝 a, R.ExtPass (f b) (g b)) :
    pull2 (extForm Ω) f a = pull2 (extForm Ω) g a := by
  have hp₀ := hp.self_of_nhds
  have hc := hR.closure_reachable_ordinary hp₀.2.good_left
  obtain ⟨z, ho, t, ht⟩ := (mem_closure_iff_frequently.mp hc).exists
  have hy : R.ExtPass (f a) (z, (f a).2.1, t + (f a).2.2) :=
    ⟨rfl, by simpa only [add_sub_cancel_right]⟩
  obtain ⟨k, he, hk⟩ := hR.carry hΩ hf (hp.mono fun _ h => h.shell_left) hy ho
  obtain ⟨k', he', hk'⟩ := hR.carry hΩ hg (hp.mono fun _ h => h.shell_right)
    (hp₀.symm.trans hy hR) ho
  rw [← he, ← he']
  apply pull2_congr
  filter_upwards [hp, hk, hk'] with _ hp hk hk'
  exact hk.1.unique (hp.trans hk'.1 hR) hR (hk.2.trans hk'.2.symm)

end Valid

end RegSys
end OAI.MathematicalPhysics.NewtonianGravity

module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.State
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Para
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet

/-!
# Polynomial augmented evolution: hypotheses

Here we encode host hypotheses for a polynomial-cost theory ([V] L7).
The same theory will supply ordinary conclusions by testing constant
families. We use the class of negligible changes for robustness, profitably
avoiding specific polynomial radii.

A poly host has fixed stage; compact safety of rates, metric values, slots;
ordinary bounds on metric jets along the **ray**; moderate paths and inputs;
channel support stability; inverse-polynomial outflow tests; and wave
estimates (see Robust and [V] K, L). No convergence in a metric function
space or on the profiles is asked for here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set
open Source (Config)

variable {c : Config}

def testLevels (c : Config) : Set ℕ := Icc (c.r + 1) (high c)

/-- A negligible change, as in `Robust.Nearby`, with difference controlled
through six derivatives. -/
structure Amendment {ι : Type} [Fintype ι] (K : Scale) (D : ℋ (Set (X 4)))
    (a b : ℋ (Wave.LinearEq ι)) : Prop where
  reg : Ev (COn 6 (b-a) D)
  close (x : ℋ (X 4)) : Ev (x ∈ D) →
    ∀ w : List (Fin 4), w.length ≤ 6 → K.Negl (pds w (b-a) x)

/-- Wave estimates will be stable under these changes. -/
abbrev Unchanged (K : Scale) (s : Stage) (a b : ℋ (Wave.LinearEq ER.IdS)) : Prop :=
  Amendment K s.D a b

/-- External wave estimates. For energy of the true equation it suffices
to have a nearby reference; we only need it as a uniqueness estimate
modulo negligible. Robust damping is convenient for applying the ordinary
theory to corrected solutions. -/
structure PolyWave (K : Scale) (c : Config) (s : Stage)
    (a : ℋ (Wave.LinearEq ER.IdS)) : Prop where
  energy : ∃ b, Unchanged K s a b ∧ Robust.BaseEnergy K s.L s.slice b
  para : Robust.ParaOK K s.L s.slice s.cover a (testLevels c)
  decay (b : ℋ (Wave.LinearEq ER.IdS)) : Unchanged K s a b →
    Ev (Cyl.Periodic b s.L ∧ COn 6 b s.D ∧ ∀ x ∈ s.D, (b x).p.Good) →
    Ev (∀ k ∈ testLevels c, Decay s.D s.L b k)

/-- Poly hypotheses other than the wave estimates. -/
structure PolyBase (K : Scale) (s : Stage) (p : ℋ (Play c)) : Prop where
  stage : Ev (p.toStage = s)
  valid : s.Valid
  settings : Ev p.Settings
  feed : Ev (p.feed.Good c)
  candidate : Ev p.Candidate
  rates : ∃ v, Cv p.rates v ∧ Source.Good c v ∧ |v.s - (c.r + 1/2 : ℝ)| < 1/10
  metric (x : ℋ (X 4)) : Ev (x ∈ s.D) →
    ∃ g, Cv (p.G x) g ∧ Temporal (ER.unpack g)
  slots (t : ℋ ℝ) : ∃ z : Source.Slots c, Cv (p.slots t) z ∧ z.pose.Valid
  ray (t : ℋ ℝ) (w : List (Fin 4)) : w.length ≤ 3*c.W →
    ordinary.Dom (pds w p.g (p.ray t)) 1
  inputs : ∃ (B : Set (X 3)) (r : ℋ ℝ), Box B ∧ K.Modt r ∧
    Ev (p.feed.Bound c B (forceReg c) r)
  monitor : K.Modt (p.monitor s)
  channels : ∃ d > 0, Ev (s.par.Channels ⊤
    {x | Metric.closedBall x d ⊆ p.inside} d)
  out : ∃ δ : ℋ ℝ, K.Modt δ⁻¹ ∧ Ev (0 < δ ∧ p.Guard false δ)

/-- Polynomial host. -/
structure PolyHost (K : Scale) (s : Stage) (p : ℋ (Play c)) : Prop
    extends PolyBase K s p where
  wave : PolyWave K c s p.alignedEqn

/-! ## Stability -/

theorem Stage.region_eq (s : Stage) (I) : Robust.region s.slice I = s.slab I := /-impl-/ by
  ext x
  simp [Robust.region, Stage.slice, Stage.slab, and_comm]

namespace Amendment

open Wave (LinearEq)
variable {ι : Type} [Fintype ι] {K : Scale} {s : Stage}
    {D : ℋ (Set (X 4))} {a b d : ℋ (LinearEq ι)}

private theorem of_difference {f g : ℋ (LinearEq ι)}
    (hf : Ev (COn 6 f D)) (hg : Ev (COn 6 g D)) (e : Ev (b - a = f - g))
    (h : ∀ x : ℋ (X 4), Ev (x ∈ D) →
      ∀ w : List (Fin 4), w.length ≤ 6 → K.Negl (pds w f x - pds w g x)) :
    Amendment K D a b := /-impl-/ by
  refine ⟨?_, fun x hx w hw => (h x hx w hw).congr ?_⟩
  · evt [hf, hg, e] with hf hg e
    rw [e]; exact fun _ hx => (hf _ hx).sub (hg _ hx)
  · evt [hf, hg, e, hx] with hf hg e hx
    have ht : (w.length : ℕ∞) ≤ 6 := by exact_mod_cast hw
    rw [e]; exact (pds_sub w ((hf _ hx).lower ht) ((hg _ hx).lower ht)).symm

theorem by_jets (ha : Ev (COn 6 a D)) (hb : Ev (COn 6 b D))
    (h : ∀ x : ℋ (X 4), Ev (x ∈ D) →
      ∀ w : List (Fin 4), w.length ≤ 6 → K.Negl (pds w b x - pds w a x)) :
    Amendment K D a b :=
  of_difference hb ha (Ev.all rfl) h

theorem refl (K : Scale) (D : ℋ (Set (X 4))) (a : ℋ (LinearEq ι)) :
    Amendment K D a a := /-impl-/
  have hz : Ev (COn 6 (0 : LinearEq ι) D) := Ev.all (fun _ _ => contDiffAt_const)
  of_difference hz hz (Ev.all (by simp)) (fun _ _ _ _ =>
    Scale.Negl.zero.congr (Ev.all (by simp)))

private theorem fork (h : Amendment K D a b) (g : Amendment K D a d) :
    Amendment K D b d := /-impl-/
  of_difference g.reg h.reg (Ev.all (by simp))
    (fun x hx w hw => (g.close x hx w hw).sub (h.close x hx w hw))

theorem symm (h : Amendment K D a b) : Amendment K D b a := h.fork (.refl ..)

theorem trans (h : Amendment K D a b) (g : Amendment K D b d) :
    Amendment K D a d := h.symm.fork g

theorem mono (h : Amendment K D a b) {S : ℋ (Set (X 4))} (hs : Ev (S ⊆ D)) :
    Amendment K S a b where
  reg := (h.reg.and hs).mono fun h _ hx => h.1 _ (h.2 hx)
  close x hx := h.close x ((hs.and hx).mono fun h => h.1 h.2)

theorem nearby (h : Amendment K s.D a b) {I : ℋ (Set ℝ)}
    (g : Robust.Nearby K s.slice I b d) : Robust.Nearby K s.slice I a d :=
  have hs : Ev (Robust.region s.slice I ⊆ s.D) := Ev.all (by
    intro; rw [s.region_eq]; exact fun _ hx => hx.1)
  have t : Amendment K (Robust.region s.slice I) a d := (h.mono hs).trans ⟨g.reg, g.close⟩
  ⟨g.valid, g.out, t.reg, t.close⟩

theorem paraOK (h : Amendment K s.D a b) {levels}
    (hp : Robust.ParaOK K s.L s.slice s.cover a levels) :
    Robust.ParaOK K s.L s.slice s.cover b levels := by
  obtain ⟨m, mm, p, d⟩ := hp
  exact ⟨m, mm, fun t v g => p t v (h.nearby g),
    fun k hk ε he => (d k hk ε he).mono fun _ hn v g => hn v (h.nearby g)⟩

theorem persist {a b} (h : Unchanged K s a b) (ha : PolyWave K c s a) :
    PolyWave K c s b where
  energy := let ⟨_, u, p⟩ := ha.energy; ⟨_, h.symm.trans u, p⟩
  decay d g := ha.decay d (h.trans g)
  para := h.paraOK ha.para

end Amendment

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

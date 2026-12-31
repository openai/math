module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.Law
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Proper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlOpticLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Level
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games.Slate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPlot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Tail
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets

/-!
# Seam launch and gauge-controller moves

The seam laws of `Rim.Law` within the exterior iteration:
* `Play` supplies the mean update with compatible gauge and tape, or
  the incoming-wave update on the seam.
* `Moves` spells out the improvement in the laws on the two turns
  and preservation in the final outgoing-wave update. The updates are
  samples to combine by log interpolation.
* `ProcessorAPI` also contains initialization, stability under grid
  interpolation, and availability for saturation.

Not needed for the actuator-free pinning problem; in particular
these contracts for the launch law concern only unit-circle twists
(apart from a couple of generic utilities).

`RestoreAPI` keeps track of the seam construction through rebase at
endpoints. The key tool is the muffling estimate, first on saturated
solutions and then accessible on individual histories; it's an estimate
even where *other* sensors may read.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Matrix
open Optic Cyl Ultra Stab.Laser Stab.Laser.GlobalK
open Games (Gain)

structure Play (P : Player) (w : Theater) (r : Ask)
    (bg : Hist Film) (x : Hist (Duo Film)) : Prop where
  rise {n : ℕ} : 2 ≤ n → Even n → OK w r n n bg x →
    ∀ (ℓ : ℝ) (p : Hy (Duo Fabric)), Wide w r p →
      let z : Hy (Duo Fabric × Duo Cmd × Duo Fabric) :=
        P.rise w.settle r.cue r.z n bg x ℓ p
      Wide w r z.1 ∧ Tape w r z.2.1 ∧ Tape w r z.2.2 ∧
        Ev (∀ i, w.site.Lin (z.1 i) (z.2.1 i) (z.2.2 i) = p i) ∧
        TicketA w r n bg x ℓ z.1 z.2.1 z.2.2
  cast {n : ℕ} : 3 ≤ n → OK w r (n+1) n bg x →
    ∀ ℓ : ℝ,
      let v : Hy (Duo WaveFn) := P.cast w.site r.cue n bg x ℓ
      Wave w r n v ∧
        ∀ u : Hy (Duo WaveFn), Ev (∀ i y, y ∈ r.cue.brim → ∀ θ, u i (y, θ) = v i (y, θ)) →
          TicketB w r n bg x ℓ u

structure Moves (w : Theater) (r : Ask) (bg : Hist Film) (x : Hist (Duo Film)) : Prop where
  degree_std (n : ℕ) : ∃ d : ℕ, Ev (degree w.site r.cue n bg x = d)
  stepA {n d : ℕ} : 2 ≤ n → Even n → OK w r n n bg x →
    Ev (degree w.site r.cue n bg x ≤ d) →
    ∀ p : Fin (d+1) → Hy (Duo Film),
      (∀ k, Row w r n (p k)) →
      (∀ k, Ev (∀ i, (p k i).v = 0)) →
      (∀ k, TicketA w r n bg x k.val
        (fun i => (p k i).g) (fun i => (p k i).β) (fun i => (p k i).j)) →
      OK w r (n+1) n bg (x + sweep n (fun k => p k))
  odd {n : ℕ} : 2 ≤ n → Odd n → OK w r n n bg x → OK w r (n+1) n bg x
  stepB {n d : ℕ} : 3 ≤ n → OK w r (n+1) n bg x →
    Ev (degree w.site r.cue n bg x ≤ d) →
    ∀ v : Fin (d+1) → Hy (Duo WaveFn),
      (∀ k, Wave w r n (v k)) →
      (∀ k, TicketB w r n bg x k.val (v k)) →
      OK w r (n+1) (n+1) bg (x + sweep n (fun k => spin (v k)))
  two : OK w r 3 2 bg x → OK w r 3 3 bg x
  stepC {n d : ℕ} : 3 ≤ n → OK w r (n+1) (n+1) bg x →
    ∀ v : Fin (d+1) → Hy (Duo WaveFn),
      (∀ k, Wave w r n (v k)) →
      (∀ k, Ev (∀ i y, y ∈ r.cue.brim → ∀ θ, v k i (y, θ) = 0)) →
      OK w r (n+1) (n+1) bg (x + sweep n (fun k => spin (v k)))
  rate {n : ℕ} : OK w r n n bg x → Rate w r n (bg w.scale.a) (x w.scale.a)

class ProcessorAPI : Prop where
  plays : ∃ P, ∀ {w : Theater} {r : Ask} {d : Hy Gain}
      {Γ : Hy WaveFn} {bg : Hist Film} {x : Hist (Duo Film)},
    Proper w r d → ¬r.pin → Form w r Γ bg x → Play P w r bg x
  moves {w : Theater} {r : Ask} {d : Hy Gain}
      {Γ : Hy WaveFn} {bg : Hist Film} {x : Hist (Duo Film)} :
    Proper w r d → ¬r.pin → Form w r Γ bg x → Moves w r bg x
  zero {w : Theater} (hw : w.Online) (r : Ask) (n m : ℕ) (bg : Hist Film) : OK w r n m bg 0
  start {w : Theater} (hw : w.Online) (Γ : Hy WaveFn) (h : Wave w .run 1 (fun _ => Γ))
      (hl : Ev (∀ x ∈ Ask.run.cue.brim, ∀ θ,
        EAlg.lorenz (w.site.mint.g x) (Render.rj1 w.site.carrier x).2 *ᵥ Γ (x,θ) = 0)) :
    OK w .run 2 2 0 (kick Γ)
  mix {w : Theater} (hw : w.Online) {n : ℕ} {g G : Grid Gain} {x y : HistFam Gain Film} :
    1 ≤ n → g.Next (n+1) G →
    Ev (g.Reps x) →
    (n = 1 → Ev (x = 0)) →
    (2 ≤ n → ∀ p : Hy Gain, Limited p → ∃ Γ : Hy WaveFn, Form w .run Γ 0 (fun b _ => x p b)) →
    Ev (G.Reps y) →
    (∀ j, ∃ Γ : Hy WaveFn, Form w .run Γ 0 (fun b _ => y (G.node j) b)) →
    (∀ j, OK w .run (n+1) (n+1) 0 (fun b _ => y (G.node j) b)) →
    (∀ j, Shift w .run n (fun b _ => y (G.node j) b - x (G.node j) b)) →
    ∀ p : Hy Gain, Limited p → ∀ Γ : Hy WaveFn, Form w .run Γ 0 (fun b _ => y p b) →
      OK w .run (n+1) (n+1) 0 (fun b _ => y p b)
  plateau (w : Theater) (r : Ask) (n : ℕ) :
    Plateau fun z : Hy (Film × Duo Film) => Rate w r n z.1 z.2

open Filter
open scoped Topology

/-! ## Muffling -/

/-- A margin sufficient for scanning the gauge profile. -/
def Range (w : Theater) : Hy (Set (V 4)) :=
  {x | ∃ b y, rad (sp y) ≤ 0.134 ∧ x = putAt b y ∧
    ∀ yy ∈ Metric.closedBall y w.scale.a, putAt b yy ∈ w.site.exterior}

def tone (s : Site) (u : Film) : Cmd :=
  still (reel s s.K⁻¹ u)

structure Soft (w : Theater) (n : ℕ) (j : Hy Fabric) (c : Hy Cmd) : Prop where
  tape (k : ℕ) : j ≲g[w.scale.sub, cdGauge k] (w.scale.a ^ evenUp n)
  mean (x : Hy (V 4)) : Ev (x ∈ Range w) → ‖c x‖ ≲[w.scale.sub] w.scale.a ^ evenUp n

def Muffled (w : Theater) (n : ℕ) (u : Hy Film) : Prop :=
  Soft w n u.j (tone w.site u)

def EchoNear (w : Theater) (n : ℕ) (u v : Hy Film) : Prop :=
  Soft w n (u.j - v.j) (tone w.site u - tone w.site v)

lemma EchoNear.transfer {w : Theater} {n : ℕ} {u v : Hy Film}
    (h : EchoNear w n u v) (g : Muffled w n u) : Muffled w n v := by
  constructor
  · intro k
    refine (EvValid.sub (.of_forall (cdGauge_valid k)) (g.tape k) (h.tape k)).congr
      (.of_forall (sub_sub_cancel ..))
  · intro x hx
    have a := g.mean x hx
    have b := h.mean x hx
    simp only [Pi.sub_apply] at b
    refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (a.add b)
    filter_upwards with _
    simpa only [sub_sub_cancel] using
      norm_sub_le (tone w.site u x) (tone w.site u x - tone w.site v x)

/-! ## Rebase

`Align` is a weak compatibility between sites:
global agreement of some data up to tiny errors;
exact local agreement on the exterior, or else a quiet-wave germ.
-/

structure Align (w a : Theater) (y x : Hist Film) : Prop where
  g : Tail w 2 (fun b => (y b).g - (x b).g)
  β : Tail w 2 (fun b => (y b).β - (x b).β)
  j : Tail w 2 (fun b => (y b).j - (x b).j)
  split : Ev (∀ z ∈ w.site.exterior, (∀ᶠ t in 𝓝 z, ∀ b θ,
        (x b).v (t, θ) = 0 ∧ (y b).v (t, θ) = 0) ∨
      (∀ᶠ t in 𝓝 z, w.site.g t = a.site.g t ∧ w.site.T t = a.site.T t ∧
        w.site.carrier t = a.site.carrier t ∧ ∀ b,
          (y b).g t = (x b).g t ∧ (y b).β t = (x b).β t ∧
          (y b).p t = (x b).p t ∧ ∀ θ, (y b).v (t, θ) = (x b).v (t, θ)))

class RestoreAPI : Prop where
  plateau (w : Theater) (n : ℕ) (v : Hy Film) : Plateau fun u : Hy Film => EchoNear w n u v
  near {w : Theater} {Γ : Hy WaveFn} {n : ℕ} {u v : Hist Film} :
    w.Online → 2 ≤ n → Form w .run Γ 0 (twice u) → Form w .run Γ 0 (twice v) →
    Shift w .run n (twice (u - v)) → EchoNear w n (u w.scale.a) (v w.scale.a)
  tile {w : Theater} (hw : w.Online) (f : Hy Fabric) (hf : Fleck w f) :
    ∃ h : Hy Fabric, Fleck w h ∧ Ev (Set.EqOn (w.site.Lin h 0 0) f w.site.tiles)

  /-- Rebase correction at power `n`. Compared to a witness at power `n`,
  the next history must agree up to `Shift`. But the input to
  this solve can be tentative: we do not ask yet for the witness or for
  any law to hold with the new site; and we leave some flexibility in
  assembling that next history from the input and the correction. -/
  adjust {w a : Theater} {side : Bool} {Γ Γ' : Hy WaveFn} {n : ℕ} {x y : Hist Film} :
    w.Online → a.Online → w.Inherits a side → 2 ≤ n →
    Form a .run Γ 0 (twice x) → Form w .run Γ' 0 (twice y) → Align w a y x →
    ∃ (k : ℕ) (d : Hy (ℝ → Cmd)), Ev (P1 k d) ∧ (∀ ℓ : ℝ, Fleck w (d ℓ)) ∧
      (Odd n → Ev (d = 0)) ∧
      Ev (∀ z ∈ w.site.tiles, ∀ ℓ, d ℓ z = 0) ∧
      Ev (∀ z, (∀ᶠ t in 𝓝 z, w.site.g t = a.site.g t ∧ w.site.T t = a.site.T t ∧
        ∀ b, (y b).g t = (x b).g t ∧ (y b).β t = (x b).β t) → ∀ ℓ, d ℓ z = 0) ∧
      ∀ y' : Hist Film, Form w .run Γ' 0 (twice y') → Align w a y' x →
        Ev (∀ z ∈ Ask.run.cue.brim, ∀ᶠ t in 𝓝 z, ∀ b,
          (y' b).g t = (y b).g t ∧ (y' b).β t = (y b).β t + b^n • d (Real.log b) t) →
        OK a .run (n+1) (n+1) 0 (twice x) → Muffled a (n+1) (x a.scale.a) →
        ∀ prev : Hist Film, Form w .run Γ' 0 (twice prev) →
          OK w .run n n 0 (twice prev) → Shift w .run n (twice (y' - prev)) →
            OK w .run (n+1) (n+1) 0 (twice y')

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim

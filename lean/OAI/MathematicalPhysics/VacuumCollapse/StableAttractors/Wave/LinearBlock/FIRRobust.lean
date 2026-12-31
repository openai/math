module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRRobustDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralFloquetDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderExtension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRRobustAux

-- internal

/-!
# Robust propagation and contraction for FIR

Uniform torus forced estimate, and results on compressed returns under
`RobustCv` (convergence with high-frequency propagation) + `TorDecay` on
the limit.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Torus
open scoped Topology Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι]

variable {a : ℋ (LinearBlock ι)} {b c : LinearBlock ι}
  {bc : Boundary} {D : Set (X 3)} {s t u : ℝ}

section
variable (h : TorCv s t u a b) (ha : Ev (a.TorValid t u s)) (hb : b.TorValid t u s)
include h ha hb

theorem TorCv.uniform :
    ∃ B : ℝ, 0 < B ∧ Ev (∀ {x f R F}, (Y ι).Bd s x R →
      (Y ι).Mass s f (volume.restrict (Icc t u)) F →
        ∀ r ∈ Icc t u, (Y ι).Bd s (a.run t u x f r) (B * (R + F))) := /-impl-/ by
  obtain ⟨C, hC⟩ := (h.tor_bounds ha hb).exists
  refine ⟨_, TorBounds.cost_pos ι C, ?_⟩
  evt [hC]
  exact fun hx hf _ hr => hC.run hx hf hr

end

variable [DecidableEq ι] {L : LinearEq ι}

/-- For *any* periodic torus extension, cylindrical decay gives the required ray decay. -/
theorem torDecay_of (hd : CylDomain D) (hlt : t < u)
    (hL : HF.Ready L univ) (hp : Function.Periodic L (X.cons (u - t) 0))
    (hc : EqOn c.eqn L (slab (Icc t u)))
    (hb : EqOn b.eqn c.eqn (cyl D t u))
    (h : b.CylDecay 100 D t u s) : c.TorDecay L s D t u := /-impl-/ by
  exact tor_decay hd hlt hL hp hc hb h

/-- Criteria for `RobustCv` using convergence of jets + convergence at level
s−1. -/
theorem RobustCv.of_smooth (ha : Ev (a.TorValid t u s)) (hb : b.TorValid t u s)
    (hlt : t < u) (hv : b.eqn.Valid .raw (Icc t u) (s + 1))
    (hL : HF.Ready L (Icc t u)) (hm : EqOn b.eqn L (slab (Icc t u)))
    (hc : JetsCv 100 (slab (Icc t u)) a.eqn b.eqn)
    (hs : ∀ ε : ℝ, 0 < ε → Ev (∀ r ∈ Icc t u, Torus.Bd (s - 1) (slice a.eqn r - slice b.eqn r) ε))
    (hch : CvList (LF.TorCv s t u) a.channels b.channels) :
    RobustCv L s t u a b := /-impl-/ by
  have hf : FIR.FreeJets .raw s t u a.eqn b.eqn :=
    ⟨hlt, fun _ => zero_le_one.trans hb.level, ha.mono fun h => h.eqn, hv, hc, fun _ => hs⟩
  exact ⟨TorCv.of_free hf hch, fun _ => hf.hf hL hm⟩

namespace TorDecay

variable (hd : b.TorDecay L s D t u) (hb : b.DomValid s bc D t u)
include hd hb

theorem quasi_at (ha : Ev (a.DomValid s bc D t u)) (h : RobustCv L s t u a b) :
    QuasiCompactAt (fun i => (@a i).compressed s bc D t u) curU
      (b.compressed s bc D t u) 1 := /-impl-/ by
  exact hd.quasi hb ha h

/-- Stable limit return ⇒ for all sufficiently long (fixed) block lengths, any
array of varying-coefficient returns will also give small norm, assuming
`RobustCv` at each step. The length can be chosen before the array; how late the
bound sets in may depend on everything. -/
theorem contraction (hs : IsStable (b.compressed s bc D t u)) :
    ∀ q : ℝ, 0 < q → ∀ᶠ n : ℕ in atTop, ∀ a : ℋ (ℕ → LinearBlock ι),
      (∀ i < n, Ev ((a i).DomValid s bc D t u)) →
      (∀ i < n, RobustCv L s t u (a i) b) →
      Ev (‖product s bc D t u a n‖ ≤ q) := /-impl-/ by
  exact hd.contract hb hs

end TorDecay

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock

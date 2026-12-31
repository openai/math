module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIParaFlame

/-!
# Energy on front packets

The packet transform at fixed time reads spatial phase-space labels
(position, frequency). We test how much packet energy lies away from
the offset front of the positive Hamiltonian flow (using reversed
momenta for negative sheet). This is one way to implement the
concentration component in the ADS annual estimates.

Here we specify the hard-frequency estimate used for energy recovery.
We also include quantization consistency on packets for the energy
observable. One can then bin energy using *packet* labels regardless
of what quantization was used to compute the transported bin energy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro RM Ultra Years

/-- Signed moving label momentum. -/
abbrev Rake.pulse (r : Rake) (t' : ℝ) (j : r.Label) : V 3 :=
  (r.side j).val • r.mom t' j

/-- Diagonal operator from a scalar symbol (on positive phase space). -/
def Rake.shadow (r : Rake) (t' : ℝ) (g : S3 → V 3 → ℝ) : MatOp r.Label r.Label :=
  MatOp.diag fun j => g (r.center t' j) (r.pulse t' j)

variable [Request] [Design] [Scene] [WGeo.Yard]

/--
Labels on the offset front to tolerance `e` at scale `R`.

`t` is the snapshot time; `t'` the analysis time parameter, not
necessarily related.
-/
def Rake.onFront [UIdx] (r : Rake) (hot : Bool) (R e t t' : ℝ) : Set r.Label :=
  {j | ∃ a, |Optic.base hot a t (r.center t' j) (r.pulse t' j) - 1| ≤ e ∧
    rad (Optic.z a t (r.center t' j) (r.pulse t' j)) ≤ R * e}

class FlakeAPI [Pace] [Cups] [Press] [Lamp] [RakeData] : Prop where
  /-- Freezing the energy observable on packet labels. -/
  freezeY {p R tc t t' : Hy ℝ}
    (hs : RakeScale p R) (hp : Ev (N ^ (0.6 : ℝ) ≤ p * R))
    (ht : Ev (t ∈ Lamp.hours)) (ht' : Ev (|t' - tc| ≤ 0.003 * R))
    {f : Hy (Bool → V 3 → ℝ)} (hf : Optic.Spice Lamp.binRate f) :
    Ev (let r := rake p R tc
        MBd 1 1 (r.matrix t' ⊚ Cups.Y true f t -
          r.shadow t' (Optic.Y true f t) ⊚ r.matrix t') (N ^ (-0.2 : ℝ)))
  /-- Energy outside the offset front. -/
  bad [Span] {p R tc t t' : Hy ℝ}
    (hs : RakeScale p R) (hp : Ev (N ^ (0.6 : ℝ) ≤ p * R))
    (ht : Ev (t ∈ Lamp.hours)) (ht' : Ev (|t' - tc| ≤ 0.003 * R))
    (hR : Ev (Optic.A + |Real.sin t| ≤ R * N ^ (2 * Optic.tau)))
    {v : Hy Veil} {φ : Hy (ℝ → SField WaveIx)} {q : Hy ℝ}
    (h : Lamp.Fire true v φ q) :
    Ev (let r := rake p R tc
        wnorm 1 ((r.onFront true R (N ^ (-0.02 : ℝ)) t t')ᶜ.indicator
          (r.matrix t' (Lamp.raw true v φ t))) ≤ N ^ (-0.1 : ℝ))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Principal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DialBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManKillingPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Statement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldWidthAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Fermi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Headline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.C
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.CreaseMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Randomness.PrescriptionAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MainPlacement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Last.MainCatalogue

/-!
# Expanded asymptotically flat results: statements

* `ProgrammableVisibility`: Last Generator Theorem, parametrized by the script;
  for the choices of script see also `Rnd.Prescription` and `Rnd.RandomTheory`.
* `CreasedPassage`: Smooth Double Censorship and Incoming Twin Theorems,
  likewise parametrized.
* `SimultaneousPrescription`, `TwoRandomExponents`: applications (“Tidal focusing
  and the first arrival of light”).

See also `Principal` for conventions. We assert all features in the same development:
`Last.StoryA` (respectively `StoryC`) gives the individual conclusion, with
the same cylinder, horizon, emitters, etc. `Last.Sweeps` collects the required open
sets of data and examples to which this conclusion must apply, including the examples
recovered from incoming news.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

namespace Last

open Set
open scoped ContDiff

variable {N : Mfd 4}

/-- Some common results for Theorems A (Last Generator) and C.

* `strong` is a flag used for a member of the strong data neighborhood.
* `k`: order of passage through the full horizon.
* `winding`: extra curvature behavior required on emitters (Theorem A).
* `P H`: physical extension (of order k) and full horizon.
* `S J`: restricted physical extension (smooth vacuum) and smooth panels of the horizon.
* `h B D F`: unphysical metric, conformal completions of M and P, sky data.
* `a γ`: starts (parameters), emitter segments (`false` null, `true` timelike).
-/
structure Both (k : ℕ∞ω) (winding strong : Bool)
    (g : Lor N) (M : Set N) (σ : V 3 → N)
    (P H S J : Set N) (h : Lor N) (B D : Set N) (F : Sky N)
    (a : Bool → ℝ) (γ : Bool → ℝ → Tangent N) : Prop where
  complete : g.PastComplete M
  causal : CausalFacts k winding g M σ P H S J h B D F a γ
  ends : g.Ends M P D
  /-- Also see `placement.games` for the stronger joint conclusions. -/
  future : FutureConclusion g M (g.launch σ)
  noKilling : N.NoKilling g.mat M
  enhanced : strong = true ∨ (g.data σ).ModelAF → Sky.Strong h P D
  placement : Placement g M σ P H S J h B D F
  effective : Ana.FermiComputable g M σ (γ false)

/-- Conclusions of the Last Generator Theorem per development.
Here `c` is the horizon cylinder, `c.good` its regular part.
See `placement.games` already for the simultaneous experiments (Aa1.4). -/
structure StoryA (r : ℕ) (f : Firmware) (s : Script) (w : Obs.Dials) (strong : Bool)
    (g : Lor N) (M : Set N) (σ : V 3 → N)
    (P : Set N) (c : Cylinder N) (S : Set N) (h : Lor N) (B D : Set N) (F : Sky N)
    (a : Bool → ℝ) (γ : Bool → ℝ → Tangent N) : Prop extends
    Both r true strong g M σ P c.image S c.good h B D F a γ where
  cylinder : c.IsNull h r
  nullEnd : c.NullEnd F.Ω D (range (fun θ => F.e (F.cut B θ, θ)))
  visible : ∀ x ∈ M, h.Visible M B x
  noTrap : g.NoWeakTrap M
  further : Cau.Plus.FurtherA g M σ P h B F a γ
  width : ∃ t : World.Strip N, t.Origin g M σ P h B D F c ∧ t.Width c P (g.chronFuture S M)
  readings : Obs.Conclusion f s w g M h B c (F.listen B) (a false) γ
  seated : ∀ l T, g.Cross P M c.image σ l T → Seated g M σ P c B F l T

/-- For an observer crossing anywhere, even at a crease, we also have a scene
for the `SmoothFutures` theorem: by allowing the initial region of that
scene to include some of the extension, we get crossing through a smooth
null panel. This gives the single-observer prescription experiment at all
crossings: the resulting extensions (and maximal enlargements) extend M'
and hence M; the observer before crossing is unchanged. -/
def Padding (g : Lor N) (M : Set N) (σ : V 3 → N) (P H : Set N) : Prop :=
  ∀ l T, g.Cross P M H σ l T →
    let p := g.launch σ l
    ∃ M' H', M ⊆ M' ∧ (scene g M' P H').Good ∧ (scene g M' P H').Cross p T ∧
      ∀ t ∈ Ico 0 T, t ∈ g.life M p ∧ g.flow M' p t = g.flow M p t

/-- Creased conclusions, per development. -/
structure StoryC (f : Firmware) (s : Script) (strong : Bool)
    (g : Lor N) (M : Set N) (σ : V 3 → N)
    (P H S J : Set N) (h : Lor N) (B D : Set N) (F : Sky N)
    (a : Bool → ℝ) (γ : Bool → ℝ → Tangent N) : Prop extends
    Both ∞ false strong g M σ P H S J h B D F a γ where
  crease : ∃ x, g.CreaseAt H x
  visible : ∀ x ∈ range σ, h.Visible M B x
  black : ∃ T, IsOpen T ∧ T.Nonempty ∧ T ⊆ M ∧
    ∀ x ∈ T, ∀ q ∈ B \ M, ¬ h.Causal B x q
  further : Cau.Plus.Further g M σ P h B F
  almost : N.Null 3 (H \ J)
  all_panels : ∀ U ⊆ H, g.Panels M U → U ⊆ J
  historical : Crease.Historical g M P H h B D F
  readings : Obs.ConclusionC f s g M H h B F (a false) γ
  padding : Padding g M σ P H

end Last

def Programmed (r : ℕ) (f : Firmware) (s : Script) (w : Obs.Dials) (strong : Bool) :
    DevPred :=
  fun _ g M σ => ∃ P c S h B D F a γ, Last.StoryA r f s w strong g M σ P c S h B D F a γ

def Realized (r : ℕ) (f : Firmware) (s : Script) : Prop :=
  ∃ w, Last.Sweeps (Programmed r f s w)

/-- Expanded Theorems A & B, in programmable form. For suitable fixed
parameters, any allowed script in the fast format is realized by the
open sets of data. In particular, the observations, throughout the
sets, satisfy the prescribed cluster and angular laws, etc.
The choice of dials (shared parameters for age scales, costs, exponents)
is internal to `Realized`; in particular they need not be the same
for different scripts. `DialBand` here and below: not just one suitable
calibration of the firmware; we can vary one parameter through a band. -/
def ProgrammableVisibility : Prop :=
  ∀ r : ℕ, r ≥ 100 →
    DialBand fun f => f.Valid ∧ ∀ s,
      f.Allows s → FastSeq s.a → FastSeq s.b → Realized r f s

def Creased (f : Firmware) (s : Script) (strong : Bool) : DevPred :=
  fun _ g M σ => ∃ P H S J h B D F a γ, Last.StoryC f s strong g M σ P H S J h B D F a γ

/-- Expanded Theorem C: creased passage with observations as in Ia and
joint families as in In. Use e.g. `Rnd.Prescription` here for
Twin (Ia1.3) or to prescribe the exponents and cluster interval. -/
def CreasedPassage : Prop :=
  DialBand fun f => f.Valid ∧ ∀ s,
    f.Allows s → FastSeq s.a → FastSeq s.b → Last.Sweeps (Creased f s)

/-! ## Projections from these programs onto A and C, respectively -/

variable {N : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N}
variable {r : ℕ} {f : Firmware} {s : Script} {w : Obs.Dials} {b : Bool}

lemma Programmed.visibility (h : Programmed r f s w b N g M σ) : Visibility r N g M σ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, A⟩ := h
  exact ⟨_, _, _, _, _, _, _, _, A.complete,
    ⟨_, A.causal, A.cylinder, A.nullEnd, A.visible, A.noTrap⟩,
    A.ends, A.future⟩

lemma Creased.throughCreases (h : Creased f s b N g M σ) : ThroughCreases N g M σ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, C⟩ := h
  exact ⟨_, _, _, _, _, C.complete,
    ⟨_, _, _, _, _, C.causal, C.crease, C.visible, C.black, C.almost, C.all_panels⟩,
    C.ends, C.future⟩

/-- The same datum captured as the reference (at all orders in the sweep).
This is used to identify the asymptotically flat seeds in the reflecting
application, after change of units and coordinates. -/
def Last.Diary (r : ℕ) (f : Firmware) (s : Script) (w : Obs.Dials) (d : Data) : Prop :=
  Last.Captured (Programmed r f s w) d

lemma Last.Diary.realized {d : Data} (h : Last.Diary r f s w d) : Realized r f s :=
  ⟨_, _, h⟩

/-! ## The measurement applications

Specialize the programmable construction to the choices for the
two measurement theorems.
-/

open Computation.Randomness

/-- Simultaneous prescription. The fixed nondegenerate intervals are
specified in `Targets`. -/
def SimultaneousPrescription : Prop :=
  ∀ r : ℕ, r ≥ 100 →
    DialBand fun f => f.Valid ∧
      ∀ J u v : ℝ, Targets f J u v →
        ∃ s, f.Allows s ∧ FastSeq s.a ∧ FastSeq s.b ∧
          f.J s = J ∧ f.vLo s = u ∧ f.vHi s = v ∧ Realized r f s

/-- Two random exponents. `ΩSetting` includes the approximations.
The precise tail equivalences are via the offset laws.
Computability on the special example follows since the data there have
`Eff`, so the `effective` field gives computable Jacobi measurements. -/
def TwoRandomExponents : Prop :=
  ∀ r : ℕ, r ≥ 100 →
    DialBand fun f => f.Valid ∧
      ∃ c₁ C₁ c₂ C₂ : ℚ, 0 < C₁ ∧ 0 < C₂ ∧
        ∀ (X : ΩSetting 0) (Y : ΩSetting (jump 0)),
          ∃ s, f.Allows s ∧ FastSeq s.a ∧ FastSeq s.b ∧
            RandomScript f c₁ C₁ c₂ C₂ X Y s ∧ Realized r f s

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

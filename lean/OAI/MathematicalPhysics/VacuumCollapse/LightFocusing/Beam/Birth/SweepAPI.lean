module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.Day
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Glass

/-!
# Sweeping out the constraint errors

Here is the interface; the procedure is described in the implementation.

We solve exactly and with strict localization the vacuum constraint
equations for the high-frequency initial data. Use the supported
solver for the statistical weld from SmoothBranching (extended to
actual smoothness) on small boxes and do a single finite sweep.
Arrange that each box contains somewhere some gas; this provides a
full-rank rig (a hypothesis to verify on the supplied wave profiles).
No tree of flux packets between boxes is needed. We do have to
transport corrections across overlaps without losing the prepared
structure. This is arranged by working in cofactor variables (strictly
linear transitions), using a common codec whose blur is preserved by
transport.

The caller supplies trial fields modeled by local films on the disks.
Specifically, for each disk a torus field reaching across the entire
torus with a film profile there (`Stave`). The fields on different disks
are consistent as tensors on overlaps. The solver does not need to know
any relationship between the films themselves; it preserves *all* the
profiles.
Everything is in a single statistical session; no locality of randomness
assumed or needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open SmoothBranching.Constraint Pack SmoothBranching.DeckStat SmoothBranching.DeckStat.Rh SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed SmoothBranching.DeckStat.Rh.QuickFinite
sb_fix_matrix

/-- Like `Consistent`, but for a list of local torus fields. -/
def MatchesLoc (Y : Mfd 3) [Pack Y] (r : ℝ) (u : Disk Y → Pair) : Prop :=
  ∀ ⦃i j : Disk Y⦄ ⦃x⦄, Overlap i j r x →
    pull (u j (move i j x)).1 (jmat i j x) = (u i x).1 ∧
    pull (u j (move i j x)).2 (jmat i j x) = (u i x).2

variable {Y : Mfd 3} [Pack Y]

/-- Weak consequence of the gas balance needed here. -/
def Folio.Dry (f : Folio Y) : Prop :=
  ∀ ⦃i : Disk Y⦄ ⦃x⦄, x ∈ disk i 0.52 →
    (∀ η, f.gas (x, η) = 0) → Res 0 f.base x = 0

namespace Sweep

/-- Our hypothesis on the codec, only used with actual smooth fields. -/
def Movable (Y : Mfd 3) [Pack Y] [Freq] {S : Session} (c : Codec S) : Prop :=
  ∀ {y : Shot ℝ}, c.Blur y → Velvet S y →
    ∀ i j : Disk Y, c.Blur (fun t => y t ∘ move i j)

/-- Mask selected before trial fields are specified. Trial fields should
equal base data wherever it vanishes (in the inner disks). -/
structure Guard (f : Folio Y) (m : V 3 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ m
  per : TPer m
  sync {i j : Disk Y} {x} : Overlap i j 0.8 x → m (move i j x) = m x
  one {i : Disk Y} {x η} : x ∈ orbit i 0.8 → f.gas (x,η) ≠ 0 → m x = 1

/-- Supports on which a rig is requested. It suffices to find a little
patch around the live point where the rank condition is available. -/
structure Hoop (f : Folio Y) (i : Disk Y) (D : Set (V 3)) : Prop where
  shell : Column.Shell D
  closed : IsClosed D
  inside : D ⊆ orbit i 0.52
  live : ∃ x ∈ disk i 0.52, x ∈ interior D ∧ ∃ η, 0 < f.gas (x,η)

/-- Masks against which the spray condition is tested. -/
structure Test (i : Disk Y) (χ : V 3 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ χ
  per : TPer χ
  supp : tsupport χ ⊆ orbit i 0.52

section

variable [Freq] (f : Folio Y) {S : Session} {c : Codec S} {I J : Type} [Fintype I] [Fintype J]
  (F : Disk Y → Film c I J) (A : Disk Y → Amp J Stack)

structure Model (y : Disk Y → Shot Stack) : Prop where
  stave (i) : (F i).Stave (y i) f.base (A i)
  velvet (i) : Velvet S (y i)
  symm (i) : ∀ᶠ t in S.hp, Ev (IsSymm (y i t))
  matches_loc : ∀ᶠ t in S.hp, Ev (MatchesLoc Y 0.52 (fun i => y i t))

/-- Solver inputs. The rig here acts on the constraint written in
cofactor variables. Use `Film.Stave.keyed` to pass there. -/
structure Trial [Change.API] (m : V 3 → ℝ) (y : Disk Y → Shot Stack) : Prop
    extends Model f F A y where
  fixed (i) : ∀ᶠ t in S.hp,
    Ev (∀ x ∈ disk i 0.52, m x = 0 → y i t x = f.base x)
  spray (i) {χ} : Test i χ →
    (F i).Spray (fun t => χ • Cof.mill.demand (encode (y i t)))
  rig (i) {D} : Hoop f i D →
    ∃ (ι : Type) (_ : Fintype ι),
      ∃ W : (F i).Rig Cof.mill (encode f.base)
        (fun p => key (fst f.base p.x) (A i p)) D ι, W.Soft

/-- Solver outputs: a single torus field with local film models.
Global coherence on inner disks, and no change off the permitted
region. Also small in metric on the *whole* torus. -/
structure Made (d : Shot Stack) : Prop where
  sheet : ∀ᶠ t in S.hp, Ev (Sheet f (d t))
  tiny : ∀ᶠ t in S.hp, ∀ x : Hy (V 3), ‖fst (d t) x - fst f.base x‖ ≺ₛ 1
  model : ∃ y, Model f F A y ∧
    ∀ i, ∀ᶠ t in S.hp, Ev (Set.EqOn (d t) (y i t) (orbit i 0.52))

end

/-- With the chosen guard we can reuse the solver on
arbitrary film systems. -/
def Works (f : Folio Y) (m : V 3 → ℝ) : Prop :=
  ∀ [Freq] [Later] [Change.API]
    {S : Session} {c : Codec S} {I J : Type} [Fintype I] [Fintype J]
    {F : Disk Y → Film c I J} {A y},
    Movable Y c → Trial f F A m y → ∃ d, Made f F A d

class API : Prop where
  solve {Y : Mfd 3} [Pack Y] {f : Folio Y}
    (h : f.Well) (hd : f.Dry) : ∃ m, Guard f m ∧ Works f m

end Sweep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth

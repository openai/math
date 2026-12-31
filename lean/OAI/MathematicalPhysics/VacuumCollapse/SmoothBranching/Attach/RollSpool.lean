module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Lyric

/-!
# Rolling from the exact singular end

This interface is used for the tracking (A) and signal (C) arguments.
It includes the effect of the PDE attachment at the degenerate end.
See Id, Ir, Ak, L; here attaching directly at the limiting station.

For the diagonal sequence index `j`, we supply an exact inner core,
then clatter over a splice region of size bounded in cylinder units,
then recover toward the connector on a long plateau, then follow it to
the anchor. The connector visits stations scheduled by a parameter
moving slowly from `δ j` (detuned plateau) to 1 (anchor). The schedule
is in common periods, also called epochs. Epoch 0 is before the splice,
`off j` still on the plateau, `top j` at anchor phase. We continue data
in both directions all the way along X—even past `top j`—so that
tracking need not reckon with varying domains. Through a large enough
radius `L j` it is vacuum in the needed region (through the horizon in
A, through a spacelike stop in C). Beyond, no equation is imposed.

In A this involves auxiliary sources strictly on the post side.
There is no need to know the resulting horizon ahead of time:
we provide vacuum through any outflow graph staying suitably out of
the actuator region on the plateau.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Cyl
open scoped ContDiff Topology Matrix.Norms.Elementwise

abbrev reelOrder [Target] : ℕ := Target.r + 50000

/-- Splices and schedules. -/
structure Reel where
  δ : ℕ → ℝ
  off : ℕ → ℤ
  top : ℕ → ℤ
  s : ℕ → ℤ → ℝ
  g : ℕ → Fabric
  L : ℕ → ℝ

section
variable [Target] [Setup] [Lyric] [ECore]

abbrev Reel.c (R : Reel) (j : ℕ) : ℝ := Real.exp (R.top j * Setup.P)

def Reel.vessel (R : Reel) (H : ℕ → RadGraph) (j : ℕ) : Vessel :=
  ⟨R.g j, H j, R.c j, R.L j⟩

/--
A test for errors (to be used after recentring at epoch `n`).

We get convergence to zero even multiplied by factors `r` such that
`r * δ` tends to zero; in essence the errors are O(δ).
If also going out to increasingly late epochs, the test is strengthened:
we can even multiply by `δ⁻¹`, i.e., errors are o(δ). In C we limit
such quantitative tests by a `Focus` condition.
-/
def Reel.Test (R : Reel) {ι : Type} (l : Filter ι) (j : ι → ℕ) (n : ι → ℤ) (r : ι → ℝ) : Prop :=
  Tendsto (fun i => r i * R.δ (j i)) l (𝓝 0) ∨
    Tendsto n l atTop ∧ r = (R.δ ∘ j)⁻¹

/-- For crease only require unscaled convergence away from detuning.
This lets us take the limiting Lyric of an auxiliary sweep without imposing
a detuning-sized convergence rate for its metric stations there. -/
def Reel.Focus (R : Reel) {ι : Type} (l : Filter ι) (j : ι → ℕ) (n : ι → ℤ) (r : ι → ℝ) : Prop :=
  Setup.z.crease = true → Tendsto (fun i => R.s (j i) (n i)) l (𝓝 0) ∨ r = 1

/-- Specification, given any requested bound `pace` on pace. -/
structure Reel.Unspools (R : Reel) (pace : ℝ → ℝ) : Prop where
  delta (j) : R.δ j ∈ Ioc 0 1
  δ_lim : Tendsto R.δ atTop (𝓝 0)
  off_lim : Tendsto R.off atTop atTop
  top_lim : Tendsto R.top atTop atTop
  range (j n) : R.s j n ∈ Icc (R.δ j) 1
  mono (j) : Monotone (R.s j)
  slow (j n) : R.s j (n + 1) - R.s j n ≤ pace (R.δ j)
  early (j n) : n ≤ R.off j → R.s j n = R.δ j
  late (j : ℕ) (n : ℤ) : R.top j - (j : ℤ) ≤ n → R.s j n = 1
  sends (H) : Sends (R.vessel H)
  base (j) : Base (R.g j)
  cd (j) {x} : x ∈ X → ContDiffAt ℝ reelOrder (met (R.g j)) x
  core (j) {x} : x ∈ X → rad x ≤ Real.exp 100 → R.g j x = Setup.g x
  coreE (j : ℕ) (u : V 4) : rad (sp u) ≤ 0.21 → u 0 ≤ 1 → ge (R.g j) u = ge Setup.g u
  vacA : Setup.z.crease = false → ∃ m > 0, ∀ j (Γ : RadGraph), Γ.Reg 2 univ →
    (∀ t x, rad x = 1 → Γ.r (t, x) ∈ Icc 0.136 0.183) →
    Γ.Outflow (ge (R.g j)) univ →
    (∀ t x, rad x = 1 → t ≤ R.off j * Setup.P → Γ.r (t, x) ≤ ECore.Γ.r (t, x) + m) →
    ∀ ⦃u⦄, Γ.gap u ≤ 0 → rad (ofE u) ≤ R.L j →
    ∀ᶠ x in 𝓝 (ofE u), Coord.ricci (met (R.g j)) x = 0
  vacC : Setup.z.crease = true → ∀ j (u : V 4), rad (sp u) ≤ wide → rad (ofE u) ≤ R.L j →
    ∀ᶠ x in 𝓝 (ofE u), Coord.ricci (met (R.g j)) x = 0
  err {ι : Type} (l : Filter ι) (j : ι → ℕ) (n : ι → ℤ) (r : ι → ℝ) :
    Tendsto j l atTop → R.Test l j n r → R.Focus l j n r →
      TendsCOn reelOrder l (fun i => r i • ((met (R.g (j i)) ∘ dy (n i * Setup.p)) -
        met (Lyric.g (R.s (j i) (n i))))) 0 X
  err_ge {ι : Type} (l : Filter ι) (j : ι → ℕ) (n : ι → ℤ) (r : ι → ℝ) :
    Tendsto j l atTop → R.Test l j n r → R.Focus l j n r →
      TendsCOn reelOrder l (fun i =>
        r i • ((fun u => ge (R.g (j i)) (u + tx (n i * Setup.P) 0)) -
          ge (Lyric.g (R.s (j i) (n i))))) 0 univ

end

/-!
## A sweep of returns

A parametric strengthening used for selection on the creased branch.
We take a family of station walks (`Lyric`) jointly continuous in the metric.
They share a detuning prefix; the marks need not be continuous between walks.
A diagonal observation can then be budgeted against its limiting Lyric even
without rate control of convergence away from detuning (`Reel.Focus`).
Schedules, offsets and splice times are fixed uniformly in the family.
In the crease case, at a fixed index, the rendered metrics can be chosen
continuous through the end of the outer annulus.
-/

namespace Roll

open Setup
abbrev station (L : unitInterval → Lyric) (w : unitInterval) : ℝ → Fabric := @Lyric.g (L w)
abbrev notes (L : unitInterval → Lyric) (i : unitInterval × ℝ) := station L i.1 i.2

variable [Setup]

/-- Only basic station data are needed (also covers returns without pin information). -/
structure Tunes (L : unitInterval → Lyric) : Prop where
  basic (v) : @LyricBasic _ (L v)
  cont (i) : TendsCOn θ.M (𝓝 i) (notes L) (notes L i) X
  same (u v t) : t ≤ 0.1 ∨ z.crease = false → station L u t = station L v t

end Roll

/-- Reels sharing a schedule. -/
structure Album where
  δ : ℕ → ℝ
  off : ℕ → ℤ
  top : ℕ → ℤ
  s : ℕ → ℤ → ℝ
  g : ℕ → unitInterval → Fabric
  L : ℕ → ℝ

abbrev Album.take (A : Album) (x : ℕ → unitInterval) : Reel :=
  ⟨A.δ, A.off, A.top, A.s, fun j => A.g j (x j), A.L⟩

/-- Cash in eventual properties of all convergent takes, uniformly over the sweep. -/
theorem eventually_uniform {α : Type} [TopologicalSpace α] [FirstCountableTopology α]
    [CompactSpace α] {P : ℕ → α → Prop}
    (h : ∀ (x : ℕ → α) (y), Tendsto x atTop (𝓝 y) → ∀ᶠ j in atTop, P j (x j)) :
    ∀ᶠ j in atTop, ∀ u, P j u := by
  by_contra hn
  obtain ⟨i, hi, hf⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  choose x hx using fun n => not_forall.mp (hf n)
  obtain ⟨y, _, r, hr, ht⟩ := isCompact_univ.tendsto_subseq (x := x)
    (fun _ => Set.mem_univ _)
  let e := i ∘ r
  have he : StrictMono e := hi.comp hr
  let z := Function.extend e (x ∘ r) (fun _ => y)
  have hze (j) : z (e j) = x (r j) := he.injective.extend_apply _ _ _
  have hz : Tendsto z atTop (𝓝 y) := by
    intro s hs
    obtain ⟨n, hn⟩ := eventually_atTop.mp (ht.eventually hs)
    change ∀ᶠ j in atTop, z j ∈ s
    filter_upwards [eventually_ge_atTop (e n)] with j hj
    by_cases h : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := h
      rw [hze]
      exact hn k (he.le_iff_le.mp hj)
    · unfold z Function.extend
      rw [dite_eq_right h]
      exact mem_of_mem_nhds hs
  obtain ⟨j, hj⟩ := (he.tendsto_atTop.eventually (h z y hz)).exists
  rw [hze] at hj
  exact hx _ hj

variable [Target] [Setup] [ECore]

structure Album.Good (A : Album) (songs : unitInterval → Lyric) (pace : ℝ → ℝ) : Prop where
  takes (x : ℕ → unitInterval) (y : unitInterval) : Tendsto x atTop (𝓝 y) →
    @Reel.Unspools _ _ (songs y) _ (A.take x) pace
  cont : Setup.z.crease = true → ∀ j y,
    TendsCOn 2 (𝓝 y) (met ∘ A.g j) (met (A.g j y)) X

class SpoolAPI : Prop where
  album {songs : unitInterval → Lyric} (hs : Roll.Tunes songs)
    (pace : ℝ → ℝ) (hpace : ∀ x ∈ Set.Ioc 0 1, 0 < pace x) :
    ∃ A : Album, A.Good songs pace

lemma exists_unspools [lyric : Lyric] [LyricBasic] [SpoolAPI]
    (pace : ℝ → ℝ) (hpace : ∀ x ∈ Ioc 0 1, 0 < pace x) : ∃ R : Reel, R.Unspools pace := by
  have ht : Roll.Tunes (fun _ => lyric) :=
    ⟨fun _ => inferInstance, fun _ x hx => (LyricBasic.cont _ x hx).reindex
      continuous_snd.continuousAt, fun _ _ _ _ => rfl⟩
  obtain ⟨_, h⟩ := SpoolAPI.album ht pace hpace
  exact ⟨_, h.takes _ 0 tendsto_const_nhds⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach

module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Script
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FourierSynthesis.Machine
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Venue
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Palisade
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Mount

/-!
# Requesting a program

The preparation theorem tells us which samples to use *after*
choosing a spectrum; then we have an affine prescription on cue
space. Its coefficients are cheap: probe the preparation request
on unit vectors. Also match the predetermined raw writing geometry
and strengths to this theorem.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Activation

open Analysis.AsymptoticField MemoryGeometry VortexLayer LayerGeneration
open scoped FastVector

@[expose] public section

namespace R

/-- Activation conditions on an individual scale. Outside the
screen we permit a very small residual (for literal runs). -/
structure Load {d : Dim} (x : Root) (s : PacketWriting.Spec d) (z : d.Z → ℝ)
    (M : R3 → R3) : Prop where
  reads : ∃ c ≤ 1000, Reads x s 1 z M c
  quiet : ∀ y ∉ s.zone x, max ‖M y‖ ‖curl M y‖ ≤ Real.exp (-x.e 295)

/-- The preparation device is ready to go from this specification. -/
def Armed {d : Dim} (x : Root) (s : PacketWriting.Spec d)
    (p : LayerGeneration.TierBudgets) (P : LayerGeneration.Plan)
    (Λ : Carriers) (f : (d.Z → ℝ) →ₗ[ℝ] Target) : Prop :=
  ∃ D : LayerGeneration.Design,
  (∀ {z M}, Load x s z M → LayerGeneration.TargetOK p P Λ 500 (f z) → D.Reads p x.L (f z) M) ∧
  D.Supplies p P Λ 500

end R

open FourierSynthesis

class Script.Ready [Scale] [Params] [Width] [LayerGeneration.Cache]
    [LayerGeneration.Premiere] [Machine] [Script] : Prop where
  armed : Ev i, R.Armed (Root.system i) (spec i) (Cache.p i)
    (Premiere.program i) (Machine.spectrum i) (Machine.target i)

end

namespace Seal

/-! ## Matching lattice geometry -/

def store : Station → LayerGeneration.Store
  | .ord => .data
  | .spec => .spectator

lemma stored : Function.Surjective store := by
  intro b
  cases b
  · exact ⟨.ord, rfl⟩
  · exact ⟨.spec, rfl⟩

def Linked (x : Root) (p : LayerGeneration.TierBudgets) : Prop :=
  @LayerGeneration.Pinned x.p (x.calendar.n x.tick) p

variable {x : Root} {p : LayerGeneration.TierBudgets} {d : Dim}

lemma Linked.temp (h : Linked x p) (b : Station) : p.Tb (store b) = x.E b := by
  let := x.p
  cases b
  · exact h.T
  · exact h.at_240000

lemma Linked.length (h : Linked x p) (b : Station) :
    p.hb (store b) = x.h (x.E b) := by
  let := x.p
  rw [TierBudgets.hb, h.temp, show p.V = x.V from h.at_250000, ← neg_div]

lemma Linked.pitch (h : Linked x p) (b : Station) : p.pitch (store b) = x.mesh b := by
  rw [TierBudgets.pitch, h.length, h.temp, Root.mesh]
  norm_cast

lemma Linked.depot (h : Linked x p) (b : Station) : p.depot (store b) = x.center b := by
  let := x.p
  cases b
  · rfl
  exact congrArg (· • unitVec 0) h.at_50000

lemma Linked.strength (h : Linked x p) (b : Station) :
    p.strength (store b) = x.strength b := by
  let := x.p
  have hE : p.E = x.power (@Expo.cellExp x.p) := h.at_230000
  have hV : p.V = x.V := h.at_250000
  have hT : p.T = x.Eo := h.T
  cases b <;>
    simp only [store, TierBudgets.strength, TierBudgets.q₀,
      TierBudgets.D, TierBudgets.b, TierBudgets.r,
      TierBudgets.a, TierBudgets.Sc₀, TierBudgets.h₀,
        TierBudgets.Rt₀, hT, hE, hV, ← neg_div] <;> rfl

lemma raw_site [x.Tuned] (h : Linked x p) (hd : x.Pins d) (b : Station)
    {y : R3} (hy : y ∈ p.sites (store b)) :
    ∃ j : d.Raw b, x.raw j = y := by
  let := x.p
  have hgrid : p.grid = x.B := h.at_40000
  have hm : 0 < x.mesh b := by cases b <;> weave
  have coord i : ∃ j : Fin (2 ^ d.bitsRaw b),
      x.center b i - 4 * x.B + x.mesh b * (j : ℕ) = y i := by
    obtain ⟨n, hn⟩ := hy.1 i
    rw [h.pitch, h.depot, hgrid, mul_comm (n : ℝ)] at hn
    obtain ⟨a, g⟩ := hy.2 i
    rw [h.depot, hgrid, hn] at a g
    have lo : (0 : ℝ) ≤ (n : ℝ) := (mul_le_mul_iff_right₀ hm).mp (by linarith only [a])
    have hi : (n : ℝ) < 2 ^ d.bitsRaw b :=
      (mul_lt_mul_iff_right₀ hm).mp (by rw [hd.raw]; linarith only [g])
    have he : (n.toNat : ℝ) = (n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ n by exact_mod_cast lo)
    rw [← he] at hi hn
    exact ⟨⟨_, by exact_mod_cast hi⟩, hn.symm⟩
  choose j hj using coord
  refine ⟨j, ?_⟩
  ext i
  exact hj i

/-!
## Affine coefficients per station

The design samples are affine on eligible targets. Feed in our linear
family of targets and read the coefficients at zero and the unit cues;
use the design bounds at those very probes to price them. In particular,
for the spectator slot there is no cue cost at all.

On live sites the matching now uses only local size
(of memory and its curl) and the average.
The surrounding quiet condition is a wake delivery charge outside the
reading: we screen to ensure exact quiet of the encoded memory there.
-/

section

variable {P : LayerGeneration.Plan} {Λ : Carriers}
variable (x) (D : LayerGeneration.Design) (f : (d.Z → ℝ) →ₗ[ℝ] Target)

open Classical

abbrev unit (l : d.Z) : d.Z → ℝ := Pi.single l 1

def write : PacketWriting.Spec d where
  live b j := decide (x.raw j ∈ D.enabled (store b))
  sample b j := if x.raw j ∈ D.enabled (store b) then
    D.sample (store b) (f 0) (x.raw j)
    else 0
  cue j l := if x.raw j ∈ D.enabled .data then
    D.sample .data (f (unit l)) (x.raw j) - D.sample .data (f 0) (x.raw j)
    else 0

lemma live (b : Station) (j : d.Raw b) :
    (write x D f).live b j = true ↔ x.raw j ∈ D.enabled (store b) :=
  decide_eq_true_iff

variable {x D f}
variable (hD : D.Programs p P Λ 500)
    (hf : ∀ z, ‖z‖ ≤ 1 → LayerGeneration.TargetOK p P Λ 500 (f z))
include hD hf

lemma target_eq {z : d.Z → ℝ} (hz : LayerGeneration.TargetOK p P Λ 500 (f z))
    (b : Station) (j : d.Raw b) (hj : x.raw j ∈ D.enabled (store b)) :
    (write x D f).target 1 z b j = D.sample (store b) (f z) (x.raw j) := by
  cases b
  case spec =>
    rw [PacketWriting.Spec.target, one_smul, store, hD.fixed (f z) (f 0)]
    exact ite_eq_left hj

  obtain ⟨g, hg⟩ := hD.affine .data
  have diff (w) (hw : LayerGeneration.TargetOK p P Λ 500 (f w)) :
      g.linear (f w) (x.raw j) =
      D.sample .data (f w) (x.raw j) - D.sample .data (f 0) (x.raw j) := by
    rw [hg _ hw, hg _ (hf _ (by simp))]
    have e := congrFun (g.linearMap_vsub (f w) (f 0)) (x.raw j)
    rw [show f w -ᵥ f 0 = f w by rw [vsub_eq_sub, map_zero, sub_zero]] at e
    exact e
  rw [PacketWriting.Spec.target, one_smul, ← eq_sub_iff_add_eq', show (write x D f).sample .ord j =
    D.sample .data (f 0) (x.raw j) from ite_eq_left hj, store, ← diff _ hz]
  have expand : z = ∑ l, z l • unit l := by
    simpa only [unit, ← Pi.single_smul, smul_eq_mul, mul_one] using
      (Finset.univ_sum_single z).symm
  conv_rhs => rw [expand, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, map_smul, Pi.smul_apply, diff _ (hf _ (by simp [unit, Pi.norm_single]))]
  exact congrArg (z l • ·) (ite_eq_left hj)

lemma costs [x.Tuned] (h : Linked x p) : (write x D f).Ok x := by
  let := x.p
  have hf0 := hf 0 (by simp)
  have hr : p.Rf = x.big 870 := h.at_180000
  have hpos : ‖(0 : R3)‖ ≤ x.Eo ^ (0.000001 : ℝ) := by rw [norm_zero]; weave
  constructor
  · intro b j
    simp only [write]
    split
    · exact (hD.bound _ _ hf0 _ ‹_›).trans (by rw [hr]; weave)
    · exact hpos
  · intro j l
    simp only [write]
    split
    next hj =>
      have hfl := hf (unit l) (by simp [unit, Pi.norm_single])
      exact (norm_sub_le ..).trans ((add_le_add (hD.bound _ _ hfl _ hj)
        (hD.bound _ _ hf0 _ hj)).trans (by rw [hr]; weave))
    · exact hpos

lemma accept [x.Tuned] (h : Linked x p) (hd : x.Pins d)
    {z M} (hl : R.Load x (write x D f) z M)
    (hz : LayerGeneration.TargetOK p P Λ 500 (f z)) : D.Reads p x.L (f z) M := by
  obtain ⟨c, hc, hr⟩ := hl.reads
  constructor
  · intro b y hy
    obtain ⟨b, rfl⟩ := stored b
    obtain ⟨j, rfl⟩ := raw_site h hd b (hD.sub _ hy)
    rw [h.pitch, h.length, h.temp, h.strength]
    intro u hu
    refine (hr.size b j ((live x D f b j).mpr hy) u hu).trans ?_
    rw [← mul_assoc]
    have hp : 0 < x.strength b := lt_of_lt_of_le (by weave) (x.strength_min b)
    gcongr
    exact (mul_le_mul_of_nonneg_right hc (by cases b <;> weave)).trans (by cases b <;> weave)
  · intro b y hy
    obtain ⟨b, rfl⟩ := stored b
    obtain ⟨j, rfl⟩ := raw_site h hd b (hD.sub _ hy)
    rw [h.pitch, h.temp, h.strength, ← target_eq hD hf hz b j hy]
    refine (hr.mean b j ((live x D f b j).mpr hy)).trans ?_
    exact (mul_le_mul_of_nonneg_right hc (by cases b <;> weave)).trans (by cases b <;> weave)
  · intro y hy hz
    refine (hl.quiet y (fun hs => hz ?_)).trans ?_
    · obtain ⟨b, j, hj, hk⟩ := hs hy
      exact ⟨_, _, (live ..).mp hj, by rw [h.pitch]; exact hk⟩
    · let := x.p
      rw [p.bond_eq, show p.tierBudget 20000 = x.e 300 from h.at_20000, ← Real.exp_neg]
      weave

end

/-- Request a design, write its coefficients into the script,
and verify acceptance. -/
lemma plan {P : LayerGeneration.Plan} {Λ : Carriers} {f : (d.Z → ℝ) →ₗ[ℝ] Target}
    [x.Tuned] (h : Linked x p) (hd : x.Pins d)
    (hp : P.Ready p 500) (hl : LayerGeneration.Palette p Λ)
    (hf : ∀ z, ‖z‖ ≤ x.big 857 → LayerGeneration.TargetOK p P Λ 500 (f z)) :
    ∃ s, R.Armed x s p P Λ f ∧ s.Ok x := by
  obtain ⟨D, hD⟩ := hp.prepare _ hl
  have hf' z (hz : ‖z‖ ≤ 1) := hf z (hz.trans (by weave))
  exact ⟨_, ⟨D, accept hD.1 hf' h hd, hD⟩, costs hD.1 hf' h⟩

end Seal

open FourierSynthesis

public theorem issue :
    WStep (Width.Sized Root.TunedTable Cache.Pins Premiere.OK Machine.OK)
      (Script Screens Script.Credited : Script.Ready) := by
  filter_upwards
  intros
  let (d : Dim) : Nonempty (PacketWriting.Spec d) := ⟨⟨fun _ _ => false, fun _ => 0, 0⟩⟩
  have h : Ev i, ∃ s : PacketWriting.Spec (Width.table i),
      R.Armed (Root.system i) s (Cache.p i) (Premiere.program i)
        (Machine.spectrum i) (Machine.target i) ∧ s.Ok (Root.system i) := by
    filter_upwards [Width.Sized.pins, Root.TunedTable.tuned,
      Cache.Pins.has, Premiere.OK.ready,
      Machine.OK.palette, Machine.OK.works] with i hd ht h hp hl hf
    exact Seal.plan h hd hp hl hf
  obtain ⟨s, hs⟩ := holds_exists_dep.mp h
  let script : Script := ⟨s⟩
  let screens : Screens := ⟨fun i => (s i).zone (Root.system i)⟩
  exact ⟨script, screens, ⟨fun _ => rfl, hs.mono (fun _ h => h.2)⟩,
    ⟨hs.mono (fun _ h => h.1)⟩⟩

/-! ## Quiet outside the support -/

open PhysicalCascade

public theorem latent :
    WStep (HarmonicTransfer.FarApart Classic Script.Credited Width.Sized) (: Lilt.Latent) := by
  filter_upwards
  intros
  constructor
  filter_upwards [eventually_funded, Classic.good, Width.Sized.pins] with i hi stamp pins
  intro M y hy hc
  refine (M.quiet y ?_).2
  rw [Script.Credited.zone]
  intro hs
  obtain ⟨b, j, _, hz⟩ := hs (fun k => by rw [PiLp.zero_apply, sub_zero]; exact abs_le.mp (hy k))
  let x := Root.system i
  have hnorm : ‖y‖ ≤ dRad i := by
    have h : ‖y - x.raw j‖ ≤ 3 * (0.49 * x.mesh b) := norm_le_three_mul _ fun k => (hz k).le
    refine (norm_le_norm_sub_add y (x.raw j)).trans ?_
    have raw := x.raw_dist pins b j
    rw [dist_eq_norm] at raw
    have h' := (norm_le_norm_sub_add (x.raw j) (x.center b)).trans
      (add_le_add raw (x.center_le b))
    refine (add_le_add h h').trans ?_
    cases b <;> bank []
  have hw : 0.18 ∈ wakes i := ⟨by norm_num, (R.life_lt i).le⟩
  have here : 1 ≤ D i 0.18 y := by
    rw [stamp.rounds hw (le_add_of_le_of_nonneg (by norm_num) (by bank))]
    exact halo_one (scalePower_pos ..) hnorm
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0.42) (here.trans hc)

end StableCascade.Activation

end

end OAI.MathematicalPhysics.NavierStokes

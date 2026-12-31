module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonMatchEnvelope
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstBranch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pour.CalcComplexChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PulseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

/-!
# Real-linear operators on complex pairs; beam linearity

For a fixed stage, beam is real-linear in the message (with
regularity for the word formula). And messages of class `Put` have
that regularity. We often need to manipulate the real-imaginary
pairs (twice-real for the physical fields). For estimates via symbol
and Fourier calculus, we also use the complex-linear structure
(`chord` for arrays of complex numbers).

Used for slow cusp decomposition (`Shelf`), variation and CP.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pour

set_option autoImplicit false

public section
noncomputable section

open ER Source Ep.Stitch Set Function
open Ep (cfg rates)
open scoped Accelerate

/-! ## Messages and beams -/

theorem realPair_apply {ι : Type} (f : ι → ℂ) : realPair f = pairCLM f := rfl

/-- Regularity needed by the word formula. -/
@[expose] def Clear [Epoch] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X 3 → E) : Prop :=
  ∀ n : Node cfg, COn (n.word.need cfg) f univ

variable [Epoch]

namespace Clear
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : X 3 → E}

theorem zero : Clear (0 : X 3 → E) :=
  fun _ _ _ => CAt.const 0

theorem add (hf : Clear f) (hg : Clear g) : Clear (f + g) :=
  fun n x hx => (hf n x hx).add (hg n x hx)

theorem clm (hf : Clear f) (L : E →L[ℝ] F) : Clear (L ∘ f) :=
  fun n x hx => (hf n x hx).clm L

theorem smul (hf : Clear f) (r : ℝ) : Clear (r • f) :=
  hf.clm (r • ContinuousLinearMap.id ℝ E)

theorem sum {ι : Type} {S : Finset ι} {f : ι → X 3 → E}
    (h : ∀ i ∈ S, Clear (f i)) :
    Clear (∑ i ∈ S, f i) :=
  Finset.sum_induction f Clear (fun _ _ => add) zero h

end Clear

section
variable {f g : Profile} {ax : Ten ℝ} {s : Slots cfg} {t : ℝ} {x : X 3}

theorem shell_add (hf : Clear f) (hg : Clear g) :
    Source.shell ax s rates (f + g) t x =
      Source.shell ax s rates f t x + Source.shell ax s rates g t x := by
  simp only [Source.shell, singular, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pulse_add (hf n) (hg n), Pi.add_apply, add_smul]

theorem shell_smul (hf : Clear f) (r : ℝ) :
    Source.shell ax s rates (r • f) t x = r • Source.shell ax s rates f t x := by
  simp only [Source.shell, singular, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pulse_smul (hf n), Pi.smul_apply, smul_assoc]

theorem shell_sum {ι : Type} {S : Finset ι} {f : ι → Profile}
    (hf : ∀ i ∈ S, Clear (f i)) :
    Source.shell ax s rates (∑ i ∈ S, f i) t x = ∑ i ∈ S, Source.shell ax s rates (f i) t x :=
  map_sum_on Clear (fun g => Source.shell ax s rates g t x) Clear.add Clear.zero shell_add hf

end

section
variable {S : Stage} {c : ℝ} {x : X 4}

theorem cast_zero : S.cast c 0 x = 0 := by
  simp [Stage.cast, Stage.casing, shell_zero]

theorem cast_add {f g : Profile} (hf : Clear f) (hg : Clear g) :
    S.cast c (f + g) x = S.cast c f x + S.cast c g x := by
  simp [Stage.cast, Stage.casing, shell_add hf hg, smul_add]

theorem cast_smul {f : Profile} (hf : Clear f) (r : ℝ) :
    S.cast c (r • f) x = r • S.cast c f x := by
  simp only [Stage.cast, comp_apply, Stage.casing, shell_smul hf]
  rw [smul_comm _ r]

variable {f g : CMsg}

theorem re_beam : reCLM (S.beam c f x) = S.cast c (reCLM ∘ f) x := rfl

theorem im_beam : imCLM (S.beam c f x) = S.cast c (imCLM ∘ f) x := rfl

theorem pair_beam (hf : Clear f) :
    pairCLM (S.beam c f x) = S.cast c (pairCLM ∘ f) x :=
  (cast_smul (hf.clm reCLM) 2).symm

theorem beam_zero : S.beam c 0 x = 0 := by
  apply split
  · rw [re_beam, map_zero]
    exact cast_zero
  · rw [im_beam, map_zero]
    exact cast_zero

theorem beam_add (hf : Clear f) (hg : Clear g) :
    S.beam c (f + g) x = S.beam c f x + S.beam c g x := by
  apply split
  · rw [map_add, re_beam, re_beam, re_beam]
    exact cast_add (hf.clm reCLM) (hg.clm reCLM)
  · rw [map_add, im_beam, im_beam, im_beam]
    exact cast_add (hf.clm imCLM) (hg.clm imCLM)

theorem beam_smul (hf : Clear f) (r : ℝ) :
    S.beam c (r • f) x = r • S.beam c f x := by
  have e (A : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℝ)) : A ∘ (r • f) = r • (A ∘ f) :=
    funext fun y => A.map_smul r (f y)
  apply split
  · rw [map_smul, re_beam, re_beam, e, cast_smul (hf.clm reCLM)]
  · rw [map_smul, im_beam, im_beam, e, cast_smul (hf.clm imCLM)]

end

variable [Ladder] {p : ℋ Parcel} {f : ℋ CMsg} {a : ℋ ℝ}

theorem put_tone (hp : Shape p) (hf : Put p f a) (x : ℋ (X 3)) :
    Ep.K.g.Sym ⊤ f x (fun _ => p.tone) a := by
  by_cases hx : Ev (x ∈ p.cage)
  · refine hf.packed.sym hp ?_
    evt [hp.cage_box, hx] with h hx
    exact interior_subset (h hx)
  · refine Gauge.Sym.zero.congr ?_
    evt [Ev.not_iff.mpr hx, hf.caged] with hx h
    exact notMem_tsupport_iff_eventuallyEq.mp (fun he => hx (closure_minimal h p.closed_cage he))

theorem put_clear (hp : Shape p) (hf : Put p f a) : Ev (Clear f) := by
  apply Ev.forall_finite.mpr
  intro n
  apply Ev.forall_iff.mpr
  intro x
  evt [(put_tone hp hf x).uc (n.word.need cfg) le_top] with hr
  exact fun _ => hr

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pour

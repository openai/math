module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Folds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Mask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Pair.Visible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.FastPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Density
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Scan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RapidBoundsCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.RapidBounds.RapidBounds

/-!
# Endpoint of the folding estimates

Realization/fold of a strict recurrence and results at acyclic points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Depth BSD.P3.Vol BSD.P3.Paired BSD.P3.Dyad

namespace BSD.P4.Fold

variable {P : Probe} [P.Saturated]

section
variable {𝕜 : Type} [RCLike 𝕜]
  (Q : Pair (EntCat (Ban 𝕜 P)) ℤ) (s : Speed)

open Classical in
def realizedBlocks : Blocks (fun n => stage (Q.R n)) :=
  if h : Q.Visible (fun _ => s) then h.blocks else .basic _

/-- Realization of the lanes at one speed (basic fallback if not visible). -/
@[instance_reducible]
def realize : Pair (Entire (Ban 𝕜 P)) ℤ where
  R n := stage (Q.R n)
  blocks := realizedBlocks Q s
  isDiff := by
    rw [realizedBlocks]
    split
    next h => exact h.isDiff
    next => exact Blocks.basic_isDiff _

/-- Parity-folded complex, evaluated at the endpoint of interest. -/
abbrev terminal (z : 𝕜) : Pair (Ban 𝕜 P) (ZMod 2) :=
  (foldPair (realize Q s)).map (Entire.eval z)

/-- Static lanes underlying the stack. -/
abbrev shadow : ℤ → PropCat (Ban 𝕜 P) :=
  fun n => (Q.R n).seq.base.prop

theorem terminal_R (z : 𝕜) : (terminal Q s z).R = stacked (shadow Q) := rfl

variable {Q}

theorem realize_blocks (h : Q.Visible (fun _ => s)) :
    (realize Q s).blocks = h.blocks := _root_.dite_eq_left h

theorem pair_eq_realize (h : Q.Visible (fun _ => s)) :
    h.pair = realize Q s := by
  have e := realize_blocks s h
  unfold realize Pair.Visible.pair
  congr
  exact e.symm

theorem LaneRapid.fastPair {L : Pair (Entire (Ban 𝕜 P)) ℤ}
    {D : DeckPile (baseSeq L.R)} (h : LaneRapid L D) (z : 𝕜) :
    FastPair ((foldPair L).map (Entire.eval z)) := by
  intro t i
  rw [Pair.map_blocks]
  have hf := (h.fold_strong t i).rapid ‖z‖
  have hf' : Fast ((Entire.eval z).map
      (((foldPair L).blocks - Blocks.basic _).get t i)) :=
    hf.fast ⟨z,le_rfl⟩
  rw [← Blocks.map_get] at hf'
  simpa using hf'

namespace Swift

variable (h : Swift Ban.rank Q) (s : Speed)
include h

theorem visible : Q.Visible (fun _ => s) := by
  obtain ⟨_,ha,hf⟩ := h.runs
  exact Pair.Visible.of_pos h.nonneg
    (fun t n => ⟨_,ha,(hf t).delayed _ n⟩) s

theorem pair_eq : (h.visible s).pair = realize Q s :=
  pair_eq_realize s (h.visible s)

theorem acts (t : Tag) (n : ℤ) :
    Acts (Q.blocks.get t n) s s ((realize Q s).blocks.get t n) := by
  rw [realize_blocks s (h.visible s)]
  exact (h.visible s).acts_blocks t n

theorem acts_sub (t : Tag) (n : ℤ) :
    Acts ((Q.blocks - Blocks.basic _).get t n) s s
      (((realize Q s).blocks - Blocks.basic _).get t n) := by
  erw [realize_blocks s (h.visible s), (h.visible s).blocks_sub_get]
  exact ((h.visible s) t n).acts

theorem laneRapid : LaneRapid (realize Q s) (depthPile h.thin) := by
  obtain ⟨_,ha,hf⟩ := h.runs
  intro t
  exact ((hf t).decay h.nonneg (fun _ => h.nonneg _) ha s).laneEntire
    (.tag t) h.thin (.const _ _) (fun n => (h.acts_sub s t n).emits)

theorem steps (z : 𝕜) :
    Steps (pπ (baseSeq (realize Q s).R))
      ((realize Q s).map (Entire.eval z)).blocks (terminal Q s z).blocks :=
  (h.laneRapid s).steps_eval z

/-- The folded blocks realize the static lanes evaluated at `z`. -/
theorem folds (z : 𝕜) (t : Tag) :
    Folds (shadow Q) (shadow Q) s s (.tag t)
      (fun n => (EntCat.eval z).map (Q.blocks.get t n)) ((terminal Q s z).blocks.get t) := by
  refine ⟨_, ?_, (h.steps s z).get t⟩
  intro n
  rw [Pair.map_blocks,Blocks.map_get]
  exact (h.acts s t n).emits.eval ((realize Q s).blocks.get t n).isEntire z

theorem folds_head (t : Tag) :
    Folds (shadow Q) (shadow Q) s s (.tag t)
      (fun n => (EntCat.head _).map (Q.blocks.get t n)) ((terminal Q s 0).blocks.get t) :=
  (h.folds s 0 t).congr (fun _ => MatSystem.hom_ext (Mat.eval_zero _)) (fun _ => rfl)

theorem fastPair (z : 𝕜) : FastPair (terminal Q s z) :=
  (h.laneRapid s).fastPair z

end Swift

end

open BSD.P3.Jensen BSD.P3.Potential
open scoped Topology

namespace Strict

variable {Q : Pair (EntCat (Ban ℂ P)) ℤ} (h : Strict Ban.rank Q) (s : Speed)
include h

theorem pairBounds : ∃ b, PairBounds (realize Q s) (depthPile h.thin) b := by
  refine PairBounds.of_exists (h.laneRapid s) (fun t => ?_)
  exact (h.east t).laneStrong (.tag t) h.nonneg h.nonneg h.thin
    (fun n => (h.acts_sub s t n).emits)

theorem rapidBounds : RapidBounds (realize Q s) := by
  obtain ⟨b,hb⟩ := h.pairBounds s
  exact hb.rapidBounds

/-- Potential hypotheses for the realized lane pivots. -/
theorem sector : Sector (realize Q s).blocks.p := by
  exact (h.rapidBounds s).sector

/-- The potential of the lanes has ap-limit at an acyclic endpoint,
given by the dyadic torsion of the evaluated fold. -/
theorem pot_ap {z : ℂ} (ha : Acyclic (terminal Q s z)) :
    Filter.Tendsto (pot (realize Q s).blocks.p) (ap z) (𝓝 (τ (terminal Q s z))) := by
  exact (h.rapidBounds s).pot_ap ha

end Strict

open MeasureTheory

/-- Collected normalization outputs for users of the potential series. -/
structure SeriesSummary (A : Pair (Entire (Ban ℂ P)) ℤ) : Prop where
  subharmonic (j) : Subharmonic (ld (A.blocks.p j))
  majorant : Normalized (fun z => (absSum A.blocks.p z).toReal)
  converges : ∃ u, Subharmonic u ∧ (∀ᵐ z ∂volume, u z ≠ ⊥) ∧
    ∀ z, u z ≠ ⊥ → P3.Jensen.Regular A.blocks.p z
  normalized : Normalized (pot A.blocks.p)
  precise {z} (hz : P3.Jensen.Regular A.blocks.p z) :
    Filter.Tendsto (pot A.blocks.p) (ap z) (𝓝 (pot A.blocks.p z))

theorem RapidBounds.summary {A : Pair (Entire (Ban ℂ P)) ℤ} (h : RapidBounds A) :
    SeriesSummary A := by
    have w := h.hyp.bounds
    exact ⟨w.subharmonic_entire, w.majorant_entire, w.copolar_entire, w.normalized_entire, h.precise⟩

end BSD.P4.Fold

end OAI.NumberTheory.BirchSwinnertonDyer

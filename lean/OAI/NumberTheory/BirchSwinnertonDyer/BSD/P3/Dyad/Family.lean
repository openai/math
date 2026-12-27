module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.FastPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Interval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.BinSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Flip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient

/-!
# Families of paired complexes: uniform rapidity and filling
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Dyad
open Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

open Paired Paired.Blocks

variable {I : Type*} [AddCommGroup I] [One I]

/-- The differential using product balls. -/
def differential (X : Pair (Ban 𝕜 P) I) := X.blocks.d (Ban.sums X.R)

/-- Uniform rapidity of deviations. -/
def RapidPair {J : Type*} (X : J → Pair (Ban 𝕜 P) I) : Prop :=
  ∀ t i, Rapid (fun j => ((X j).blocks - basic (X j).R).get t i)

/-- Filling costs (product balls) decay uniformly in the index. -/
def TightFill {J : Type*} (X : J → Pair (Ban 𝕜 P) I) : Prop :=
  ∀ (i : I) (ε : ℝ≥0∞), 0 < ε → ∃ t : ℝ, ∀ j,
    fill (differential (X j) i) (differential (X j) (i+1)) t ≤ ε

variable {J J' : Type*} {X : J → Pair (Ban 𝕜 P) I}

theorem RapidPair.reindex (h : RapidPair X) (u : J' → J) : RapidPair (X ∘ u) :=
  fun t i => (h t i).reindex _

omit [P.Saturated] in
theorem TightFill.reindex (h : TightFill X) (u : J' → J) : TightFill (X ∘ u) :=
  fun _ _ hε => (h _ _ hε).imp fun _ ht j => ht (u j)

theorem RapidPair.fastPair (h : RapidPair X) (j : J) : FastPair (X j) :=
  fun t i => (h t i).fast j


theorem FastPair.rapidPair {W : Pair (Ban 𝕜 P) I} (h : FastPair W) :
    RapidPair (fun _ : J => W) :=
  fun t i => (h t i).rapid

omit [P.Saturated] in
theorem differential_real (W : Pair (Ban 𝕜 P) I) (i : I) :
    differential (W.map (Ban.forgetReal 𝕜 P)) i = (differential W i).real :=
  (W.blocks.map_d (Ban.forgetReal 𝕜 P) (Ban.sums W.R) i).symm

theorem RapidPair.real (h : RapidPair X) :
    RapidPair (fun j => (X j).map (Ban.forgetReal 𝕜 P)) := by
  intro t i
  have := (h t i).real
  cases t <;> exact this

omit [P.Saturated] in
theorem TightFill.real (h : TightFill X) :
    TightFill (fun j => (X j).map (Ban.forgetReal 𝕜 P)) := by
  simp only [TightFill, differential_real]
  exact h


section

variable (W : Pair (Ban 𝕜 P) I)

omit [P.Saturated] in
theorem differential_sq (i : I) :
    differential W i ≫ differential W (i+1) = 0 :=
  W.isDiff.d_sq (Ban.sums W.R) i

omit [P.Saturated] in
theorem differential_hom_sq (i : I) :
    (differential W i).hom ≫ (differential W (i+1)).hom = 0 :=
  congrArg Ban.Hom.hom (differential_sq W i)

omit [P.Saturated] in
theorem acyclic_iff_differential :
    Acyclic W ↔ ∀ i, (ShortComplex.mk _ _ (differential_hom_sq W i)).Exact := by
  let F := Ban.forget 𝕜 P
  let s : Sums (W.map F).R := fun i => (Ban.sums W.R i).image F
  refine (homological_acyclic_iso ((W.map F).changeSums (std _) s)).trans ?_
  rw [Pair.acyclic_iff]
  have e (i : I) : (W.map F).blocks.d s i = (differential W i).hom :=
    (W.blocks.map_d F (Ban.sums W.R) i).symm
  simp only [e]

theorem acyclic_iff_fill :
    Acyclic W ↔ ∀ i, Tendsto (fill (differential W i) (differential W (i+1))) atTop (𝓝 0) := by
  exact (acyclic_iff_differential W).trans (forall_congr' fun _ => ⟨exact_fill_tendsto _ _, Det.exact_of_tendsto_fill _⟩)

end


theorem Acyclic.tightFill {W : Pair (Ban 𝕜 P) I} (h : Acyclic W) :
    TightFill (fun _ : J => W) := by
  intro i ε hε
  obtain ⟨t, ht⟩ := (((acyclic_iff_fill W).mp h i).eventually (ge_mem_nhds hε)).exists
  exact ⟨t, fun _ => ht⟩

open Probe Probe.RAb.Part in
theorem TightFill.acyclic (h : TightFill X) (j : J) : Acyclic (X j) := by
  rw [acyclic_iff_fill]
  intro i
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨t,ht⟩ := h i ε hε
  filter_upwards [eventually_ge_atTop t] with s hs
  refine le_trans ?_ (ht j)
  exact h_mono le_rfl (image_mono _ ((Ban.sums (X j).R i).pt.gauge.ball_mono (Real.exp_le_exp.mpr hs)))

end BSD.P3.Dyad

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.PointedLimit

/-!
# Dependent ultrafilter sums

Product-indexing convention for iterated ultralimits, with the first
coordinate outermost. Eventuality on `uSum` agrees definitionally with
iterated eventuality. Here `UL.Free` means countable incompleteness as
in the import.
-/

@[expose] public section

open Filter
open scoped Topology
open OAI.NumberTheory.Transcendence.Schanuel.CAT

namespace OAI.NumberTheory.BSD

variable {I : Type*} {J : I → Type*}

/-- Dependent sum of ultrafilters. -/
def uSum (u : Ultrafilter I) (v : ∀ i, Ultrafilter (J i)) : Ultrafilter (Σ i, J i) :=
  u.bind fun i => (v i).map (Sigma.mk i)

variable {u : Ultrafilter I} {v : ∀ i, Ultrafilter (J i)}

lemma eventually_uSum {p : (Σ i, J i) → Prop} :
    (∀ᶠ x in (uSum u v : Filter _), p x) ↔
      ∀ᶠ i in (u : Filter _), ∀ᶠ j in (v i : Filter _), p ⟨i, j⟩ :=
  Iff.rfl

lemma tendsto_uSum_fst : Tendsto (@Sigma.fst I J) (uSum u v) u := by
  intro s hs
  exact eventually_uSum.mpr
    (Eventually.mono hs fun _ hi => Eventually.of_forall fun _ => hi)

instance [UL.Free u] : UL.Free (uSum u v) where
  exists_tendsto := by
    obtain ⟨n, hn⟩ := UL.Free.exists_tendsto (U := u)
    exact ⟨_, hn.comp tendsto_uSum_fst⟩

variable {X : Type*} [TopologicalSpace X]

lemma tendsto_uSum {f : (Σ i, J i) → X} {g : I → X} {x : X}
    (hf : ∀ᶠ i in (u : Filter _), Tendsto (fun j => f ⟨i, j⟩) (v i) (𝓝 (g i)))
    (hg : Tendsto g u (𝓝 x)) :
    Tendsto f (uSum u v) (𝓝 x) := by
  intro s hs
  apply eventually_uSum.mpr
  filter_upwards [hf, hg.eventually (eventually_eventually_nhds.mpr hs)] with i hi hi'
  exact hi hi'

lemma tendsto_uSum_iff [RegularSpace X] {f : (Σ i, J i) → X} {g : I → X} {x : X}
    (hf : ∀ᶠ i in (u : Filter _), Tendsto (fun j => f ⟨i, j⟩) (v i) (𝓝 (g i))) :
    Tendsto f (uSum u v) (𝓝 x) ↔ Tendsto g u (𝓝 x) := by
  refine ⟨fun h s hs => ?_, tendsto_uSum hf⟩
  obtain ⟨t, ht, ht', hts⟩ := exists_mem_nhds_isClosed_subset hs
  change ∀ᶠ i in (u : Filter _), g i ∈ s
  filter_upwards [hf, eventually_uSum.mp (h.eventually (eventually_mem_set.mpr ht))]
    with i hi hi'
  exact hts (ht'.mem_of_tendsto hi hi')

end OAI.NumberTheory.BSD

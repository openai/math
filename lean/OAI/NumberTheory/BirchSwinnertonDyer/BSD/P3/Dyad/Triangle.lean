module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.FastPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Exact
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Paired complexes: triangular exactness and fast diagonal
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Dyad
open Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

open Paired

variable {I : Type*} [AddCommGroup I] [One I]
    {X Y Z : Pair (Ban 𝕜 P) I}
    (s : ∀ i, SumFrame (X.R i) (Z.R i) (Y.R i))
    (hs : Paired.Inter X.blocks Y.blocks (fun i => (s i).inl))
    (ht : Paired.Inter Y.blocks Z.blocks (fun i => (s i).snd))

include hs ht in
private theorem exact_triangle :
    (Acyclic X → Acyclic Z → Acyclic Y) ∧
    (Acyclic Y → (Acyclic X ↔ Acyclic Z)) := by
  let F := Ban.forget 𝕜 P
  let f : X ⟶ Y := ⟨_,hs⟩
  let g : Y ⟶ Z := ⟨_,ht⟩
  let S := (ShortComplex.mk f g (Pair.hom_ext (fun i => (s i).inl_snd))).map (Pair.mapFunctor I F)
  have h : S.ShortExact := by
    rw [Pair.shortExact_iff]
    intro i
    let t := (s i).bin.image F
    exact ShortComplex.Splitting.shortExact
      ⟨t.fst, t.inr, t.inl_fst, t.inr_snd, t.total⟩
  have := h.mono_f
  have := h.epi_g
  have h' := h.map (Pair.complexFunctor P.RAb I)
  refine ⟨h'.acyclic_X₂, fun hy =>
    ⟨fun hx => h'.acyclic_X₃ ?_, fun hz => h'.acyclic_X₁ ?_⟩⟩
  · exact ⟨fun i => (quasiIsoAt_iff_exactAt _ i (hx i)).mpr (hy i)⟩
  · exact ⟨fun i => (quasiIsoAt_iff_exactAt _ i (hy i)).mpr (hz i)⟩



include hs ht in
theorem acyclic_triangular (hx : Acyclic X) (hz : Acyclic Z) : Acyclic Y :=
  (exact_triangle s hs ht).1 hx hz

include hs ht in
theorem acyclic_triangular_iff (hy : Acyclic Y) : Acyclic X ↔ Acyclic Z :=
  (exact_triangle s hs ht).2 hy

include hs in
theorem fastPair_fst [P.Saturated] (hy : FastPair Y) : FastPair X :=
  hy.of_split_mono ⟨_, hs⟩ (fun i => (s i).fst) (fun i => (s i).inl_fst)

include ht in
theorem fastPair_snd [P.Saturated] (hy : FastPair Y) : FastPair Z :=
  hy.of_split_epi ⟨_, ht⟩ (fun i => (s i).inr) (fun i => (s i).inr_snd)

end BSD.P3.Dyad

end OAI.NumberTheory.BirchSwinnertonDyer

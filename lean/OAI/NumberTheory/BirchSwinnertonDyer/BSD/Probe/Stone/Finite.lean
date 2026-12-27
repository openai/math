module

public import Mathlib.Topology.LocallyConstant.Basic

/-!
## Finite dependence for labels

A label determined by observations on a compact space is a function of finitely many.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {A : Type*} {ι : Type*}
variable {B : ι → Type*}

omit [CompactSpace X] in
private lemma clopen_ne {A : Type*} (x : LocallyConstant X A) :
    IsClopen {u : X × X | x u.1 ≠ x u.2} := by
  have h :=
    (x.isLocallyConstant.comp_continuous (continuous_fst (Y := X))).prodMk
      (x.isLocallyConstant.comp_continuous continuous_snd)
  let s := {a : A × A | a.1 ≠ a.2}
  exact ⟨⟨h sᶜ⟩, h s⟩

lemma finite_depends (g : ∀ i, LocallyConstant X (B i)) (x : LocallyConstant X A)
    (dep : ∀ u v, (∀ i, g i u = g i v) → x u = x v) :
    ∃ s : Finset ι, ∀ u v, (∀ i ∈ s, g i u = g i v) → x u = x v := by
  let U (i : ι) := {u : X × X | g i u.1 ≠ g i u.2}
  have h : {u : X × X | x u.1 ≠ x u.2} ⊆ ⋃ i, U i := by
    rintro ⟨u, v⟩ (hne : x u ≠ x v)
    rw [Set.mem_iUnion]
    exact not_forall.mp (mt (dep u v) hne)
  obtain ⟨s, hs⟩ := (clopen_ne x).isClosed.isCompact.elim_finite_subcover U
    (fun i => (clopen_ne (g i)).isOpen) h
  refine ⟨s, fun u v huv => ?_⟩
  by_contra hne
  obtain ⟨i, hi, hne'⟩ := Set.mem_iUnion₂.mp (hs (a := (u, v)) hne)
  exact hne' (huv i hi)

lemma finite_factor [Nonempty X] (g : ∀ i, LocallyConstant X (B i)) (x : LocallyConstant X A)
    (dep : ∀ u v, (∀ i, g i u = g i v) → x u = x v) :
    ∃ (s : Finset ι) (f : (∀ i : s, B i) → A), ∀ u, x u = f (fun i => g i u) := by
  obtain ⟨s, hs⟩ := finite_depends g x dep
  let : Nonempty A := Nonempty.map x inferInstance
  have h : Function.FactorsThrough x (fun u (i : s) => g i u) :=
    fun u v huv => hs u v fun i hi => congrFun huv ⟨i, hi⟩
  obtain ⟨f, hf⟩ := (Function.factorsThrough_iff _).mp h
  exact ⟨s, f, congrFun hf⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone

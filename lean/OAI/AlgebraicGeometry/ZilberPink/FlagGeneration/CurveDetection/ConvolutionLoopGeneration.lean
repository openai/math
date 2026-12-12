module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.RootMonodromy
import OAI.NumberTheory.Transcendence.Curves.PathTopology

/-!
# Two-patch loop generation
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace MiddleConvolution
open Path.Homotopic.Quotient
open Set Filter _root_.Topology
open scoped unitInterval

variable {X : Type} [TopologicalSpace X]

abbrev loop {x : X} (p : Path x x) : FundamentalGroup X x := .mk p

lemma two {u v : Set X} (cover : ∀ x, u ∈ 𝓝 x ∨ v ∈ 𝓝 x)
    {o : X} (ho : o ∈ u ∩ v)
    (conn : ∀ x ∈ u ∩ v, ∃ p : Path o x, range p ⊆ u ∩ v)
    (H : Subgroup (FundamentalGroup X o))
    (left : ∀ p : Path o o, range p ⊆ u → loop p ∈ H)
    (right : ∀ p : Path o o, range p ⊆ v → loop p ∈ H)
    (g : FundamentalGroup X o) : g ∈ H := by
  let ok := fun {x} (s : Set X) (a : Path.Homotopic.Quotient o x) =>
    ∃ p : Path o x, range p ⊆ s ∧ (a.trans (mk p).symm : FundamentalGroup X o) ∈ H
  let good := fun {x} (a : Path.Homotopic.Quotient o x) => (x ∈ u → ok u a) ∧ (x ∈ v → ok v a)
  have prop {x} {a : Path.Homotopic.Quotient o x} {s}
      (lo : ∀ p : Path o o, range p ⊆ s → loop p ∈ H)
      (e : ok s a) (q : Path o x) (hq : range q ⊆ s) :
      (a.trans (mk q).symm : FundamentalGroup X o) ∈ H := by
    obtain ⟨p,hp,h⟩ := e
    have := H.mul_mem (lo (p.trans q.symm) (by rw [Path.trans_range,Path.symm_range]; exact union_subset hp hq)) h
    rw [FundamentalGroup.mul_def] at this
    simpa [loop,trans_assoc] using! this
  have step {x y} {s} (a : Path.Homotopic.Quotient o x)
      (e : x ∈ s → ok s a) (p : Path x y) (hp : range p ⊆ s) :
      y ∈ s ∧ ok s (a.trans (mk p)) := by
    obtain ⟨q,hq,h⟩ := e (hp ⟨_,p.source⟩)
    refine ⟨hp ⟨_,p.target⟩,q.trans p,?_,?_⟩
    · rw [Path.trans_range]; exact union_subset hq hp
    simpa [trans_assoc] using h
  have all := Curves.path_induction (fun _ _ p => ∀ a, good a → good (a.trans p))
    (fun _ _ _ _ _ ih jh a ha => by rw [← trans_assoc]; exact jh _ (ih _ ha)) (by
      intro x
      rcases cover x with k | k
      · refine ⟨u,k,fun _ _ p hp a ha => ?_⟩
        obtain ⟨h,e⟩ := step a ha.1 p hp
        refine ⟨fun _ => e,fun y => ?_⟩
        obtain ⟨q,hq⟩ := conn _ ⟨h,y⟩
        exact ⟨q,hq.trans inter_subset_right,prop left e q (hq.trans inter_subset_left)⟩
      · refine ⟨v,k,fun _ _ p hp a ha => ?_⟩
        obtain ⟨h,e⟩ := step a ha.2 p hp
        refine ⟨fun y => ?_,fun _ => e⟩
        obtain ⟨q,hq⟩ := conn _ ⟨y,h⟩
        exact ⟨q,hq.trans inter_subset_left,prop right e q (hq.trans inter_subset_right)⟩)
  have i (s) (hs : o ∈ s) : ok s (.refl o) :=
    ⟨.refl o, by simpa, by simpa using! H.one_mem⟩
  simpa using! prop left ((all o o g _ ⟨i u,i v⟩).1 ho.1) (.refl o) (by simpa using ho.1)

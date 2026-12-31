module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Render
public import OAI.NumberTheory.Langlands.Permit
import OAI.NumberTheory.Langlands.BlochKato.InkAPI

/-!
# Writing relative slots
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

theorem only_ext {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {B : Surface G} {A : Lab finiteKit} {s t : Script B.D A}
    (hs : s.relOnly = s) (ht : t.relOnly = t) (e : ∀ z, s.rel z = t.rel z) : s = t := by
  rw [← hs, ← ht]
  funext a b
  exact congrArg B.rel (Age.ext (fun z => congrFun (congrFun (e z) a) b))

namespace Screen

variable (T : Screen B S) (i : T.I) {A : Lab finiteKit}

abbrev stencil := B.C.stencil (T.k i)
abbrev pull := B.C.pull (T.k i)

theorem pull_pos {f} (h : 0 ≤ f) : 0 ≤ T.pull i f := fun z => h (T.blur i z)

theorem pull_short {f} (h : Surface.Short f) : Surface.Short (T.pull i f) := by
  obtain ⟨x,y,lt,h⟩ := h
  exact ⟨x,y,lt,fun z => h (T.blur i z)⟩

theorem pull_apart {f g} (h : f ⊓ g = 0) : T.pull i f ⊓ T.pull i g = 0 :=
  Age.ext fun z => congrArg (fun f : Age _ => f (T.blur i z)) h

theorem ink_formula (f) (t : T.Label i → Tone A) :
    T.ink i f t =
      (T.stencil i).relInk (T.surface i) (T.pull i f) (fun g => t g⁻¹) := by
  let P (s : Script (T.surface i).D A) :=
    s.relOnly = s ∧ ∀ z, s.rel z = f (T.blur i z) • t (T.record i z)
  have hp : P ((T.stencil i).relInk (T.surface i) (T.pull i f) (fun g => t g⁻¹)) :=
    ⟨Stencil.relOnly_relInk ..,fun z => Stencil.rel_relInk ..⟩
  have h : P (T.ink i f t) := Classical.epsilon_spec ⟨_,hp⟩
  exact only_ext h.1 hp.1 (fun z => (h.2 z).trans (hp.2 z).symm)

theorem ink_only (f) (t : T.Label i → Tone A) :
    (T.ink i f t).relOnly = T.ink i f t := by
  rw [ink_formula, Stencil.relOnly_relInk]

theorem ink_rel (f) (t : T.Label i → Tone A) (z) :
    (T.ink i f t).rel z = f (T.blur i z) • t (T.record i z) := by
  rw [ink_formula, Stencil.rel_relInk]
  rfl

theorem ink_valid {f} (hf : 0 ≤ f) (sf : Surface.Short f)
    {t : T.Label i → Tone A} (ht : ∀ g, (t g).Good) : (T.ink i f t).Valid := by
  rw [ink_formula]
  exact Stencil.valid_relInk _ _ (T.pull_pos i hf) (T.pull_short i sf) (fun _ => ht _)

variable {J : Type} [Fintype J] (f : J → Age B.C.base.G)
  (t : J → T.Label i → Tone A)

theorem inks_valid (hf : ∀ j, 0 ≤ f j) (sf : ∀ j, Surface.Short (f j))
    (apart : Pairwise (fun j k => f j ⊓ f k = 0)) (ht : ∀ j g, (t j g).Good) :
    (∑ j, T.ink i (f j) (t j)).Valid := by
  simp_rw [T.ink_formula]
  exact Stencil.valid_sum_relInk _ _
    (fun j => T.pull_pos i (hf j)) (fun j => T.pull_short i (sf j))
    (fun _ _ ne => T.pull_apart i (apart ne)) (fun _ _ => ht _ _)

theorem inks_rel (z) :
    (∑ j, T.ink i (f j) (t j)).rel z =
      ∑ j, f j (T.blur i z) • t j (T.record i z) := by
  simp_rw [← T.ink_rel]
  funext a b
  simp [Script.rel]

theorem inks_only :
    (∑ j, T.ink i (f j) (t j)).relOnly = ∑ j, T.ink i (f j) (t j) := by
  calc
    _ = ∑ j, (T.ink i (f j) (t j)).relOnly := by
      funext a b
      simp [Script.relOnly]
    _ = _ := by simp_rw [T.ink_only]

end Screen
end OAI.NumberTheory.Langlands.BlochKato.SR

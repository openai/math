module
public import OAI.NumberTheory.EllipticRank.Oracle.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

namespace Oracle

/-!
## Realizing the oracle by internal forms

'Eventually' we can realize the evaluations for given readers and honor
given tickets (when full). Convenient when combining a few requests.
-/

/-! ### Realizations -/

@[internal] def applyForm (σ : Hy Form) (f : Read) : ℝˢ := ★(σ f)

@[internal] def Normal (σ : Hy Form) := ★(Supports σ (fun _ => True))

def Honors (σ : Hy Form) (t : Worlds) :=
  ★[b := width](Supports σ (fun w => (w.card : ℝ) ≤ b ∧ t ⊆ w))

theorem Honors.mono {σ : Hy Form} {t t' : Worlds}
    (h : Honors σ t') (ss : ★(t ⊆ t')) : Honors σ t := by
  unfold Honors at *
  standardize with h ss
  exact h.mono (fun _ p => ⟨p.1,ss.trans p.2⟩)

namespace Observer
variable {full : Prop} (ω : Observer full) {I : Obj}

def Realizes (σ : Hy Form) (s : Hy (Finset Reader)) (t : Worlds) :=
  Normal σ ∧ (full → Honors σ t) ∧
  ∀ f : Read, ★(f ∈ s) → ω.eval f = applyForm σ f

theorem Realizes.mono {σ : Hy Form} {s s' : Hy (Finset Reader)} {t t' : Worlds}
    (h : ω.Realizes σ s' t') (ss : ★(s ⊆ s')) (st : ★(t ⊆ t')) : ω.Realizes σ s t := by
  refine ⟨h.1,fun g => (h.2.1 g).mono st,fun f hf => h.2.2 f ?_⟩
  standardize with ss hf
  exact ss hf

def realizations : Filter (Hy Form) where
  sets := {p | ∃ s t, Fits s ∧ Fits t ∧ ∀ σ, ω.Realizes σ s t → p σ}
  univ_sets := ⟨_,_,fits_empty,fits_empty,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨s,t,hs,ht,h⟩ ss
    exact ⟨s,t,hs,ht,fun σ r => ss (h σ r)⟩
  inter_sets := by
    classical
    rintro _ _ ⟨s,t,hs,ht,h⟩ ⟨s',t',hs',ht',h'⟩
    refine ⟨_,_,hs.union hs', ht.union ht', fun σ r =>
      ⟨h σ (r.mono ω ?_ ?_), h' σ (r.mono ω ?_ ?_)⟩⟩
    all_goals standardize; simp

instance : ω.realizations.NeBot := by
  constructor
  intro g
  have : (∅ : Set _) ∈ ω.realizations := by rw [g]; simp
  obtain ⟨s,t,hs,ht,h⟩ := this
  obtain ⟨σ,r⟩ := ω.realize s t hs ht
  exact h σ r

open Filter

theorem normal : ∀ᶠ σ in ω.realizations, Normal σ :=
  ⟨_,_,fits_empty,fits_empty,fun _ r => r.1⟩

theorem honors (h : full) {t : Worlds} (ht : Fits t) : ∀ᶠ σ in ω.realizations, Honors σ t :=
  ⟨_,t,fits_empty,ht,fun _ r => r.2.1 h⟩

/-- Eventual realization for a reader. -/
theorem see (f : Read) : ∀ᶠ σ in ω.realizations, ω.eval f = applyForm σ f :=
  ⟨_,_,fits_singleton (★(f) : Hy Reader),fits_empty,fun _ r => r.2.2 f (by standardize; simp)⟩

/-- Eventual realization for a Testable list of readers. -/
theorem seeAll [Testable I] (f : I ⟶ᵢ Read) :
    ∀ᶠ σ in ω.realizations, ∀ i, ω.eval (f i) = applyForm σ (f i) := by
  obtain ⟨s,hs,h⟩ := fits_range (★(f) : I ⟶ᵢ fixed Reader)
  refine ⟨s,_,hs,fits_empty,fun _ r i => r.2.2 _ ?_⟩
  standardize with h
  exact (h _).mpr ⟨i,rfl⟩

@[legal] theorem legal_eval : Legal ω.eval := by
  legal_intro I f hf
  obtain ⟨f,rfl⟩ := hf.internal
  obtain ⟨σ,hσ⟩ := (ω.seeAll f).exists
  rw [funext hσ]
  legal

end Observer
end Oracle
end OAI.NumberTheory.RankCircuits.NSA

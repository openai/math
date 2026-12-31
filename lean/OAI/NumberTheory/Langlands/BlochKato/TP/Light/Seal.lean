module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Pool

/-!
# Light: charges off v from contact separation

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K}
  {v : Place ℚ} {P F G : Profile K} {I : Type} {H : I → Profile K}

def SealLaw (R : Rates K) : Prop :=
  ∀ {P F G} {v : Place ℚ}, Gentle P → Gentle F → Gentle G → ¬Contact v F G →
    ∃ y, Off v y ∧ ∃ r,
      R.catalog.PulseGuard (P+F,0) (P+G,0) (P,Pi.single true y) r

private lemma other (f : ∀ i, Gentle (H i)) (n : ∀ i, ¬Contact v F (H i))
    (s : Finset I) :
    ∃ G, Gentle G ∧ ¬Contact v F G ∧ ∀ i ∈ s, H i ≤ G := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,Gentle.zero,?_,by simp⟩
    rintro ⟨_,_,_,_,_,h,_⟩
    exact (lt_irrefl _ h).elim
  | @insert i s _ ih =>
    obtain ⟨G,g,h,j⟩ := ih
    refine ⟨H i ⊔ G,(f i).sup g,?_,?_⟩
    · rintro ⟨_,q,a,b,ha,hb,p⟩
      rcases lt_max_iff.mp hb with u|u
      · exact n i ⟨_,q,a,b,ha,u,p⟩
      · exact h ⟨_,q,a,b,ha,u,p⟩
    · intro k t
      rcases Finset.mem_insert.mp t with rfl|m
      · exact le_sup_left
      · exact (j k m).trans le_sup_right

lemma SealLaw.against [Finite I] (law : SealLaw R)
    (p : Gentle P) (f : ∀ i, Gentle (H i))
    (h : Pairwise fun i j => ¬Contact v (H i) (H j)) (i : I) :
    ∃ G, Gentle G ∧ (∀ j ≠ i, H j ≤ G) ∧
      ∃ y, Off v y ∧ ∃ r, R.catalog.PulseGuard
        (P+H i,0) (P+G,0) (P,Pi.single true y) r := by
  let := Fintype.ofFinite {j // j ≠ i}
  obtain ⟨G,g,n,k⟩ := other (F := H i) (v := v) (fun j : {j // j ≠ i} => f j.val)
    (fun j => h (Ne.symm j.property)) Finset.univ
  exact ⟨G,g,fun j t => k ⟨j,t⟩ (Finset.mem_univ _),law p (f i) g n⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Light

module

public import OAI.NumberTheory.Langlands.ArchIndTower
import OAI.NumberTheory.Langlands.HilbRep.Basic

/-!
# Binary archimedean parabolic induction

Associativity and building a family induction by adding a final block.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] [HasArchTower]
  {a b n : ℕ}

abbrev Rep (K : Type) [NontriviallyNormedField K] (a : ℕ) := HilbRep (MGL a K)

abbrev graded (σ : Rep K a) : Σ i, Rep K i := ⟨_, σ⟩

variable (h : a + b = n)

abbrev binParts (σ : Rep K a) (τ : Rep K b) :
    ∀ i, Rep K ((Blocks.bin a b h).size i) :=
  @Bool.rec (fun i => Rep K ((Blocks.bin a b h).size i)) σ τ

/-- Binary parabolic induction. -/
abbrev bin (σ : Rep K a) (τ : Rep K b) : Rep K n :=
  (Blocks.bin a b h).parInd (binParts h σ τ)

lemma bin_iso {σ σ' : Rep K a} {τ τ' : Rep K b}
    (hs : σ.IsIso σ') (ht : τ.IsIso τ') : (bin h σ τ).IsIso (bin h σ' τ') := by
  apply ((Blocks.bin a b h).towerProps K).parInd_iso
  rintro (_ | _)
  · exact hs
  · exact ht

variable {ι κ υ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
  [Fintype υ] [LinearOrder υ]

/-- Concatenating two ordered inductions. -/
lemma bin_parInd (s : Blocks a ι) (σ : ∀ i, Rep K (s.size i))
    (t : Blocks b κ) (τ : ∀ i, Rep K (t.size i))
    (u : Blocks n υ) (π : ∀ i, Rep K (u.size i))
    (f : ι → υ) (g : κ → υ) (hf : StrictMono f) (hg : StrictMono g)
    (hfg : ∀ i j, f i < g j)
    (hs : ∀ k, (∃ i, f i = k) ∨ ∃ j, g j = k)
    (hσ : ∀ i, graded (σ i) = graded (π (f i)))
    (hτ : ∀ i, graded (τ i) = graded (π (g i))) :
    (bin h (s.parInd σ) (t.parInd τ)).IsIso (u.parInd π) := by
  let r := Blocks.bin a b h
  let I := @Bool.rec (fun _ => Type) ι κ
  let : ∀ i, Fintype (I i) :=
    @Bool.rec (fun i => Fintype (I i))
      (inferInstanceAs (Fintype ι)) (inferInstanceAs (Fintype κ))
  let : ∀ i, LinearOrder (I i) :=
    @Bool.rec (fun i => LinearOrder (I i))
      (inferInstanceAs (LinearOrder ι)) (inferInstanceAs (LinearOrder κ))
  let p := @Bool.rec (fun i => Blocks (r.size i) (I i)) s t
  let ρ := @Bool.rec (fun i => ∀ j, Rep K ((p i).size j)) σ τ
  have e : (binParts h (s.parInd σ) (t.parInd τ)) =
      (fun i => (p i).parInd (ρ i)) := by funext i; cases i <;> rfl
  let F (x : Blocks.RefIdx I) := @Bool.rec (fun i => I i → υ) f g x.1 x.2
  have mono : StrictMono F := by
    rintro ⟨(_|_), i⟩ ⟨(_|_), j⟩ hij
    · exact hf (Blocks.RefIdx.mk_lt_mk.mp hij)
    · exact hfg _ _
    · exact (hij.not_gt (Blocks.RefIdx.lt_of_fst_lt (show false < true by decide))).elim
    · exact hg (Blocks.RefIdx.mk_lt_mk.mp hij)
  have surj : Function.Surjective F := by
    intro k; rcases hs k with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact ⟨⟨false, i⟩, hi⟩
    · exact ⟨⟨true, j⟩, hj⟩
  rw [bin, e]
  refine ((r.towerProps K).parInd_stages p ρ).trans ?_
  apply ((r.refine p).towerProps K).parInd_reindex u _ _ (mono.orderIsoOfSurjective F surj)
  rintro ⟨(_|_), i⟩
  · exact hσ i
  · exact hτ i

abbrev single (a : ℕ) : Blocks a Unit :=
  ⟨fun _ => a, by simp⟩

lemma single_iso (σ : Rep K a) (h : σ.Unitary) :
    ((single a).parInd (fun _ => σ)).IsIso σ :=
  ((single a).towerProps K).parInd_singleton _ _ (fun _ => rfl) (fun k => h k)

lemma bin_assoc {c ab bc : ℕ} (h₁ : a + b = ab) (h₂ : b + c = bc)
    (hl : ab + c = n) (hr : a + bc = n)
    (σ : Rep K a) (τ : Rep K b) (π : Rep K c) (hs : σ.Unitary) (hp : π.Unitary) :
    (bin hl (bin h₁ σ τ) π).IsIso (bin hr σ (bin h₂ τ π)) := by
  let r : Blocks n (Fin 3) := ⟨![a, b, c], by rw [Fin.sum_univ_three]; exact h₁ ▸ hl⟩
  let f : ∀ i, Rep K (r.size i) :=
    Fin.cases σ (Fin.cases τ (Fin.cases π (fun i => Fin.elim0 i)))
  apply HilbRep.IsIso.trans (σ := r.parInd f)
  · refine (bin_iso hl (.refl _) (single_iso π hp).symm).trans ?_
    apply bin_parInd hl (Blocks.bin _ _ h₁) _ (single c) _ r f
      (@Bool.rec (fun _ => Fin 3) 0 1) (fun _ => 2)
    · decide
    · decide
    · decide
    · decide
    · rintro (_|_) <;> rfl
    · intro; rfl
  · apply HilbRep.IsIso.symm
    refine (bin_iso hr (single_iso σ hs).symm (.refl _)).trans ?_
    apply bin_parInd hr (single a) _ (Blocks.bin _ _ h₂) _ r f
      (fun _ => 0) (@Bool.rec (fun _ => Fin 3) 1 2)
    · decide
    · decide
    · decide
    · decide
    · intro; rfl
    · rintro (_|_) <;> rfl

/-- To prove a property `p` of a parabolic induction, show preservation on adding
each of its (assumed unitary) blocks as a final block. -/
lemma parInd_by_step
    (p : ∀ {a}, Rep K a → Prop)
    (congr : ∀ {a} {σ τ : Rep K a}, σ.IsIso τ → p σ → p τ)
    (zero : p (HilbRep.trivial (MGL 0 K)))
    (s : Blocks n ι) (τ : ∀ i, Rep K (s.size i))
    (hu : ∀ i, (τ i).Unitary)
    (step : ∀ i {a} (σ : Rep K a), p σ → p (bin rfl σ (τ i))) :
    p (s.parInd τ) := by
  induction hm : Fintype.card ι using Nat.strong_induction_on generalizing ι n with
  | _ m ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      obtain rfl : n = 0 := by simpa using s.total.symm
      exact congr ((s.towerProps K).parInd_empty τ).symm zero
    | inr _ =>
      let j := (Finset.univ : Finset ι).max' Finset.univ_nonempty
      have hj (i : ι) : i ≤ j := Finset.le_max' _ _ (Finset.mem_univ i)
      let I := {i : ι // i ≠ j}
      let a := ∑ i : I, s.size i.val
      let t : Blocks a I := ⟨_, rfl⟩
      let u : ∀ i, Rep K (t.size i) := fun i => τ i.val
      have hp : p (t.parInd u) := by
        have hc : Fintype.card I < m := by
          rw [← hm]
          exact Fintype.card_subtype_lt (x := j) (by simp)
        exact ih _ hc t u (fun i => hu i.val) (fun i => step i.val) rfl
      have h : a + s.size j = n := by
        rw [add_comm]
        exact (Fintype.sum_eq_add_sum_subtype_ne s.size j).symm.trans s.total
      have hp' (r : ℕ) (hr : a + s.size j = r) :
          p (bin hr (t.parInd u) (τ j)) := by
        subst r; exact step _ _ hp
      refine congr ?_ (hp' _ h)
      refine (bin_iso h (.refl _) (single_iso (τ j) (hu j)).symm).trans ?_
      apply bin_parInd h t u (single _) _ s τ Subtype.val (fun _ => j)
      · exact fun _ _ h => h
      · exact fun i i' h => (h.ne (Subsingleton.elim ..)).elim
      · exact fun i _ => (hj _).lt_of_ne i.property
      · intro k; by_cases e : k = j
        · exact .inr ⟨(), e.symm⟩
        · exact .inl ⟨⟨k, e⟩, rfl⟩
      · intro; rfl
      · intro; rfl

end OAI.NumberTheory.Langlands.ArchGL

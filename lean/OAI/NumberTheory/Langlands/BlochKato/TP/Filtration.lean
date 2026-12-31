module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cell.Rows

/-!
# Finite filtration with infinite vanishing complement
-/

@[expose] public section

noncomputable section

open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open DC

variable {R M : Type} [Ring R] [AddCommMonoid M]

/-- An extension-closed property enriched with an additive score.
For instance, a Betti bound in one degree. -/
structure DC.ExtensionRule (P : DC R → M → Prop) (k : Set ℤ) : Prop where
  van {X} (h : ∀ i ∈ k, X.Van i) : P X 0
  quasi {X Y a} (f : X ⟶d Y) (hf : f.Quasi) : P X a ↔ P Y a
  short {X Y Z a b} {f : X ⟶d Y} {g : Y ⟶d Z} (s : Short f g) :
    P X a → P Z b → P Y (a+b)

namespace Cell

open Finset

variable {ι : Type} [LinearOrder ι] (C : Cell R ι)

abbrev piece (s : Finset ι) : DC R := (C.full s).shift (- (#s : ℤ))

/-- Projection of total to a bottom face. -/
def projBottom (s : Finset ι) (h : ∀ t ⊂ s, Subsingleton (C.full t)) :
    C.total ⟶d C.piece s where
  f := LinearMap.proj s
  d_f x := by
    have e : C.hor x s = 0 := by
      rw [hor_apply]
      exact sum_eq_zero fun i hi ↦ by rw [(h _ (erase_ssubset hi)).elim (x _) 0]; simp
    simp [piece, total_d, e]
  p_f _ _ := rfl

theorem projBottom_f (s h x) : (C.projBottom s h).f x = x s := rfl

theorem projBottom_surjective (s h) : Surjective (C.projBottom s h).f :=
  fun x ↦ ⟨Pi.single s x, by rw [projBottom_f]; exact Pi.single_eq_same ..⟩

/-- If only one face can be nonzero, total is just that shifted face. -/
theorem exists_iso_piece (s) (h : ∀ t ≠ s, Subsingleton (C.full t)) :
    ∃ f : C.total ⟶d C.piece s, Bijective f.f := by
  refine ⟨C.projBottom s (fun t ht ↦ h t (ne_of_lt ht)), ?_, C.projBottom_surjective _ _⟩
  intro x y e; funext t
  by_cases he : t = s
  · subst t; exact e
  · exact (h t he).elim ..

theorem total_van_of_piece (i) (h : ∀ s, (C.piece s).Van i) : C.total.Van i :=
  C.total_van_of_full i (fun s ↦ (shift_van _ _ _).mp (h s))

variable {P : DC R → M → Prop} {k : Set ℤ} {p : Finset ι → Prop}

omit [LinearOrder ι] in
theorem P_cut_piece (rule : ExtensionRule P k) (hp : FaceConvex p)
    {s} {a} (hs : p s) (h : P (C.piece s) a) :
    P ((C.cut p (@hp)).piece s) a :=
  (rule.quasi ((C.cutAt hp s).shift _) (DC.Hom.quasi_of_bijective _ (C.cutAt_bijective hp hs))).mp h

omit [LinearOrder ι] in
theorem van_cut_piece (hp : FaceConvex p)
    {s} {i} (h : p s → (C.piece s).Van i) :
    ((C.cut p (@hp)).piece s).Van i := by
  by_cases hs : p s
  · exact ((((C.cutAt hp s).shift _).quasi_of_bijective (C.cutAt_bijective hp hs)).van _).mp (h hs)
  · exact van_of_subsingleton ((C.cut p hp).piece s) ((C.cut p hp).dead (fun h ↦ hs h.2)) _

/-- Cube with an exceptional top face. -/
theorem P_total_of_top (rule : ExtensionRule P k) (s : Finset ι) (a)
    (h : ∀ t, C.live t → t ≤ s) (hs : P (C.piece s) a)
    (hv : ∀ t ≠ s, ∀ i ∈ k, (C.piece t).Van i) :
    P C.total a := by
  have hp : Monotone (fun t ↦ s ≤ t) := fun _ _ b h ↦ h.trans b
  have hq : Antitone (fun t ↦ ¬ s ≤ t) := fun _ _ b h k ↦ h (k.trans b)
  have h0 : P (C.lower hq).total 0 := rule.van fun i hi ↦
    total_van_of_piece _ _ fun t ↦ C.van_cut_piece _ (fun ht ↦ hv t (fun e ↦ ht (le_of_eq e.symm)) i hi)
  have h1 : P (C.upper hp).total a := by
    obtain ⟨f, hf⟩ := (C.upper hp).exists_iso_piece s
      (fun t ne ↦ dead _ (fun ht ↦ ne ((h t ht.1).antisymm ht.2)))
    exact (rule.quasi f (f.quasi_of_bijective hf)).mpr (C.P_cut_piece rule _ le_rfl hs)
  simpa using rule.short (C.cut_short hp hq (fun _ ↦ Iff.rfl)) h1 h0

/-- Filtration with finitely many possibly exceptional faces. -/
theorem P_total (rule : ExtensionRule P k) (s : Finset (Finset ι)) (w : Finset ι → M)
    (h : ∀ t ∈ s, P (C.piece t) (w t))
    (hv : ∀ t ∉ s, ∀ i ∈ k, (C.piece t).Van i) :
    P C.total (∑ t ∈ s, w t) := by
  induction s using Finset.strongInductionOn generalizing C with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [sum_empty]
      exact rule.van fun i hi ↦ C.total_van_of_piece i (fun t ↦ hv t (notMem_empty _) i hi)
    obtain ⟨t, ht, hmin⟩ := Finset.exists_minimal hs
    have ex (u) (hu : u ∈ s) (hle : u ≤ t) : u = t :=
      hle.antisymm (hmin hu hle)
    have hp : Monotone (fun u ↦ ¬ u ≤ t) := fun _ _ b h k ↦ h (b.trans k)
    have hq : Antitone (fun u ↦ u ≤ t) := fun _ _ b h ↦ b.trans h
    rw [← sum_erase_add _ _ ht]
    apply rule.short (C.cut_short hp hq (fun _ ↦ not_not.symm))
    · apply ih (s.erase t) (erase_ssubset ht)
      · intro u hu
        obtain ⟨ne, hu⟩ := mem_erase.mp hu
        exact C.P_cut_piece rule _ (fun le ↦ ne (ex u hu le)) (h u hu)
      · intro u hu i hi
        apply C.van_cut_piece
        intro hun
        exact hv u (fun hu' ↦ hu (mem_erase.mpr ⟨fun e ↦ hun e.le, hu'⟩)) i hi
    · apply P_total_of_top (C.lower hq) rule t _ (fun _ h ↦ h.2)
      · exact C.P_cut_piece rule _ le_rfl (h t ht)
      · intro u ne i hi
        exact C.van_cut_piece _ (fun le ↦ hv u (fun hu ↦ ne (ex u hu le)) i hi)

/-- Finite-exception row filtration. -/
theorem P_total_of_row (rule : ExtensionRule P k) (a : Set ι)
    (s : Finset (Finset ι)) (w : Finset ι → M)
    (hs : ∀ σ ∈ s, (σ : Set ι) ⊆ aᶜ)
    (h : ∀ σ ∈ s, P ((C.row σ a).total.shift (- (#σ : ℤ))) (w σ))
    (hv : ∀ σ ∉ s, (σ : Set ι) ⊆ aᶜ →
      ∀ i ∈ k, (C.row σ a).total.Van (i - #σ)) :
    P C.total (∑ σ ∈ s, w σ) := by
  apply (rule.quasi _ (C.toRows_quasi a)).mpr
  apply P_total _ rule
  · intro σ hσ
    let f := (padEval ((C.rows a).X σ) (hs σ hσ)).shift (- (#σ : ℤ))
    exact (rule.quasi f (f.quasi_of_bijective (padEval_bijective _ _))).mpr (h σ hσ)
  · intro σ hσ i hi
    rw [piece, shift_van]
    by_cases hl : (C.rows a).live σ
    · exact (((padEval _ hl).quasi_of_bijective (padEval_bijective _ _)).van _).mpr
        (hv σ hσ hl i hi)
    · exact van_of_subsingleton _ ((C.rows a).dead hl) _

end Cell
end OAI.NumberTheory.Langlands.BlochKato.TP

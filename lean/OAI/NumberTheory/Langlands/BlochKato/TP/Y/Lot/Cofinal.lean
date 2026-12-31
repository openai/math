module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Square

/-!
# Critical complements along cofinal budgets
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot

open Pad Triangle Mark

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable {E : Point} {G : Type} [AddCommGroup G] [Module E.R G]
variable {W : Cost P → Submodule E.R G} {c : ℝ}
variable {L : Lot P} {D : Set (Cost P)} {Y : Mark (Cost P) (Submodule E.R G)}

omit [Lattice P] in
lemma slot_far (s t : I) :
    L.slot D W Y s t = widen D (fun d => W (d - poi L.x ((s : ℝ) • L.p)) ⊔ Y d t) := by
  simp only [slot, far, nick_eq _ _ _ _ (lo s)]
  rw [widen.sup]

variable [IsOrderedAddMonoid P]

lemma square_of_cofinal (hy : Valid W Y) (base : L.d ∈ D) (dir : DirectedOn (· ≤ ·) D)
    (cof : ∀ (s t : I) (d), d ∈ D → ∃ e ∈ D, d ≤ e ∧
      let K := W (e - poi L.x ((s : ℝ) • L.p)) ⊔ Y e t
      W e ≤ W (L.box s t) ⊔ K ∧ Disjoint (W (L.box s t)) K) :
    L.Square D W Y := by
  refine ⟨hy, base, dir, ?_, ?_⟩
  · intro s t
    rw [slot_far]
    refine Submodule.disjoint_def.mpr (fun z hz kz => ?_)
    have mono : Monotone (fun d => W (d - poi L.x ((s : ℝ) • L.p)) ⊔ Y d t) :=
      fun _ _ h => sup_le_sup (hy.wmono (sub_le_sub h le_rfl)) (hy.mono _ h)
    obtain ⟨d, hd, hkd⟩ := widen.exists_of_mem ⟨_, base⟩ dir mono kz
    obtain ⟨e, _, hde, _, disj⟩ := cof s t d hd
    exact Submodule.disjoint_def.mp disj z hz (mono hde hkd)
  · intro s t
    rw [slot_far]
    apply widen.le
    intro d hd
    obtain ⟨e, he, hde, span, _⟩ := cof s t d hd
    exact (hy.wmono hde).trans (span.trans (sup_le_sup le_rfl
      (widen.reach (fun d => W (d - poi L.x ((s : ℝ) • L.p)) ⊔ Y d t) he)))

end OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot

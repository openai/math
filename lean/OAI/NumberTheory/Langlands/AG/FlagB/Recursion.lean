module

public import OAI.NumberTheory.Langlands.AG.FlagBBasic
public import OAI.NumberTheory.Langlands.AG.Grass.Kernel
public import OAI.NumberTheory.Langlands.FlagPoint.Cons

/-! # Flag bundles as iterated Grassmannians -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.FlagB
open CategoryTheory

variable {k : Type} [CommRing k] {X : Space k} (M : QC X) {m : ℕ}

lemma nil (w : Fin 0 → ℕ) (h : M.HasRank 0) : IsIso (π M w) := by
  rw [Space.isIso_iff_bijective]
  intro A
  constructor
  · rintro ⟨x, p⟩ ⟨y, q⟩ (rfl : x = y)
    have h : p = q := @Subsingleton.elim (FlagPoint _ _ w) _ p q
    cases h
    rfl
  · exact fun x => ⟨⟨x, FlagPoint.nil (h _)⟩, rfl⟩

variable (w : Fin (m+1) → ℕ)

/-- A flag is a first quotient and a flag in the kernel. -/
def cons : FlagB (Grass.K M (w 0)) (Fin.tail w) ⟶ FlagB M w where
  app u := ⟨u.1.base, FlagPoint.cons w u.1.pt u.2⟩
  naturality φ u := by
    symm
    exact ((flagD M w).map_eq _ _ _ rfl).mpr
      (FlagPoint.map_cons (M.isBC φ rfl)
        ((Grass.K M (w 0)).isBC φ (x := u.1) rfl) (fun _ => rfl) u.2)

lemma cons_π :
    cons M w ≫ π M w =
      π (Grass.K M (w 0)) (Fin.tail w) ≫ Grass.π M (w 0) := rfl

instance : IsIso (cons M w) := by
  rw [Space.isIso_iff_bijective]
  intro A
  let q : ((FlagB (Grass.K M (w 0)) (Fin.tail w)) A) ≃
      (Σ x : X A, Σ h : QuotientPoint A (M.obj x) (w 0),
        FlagPoint A h.kernel (Fin.tail w)) :=
    { toFun := fun u => ⟨u.1.base, u.1.pt, u.2⟩
      invFun := fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (q.trans (Equiv.sigmaCongrRight (fun _ => (FlagPoint.uncons w).symm))).bijective

lemma hasRank_K (h : M.HasRank (∑ i, w i)) :
    (Grass.K M (w 0)).HasRank (∑ i, Fin.tail w i) := by
  simpa [FlagShape.sum_tail] using Grass.hasRank_K (w 0) h

end OAI.NumberTheory.Langlands.AG.FlagB

module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Bix.Tail

/-!
# Persistence along transitions

Peel the columns of a bicomplex. Suppose each class in the relevant
degree of any positive column disappears after some transitions. Then
any persistent class in the total projects to a nonzero class in column zero.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Bix

variable {ι : Type*} {Edge : ι → ι → Sort*}
    (A : ι → Bix)
    (t : ∀ {i j}, Edge i j → (A i).Hom (A j))

theorem persists_proj (n : ℕ)
    (low : ∀ p q, 0 < p → p + q = n →
      ∀ C : ∀ i, ((A i).col p).H q → Prop,
      (∀ i, ¬ C i 0) →
      (∀ {i j} (e : Edge i j) x, C i x → C j (((t e).col p).H q x)) →
      ∀ i x, ¬ C i x)
    (P : ∀ i, (A i).total.H n → Prop)
    (ne : ∀ i, ¬ P i 0)
    (stable : ∀ {i j} (e : Edge i j) x, P i x → P j ((t e).total.H n x))
    (i x) (hx : P i x) :
    (A i).proj.H n x ≠ 0 := by
  induction n generalizing A i with
  | zero =>
    intro hz
    obtain ⟨y, rfl⟩ := ((A i).tail_ses.exact_middle 0 x).mp hz
    rw [Subsingleton.elim y 0, map_zero] at hx
    exact ne _ hx
  | succ n ih =>
    let T i := (A i).tail
    let R i z := ∃ y, P i ((A i).incl.H (n+1) y) ∧ (T i).total.unshiftH n y = z
    have nz i : ¬ R i 0 := by
      rintro ⟨y, h, hy⟩
      rw [← map_zero ((T i).total.unshiftH n)] at hy
      rw [((T i).total.unshiftH_bijective n).1 hy, map_zero] at h
      exact ne i h
    have st {i j} (e : Edge i j) z :
        R i z → R j ((t e).tail.total.H n z) := by
      rintro ⟨y, h, rfl⟩
      refine ⟨_, ?_, (t e).tail.total.unshiftH_shift ..⟩
      rw [Cx.comm_H (t e).incl_comm]
      exact stable e _ h
    have ht := ih T (fun e => (t e).tail)
      (fun p q _ _ => low (p+1) q (by omega) (by omega))
      R nz st
    intro hz
    obtain ⟨y, rfl⟩ := ((A i).tail_ses.exact_middle _ x).mp hz
    apply low 1 n (by omega) (by omega)
      (fun j c => ∃ z, R j z ∧ (T j).proj.H n z = c)
      (fun j ⟨z, h, e⟩ => ht j z h e) _ i _ ⟨_, ⟨y, hx, rfl⟩, rfl⟩
    rintro j k e _ ⟨z, h, rfl⟩
    exact ⟨_, st e _ h, by apply Cx.comm_H; intros; rfl⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Bix

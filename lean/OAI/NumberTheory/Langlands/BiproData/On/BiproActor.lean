module

public import OAI.NumberTheory.Langlands.BiproData.BiproEnd
public import OAI.NumberTheory.Langlands.BiproData.BiproBuild
public import Mathlib.Data.Matrix.Basis

/-!
# Matrix action on a fixed biproduct

`BiproData.On` records biproduct data resolving a *given* object.
Transport along additive functors, replace summands by isomorphic ones,
and use the matrix action (`actor`) in the homogeneous case.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BiproData.On

open scoped Ac

variable {C D : Ac} {X Y : C} {I : Type*} {A B : I → C}

section Any

/-- Constructor by sum identity. -/
def ofSplitSum [Fintype I]
    (u : ∀ i, Mor (A i) X) (v : ∀ i, Mor X (A i))
    (hd : ∀ i, u i ≫ₐ v i = aid _)
    (ho : ∀ {i j}, i ≠ j → u i ≫ₐ v j = 0)
    (ht : ∑ i, v i ≫ₐ u i = aid _) :
    On A X where
  incl := u
  proj := v
  diag := hd
  off := ho
  ext_out {Y f g} h := by
    rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← ht]
    simp only [Mor.sum_seq, Mor.seq_assoc, h]

variable (p : On A X)

/-- Transport along additive functor. -/
def conduct [Finite I] (F : AF C D) : On (fun i => F (A i)) (F X) :=
  (F.mapBipro p.data).toOn

@[simp]
lemma conduct_incl [Finite I] (F : AF C D) (i) :
    (p.conduct F).incl i = F.map (p.incl i) := rfl

@[simp]
lemma conduct_proj [Finite I] (F : AF C D) (i) :
    (p.conduct F).proj i = F.map (p.proj i) := rfl

/-- Identify summands along isos. -/
def identify (e : ∀ i, IsoA (B i) (A i)) : On B X :=
  (p.data.replace e).toOn

@[simp]
lemma identify_incl (e : ∀ i, IsoA (B i) (A i)) (i) :
    (p.identify e).incl i = (e i).hom ≫ₐ p.incl i := rfl

@[simp]
lemma identify_proj (e : ∀ i, IsoA (B i) (A i)) (i) :
    (p.identify e).proj i = p.proj i ≫ₐ (e i).inv := rfl

lemma total_projectors [Fintype I] : ∑ i, p.proj i ≫ₐ p.incl i = aid _ :=
  p.data.total

end Any

section Actor

variable [Fintype I] (p : On (fun _ : I => X) Y)

/-- The action of endomorphism matrices. -/
def actor : Matrix I I (Mor X X) ≃+* Mor Y Y :=
  p.data.ofMatrixEquiv

lemma actor_symm_apply (f) (j i) :
    p.actor.symm f j i = p.incl i ≫ₐ f ≫ₐ p.proj j := rfl

@[simp]
lemma actor_entry (M) (j i) :
    p.incl i ≫ₐ p.actor M ≫ₐ p.proj j = M j i := by
  rw [← actor_symm_apply, RingEquiv.symm_apply_apply]

lemma actor_eq {M} {f}
    (h : ∀ j i, p.incl i ≫ₐ f ≫ₐ p.proj j = M j i) :
    p.actor M = f := by
  rw [← p.actor.apply_symm_apply f]
  congr 1
  exact Matrix.ext fun j i => (h j i).symm

lemma conduct_actor (F : AF C D) (M : Matrix I I (Mor X X)) :
    (p.conduct F).actor (M.map (F.endHom X)) = F.map (p.actor M) := by
  refine actor_eq _ fun j i => ?_
  rw [conduct_incl, conduct_proj, ← AF.map_seq, ← AF.map_seq, actor_entry]
  rfl

lemma actor_incl (M) (i) :
    p.incl i ≫ₐ p.actor M = ∑ j, M j i ≫ₐ p.incl j := by
  rw [← Mor.seq_aid (p.incl i ≫ₐ p.actor M), ← p.total_projectors, Mor.seq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Mor.seq_assoc, Mor.seq_assoc (p.incl i), actor_entry]

lemma actor_proj (M) (j) :
    p.actor M ≫ₐ p.proj j = ∑ i, p.proj i ≫ₐ M j i := by
  rw [← Mor.aid_seq (p.actor M ≫ₐ p.proj j), ← p.total_projectors, Mor.sum_seq]
  simp

lemma actor_sum (M) :
    p.actor M = ∑ i, ∑ j, p.proj i ≫ₐ M j i ≫ₐ p.incl j := by
  rw [← Mor.aid_seq (p.actor M), ← p.total_projectors]
  simp [Mor.sum_seq, actor_incl, Mor.seq_sum]

variable [DecidableEq I]

@[simp]
lemma actor_single (j i) (f : Mor X X) :
    p.actor (Matrix.single j i f) = p.proj i ≫ₐ f ≫ₐ p.incl j := by
  rw [actor_sum, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Matrix.single, hk.symm]
    · simp
  · intro l _ hl
    simp [Matrix.single, hl.symm]
  · simp

lemma actor_diagonal (g : I → Mor X X) :
    p.actor (Matrix.diagonal g) = ∑ i, p.proj i ≫ₐ g i ≫ₐ p.incl i := by
  rw [actor_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Matrix.diagonal, hk]
  · simp

end Actor

end OAI.NumberTheory.Langlands.BiproData.On

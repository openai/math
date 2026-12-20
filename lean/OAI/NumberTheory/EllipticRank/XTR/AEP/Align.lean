module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Bundle
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.AEP
open Leaf Equiv
variable {I : Type} [Finite I]

private lemma embed {c d : Code I} (a : Sub c d) :
    ∃ p : Perm I, ∀ i ∈ c.2, p i ∈ d.2 := by
  have card := Factors.H_le a
  rw [(uniform_read _).H_eq, (uniform_read _).H_eq, log_card_read, log_card_read] at card
  have n : c.2.card ≤ d.2.card := by
    exact_mod_cast le_of_mul_le_mul_right card (by linarith [log2])
  obtain ⟨f⟩ : Nonempty (c.2 ↪ d.2) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  obtain ⟨p,h⟩ := Perm.exists_extending_pair Subtype.val (fun i => (f i).val)
    Subtype.val_injective (Subtype.val_injective.comp f.injective)
  exact ⟨p,fun i x => by simpa only [← h] using (f ⟨i,x⟩).property⟩

def fixes (p : Perm (Bits I)) (s : Finset I) : Prop :=
  ∀ x y, (∀ i ∈ s, p x i = p y i) ↔ ∀ i ∈ s, x i = y i

omit [Finite I] in
private theorem fixes_of {g k : Perm (Bits I)} {s : Finset I}
    (h : ∀ x y, read (k,s) x = read (k,s) y ↔ read (g,s) x = read (g,s) y) :
    fixes (k * g⁻¹) s := by
  intro x y
  obtain ⟨x,rfl⟩ := g.surjective x
  obtain ⟨y,rfl⟩ := g.surjective y
  simpa [read,funext_iff] using h x y

/-- Realize two nested code partitions in one frame on nested masks. -/
theorem align {s t : Finset I} {g h : Perm (Bits I)} (a : Sub (g,s) (h,t)) :
    ∃ (p : Perm I) (b : Perm (Bits I)),
      (∀ i ∈ s, p i ∈ t) ∧
      fixes ((Equiv.arrowCongr p (Equiv.refl _))⁻¹ * b * g⁻¹) s ∧
      fixes (b * h⁻¹) t := by
  obtain ⟨p,k⟩ := embed a
  let cut (x : Bits t) (i : s) := x ⟨p i,k _ i.property⟩
  have u : Uniform cut := by
    rw [Uniform,← (uniform_read (1,t)).map cut]
    exact uniform_read ((arrowCongr p (Equiv.refl _))⁻¹,s)
  obtain ⟨f,kf⟩ := Factors.extract a
  have w : Uniform f := by
    rw [Uniform,← (uniform_read (h,t)).map,← kf]
    exact uniform_read _
  obtain ⟨e,ke⟩ := perm_of_law (X:=cut) (Y:=f)
    (Eq.trans u (Eq.symm w))
  have l := (uniform_read (h,t)).comp (Uniform.equiv e)
  obtain ⟨b,kb⟩ := perm_of_law (Eq.trans (uniform_read (1,t)) (Eq.symm l))
  change ∀ x, read (b,t) x = e (read (h,t) x) at kb
  refine ⟨p,b,k,fixes_of ?_,fixes_of ?_⟩
  · intro x y
    change cut (read (b,t) x) = cut (read (b,t) y) ↔ _
    rw [kb,kb,ke,ke,kf]
  · intro x y
    rw [kb,kb,e.injective.eq_iff]

variable {P : Type} [Finite P] [Nonempty P]

/-- Moved fraction on lanes bounded by lane length times moved fraction,
with conjugation allowed. -/
lemma lane (p g : Perm P) (n : ℕ) :
    let e := arrowCongr (Equiv.refl (Fin n))
      ((g * p * g⁻¹).prodCongr (Equiv.refl Bool))
    Nat.card {x // e x ≠ x} / (Nat.card (Fin n → P × Bool) : ℝ) ≤ n * miss p id := by
  classical
  intro e
  rw [← event_unif_card (fun x => e x ≠ x)]
  let read (i : Fin n) (x : Fin n → P × Bool) := g⁻¹ (x i).1
  have u i : Uniform (read i) :=
    ((uniform_coordinate i).comp Uniform.fst).comp (Uniform.equiv g⁻¹)
  apply le_trans (b:=∑ i, miss (p ∘ read i) (id ∘ read i)) _ (by
    simp only [fun i => miss_pull p id (u i)]
    simp)
  unfold miss
  simp only [Function.comp_apply,id_eq,Prob.event_eq]
  rw [← Prob.avg_sum]
  apply Prob.avg_mono
  intro x
  split
  next ne =>
    obtain ⟨i,h⟩ : ∃ i, p (read i x) ≠ read i x := by
      by_contra! h
      apply ne
      funext i
      refine Prod.ext ?_ rfl
      change g (p (read i x)) = _
      rw [h]; exact g.apply_symm_apply _
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split <;> simp) (Finset.mem_univ i))
    rw [ite_eq_left h]
  exact Finset.sum_nonneg (fun _ _ => by split <;> simp)

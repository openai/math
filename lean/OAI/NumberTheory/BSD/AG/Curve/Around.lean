module
public import OAI.NumberTheory.BSD.AG.Space.Spec
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Lemmas on principal neighborhoods
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.AG.Around

variable {A B : Type} [CommRing A] [CommRing B]
variable {P Q : ∀ {B : Type} [CommRing B], (A →+* B) → Prop}

theorem of_all (h : ∀ ⦃B : Type⦄ [CommRing B] (f : A →+* B), P f) : Around A P :=
  fun _ _ => ⟨1, by simp, fun f _ => h f⟩

theorem local_point (h : Around A P) (R : LR) (i : A →+* R) : P i := by
  obtain ⟨s,hs,H⟩ := h R i
  exact H i hs

theorem local_id [IsLocalRing A] (h : Around A P) : P (RingHom.id A) :=
  local_point h (.of A) (.id _)

theorem mono (h : Around A P) (hpq : ∀ ⦃B : Type⦄ [CommRing B] (f : A →+* B), P f → Q f) :
    Around A Q := by
  intro R i
  obtain ⟨s,hs,H⟩ := h R i
  exact ⟨s,hs,fun f hf => hpq f (H f hf)⟩

theorem res (h : Around A P) (f : A →+* B) :
    Around B (fun g => P (g.comp f)) := by
  intro R i
  obtain ⟨s,hs,H⟩ := h R (i.comp f)
  exact ⟨f s,hs,fun g => H (g.comp f)⟩

theorem and (hp : Around A P) (hq : Around A Q) :
    Around A (fun f => P f ∧ Q f) := by
  intro R i
  obtain ⟨s,hs,Hs⟩ := hp R i
  obtain ⟨t,ht,Ht⟩ := hq R i
  refine ⟨s*t, by rw [map_mul]; exact hs.mul ht, ?_⟩
  intro B _ f hf
  rw [map_mul, IsUnit.mul_iff] at hf
  exact ⟨Hs f hf.1, Ht f hf.2⟩

theorem exists_away (h : Around A P) (R : LR) (i : A →+* R) :
    ∃ s : A, IsUnit (i s) ∧ P (away s) := by
  obtain ⟨s,hs,H⟩ := h R i
  exact ⟨s,hs,H _ (unit_away s)⟩

theorem of_away
    (stable : ∀ ⦃B C : Type⦄ [CommRing B] [CommRing C]
      (f : A →+* B) (g : B →+* C), P f → P (g.comp f))
    (h : ∀ (R : LR) (i : A →+* R), ∃ s : A, IsUnit (i s) ∧ P (away s)) :
    Around A P := by
  intro R i
  obtain ⟨s,hs,H⟩ := h R i
  refine ⟨s,hs,?_⟩
  intro B _ f hf
  obtain ⟨g,rfl⟩ := factor_away hf
  exact stable _ _ H

theorem trans (hp : Around A P)
    (h : ∀ ⦃B : Type⦄ [CommRing B] (f : A →+* B),
      P f → Around B (fun g => Q (g.comp f))) :
    Around A Q := by
  intro R i
  obtain ⟨s,hs,H⟩ := exists_away hp R i
  obtain ⟨j,rfl⟩ := factor_away hs
  obtain ⟨t,ht,Ht⟩ := h (away s) H R j
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj (Submonoid.powers s) t
  change t * away s b = away s a at hab
  have ha : IsUnit ((j.comp (away s)) a) := by
    rw [RingHom.comp_apply, ← hab, map_mul]
    exact ht.mul ((IsLocalization.map_units _ b).map j)
  refine ⟨s*a, by rw [map_mul]; exact hs.mul ha, ?_⟩
  intro B _ f hf
  rw [map_mul, IsUnit.mul_iff] at hf
  obtain ⟨g,rfl⟩ := factor_away hf.1
  apply Ht
  have := hf.2
  rw [RingHom.comp_apply, ← hab, map_mul, IsUnit.mul_iff] at this
  exact this.1

theorem join (h : Around A (fun {B} _ f => Around B (fun g => P (g.comp f)))) :
    Around A P :=
  trans h (fun _ _ _ hf => hf)

theorem of_prime (h : ∀ (p : Ideal A) [p.IsPrime], ∃ s ∉ p,
    ∀ ⦃B : Type⦄ [CommRing B] (f : A →+* B), IsUnit (f s) → P f) :
    Around A P := by
  intro R i
  obtain ⟨s,hs,H⟩ := h ((IsLocalRing.maximalIdeal R).comap i)
  exact ⟨s, Classical.byContradiction hs, fun f => H f⟩

end OAI.NumberTheory.BSD.AG.Around

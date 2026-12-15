module
public import OAI.NumberTheory.Beal.Cone.Price
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Push
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K X I : Type}

theorem Fam.Sim.tpi [Fintype I] [CommRing K] {R : Subring K} {t u : I → Fam K X}
    (h : ∀ i, (t i).Sim R (u i)) : (Fam.tpi t).Sim R (Fam.tpi u) := by
  let (i : I) := Fintype.ofFinite (t i).idx
  simp only [sim_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (Fam.tpi t).idx × (Fam.tpi u).idx) := (p.1 i, p.2 i)
  have ha (i : I) : ((Fam.tpi t).lay.prod (Fam.tpi u).lay).Local
      ((t i).lay.prod (u i).lay) (a i) := fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), Layout.pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro x y
  simp only [Fam.tpi, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a,
    SubmonoidClass.coe_finsetProd]

theorem Body.gen_sum {L : PriceModel} [Fintype I] {b : I → Body L X} {t : I → Fam L.K X}
    (h : ∀ i, (b i).Gen (t i)) : (∑ i, b i).Gen (Fam.tpi t) := by
  induction he : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl hempty =>
      rw [Fintype.sum_empty]
      let e : Unit ≃ (Fam.tpi t).idx :=
        ⟨fun _ i => isEmptyElim i, fun _ => (), fun _ => rfl,
          fun _ => funext fun i => isEmptyElim i⟩
      apply zero_gen.reindex e
      · exact fun _ _ _ => ⟨fun _ i => isEmptyElim i, fun _ => trivial⟩
      · exact fun _ _ => (Fintype.prod_empty ..).symm
    | inr hn =>
      let i := Classical.choice hn
      have h' := ih _ (he ▸ Fintype.card_subtype_lt (x := i) (not_not.mpr rfl))
        (I := {j // j ≠ i}) (b := fun j => b j) (t := fun j => t j) (fun j => h j) rfl
      rw [Fintype.sum_eq_add_sum_subtype_ne b i]
      let t' := (t i).tmul (Fam.tpi (fun j : {j // j ≠ i} => t j))
      have hs : (Fam.tpi t).Sim L.int t' ∧ t'.Sim L.int (Fam.tpi t) := by
        refine Fam.sim_equiv (Equiv.piSplitAt i _) ?_ ?_
        · intro a p q
          refine ⟨fun h => ⟨h i, fun j => h j⟩, fun h j => ?_⟩
          by_cases e : j = i
          · subst j; exact h.1
          exact h.2 ⟨j,e⟩
        · exact fun x p => Fintype.prod_eq_mul_prod_subtype_ne _ i
      exact ((h i).add h').change hs.2 hs.1

/-- Restrict a power to words in `s`. -/
abbrev Fam.batch [CommMonoid K] (t : Fam K X) {n : ℕ} (s : Finset (Fin n → X)) :
    Fam K s :=
  Fam.tpi (fun i => t.comap (fun x => x.val i))

theorem Body.Gen.batch {L : PriceModel} {b : Body L X} {t : Fam L.K X} (h : b.Gen t)
    {n : ℕ} (s : Finset (Fin n → X)) : (b.batch s).Gen (t.batch s) :=
  Body.gen_sum (fun _ => h.comap _)

namespace Fam
variable [CommSemiring K] [Finite X] {V : View Plane X}

theorem total_view_tmul_encode (t : Fam K X) (h : V.Separates) (x : X) (j : t.idx) :
    ((view K V).tmul t).total (V.encode x, j) = t.coeff x j := by
  let := Fintype.ofFinite X
  simp [total_apply, view, tmul, basis, h.injective.eq_iff]

theorem total_view_tmul_ne (t : Fam K X) (j : V.Space × t.idx)
    (hj : ((view K V).tmul t).total j ≠ 0) : ∃ x, V.encode x = j.1 := by
  let := Fintype.ofFinite X
  contrapose! hj
  rw [total_apply]
  exact Finset.sum_eq_zero fun x _ => by simp [view,basis,hj x]

variable {n : ℕ}

theorem total_batch_encode (t : Fam K X) (h : V.Separates) {s : Finset (Fin n → X)}
    (w : Fin n → X) (hw : w ∈ s) (j : Fin n → t.idx) :
    (((view K V).tmul t).batch s).total (fun i => (V.encode (w i), j i)) =
      ∏ i, t.coeff (w i) (j i) := by
  rw [total_apply, Finset.sum_eq_single (⟨w,hw⟩ : s)]
  · simp
  · intro v _ hv
    have hne : ∃ i, V.encode (v.val i) ≠ V.encode (w i) := by
      by_contra! k
      exact hv (Subtype.ext (funext fun i => h.injective (k i)))
    obtain ⟨i, hi⟩ := hne
    dsimp only [batch,tpi,comap,tmul,view,basis]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi, zero_mul])
  · simp

theorem total_batch_ne (t : Fam K X) {s : Finset (Fin n → X)}
    (j : Fin n → V.Space × t.idx)
    (hj : (((view K V).tmul t).batch s).total j ≠ 0) :
    ∃ w ∈ s, ∀ i, V.encode (w i) = (j i).1 := by
  contrapose! hj
  rw [total_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  obtain ⟨i, hi⟩ := hj v.val v.2
  dsimp only [batch,tpi,comap,tmul,view,basis]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi, zero_mul])

variable {K' : Type} [CommSemiring K']

theorem total_mapCoeff (t : Fam K X) (φ : K →+* K') (i : t.idx) :
    (t.mapCoeff φ).total i = φ (t.total i) := by
  let := Fintype.ofFinite X
  simp [total_apply,mapCoeff]

theorem total_view_tmul_map (t : Fam K X) (φ : K →+* K') (j : V.Space × t.idx) :
    ((view K' V).tmul (t.mapCoeff φ)).total j =
      φ (((view K V).tmul t).total j) := by
  let := Fintype.ofFinite X
  simp [total_apply, view, tmul, basis, mapCoeff, apply_ite φ]

theorem total_batch_map (t : Fam K X) (φ : K →+* K') (s : Finset (Fin n → X))
    (j : Fin n → V.Space × t.idx) :
    (((view K' V).tmul (t.mapCoeff φ)).batch s).total j =
      φ ((((view K V).tmul t).batch s).total j) := by
  simp [total_apply, batch, tpi, comap, view, tmul, basis, mapCoeff, apply_ite φ]

end Fam
end OAI.NumberTheory.Beal.Cone

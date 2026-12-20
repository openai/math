module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Pile
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Pi

/-!
# Piles and pi products
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

variable {ι : Type} [Fintype ι]

omit [CharZero K] in
lemma caged_pi {u : Ultrafilter I} {R : ι → I → Type}
    {g : ∀ j i, Gen K (R j i)} (h : ∀ j, Caged u (g j)) :
    Caged u (fun i => Gen.pi (fun j => g j i)) := by
  choose b p using h
  obtain ⟨B,q⟩ := (Set.finite_range b).bddAbove
  refine ⟨B, (eventually_all.mpr p).mono fun i h p hp => ?_⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (View.supp_pi (fun j => (g j i).view) hp)
  exact (h j p hj).trans (q (Set.mem_range_self j))

omit [CharZero K] in
lemma Caged.pi {u : Ultrafilter I} {L : ι → Layout τ} {g : ∀ j, I → Card K D (L j)}
    (h : ∀ j, Caged u (g j)) :
    Caged u (fun i => D.pi (fun j => g j i)) := caged_pi h

namespace Scroll

@[instance_reducible] def pi (g : ι → Scroll S D) : Scroll S D where
  lay := Layout.join (fun j => (g j).lay)
  card i := D.pi (fun j => (g j).card i)
  caged := Caged.pi (fun j => (g j).caged)
  wt i x := ∑ j, (g j).wt i (x j)
  bound := by
    choose N h using fun j => (g j).bound
    exact ⟨∑ j, N j, fun _ _ => Finset.sum_le_sum fun j _ => h ..⟩

def fuse (L : ι → Layout τ) (j : ι) :
    Hom (L j ++ₗ Layout.join (fun k : {k // k ≠ j} => L k)) (Layout.join L) :=
  ⟨Equiv.ofBijective
      (Sum.elim (fun a => ⟨j,a⟩) (fun x => ⟨x.1, x.2⟩))
      (by
        constructor
        · rintro (a|⟨⟨k,hk⟩,b⟩) (a'|⟨⟨k',hk'⟩,b'⟩) h
          · cases h; rfl
          · exact (hk' (congrArg Sigma.fst h.symm)).elim
          · exact (hk (congrArg Sigma.fst h)).elim
          · have : k = k' := congrArg Sigma.fst h
            subst k'
            cases h; rfl
        · rintro ⟨k,x⟩
          by_cases h : k = j
          · subst k; exact ⟨.inl x, rfl⟩
          · exact ⟨.inr ⟨⟨k,h⟩, x⟩, rfl⟩),
    by rintro (_|_); rfl; rfl⟩

@[to_additive]
lemma prod_split {M : Type*} [CommMonoid M] (j : ι) (f : ι → M) :
    ∏ k, f k = f j * ∏ k : {k // k ≠ j}, f k := by
  rw [Fintype.prod_eq_mul_prod_compl j]
  exact congrArg _ (Finset.prod_subtype _ (by simp) f)

lemma pi_split (g : ι → Scroll S D) (j : ι) :
    Rel (pi g) ((g j).mul (pi fun k : {k // k ≠ j} => g k)) := by
  refine ⟨(fuse (fun j => (g j).lay) j).symm, Eventually.of_forall fun i =>
    ⟨.piSplitAt j (fun k => (g k).X i), ?_, ?_, ?_, ?_⟩⟩
  · intro p x y
    refine ⟨fun h => ⟨h j, fun k => h k⟩, fun h k => ?_⟩
    by_cases hk : k = j
    · subst k; exact h.1
    · exact h.2 ⟨k,hk⟩
  · exact fun x => sum_split j (fun k => ((g k).card i).s (x k))
  · exact fun r x => prod_split j (fun k => ((g k).card i).T (fun d => r ⟨k,d⟩) (x k))
  · exact fun x => sum_split j (fun k => (g k).wt i (x k))

lemma pi_empty [IsEmpty ι] (g : ι → Scroll S D) : Rel (pi g) one := by
  refine ⟨⟨.equivOfIsEmpty (Σ j, (g j).lay.idx) Empty, fun i => isEmptyElim i.1⟩,
    Eventually.of_forall fun i => ?_⟩
  let e : (∀ j, (g j).X i) ≃ D.Let empty :=
    ⟨fun _ => default, fun _ => default, fun _ => Subsingleton.elim ..,
      fun _ => Subsingleton.elim ..⟩
  refine ⟨e, ?_, fun x => Fintype.sum_empty (fun j => ((g j).card i).s (x j)), ?_,
    fun x => Fintype.sum_empty (fun j => (g j).wt i (x j))⟩
  · exact fun _ _ _ => ⟨fun _ _ => Subsingleton.elim .., fun _ j => isEmptyElim j⟩
  · exact fun r x => (Fintype.prod_empty
      (fun j => ((g j).card i).T (fun d => r ⟨j,d⟩) (x j))).trans
        (wire_unit (R := D.Let empty) ..).symm

lemma pile_pi (g : ι → Scroll S D) : (pi g).pile = ∏ j, (g j).pile := by
  induction n : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h _ ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ => rw [Fintype.prod_empty]; exact (pi_empty g).pile
    | inr h =>
      obtain ⟨j⟩ := h
      rw [(pi_split g j).pile, pile_mul, prod_split j]
      rw [ih _ ?_ _ rfl]
      · rw [← n]; exact Fintype.card_subtype_lt (x := j) (not_not.mpr rfl)

lemma pile_pi_const (g : Scroll S D) (n : ℕ) :
    (pi (fun _ : Fin n => g)).pile = g.pile ^ n := by
  simp [pile_pi]

end Scroll

lemma Hand.val_pi [ScoreAPI] (F : Hand s D) {L : ι → Layout τ}
    {g : ∀ j, I → Card K D (L j)} (h : ∀ j, Caged S.u (g j)) :
    F.val (fun i => D.pi (fun j => g j i)) = ∑ j, F.val (g j) := by
  have e := congrArg F.price (Scroll.pile_pi (fun j => Scroll.plain (h j)))
  rw [Hand.price_prod] at e
  exact e

end OAI.NumberTheory.BSD.RADCOM.Stamp

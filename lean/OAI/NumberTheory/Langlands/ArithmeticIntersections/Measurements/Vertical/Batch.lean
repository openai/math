module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Stamp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Stamp.Same

/-!
Finite stamp products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open OC Oscillator Literal
open Stamp (Same)

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L I J : Type}

section
variable [Fintype I] (f : I → Stamp s p N L)

abbrev batchRack : Rack s p L :=
  ⟨.pack (Σ i, (f i).rack.I), fun x => (f x.1).rack.cell x.2⟩

lemma batchRack_nil (h : ∀ i, (f i).rack = .nil) : (batchRack f).Same .nil := by
  have : IsEmpty (batchRack f).I := ⟨by
    rintro ⟨i,x⟩
    rw [h] at x
    exact Empty.elim x⟩
  exact ⟨Equiv.equivOfIsEmpty _ Empty, isEmptyElim⟩

/-- Product of stamps. -/
abbrev batch : Stamp s p N L :=
  ⟨.pi (fun i => (f i).tag), (fun l v => ∏ i, (f i).val l (v i)), batchRack f⟩

lemma batch_empty [IsEmpty I] : (batch f).Same .one := by
  let e : (∀ i, (f i).tag.Val) ≃ Unit :=
    ⟨fun _ => (), fun _ i => isEmptyElim i, fun _ => funext fun i => isEmptyElim i,fun _ => rfl⟩
  refine ⟨batchRack_nil _ isEmptyElim, e, fun x v w => ?_, fun v => ?_, fun l v => ?_⟩
  · rw [Tags.pi_eqAt,iff_true_intro (Tensor.Format.triv_eqAt ..)]
    simp
  · change (∑ᶠ i, _) = 0
    simp [finsum_eq_sum_of_fintype]
  · change (∏ i, _) = 1
    simp

lemma batch_unique [Unique I] : (batch f).Same (f default) := by
  refine ⟨?_, Equiv.piUnique (fun i => (f i).tag.Val), fun x v w => ?_, fun v => ?_, fun l v => ?_⟩
  · apply Rack.Same.symm
    refine ⟨Equiv.ofBijective (fun x => ⟨default,x⟩) ?_, fun _ => rfl⟩
    exact ⟨fun _ _ h => by cases h; rfl, by
      rintro ⟨i,x⟩; cases Subsingleton.elim (default : I) i; exact ⟨x,rfl⟩⟩
  · exact (Tags.pi_eqAt ..).trans (Unique.forall_iff)
  · exact (finsum_eq_sum_of_fintype ..).trans (Fintype.sum_unique _)
  · exact Fintype.prod_unique _

variable [Fintype J]

lemma batch_equiv (e : J ≃ I) : (batch f).Same (batch (f ∘ e)) := by
  refine ⟨?_,
    Equiv.piCongrLeft' (fun i => (f i).tag.Val) e.symm, fun _ _ _ => ?_, fun _ => ?_, fun _ _ => ?_⟩
  · exact Rack.Same.symm
      ⟨Equiv.sigmaCongrLeft (β := fun i => (f i).rack.I) e, fun _ => rfl⟩
  · rw [Tags.pi_eqAt, Tags.pi_eqAt]
    exact e.forall_congr_right.symm
  · change (∑ᶠ i, _) = ∑ᶠ i, _
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    exact (Equiv.sum_comp e _).symm
  · exact (Equiv.prod_comp e _).symm

lemma batch_sum (g : I ⊕ J → Stamp s p N L) :
    (batch g).Same ((batch (g ∘ Sum.inl)).pair (batch (g ∘ Sum.inr))) := by
  refine ⟨?_, Equiv.sumPiEquivProdPi (fun i => (g i).tag.Val),
    fun _ _ _ => ?_, fun _ => ?_, fun _ _ => ?_⟩
  · exact ⟨Equiv.sumSigmaDistrib (fun i => (g i).rack.I), by
      rintro ⟨_ | _, _⟩ <;> rfl⟩
  · rw [Tags.pi_eqAt, Sum.forall]
    rfl
  · change (∑ᶠ i, _) = (∑ᶠ i, _) + ∑ᶠ i, _
    simp only [finsum_eq_sum_of_fintype]
    exact Fintype.sum_sum_type _
  · exact Fintype.prod_sum_type _

lemma legal_batch {M : Osc p L} (h : ∀ i, (f i).Legal M) : (batch f).Legal M :=
  ⟨fun x => (h _).1 x.2, fun l v => Finset.univ.prod_induction _ _ (fun _ _ => Osc.Legal.mul) Osc.legal_one
    (fun i _ => (h i).2 l (v i))⟩

end



variable (f : I → Stamp s p N L)

/-- Stamp subproduct. -/
def packet (S : Finset I) : Stamp s p N L := batch (fun i : S => f i)

lemma packet_empty : (packet f ∅).Same .one := batch_empty _

lemma packet_univ [Fintype I] : (packet f Finset.univ).Same (batch f) :=
  (batch_equiv f (Equiv.subtypeUnivEquiv (Finset.mem_univ))).symm

private def split {i : I} {S : Finset I} (h : i ∉ S) : Unit ⊕ S ≃ (S.cons i h) :=
  Equiv.ofBijective (Sum.elim (fun _ => ⟨i,Finset.mem_cons_self ..⟩)
    (fun y => ⟨y, Finset.mem_cons.mpr (.inr y.2)⟩)) (by
      constructor
      · rintro (_|⟨_,_⟩) (_|⟨_,_⟩) <;> simp <;> aesop
      · rintro ⟨y,hy⟩
        rcases Finset.mem_cons.mp hy with rfl|hy
        · exact ⟨.inl (),rfl⟩
        · exact ⟨.inr ⟨_,hy⟩,rfl⟩)

lemma packet_cons {i} {S : Finset I} (h : i ∉ S) :
    (packet f (S.cons i h)).Same ((f i).pair (packet f S)) :=
  (batch_equiv _ (split h)).trans ((batch_sum _).trans ((batch_unique _).pair (.refl _)))

variable {f} {S : Finset I}

lemma packet_congr {g} (h : ∀ i ∈ S, f i = g i) : packet f S = packet g S :=
  congrArg batch (funext fun i => h i i.2)

lemma legal_packet {M : Osc p L} (h : ∀ i ∈ S, (f i).Legal M) :
    (packet f S).Legal M :=
  legal_batch _ (fun i => h i i.2)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

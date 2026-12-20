module
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Cover

/-! Stable evaluating sets. -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open AG Function

public class UnaryStableInput : Prop where
  eval {E : Curve} {F : Type} [Field F] [E.Smooth F]
    {L : Line (E.X F)} {d : ℤ} {a : E.Point F} (h : L.HasDiv d a) (hd : 0 < d)
    {ι : Type} [Fintype ι] (hι : (Fintype.card ι : ℤ) = d)
    (x : ι → E.Point F) (hi : Injective x) (hx : ∑ i, x i ≠ a) :
    Bijective (fun s : L.sects => fun i : ι => s.val (R := .of F F) (x i).toProj)

private lemma exists_reps {G ι : Type} [AddCommGroup G] [Infinite G]
    [Fintype ι] (K : AddSubgroup G) [Finite K] :
    ∃ x : ι → G, Injective (fun i : ι × K => x i.1 + i.2.val) := by
  let e : (G ⧸ K) × K ≃ G := AddSubgroup.addGroupEquivQuotientProdAddSubgroup.symm
  have : Infinite (G ⧸ K) :=
    not_finite_iff_infinite.mp fun _ => (not_finite_iff_infinite.mpr ‹Infinite G›) (Finite.of_equiv _ e)
  let f : ι ↪ (G ⧸ K) := ((Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding).trans
    (Infinite.natEmbedding _)
  choose x hx using (fun i => QuotientAddGroup.mk'_surjective K (f i))
  have hm (a : K) : QuotientAddGroup.mk' K a.val = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr a.property
  refine ⟨x, ?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  change x i + a.val = x j + b.val at h
  have e := congrArg (QuotientAddGroup.mk' K) h
  rw [map_add,map_add,hx,hx,hm,hm] at e
  obtain rfl := f.injective (add_right_cancel e)
  exact Prod.ext rfl (Subtype.ext (add_left_cancel h))

public theorem unaryStable [UnaryStableInput] [UnaryCover] : UnaryStable where
  stable {E F} _ _ _ {L d a} h hd K ι hι := by
    have : Finite K := Nat.finite_of_card_ne_zero (by intro e; simp [e] at hι; omega)
    have : Finite ι := Nat.finite_of_card_ne_zero (by intro e; simp [e] at hι; omega)
    have := UnaryCover.infinite E F
    let := Fintype.ofFinite K
    let := Fintype.ofFinite ι
    have hc : (Fintype.card (ι × K) : ℤ) = d := by
      simpa [Nat.card_eq_fintype_card] using hι
    obtain ⟨x,hi⟩ := exists_reps (ι := ι) K
    obtain ⟨b,hb⟩ := exists_ne a
    obtain ⟨t,ht⟩ := UnaryCover.surjective E F hd.ne'
      (b - ∑ i : ι × K, (x i.1 + i.2.val))
    have hi' : Injective (fun i : ι × K => t + x i.1 + i.2.val) := by
      simp_rw [add_assoc]
      exact fun _ _ e => hi (add_left_cancel e)
    refine ⟨fun i => t + x i, hi', UnaryStableInput.eval h hd hc _ hi' ?_⟩
    simp_rw [add_assoc]
    beta_reduce at ht
    rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← natCast_zsmul, hc,
      ht, sub_add_cancel]

end OAI.NumberTheory.BSD.RADCOM

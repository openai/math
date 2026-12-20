module

public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Points
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Bpf
import Mathlib.RingTheory.Coprime.Lemmas

/-! On an elliptic curve with infinitely many points, two sections
generate in any degree at least two. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM

open AG

private lemma avoidSum {G : Type*} [AddCommGroup G] [Infinite G] {D : Set G} (hD : D.Finite)
    (a : G) {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : Fin n → G, ∑ i, x i = a ∧ ∀ i, x i ∉ D := by
  induction n, hn using Nat.le_induction generalizing a with
  | base =>
    obtain ⟨x,hx⟩ := (hD.union (hD.image (a - ·))).exists_notMem
    have h : x ∉ D := fun h => hx (.inl h)
    have k : a-x ∉ D := fun h => hx (.inr ⟨_,h,sub_sub_cancel ..⟩)
    refine ⟨![x,a-x], by simp [Fin.sum_univ_two], ?_⟩
    intro i; fin_cases i
    · exact h
    · exact k
  | succ n _ ih =>
    obtain ⟨x,hx⟩ := hD.exists_notMem
    obtain ⟨y,hy,h⟩ := ih (a-x)
    refine ⟨Fin.cons x y, by simp [Fin.sum_univ_succ, hy], ?_⟩
    simp [Fin.forall_fin_succ, hx, h]

variable {E : Curve} {K : Type} [Field K] [E.Smooth K]

-- cf. bpf_zAt_field in Jet.LitAssociated
lemma Curve.coprime_zAt {P Q : E.Proj K} (hne : P ≠ Q) :
    IsCoprime (E.zAt P) (E.zAt Q) := by
  rw [← bpf_iff_isCoprime, bpf_iff_no_common_zero (E.zAt_mem _) (E.zAt_mem _)]
  intro R x h h'
  rw [E.zAt_eq_zero] at h h'
  exact hne (Curve.Proj.map_injective (algebraMap K R).injective (h.symm.trans h'))

open Finset in
lemma AG.Line.HasDiv.exists_coprime [Infinite (E.Point K)] [CubeLaw]
    {L : Line (E.X K)} {d : ℤ} {a} (h : L.HasDiv d a) (hd : 2 ≤ d) :
    ∃ s ∈ L.sects, ∃ t ∈ L.sects, IsCoprime s t := by
  let n := d.toNat
  have hn : 2 ≤ n := by unfold n; omega
  have H (x : Fin n → E.Point K) (hx : ∑ i, x i = a) :
      ∃ u, IsUnit u ∧ u * (∏ i, E.zAt (x i).toProj) ∈ L.sects := by
    have hx' := sum_thetaAt univ x
    rw [hx, card_univ, Fintype.card_fin, show (n : ℤ) = d by unfold n; omega] at hx'
    obtain ⟨u,hu,hu'⟩ := Line.pic_eq.mp (hx'.pic_eq h)
    exact ⟨u,hu', Line.mul_mem_sub hu (Line.prod_mem univ _ (fun _ _ => E.zAt_mem _))⟩
  obtain ⟨x,hx,_⟩ := avoidSum Set.finite_empty a hn
  obtain ⟨y,hy,hdj⟩ := avoidSum (Set.finite_range x) a hn
  obtain ⟨u,hu,hu'⟩ := H x hx
  obtain ⟨v,hv,hv'⟩ := H y hy
  refine ⟨_,hu',_,hv',?_⟩
  rw [isCoprime_mul_units_left hu hv]
  refine .prod_left fun i _ => .prod_right fun j _ => Curve.coprime_zAt ?_
  exact (E.project K).injective.ne (fun e => hdj j ⟨i,e⟩)

end OAI.NumberTheory.BSD.RADCOM

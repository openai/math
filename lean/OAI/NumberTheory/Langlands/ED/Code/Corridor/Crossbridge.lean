module

public import OAI.NumberTheory.Langlands.ED.Code.Corridor.Land

/-!
# Choosing compatible factorizations on stars
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

namespace Corridor

open Module

variable [Phases] [Division] [TorsionData] [PhaseLaws] [UnaryLaws]
variable {B : Mat} {p₀ q₀ : Dir} {κ : Type} [Fintype κ]

abbrev Register (κ : Type) (B : Mat) (p : Dir) := Basis κ K0 (Arm.center ⟨B,p⟩)

lemma starBases (hs : B.IsSymm) (hd : B.det < 0) (h₀ : AmplePair B p₀ q₀)
    (hk : Fintype.card κ = (-B.det).toNat) :
    ∃ (l : ∀ p, AmplePair B p q₀ → Register κ B p)
      (r : ∀ q, AmplePair B p₀ q → Register κ (-B) q),
      (∀ p hp, (makePair hs hd hp).Matched (l p hp) (r q₀ h₀)) ∧
      (∀ q hq, (makePair hs hd hq).Matched (l p₀ h₀) (r q hq)) := by
  classical
  have hdim := (makePair hs hd h₀).left.center_dim
  let a : Register κ B p₀ := (finBasis _ _).reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hdim, hk]))
  choose r hr using fun q (h : AmplePair B p₀ q) => (makePair hs hd h).exists_right a
  have hex (p) (hp : AmplePair B p q₀) :
      ∃ b, (makePair hs hd hp).Matched b (r q₀ h₀) ∧
        ∀ he : p = p₀, b = he.symm ▸ a := by
    by_cases h : p = p₀
    · subst p
      exact ⟨a, hr _ _, fun _ => rfl⟩
    · obtain ⟨b,hb⟩ := (makePair hs hd hp).exists_left (r q₀ h₀)
      exact ⟨b, hb, fun he => (h he).elim⟩
  choose l hl hl' using hex
  exact ⟨l,r,hl,by rw [show l p₀ h₀ = a from hl' _ _ rfl]; exact hr⟩

omit [PhaseLaws] [Fintype κ] in
lemma leg_choice (P : Dir → Prop) (h : ∀ p, P p → Good ⟨B,p⟩)
    (l : ∀ p, P p → Register κ B p) (u) (s : Dir → Plane) :
    ∃ L : Leg B u κ, ∀ p hp a j f y, L p a j f y =
      (h p hp).sweep u a (l p hp j) f (s p ⬝ᵥ y) := by
  classical
  let L : Leg B u κ := fun p a j =>
    if hp : P p then
      let m := (h p hp).sweep u a (l p hp j)
      { toFun f y := m f (s p ⬝ᵥ y)
        map_add' _ _ := funext fun _ => congrFun (map_add m _ _) _
        map_smul' _ _ := funext fun _ => congrFun (map_smul m _ _) _ }
    else 0
  refine ⟨L, fun p hp a j f y => ?_⟩
  unfold L
  rw [dite_eq_left hp]
  rfl

variable [InfiniteLaws] [TorsionLaws]

lemma bridge (hs : B.IsSymm) (hd : B.det < 0) (u) (h₀ : AmplePair B p₀ q₀)
    (hk : Fintype.card κ = (-B.det).toNat) :
    ∃ (L : Leg B u κ), ∃ R W, Bridge L R W p₀ q₀ := by
  obtain ⟨l,r,hl,hr⟩ := starBases hs hd h₀ hk
  let W : Width (Fin 2) := ⟨_, (mp_hermitian_mat hs).inv.neg⟩
  obtain ⟨L,hL⟩ := leg_choice (fun p => AmplePair B p q₀)
    (fun _ h => (makePair hs hd h).left) l u (fun p => -vp (Arm.r ⟨B,p⟩))
  obtain ⟨R,hR⟩ := leg_choice (fun q => AmplePair B p₀ q)
    (fun _ h => (makePair hs hd h).right) r (-u) (fun q => vp (Arm.r ⟨-B,q⟩))
  refine ⟨L,R,W,rfl,fun {p} hp => ?_,fun {q} hq => ?_,?_⟩
  · exact (makePair hs hd hp).left.legOK (l p hp) (Or.inr rfl) (hL p hp) rfl
  · exact (makePair hs hd hq).right.legOK (r q hq) (Or.inl rfl) (hR q hq) (neg_mid hd.ne rfl)
  intro p q h star a b ι _ t s hc f g y
  have h' := makePair hs hd h
  obtain ⟨hp,hq,hm⟩ : ∃ hp hq, h'.Matched (l p hp) (r q hq) := by
    rcases star with rfl | rfl
    · exact ⟨_, _, hr _ h⟩
    · exact ⟨_, _, hl _ h⟩
  refine Eq.trans ?_ (h'.sample_kernel f g hc y)
  rw [← hm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Good.test_sample, Good.test_sample, dotProduct_neg, neg_neg, hL p hp, hR q hq, neg_dotProduct]

end Corridor
end OAI.NumberTheory.Langlands.ED.Code

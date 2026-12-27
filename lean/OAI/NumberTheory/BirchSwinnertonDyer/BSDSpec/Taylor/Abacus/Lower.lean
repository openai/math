module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.TaylorEffective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Total
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Paint.Trial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic

/-!
# Certifying a lower bound on rank
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus
open Paint BSD.Common FP

open scoped Classical

private theorem boxes (ℓ : Nat.Primes) (w : Coeffs) [(equation w).IsElliptic]
    (z : Geo w) : Nonempty (Fin (ℓ.val^2) ≃ Fiber ℓ z) := by
  let G := Cubic.grp (equation w)
  let f := algebraMap ℚ Bar
  let e : Geo w ≃+ G.pt f := Cubic.ofPt _ _
  have : NeZero (ℓ.val : Bar) := ⟨Nat.cast_ne_zero.mpr ℓ.prop.ne_zero⟩
  obtain ⟨x,hx⟩ := G.surjective_nsmul f ℓ (e z)
  have c : Nat.card (ntors (G.pt f) ℓ) = ℓ.val^2 := by
    simpa [G] using G.card_ntors f ℓ
  have := G.finite_ntors f ℓ
  refine ⟨(Finite.equivFinOfCardEq c).symm.trans ?_⟩
  change ℓ.val • x = e z at hx
  refine
    { toFun := fun t => ⟨e.symm (t + x), ?_⟩
      invFun := fun y => ⟨e y - x, ?_⟩
      left_inv := fun t => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  · have ht : ℓ.val • t.val = 0 := t.prop
    rw [← map_nsmul, smul_add, ht, zero_add, hx, e.symm_apply_apply]
  · change ℓ.val • (e y - x) = 0
    rw [smul_sub,hx,← map_nsmul,y.prop,sub_self]

private theorem iff_test (ℓ : Nat.Primes) (w : Coeffs) [(equation w).IsElliptic] (n) :
    passes w n ℓ ↔ ∃ x : Fin n → Elliptic.MW (equation w), Test (equation w) x ℓ := by
  simp_rw [← honest_iff]
  exact ⟨pass_sound (fun z => (boxes ℓ w z).some),
    fun ⟨x,h⟩ => pass_full (fun z => (boxes ℓ w z).some) x h⟩

/-- We can certify lower bounds, and can reach the rank. -/
public theorem lower (T : Result) :
    ∃ check : Coeffs × ℕ → Prop, RE check ∧
      ∀ w P, Records (equation w) P →
        (∀ n, check (w,n) → n ≤ P.r) ∧ check (w,P.r) := by
  refine ⟨fun x => ∃ l : ℕ, l.Prime ∧ passes x.1 x.2 l,
    by with_reducible_and_instances fun_prop (maxTransitionDepth := 2), ?_⟩
  intro w P hp
  have := hp.elliptic
  have h := T.arithmetic _ _ hp
  constructor
  · rintro n ⟨l,hl,p⟩
    obtain ⟨x,hx⟩ := (iff_test ⟨l,hl⟩ w n).mp p
    exact (h.necessary _ (h.sufficient _ _ hx)).1
  · obtain ⟨x,_,hx⟩ := h.basis
    obtain ⟨ℓ,hℓ⟩ := (h.necessary _ hx).2.exists
    exact ⟨ℓ,ℓ.prop,(iff_test ℓ _ _).mpr ⟨x,hℓ⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus

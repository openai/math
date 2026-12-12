module

public import OAI.NumberTheory.EffectiveVojta.TruncatedCount
public import OAI.NumberTheory.EffectiveVojta.ContactCosts
public import OAI.NumberTheory.EffectiveVojta.ModelContact.ReductionTest
public import OAI.NumberTheory.EffectiveVojta.HomogeneousContact
import OAI.NumberTheory.EffectiveVojta.HomogeneousContactTest
import OAI.NumberTheory.Vojta.Geometry.Counting.Model
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification

/-!
# The truncated counting function

The counting function satisfies `ContactReading`. Each place selected
by the test contributes once. At a finite place the product of the
weight and the step equals the normalized logarithm of the residue
field size. The valuation ring is the localization of the integers at
that place. Excluded primes are detected by contraction to the base field.
-/

public section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry

namespace OAI.NumberTheory.EffectiveVojta.Contact

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}
  {F : Type} [Field F] [NumberField F]

theorem finite_hit (t : Contact π D) (x : X.pt F) (hD : x.support ∉ D) :
    {w | t.hit x w}.Finite := by
  cases t with
  | inl m => exact m.finite_hit x hD
  | inr m => exact m.finite_hit x hD

private theorem count_sum (t : Contact π D) (x : X.pt F) (s : Finset (FinPlace F))
    (h : ∀ w, w ∈ s ↔ t.hit x w) :
    t.count x = (∑ w ∈ s, Real.log w.asIdeal.absNorm) / Module.finrank ℚ F := by
  rw [count, finsum_eq_sum_of_support_subset _ (s := s)]
  · congr 1
    exact Finset.sum_congr rfl fun w hw => ite_eq_left ((h w).mp hw)
  · intro w hw
    exact (h w).mpr (Classical.byContradiction fun hn => hw (ite_eq_right hn))

theorem count_eq_sum (t : Contact π D) (x : X.pt F) (hD : x.support ∉ D) :
    t.count x =
      (∑ w ∈ (t.finite_hit x hD).toFinset,
          Real.log (Nat.card (IsLocalRing.ResidueField (finRing w)))) /
        Module.finrank ℚ F := by
  simp_rw [← fun w => (countCertificate.residue w).2]
  apply count_sum
  simp

variable {t : Contact π D} {α : k} {a : Patch π} {C : ContactCode}

theorem Presented.testCorrect (h : t.Presented α a C) :
    TestCorrect π D t.hit α a C := by
  cases t with
  | inl m => exact ModelContact.Presented.testCorrect (m := m) h
  | inr m => exact HomogContact.Presented.testCorrect (show m.Presented _ _ _ from h)

theorem Presented.reading (h : t.Presented α a C) [Algebra k F]
    (x : X.pt F) (hx : π.pt x = Sp.pt (algebraMap k F))
    (hs : x.support ∈ a.U) (hD : x.support ∉ D) :
    ContactReading C (algebraMap k F α) (a.coord x) (t.count x) := by
  classical
  let s := (t.finite_hit x hD).toFinset
  have hs' : ∀ w, w ∈ s ↔ t.hit x w := by simp [s]
  let S := s.image Place.fin
  have hS {w} (hw : w ∈ s) : Place.fin w ∈ S := Finset.mem_image_of_mem _ hw
  let c := Finsupp.onFinset S (fun v => if v ∈ S then ArithmeticJacobian.step v else 0)
    (by intro v; contrapose!; exact fun h => ite_eq_right h)
  have hc : 0 ≤ c := fun v => ite_nonneg (ArithmeticJacobian.step_nonneg _) le_rfl
  have he {v} (hv : v ∈ S) : c v = ArithmeticJacobian.step v := ite_eq_left hv
  refine ⟨c, ?_, hc, ?_⟩
  · rw [count_sum _ _ s hs', Finset.sum_div, finsum_eq_sum_of_support_subset _ (s := S)]
    · rw [Finset.sum_image (fun _ _ _ _ => Place.fin.inj)]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [he (hS hw)]
      exact (ArithmeticJacobian.weight_mul_step w).symm
    · intro v hv
      by_contra hn
      have : c v = 0 := ite_eq_right hn
      exact hv (by simp only [this, mul_zero])
  · rintro (v | w) ht
    · exact hc _
    · have hw := h.testCorrect.std x hs w
      rw [hx, Sp.toRingHom_pt] at hw
      exact (he (hS ((hs' w).mpr (hw ht)))).ge

end OAI.NumberTheory.EffectiveVojta.Contact

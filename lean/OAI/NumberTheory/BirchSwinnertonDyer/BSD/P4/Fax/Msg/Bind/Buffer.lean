module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Bind.Head
import OAI.NumberTheory.BirchSwinnertonDyer.Tag

/-!
# A common unramified buffer

At any modulus there is one locally constant unramified quotient
capturing all the lanes to that precision.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix

namespace BSD.P4.Fax.Msg.Bind
open Common

variable {m : Msg} {ℓ : Nat.Primes} (b : m.Bind ℓ) (n : ℕ)

abbrev reduce (_b : m.Bind ℓ) (n : ℕ) := PadicInt.toZModPow (p := ℓ) n

structure Buffer where
  T : Type
  [group : Group T]
  tag : b.K →* T
  lcd : IsLocallyConstant tag
  inertia k : k.val ∈ localInertia ℚ_[m.p] → tag k = 1
  onto : Function.Surjective tag
  read (L : b.Lane) (r) : L.ok r → ∀ k k', tag k = tag k' →
    (r * b.run k * L.P).map (b.reduce n) = (r * b.run k' * L.P).map (b.reduce n)

attribute [instance] Buffer.group


lemma buffer : Nonempty (b.Buffer n) := by
  let I := Subgroup.comap b.K.subtype (localInertia ℚ_[m.p])
  let f := (b.reduce n).mapMatrix.toMonoidHom.comp b.run
  let N := f.ker ⊔ I
  have cf : Continuous f := continuous_matrix fun i j =>
    (PadicInt.continuous_toZModPow n).comp
      (((m.A.obj.atPrime m.p ℓ).continuous_act.comp continuous_subtype_val).matrix_elem i j)
  refine ⟨⟨_,QuotientGroup.mk' N,?_,?_,QuotientGroup.mk'_surjective _,?_⟩⟩

  · rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨_,(isOpen_discrete ({f x} : Set _)).preimage cf,rfl,fun y (e : f y = f x) =>
      QuotientGroup.eq.mpr ((show f.ker ≤ N from le_sup_left) ?_)⟩
    rw [MonoidHom.mem_ker,map_mul, ← e, ← map_mul,inv_mul_cancel,map_one]
  · exact fun k h => (QuotientGroup.eq_one_iff k).mpr ((show I ≤ N from le_sup_right) h)
  · intro L r hr k k' h
    obtain ⟨u,hu,i,hi,eq⟩ := Subgroup.mem_sup_of_normal_left.mp (QuotientGroup.eq.mp h)
    have e : (b.run (k*u)).map (b.reduce n) = (b.run k).map (b.reduce n) := by
      change f (k*u) = f k
      rw [map_mul,MonoidHom.mem_ker.mp hu,mul_one]
    rw [show k' = (k*u)*i by rw [mul_assoc,eq,mul_inv_cancel_left],
      map_mul, ← Matrix.mul_assoc r, L.inertia (L.shift hr _) i hi]
    simp only [Matrix.map_mul,e]

end BSD.P4.Fax.Msg.Bind

end OAI.NumberTheory.BirchSwinnertonDyer

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Count

/-!
The open on which a prime is invertible.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open AlgebraicGeometry CategoryTheory

variable {X Y : Scheme.{0}} (p : Nat.Primes)

/-- Invert `p`. -/
def invert (X : Scheme.{0}) (p : Nat.Primes) : X.Opens :=
  X.basicOpen ((p.val : ℕ) : Γ(X, ⊤))

theorem preimage_invert (f : X ⟶ Y) : f ⁻¹ᵁ invert Y p = invert X p := by
  unfold invert
  rw [Scheme.Hom.preimage_basicOpen, map_natCast]

variable {k : Type} [Field k]

theorem primeCast_ne_zero_iff : (p.val : k) ≠ 0 ↔ ringChar k ≠ p.val := by
  rw [Ne, Ne, ← CharP.charP_iff_prime_eq_zero p.2, ringChar.eq_iff]

theorem mem_invert_spec (f : Spec (.of k) ⟶ X) (x : Spec (.of k)) :
    f x ∈ invert X p ↔ ringChar k ≠ p.val := by
  rw [← Scheme.Hom.mem_preimage, preimage_invert, invert, ← primeCast_ne_zero_iff]
  let i : k →+* Γ(Spec (.of k), ⊤) := (Scheme.ΓSpecIso (.of k)).inv.hom
  rw [← map_natCast i p.val]
  constructor
  · intro h hz
    rw [hz, map_zero, Scheme.basicOpen_zero] at h
    exact h
  · intro h
    rw [Scheme.basicOpen_of_isUnit _ ((isUnit_iff_ne_zero.mpr h).map i)]
    trivial

theorem mem_invert (x : X) :
    x ∈ invert X p ↔ ringChar (X.residueField x) ≠ p.val := by
  let f : Spec (.of (X.residueField x)) ⟶ X := X.fromSpecResidueField x
  have h := mem_invert_spec p f default
  rw [show f default = x from Scheme.fromSpecResidueField_apply _ _] at h
  exact h

namespace Land

variable {T : Land}

theorem mem_invert_pt (x : T.Pt) :
    x.top ∈ invert T.scm p ↔ x.color.val ≠ p.val := by
  rw [Pt.top, mem_invert_spec, ringChar.eq _ x.color.val]

theorem inv_iff :
    T.Inv p ↔ invert T.scm p = ⊤ := by
  constructor
  · intro h
    refine top_unique fun t _ => ?_
    obtain ⟨x, rfl⟩ := T.top_surjective t
    exact (mem_invert_pt p x).mpr (h x)
  · intro h x
    rw [← mem_invert_pt, h]
    trivial

variable {p}

theorem Inv.ne (h : T.Inv p) (f : Spec (.of k) ⟶ T.scm) :
    ringChar k ≠ p.val := by
  rw [← mem_invert_spec p f default, (inv_iff p).mp h]
  trivial

theorem Inv.cast (h : T.Inv p) (f : Spec (.of k) ⟶ T.scm) :
    (p.val : k) ≠ 0 :=
  (primeCast_ne_zero_iff p).mpr (h.ne f)

end Land

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

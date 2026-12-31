module

public import OAI.ArithmeticGeometry.Langlands.DVRHull

/-!
# Jet projections of a DVR hull
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.DVRHull

variable {R A k : Type} [CommRing R] [CommRing A] [Field k] [Algebra R A] [Algebra R k]
variable {θ : A →ₐ[R] k} {t : A} (H : DVRHull θ t) (n : ℕ)

private def forward : (A ⧸ Ideal.span {t ^ n}) →ₐ[R] (H.O ⧸ Ideal.span {H.ι t ^ n}) :=
  Ideal.quotientMapₐ _ H.ι (fun a => by
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_singleton, H.pow_dvd_ι]
    exact id)

private theorem bijective : Function.Bijective (forward H n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (H.ι a) = _ → _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, H.pow_dvd_ι,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact id
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := H.approx x n
    exact ⟨Ideal.Quotient.mk _ a,
      (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ha)).symm⟩

private def equiv : (A ⧸ Ideal.span {t ^ n}) ≃ₐ[R] (H.O ⧸ Ideal.span {H.ι t ^ n}) :=
  AlgEquiv.ofBijective _ (bijective H n)

/-- Projection to jets, presented in the input ring. -/
def jet : H.O →ₐ[R] A ⧸ Ideal.span {t ^ n} :=
  (equiv H n).symm.toAlgHom.comp (Ideal.Quotient.mkₐ R _)

@[simp] theorem jet_ι (a : A) : H.jet n (H.ι a) = Ideal.Quotient.mk _ a :=
  (equiv H n).symm_apply_apply (Ideal.Quotient.mk _ a)

theorem jet_surjective : Function.Surjective (H.jet n) := by
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨_, H.jet_ι _ _⟩

theorem jet_eq_iff {x y} : H.jet n x = H.jet n y ↔ H.ι t ^ n ∣ x - y := by
  change (equiv H n).symm (Ideal.Quotient.mk _ _) = (equiv H n).symm (Ideal.Quotient.mk _ _) ↔ _
  rw [(equiv H n).symm.injective.eq_iff, Ideal.Quotient.eq, Ideal.mem_span_singleton]

theorem jet_eq_zero_iff {x} : H.jet n x = 0 ↔ H.ι t ^ n ∣ x := by
  simpa only [map_zero, sub_zero] using H.jet_eq_iff n (x := x) (y := 0)

end OAI.ArithmeticGeometry.Langlands.DVRHull

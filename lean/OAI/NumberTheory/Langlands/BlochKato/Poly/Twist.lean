module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Family
public import OAI.NumberTheory.Langlands.NormalizationAPI
public import OAI.NumberTheory.Langlands.FRep.Invariants

/-! # Twisted orders -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

variable {k H G : Type} [Field k] [Group H] [Group G] (X : FRep k (H × G))

abbrev down := X.comp (MonoidHom.inr H G)

def downLinHom (τ : FRep k (H × G)) :
    (down (τ.linHom X)).Equiv ((down τ).linHom (down X)) :=
  .mk (.refl _ _) fun g => LinearMap.ext fun f => LinearMap.ext fun t => by
    change τ →ₗ[k] X at f
    change X.ρ (1,g) (f (τ.ρ (1,g)⁻¹ t)) = X.ρ (1,g) (f (τ.ρ (1,g⁻¹) t))
    rw [show ((1,g) : H × G)⁻¹ = (1,g⁻¹) from Prod.ext inv_one rfl]

def act (h : H) : (down X).Hom (down X) :=
  FRep.Hom.mk' _ _ (X.ρ (h,1)) fun g x => by
    change X.ρ (h,1) (X.ρ (1,g) x) = X.ρ (1,g) (X.ρ (h,1) x)
    simp_rw [← Module.End.mul_apply, ← map_mul]
    simp

lemma act_one (x) : act X 1 x = x :=
  congrArg (fun f => f x) (map_one X.ρ)

lemma act_mul (h j) (x) : act X (h * j) x = act X h (act X j x) := by
  change X.ρ (h * j,1) x = X.ρ (h,1) (X.ρ (j,1) x)
  simp_rw [← Module.End.mul_apply, ← map_mul]
  simp

lemma together (h g x) : X.ρ (h,g) x = act X h ((down X).ρ g x) := by
  change _ = X.ρ (h,1) (X.ρ (1,g) x)
  simp_rw [← Module.End.mul_apply, ← map_mul]
  simp

abbrev partSpace : Submodule k (down X) :=
  (X.comp (MonoidHom.inl H G)).ρ.invariants

lemma mem_partSpace (x) : x ∈ partSpace X ↔ ∀ h, act X h x = x := Iff.rfl

@[instance_reducible]
def part : FRep k G :=
  FRep.of <| (down X).ρ.subrepresentation (partSpace X) (by
    intro g x hx
    rw [mem_partSpace] at *
    intro h
    exact ((act X h).comm g x).trans (congrArg _ (hx h)))

def addBack : (part X).Hom (down X) := ⟨(partSpace X).subtype, fun _ => rfl⟩

lemma addBack_injective : Function.Injective (addBack X) := Subtype.val_injective

lemma act_addBack (h x) : act X h (addBack X x) = addBack X x :=
  (mem_partSpace X _).mp x.property h

variable [Fintype H]

def avg : (down X).Hom (down X) := (Fintype.card H : k)⁻¹ • ∑ h, act X h

lemma avg_apply (x) : avg X x = (Fintype.card H : k)⁻¹ • ∑ h, act X h x := by
  let p : (down X).Hom (down X) →ₗ[k] down X := ⟨⟨fun f => f x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change p (avg X) = _
  rw [avg, map_smul, map_sum]
  rfl

lemma act_avg (h x) : act X h (avg X x) = avg X x := by
  rw [avg_apply, map_smul, map_sum]
  simp_rw [← act_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft h) (fun j => act X j x)

def project : (down X).Hom (part X) :=
  FRep.Hom.mk' _ _ ((avg X).toLinearMap.codRestrict (partSpace X) (fun x h => act_avg X h x))
    (fun g x => Subtype.ext ((avg X).comm g x))

lemma addBack_project (x) : addBack X (project X x) = avg X x := rfl

variable [CharZero k]

lemma avg_fixed (x) (hx : ∀ h, act X h x = x) : avg X x = x := by
  rw [avg_apply]
  simp_rw [hx, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
  rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]

lemma project_addBack (x) : project X (addBack X x) = x :=
  Subtype.ext (avg_fixed X _ (fun h => act_addBack X h x))

lemma char_part (g) :
    (part X).char g = (Fintype.card H : k)⁻¹ * ∑ h, X.char (h,g) := by
  let f := (project X).toLinearMap ∘ₗ (down X).ρ g
  have fg : (part X).ρ g = f ∘ₗ (addBack X).toLinearMap := LinearMap.ext fun x => by
    change _ = project X ((down X).ρ g (addBack X x))
    rw [← (addBack X).comm, project_addBack]
  have gf : (addBack X).toLinearMap ∘ₗ f = (Fintype.card H : k)⁻¹ • ∑ h, X.ρ (h,g) :=
    LinearMap.ext fun x => by
      rw [LinearMap.smul_apply, LinearMap.sum_apply]
      change avg X ((down X).ρ g x) = _
      rw [avg_apply]
      simp_rw [together]
  rw [FRep.char, fg, LinearMap.trace_comp_comm', gf, map_smul, map_sum]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.Poly

namespace OAI.NumberTheory.Langlands.BlochKato.Poly

variable {E F H : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Group H]

namespace Family

variable (Y : Family E F H) (x : View E) (χ : FRep ℂ (H × AbsGal F))

abbrev transferRep := χ.map x.ι.symm.toRingHom

abbrev twAll := (transferRep x χ).linHom (Y.split x)

def twist := part (Y.twAll x χ)

def order [LocalWDData] : ℤ := (Y.twist x χ).ordL x.ι ∅

end Family

/-- Parity input for the field descent, formulated in terms of twists. -/
def ParityTheorem [PeriodRings] [LocalWDData] : Prop :=
  ∀ {E F H : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H],
    ∀ Y : Family E F H, Y.Healthy → (E →+* ℝ) →
    ∀ x χ, HasAlt χ 1 → χ.OpenKer →
    (Y.twist x χ).Geometric → (Y.twist x χ).HasWeight x.ι (-1) →
    Even (Y.order x χ)

end OAI.NumberTheory.Langlands.BlochKato.Poly

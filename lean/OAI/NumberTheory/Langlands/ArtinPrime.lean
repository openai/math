module

public import OAI.NumberTheory.Langlands.FinPlace.Relative
public import OAI.NumberTheory.Langlands.MotionArtin
public import OAI.NumberTheory.Langlands.Displacement
public import OAI.NumberTheory.Langlands.MotionProjection
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.LFieldLocal

/-!
# Good at an Artin quotient iff unramified
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]


lemma goodPrime_at_std (v : FinPlace ℚ) (E : Type*) [Group E]
    (f : K →* E) (P : Prolong K (.id ℚ) v) :
    goodPrime K v {k | f k = 1} ↔
      ∀ z : P.D, P.time z = 1 → f z.val.2 = 1 := by
  constructor
  · intro h z ht
    change z.val.1 = 1 at ht
    exact h P.pt P.place _ (by rw [← ht]; exact z.property)
  · intro h x hx k hk
    change f k = 1
    obtain ⟨g,e⟩ := (PlacePt.rational_eq ..).mp (hx.trans P.place.symm)
    have n : (1,g.2 * k * g.2⁻¹) ∈ P.pt.D := by
      rw [show (1,g.2 * k * g.2⁻¹) = g * (1,k) * g⁻¹ by ext <;> simp]
      change _ • P.pt = _
      change (1,k) • x = x at hk
      rw [← e, mul_smul,inv_smul_smul,mul_smul,hk]
    have b : f (g.2*k*g.2⁻¹) = 1 :=
      h ⟨(ZF.rational K _).symm (1,g.2*k*g.2⁻¹), n⟩ rfl
    simp only [map_mul,map_inv,mul_inv_eq_one,mul_eq_left] at b
    exact b

variable [StabProjection K]

open LocalWeil


theorem goodPrime_artin_iff (v : FinPlace ℚ) (F : GField) :
    goodPrime K v (LieQuotient.artin K F).kernel ↔ v.Unram F := by
  let P := Prolong.std K (.id ℚ) (v : Place ℚ)
  let f := (GalCompact.artin K F).toMonoidHom
  have e (z : P.D) : F.proj (v.loc.galMap (P.toGal z)) = f z.val.2 := by
    rw [show v.loc=P.loc from rfl, P.galMap_toGal]
    change _ = F.proj (TimeGroup.gal K (ZF.subtype K _ z.val))
    rw [← ZF.galMap_gal]
    simp
  rw [LieQuotient.kernel_artin,F.unram_iff]
  change goodPrime K v {k | f k = 1} ↔ _
  rw [goodPrime_at_std K _ _ _ P]
  constructor
  · intro h σ hs
    rw [AbsGal.mem_inertia] at hs
    obtain ⟨w,rfl,d⟩ := exists_lift_na σ 0 (by simp [hs])
    obtain ⟨z,j,t⟩ := P.exists_toGal_time w
    rw [← j,e]
    exact h z (Multiplicative.toAdd.injective (by simp [t,ntime_apply_na,d]))
  · intro h z hz
    rw [← e]
    apply h
    have u := ntime_apply_na (P.toWeil z)
    rw [P.ntime_toWeil,hz] at u
    have d := (mul_eq_zero.mp u.symm).resolve_right
      (Real.log_pos (by exact_mod_cast one_lt_resCard _)).ne'
    rw [Int.cast_eq_zero] at d
    rw [AbsGal.mem_inertia,← P.toGalois_toWeil]
    apply Multiplicative.toAdd.injective
    rw [degree_toGalois,d]; simp

end OAI.NumberTheory.Langlands


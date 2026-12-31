module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Chime
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Octave
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.PlacesBasic
import OAI.NumberTheory.Langlands.AbsoluteIndices
import OAI.NumberTheory.Langlands.WeightSum
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Kummer label sharpens shard cost
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

namespace Chime.Bell

variable {ℓ p : ℕ} [Fact ℓ.Prime] (B : Bell ℓ p)

private def subgroup : OpenSubgroup Gal where
  carrier := {g | pale ℓ g = 1 ∧ B.κ g = 0}
  one_mem' := ⟨map_one _, B.κ_one⟩
  mul_mem' := by
    rintro a b ⟨h,e⟩ ⟨k,f⟩
    exact ⟨by rw [map_mul,h,k,one_mul],by rw [B.adds h,e,f,add_zero]⟩
  inv_mem' := by
    rintro a ⟨h,e⟩
    exact ⟨by rw [map_inv,h,inv_one], by rw [← zero_add (B.κ a⁻¹), ← e,
      ← B.adds h, mul_inv_cancel, B.κ_one, e]⟩
  isOpen' := ((pale_lc ℓ) {1}).inter (B.κ_lc {0})

private lemma normal : B.subgroup.toSubgroup.Normal := by
  constructor
  rintro a ⟨h,e⟩ b
  refine ⟨by rw [map_mul,map_mul,h,mul_one,map_inv,mul_inv_cancel], ?_⟩
  rw [mul_assoc, B.κ_mul, B.adds h,e,zero_add,← B.κ_mul,mul_inv_cancel,B.κ_one]

private lemma sharp : ∃ E : GField,
    (∀ a b, pale ℓ a = 1 → pale ℓ b = 1 → B.κ a = B.κ b → E.proj a = E.proj b) ∧
    (∃ t : E, t ^ ℓ = p) := by
  let E := GField.fixed _ B.normal
  have s : E.U = B.subgroup := GField.U_fixed ..
  refine ⟨E, fun a b h k e => ?_, ?_⟩
  · rw [← mul_inv_eq_one,← map_inv,← map_mul,E.proj_eq_one,s]
    exact ⟨by rw [map_mul,h,map_inv,k,one_mul,inv_one], by
      rw [B.adds h,e,← B.adds k,mul_inv_cancel,B.κ_one]⟩
  have mem : E.base.bar B.α ∈ Set.range (algebraMap E (AlgClosure E)) := by
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro g
    rw [← E.base.bar_galMap]
    have h : E.base.galMap g ∈ B.subgroup := by rw [← s]; exact ⟨g,rfl⟩
    rw [B.apply,h.2,ZMod.val_zero,pow_zero,one_mul]
  obtain ⟨t,h⟩ := mem
  exact ⟨t,(algebraMap E (AlgClosure E)).injective
    (by rw [map_pow,h,← map_pow,B.pow,map_natCast,map_natCast])⟩

variable {F : Type} [Field F] [NumberField F]

private lemma ram {n : ℕ} (w : FinPlace F) (x : w.Comp)
    (h : ‖x ^ n‖ = ‖(w.p.val : w.Comp)‖) : n ≤ absRamIndex w.Comp := by
  have e := ordInt_zpow x (n : ℤ)
  rw [zpow_natCast,ordInt,ord_eq_ord.mpr h,← w.resChar_comp,ord_resChar] at e
  apply Nat.le_of_dvd (absRamIndex_pos _)
  rw [← WithTop.coe_natCast,WithTop.untopD_coe] at e
  have d : (n : ℤ) ∣ absRamIndex w.Comp := ⟨_,e⟩
  exact_mod_cast d

lemma unpitched (v : FinPlace ℚ) (x : v.Comp) : ‖x ^ ℓ‖ ≠ ‖(v.p.val : v.Comp)‖ := by
  intro h
  have d := Place.weight_rat v
  simp only [Place.weight,Module.finrank_self,Nat.cast_one,div_one] at d
  have q : absDegree v.Comp = 1 := by exact_mod_cast d
  rw [← absRamIndex_mul_absResDegree] at q
  exact (Fact.out (p := ℓ.Prime)).one_lt.not_ge
    ((ram v x h).trans ((mul_eq_one.mp q).1).le)

/-- Residue cardinal compatibility (`FinPlace.Residue`). -/
def Residues : Prop :=
  ∀ {L : Type} [Field L] [NumberField L] (w : FinPlace L), resCard w.Comp = w.q

variable (v : FinPlace ℚ)

private lemma bound (res : Residues) (u : Place F)
    (h : u.restrict (algebraMap ℚ F) = v) (t : F) (e : t ^ ℓ = v.p.val) :
    u.period / (u.weight * Module.finrank ℚ F) ≤ v.toPlace.period / ℓ := by
  cases u with
  | infinite _ =>
      rw [Place.infinite_period,zero_div]
      exact div_nonneg (Place.period_nonneg _) (by positivity)
  | finite w =>
    have pe : w.p = v.p := by
      rw [← w.p_restrict (algebraMap ℚ F), Place.finite_inj.mp h]
    have cost := ram (n := ℓ) w (algebraMap F w.Comp t)
      (by rw [← map_pow,e,pe,map_natCast])
    have g : (Module.finrank ℚ F : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr Module.finrank_pos).ne'
    rw [Place.weight,div_mul_cancel₀ _ g]
    refine (div_le_div_iff₀ (Nat.cast_pos.mpr (absDegree_pos _))
      (Nat.cast_pos.mpr (NeZero.pos ℓ))).mpr ?_
    calc
      _ ≤ w.toPlace.period * absRamIndex w.Comp := by
        gcongr
        exact Place.period_nonneg _
      _ = _ := by
        rw [Place.finite_period,Place.finite_period,v.q_rat,← absRamIndex_mul_absResDegree,
          ← res w,resCard_eq_resChar_pow,w.resChar_comp,pe,Nat.cast_pow,Real.log_pow,
          Nat.cast_mul]
        ring

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

theorem sharpen (res : Residues) (h : p = v.p.val) :
    ∃ E : GField,
    (∀ a b, pale ℓ a = 1 → pale ℓ b = 1 → B.κ a = B.κ b → E.proj a = E.proj b) ∧
    ∀ x : PlacePt K, x.rational = v → shard x E ≤ v.toPlace.period / ℓ := by
  obtain ⟨E,r,t,e⟩ := B.sharp
  exact ⟨E,r,fun x k =>
    bound v res _ ((x.restrict_rational _).trans k) t (by rwa [← h])⟩

end Chime.Bell
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

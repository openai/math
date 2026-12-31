module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Ripple
public import OAI.NumberTheory.Langlands.LatticeModifications.Sunset
import OAI.NumberTheory.Langlands.WittFrobenius
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# The even sunset on standard nonnegative turns
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}

namespace LatticeModifications

open Wall Polynomial

private lemma eval_injective {G : Ground} (K : FieldOver G)
    (t : unitBall K.K) (hne : t ≠ 0) (ht : ‖t‖ < 1) :
    Function.Injective (K.evalAt t) := by
  apply transcendental_iff_injective.mp
  intro h
  let L := integralClosure G.k (unitBall K.K)
  let a : L := ⟨t, h.isIntegral⟩
  obtain ⟨z,hz⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := G.k)).2 a
  obtain ⟨n,hn,k⟩ := G.periodic z
  have e : a ^ G.p ^ n = a := by rw [← hz, ← map_pow, k]
  have e' : t ^ G.p ^ n = t := congrArg Subtype.val e
  have hp := Fact.out (p := G.p.Prime)
  have hlt := pow_lt_self_of_lt_one₀ (norm_pos_iff.mpr hne) ht (one_lt_pow₀ hp.one_lt hn.ne')
  rw [← norm_pow,e'] at hlt
  exact hlt.false

variable {S : FieldSetup F} {l : S.Scope p}

lemma Sunset.Tagged.polynomial_eq {s : Sunset l} {z u} (h : s.Tagged z u) :
    s.polynomial z = u := by
  apply eval_injective l.field s.t s.nonzero s.small
  have e := (show s.Taggable z from ⟨_,h⟩).tagged.2.symm.trans h.2
  have k := congrArg (fun x => x.coeff 0) (sub_right_inj.mp e)
  simpa using k

end LatticeModifications

namespace Tilt

variable (p : Nat.Primes)

private lemma exists_half :
    ∃ x : unitBall (Tilt p (Cp p)), x ^ 2 = pFlat p := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (pFlat p : Tilt p (Cp p)) (n := 2) (by decide)
  have : ‖x‖ ≤ 1 := by
    by_contra! h
    have k : ‖x‖ ^ 2 ≤ 1 := by rw [← norm_pow,hx]; exact (pFlat p).property
    exact k.not_gt (one_lt_pow₀ h (by decide))
  exact ⟨⟨x,this⟩,Subtype.ext hx⟩

def halfFlat := (exists_half p).choose

lemma halfFlat_sq : halfFlat p ^ 2 = pFlat p :=
  (exists_half p).choose_spec

end Tilt

namespace LatticeModifications.FieldSetup.Scope

open Polynomial

variable {S : FieldSetup F} (l : S.Scope p) (floor : ℕ)

abbrev evening : Sunset l where
  t := Tilt.pFlat p
  nonzero := by
    change Tilt.pFlat p ≠ 0
    rw [← norm_pos_iff,Tilt.norm_pFlat]
    have := p.property.pos
    positivity
  small := by
    change ‖Tilt.pFlat p‖ < 1
    rw [Tilt.norm_pFlat]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)
  floor := floor

abbrev twilight : Sunset l where
  t := Tilt.halfFlat p
  floor := floor
  nonzero := by
    change Tilt.halfFlat p ≠ 0
    intro h
    apply (l.evening 0).nonzero
    change Tilt.pFlat p = 0
    rw [← Tilt.halfFlat_sq,h]
    simp
  small := by
    change ‖Tilt.halfFlat p‖ < 1
    by_contra! h
    have k := one_le_pow₀ h (n := 2)
    rw [← norm_pow,Tilt.halfFlat_sq] at k
    exact k.not_gt (l.evening 0).small

lemma twilight_sq : (l.twilight floor).t ^ 2 = Tilt.pFlat p :=
  Tilt.halfFlat_sq p

open Wall in
private lemma eval_X_pow {G : Ground} (K : FieldOver G)
    (t : unitBall K.K) (n : ℕ) :
    K.evalAt t (Polynomial.X ^ n) = t ^ n := by
  rw [map_pow,FieldOver.evalAt,aeval_X]

private lemma tagged_none (s : Sunset l) :
    s.Tagged (Coil.hue p none) 0 :=
  ⟨by simp, by simp [Coil.hue,Coil.pTag]⟩

private lemma tagged_poly (s : Sunset l) (d : ℕ) (hd : d ≠ 0)
    (e : s.t ^ d = Tilt.pFlat p) (n : ℕ) :
    s.Tagged (Coil.hue p (some n)) (Polynomial.X ^ (d * p.val ^ n)) := by
  have hp : p.val ^ n ≠ 0 := pow_ne_zero _ p.property.ne_zero
  refine ⟨by rw [eval_pow,eval_X,zero_pow (mul_ne_zero hd hp)], ?_⟩
  have hk : ‖(AG.pfrobEquiv _ p.val ^ (n : ℤ)) (Tilt.pFlat p)‖ < 1 := by
    rw [zpow_natCast,Witt.pfrobEquiv_pow_apply,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (l.evening 0).small hp
  have : Coil.hue p (some n) = Tag.standard p _ hk := Tag.F_standard ..
  rw [this,Tag.standard_α,zpow_natCast,Witt.pfrobEquiv_pow_apply]
  rw [eval_X_pow,pow_mul,e]

private lemma can_tag (s : Sunset l) (d : ℕ) (hd : d ≠ 0)
    (e : s.t ^ d = Tilt.pFlat p) (i : Option ℤ) (h : ∀ j ∈ i, (0 : ℤ) ≤ j) :
    s.Taggable (Coil.hue p i) := by
  cases i with
  | none => exact ⟨_,tagged_none l s⟩
  | some j =>
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (h j rfl)
    exact ⟨_, tagged_poly l s d hd e n⟩

lemma evening_hue (i : Option ℤ) (h : ∀ j ∈ i, (0 : ℤ) ≤ j) :
    (l.evening floor).Taggable (Coil.hue p i) := by
  exact can_tag l _ 1 one_ne_zero (pow_one _) i h

lemma twilight_hue (i : Option ℤ) (h : ∀ j ∈ i, (0 : ℤ) ≤ j) :
    (l.twilight floor).Taggable (Coil.hue p i) :=
  can_tag l _ 2 (by decide) (l.twilight_sq floor) i h

lemma twilight_none :
    (l.twilight floor).Tagged (Coil.hue p none) 0 := tagged_none l _

lemma twilight_hue_poly (n : ℕ) :
    (l.twilight floor).Tagged (Coil.hue p (some n)) (Polynomial.X ^ (2 * p.val ^ n)) :=
  tagged_poly l _ 2 (by decide) (l.twilight_sq floor) n

end LatticeModifications.FieldSetup.Scope

namespace ArithmeticShtukas

open LatticeModifications

variable {g : Config F} (l : g.setup.Scope p) (floor : ℕ)
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {v : Visit g K}

lemma Visit.OK.evening (h : v.OK) :
    (l.evening floor).Fits (g.ripple l v.l v.r) := by
  rintro (i|i)
  · exact l.evening_hue floor (some (v.l.turn i)) (by simpa using h.left.nonneg i)
  · exact Fin.elim0 i

lemma Visit.OK.twilight (h : v.OK) :
    (l.twilight floor).Fits (g.ripple l v.l v.r) := by
  rintro (i|i)
  · exact l.twilight_hue floor (some (v.l.turn i)) (by simpa using h.left.nonneg i)
  · exact Fin.elim0 i

end ArithmeticShtukas
end OAI.NumberTheory.Langlands

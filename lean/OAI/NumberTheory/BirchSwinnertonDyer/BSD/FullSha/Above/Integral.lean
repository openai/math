module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.SeedClose

/-!
# Valuation rings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2 Filter


open IsLocalRing

namespace Above

variable {q : Nat.Primes} (u : Above q)

def valRing : ValuationSubring Qbar where
  carrier := {x | u.abs x ≤ 1}
  zero_mem' := by change u.abs 0 ≤ 1; simp
  one_mem' := by change u.abs 1 ≤ 1; simp
  neg_mem' := by simp
  add_mem' := u.add_le
  mul_mem' := u.mul_le
  mem_or_inv_mem' x := (le_or_gt (u.abs x) 1).imp id fun h => by
    change u.abs x⁻¹ ≤ 1
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ h.le

abbrev VR := ↥u.valRing

abbrev inc : u.VR →+* Qbar := algebraMap _ _

lemma inc_abs (a : u.VR) : u.abs (u.inc a) ≤ 1 := a.2

lemma inc_inj : Function.Injective u.inc := Subtype.val_injective


lemma unit_VR (x : u.VR) : IsUnit x ↔ u.abs (u.inc x) = 1 := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨y,h⟩
    have := u.mul_le (a:=u.inc x) le_rfl (u.inc_abs y)
    rw [← map_mul,h,map_one,map_one] at this
    exact (u.inc_abs x).antisymm this
  · intro h
    have ne : u.inc x ≠ 0 := u.abs.pos_iff.mp (by rw [h]; simp)
    refine ⟨⟨(u.inc x)⁻¹, ?_⟩,u.inc_inj (mul_inv_cancel₀ ne)⟩
    change u.abs _ ≤ _
    rw [map_inv₀,h,inv_one]

lemma residue_VR (x y : u.VR) :
    residue u.VR x = residue u.VR y ↔ u.abs (u.inc x - u.inc y) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← map_sub]
  change ¬IsUnit _ ↔ _
  rw [u.unit_VR]
  exact (u.inc_abs _).lt_iff_ne.symm

lemma nat_unit {n : ℕ} (h : ¬ q.val ∣ n) : IsUnit (n : u.VR) := by
  rw [u.unit_VR,map_natCast,← Rat.cast_natCast (α:=Qbar)]
  change u.val.abs _ = _
  rw [u.val.abs_base,u.property]
  change ‖algebraMap ℚ ℚ_[q.val] n‖ = _
  rw [map_natCast,Padic.norm_natCast_eq_one_iff,q.property.coprime_iff_not_dvd]
  exact h


lemma exists_ball_reduction {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S) (p : u.VR →+* S),
      IsLocalHom p ∧ ∀ x y, p x = p y ↔ u.abs (u.inc x - u.inc y) ≤ r := by
  let I : Ideal u.VR := {
    carrier := {x | u.abs (u.inc x) ≤ r}
    zero_mem' := by simpa
    add_mem' := by
      intro _ _ hx hy
      change u.abs (u.inc (_+_)) ≤ _
      rw [map_add]
      exact u.add_le hx hy
    smul_mem' := by
      intro a x hx
      change u.abs (u.inc (a*x)) ≤ _
      rw [mul_comm,map_mul]
      exact u.mul_le hx (u.inc_abs a)
  }
  have : Nontrivial (u.VR ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (by
    rw [Ne, Ideal.eq_top_iff_one]
    change ¬ u.abs (u.inc 1) ≤ r
    rw [map_one,map_one,not_le]
    exact hr')
  let p := Ideal.Quotient.mk I
  have : IsLocalHom p := .of_surjective _ Ideal.Quotient.mk_surjective
  refine ⟨_,_, .of_surjective p Ideal.Quotient.mk_surjective,p,this, ?_⟩
  intro x y
  rw [← map_sub]
  exact Ideal.Quotient.eq


lemma eventually_abs_le_one (x : Qbar) :
    ∀ᶠ q in cofinite, ∀ u : Above q, u.abs x ≤ 1 := by
  have hx : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ _).mpr (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨n,ne,hn⟩ := hx.exists_integral_multiple
  have : ∀ᶠ q : Nat.Primes in cofinite, n.natAbs < q.val :=
    eventually_cofinite.mpr (by
      simp only [not_lt]
      exact (Set.finite_Iic n.natAbs).preimage Subtype.val_injective.injOn)
  filter_upwards [this] with q h u
  have hunit : IsUnit (n : u.VR) := by
    have ha := u.nat_unit (n:=n.natAbs)
      (fun hd => h.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) hd))
    cases n with
    | ofNat n => simpa using ha
    | negSucc n => rw [Int.cast_negSucc]; exact ha.neg
  rw [u.unit_VR,map_intCast] at hunit
  simpa only [zsmul_eq_mul,map_mul,hunit,one_mul] using AbsPlace.abs_le_one u.not_isArch hn


lemma eventually_lands {R : Type} [CommRing R] [Algebra.FiniteType ℤ R]
    (f : R →+* Qbar) :
    ∀ᶠ q in cofinite, ∀ u : Above q, ∃ a, u.inc.comp a = f := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R:=ℤ) (A:=R)
  have : ∀ᶠ q in cofinite, ∀ i : s, ∀ u : Above q, u.abs (f i.val) ≤ 1 :=
    eventually_all.mpr fun _ => eventually_abs_le_one _
  filter_upwards [this] with q h u
  suffices h : ∀ x, u.abs (f x) ≤ 1 from ⟨f.codRestrict u.valRing h,rfl⟩
  intro x
  apply Algebra.adjoin_induction (R:=ℤ) (s:= (s : Set R))
    (p:=fun x _ => u.abs (f x) ≤ 1) (fun x hx => h ⟨x,hx⟩ u)
  · intro n
    rw [algebraMap_int_eq,Int.coe_castRingHom,map_intCast]
    exact u.nonarch.apply_intCast_le_one (by simp) (by simp) (by simp)
  · intros; rw [map_add]; exact u.add_le ‹_› ‹_›
  · intros; rw [map_mul]; exact u.mul_le ‹_› ‹_›
  · rw [hs]; trivial

end Above
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

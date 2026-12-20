module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Arc
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Arc over a smaller series ring

For Cartier checks over a non-Noetherian local ring, we want a ring of
arcs in which any series whose reduction over residue is nonzero is regular.
We take series whose coefficients lie in some finite-type algebra over a
fixed Noetherian ring in the base.

In particular the origin arc can be run in such a ring.
-/

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SmallArc

open PowerSeries IsLocalRing

variable {A : Type} [CommRing A] [IsLocalRing A]

def ideal (g : A⟦X⟧) : Ideal A := Ideal.span (Set.range fun n => coeff n g)

theorem regular {f g : A⟦X⟧} (hf : map (residue A) f ≠ 0) (hg : (ideal g).FG)
    (e : f*g = 0) : g = 0 := by
  classical
  have hf' : ∃ n, IsUnit (coeff n f) := by
    by_contra! h
    apply hf
    ext n
    rw [coeff_map, map_zero, ← not_ne_iff, residue_ne_zero_iff_isUnit]
    exact h n
  let d := Nat.find hf'
  have hd : IsUnit (coeff d f) := Nat.find_spec hf'
  let I := ideal g
  have hc (n : ℕ) : coeff n g ∈ I := Ideal.subset_span (Set.mem_range_self n)
  suffices I = ⊥ by
    ext n
    rw [map_zero]
    have := this ▸ hc n
    exact this
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) I hg _
    (jacobson_eq_maximalIdeal _ bot_ne_top).ge
  let J := maximalIdeal A * I
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨n,rfl⟩
  change coeff n g ∈ J
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [← J.unit_mul_mem_iff_mem hd]
    have e := congrArg (coeff (d+n)) e
    rw [coeff_mul, ← Finset.add_sum_erase _ _ (a := (d,n)) (by simp), map_zero,
      add_eq_zero_iff_eq_neg] at e
    rw [e]
    apply neg_mem
    apply Ideal.sum_mem
    rintro ⟨i,j⟩ h
    simp [Prod.ext_iff] at h
    by_cases hi : i < d
    · have hi' : coeff i f ∈ maximalIdeal A := Nat.find_min hf' hi
      exact Ideal.mul_mem_mul hi' (hc _)
    · exact J.mul_mem_left _ (ih j (by omega))

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]

private theorem fg_adj (a : A) : (Algebra.adjoin R ({a} : Set A)).FG := by
  classical
  exact ⟨{a}, by simp⟩

def small : Subalgebra A A⟦X⟧ where
  carrier := {f | ∃ S : Subalgebra R A, S.FG ∧ ∀ n, coeff n f ∈ S}
  add_mem' := by
    rintro f g ⟨S, hs, hf⟩ ⟨T, ht, hg⟩
    refine ⟨S ⊔ T, hs.sup ht, fun n => ?_⟩
    rw [map_add]
    exact add_mem ((show S ≤ S ⊔ T from le_sup_left) <| hf n)
      ((show T ≤ S ⊔ T from le_sup_right) <| hg n)
  mul_mem' := by
    rintro f g ⟨S, hs, hf⟩ ⟨T, ht, hg⟩
    refine ⟨S ⊔ T, hs.sup ht, fun n => ?_⟩
    rw [coeff_mul]
    exact sum_mem fun i _ => mul_mem
      ((show S ≤ S ⊔ T from le_sup_left) (hf i.1))
      ((show T ≤ S ⊔ T from le_sup_right) (hg i.2))
  algebraMap_mem' a := by
    refine ⟨Algebra.adjoin R {a}, ?_, ?_⟩
    · exact fg_adj R A a
    intro n
    rw [algebraMap_eq, coeff_C]
    split
    · exact Algebra.subset_adjoin rfl
    · exact zero_mem _

variable {A}

theorem small_fg [IsNoetherianRing R] (g : small R A) : (ideal g.val).FG := by
  obtain ⟨S, hs, hg⟩ := g.property
  have := S.fg_iff_finiteType.mp hs
  have := Algebra.FiniteType.isNoetherianRing R S
  let c : ℕ → S := fun n => ⟨_, hg n⟩
  let h := Ideal.FG.map (IsNoetherian.noetherian (Ideal.span (Set.range c))) S.val.toRingHom
  rw [Ideal.map_span, ← Set.range_comp] at h
  exact h

theorem small_unit (f : small R A) (hu : IsUnit (constantCoeff f.val)) : IsUnit f := by
  obtain ⟨S, hs, hf⟩ := f.property
  obtain ⟨a,e⟩ := isUnit_iff_exists_inv.mp hu
  let T := Algebra.adjoin R ({a} : Set A)
  let U := S ⊔ T
  have ha : a ∈ U := (show T ≤ U from le_sup_right) (Algebra.subset_adjoin rfl)
  let i := U.val.toRingHom
  let g : PowerSeries U := mk fun n => ⟨_, (show S ≤ U from le_sup_left) (hf n)⟩
  have hg : map i g = f.val := by
    ext n
    rw [coeff_map, coeff_mk]
    rfl
  have hgc : IsUnit (constantCoeff g) := by
    rw [← hg, ← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff] at e
    exact isUnit_iff_exists_inv.mpr ⟨⟨a,ha⟩, Subtype.ext e⟩
  obtain ⟨h,hh⟩ := isUnit_iff_exists_inv.mp (isUnit_iff_constantCoeff.mpr hgc)
  have hm : map i h ∈ small R A := by
    refine ⟨U, hs.sup (fg_adj R A a), fun n => ?_⟩
    rw [coeff_map]
    exact (coeff n h).property
  refine isUnit_iff_exists_inv.mpr ⟨⟨_,hm⟩, Subtype.ext ?_⟩
  change f.val * map i h = 1
  rw [← hg, ← map_mul, hh, map_one]

instance [IsLocalRing A] : IsLocalRing (small R A) := by
  apply of_isUnit_or_isUnit_one_sub_self
  intro f
  refine (isUnit_or_isUnit_one_sub_self (constantCoeff f.val)).imp (small_unit R f) ?_
  intro h
  apply small_unit R
  change IsUnit (constantCoeff (1 - f.val))
  rwa [map_sub,map_one]

/-- Coefficient lift from a power series ring over R. -/
def smallLift : R⟦X⟧ →+* small R A :=
  (map (algebraMap R A)).codRestrict _ fun f => by
    refine ⟨⊥, Subalgebra.fg_bot, fun n => ?_⟩
    rw [coeff_map]
    exact Subalgebra.algebraMap_mem _ _

variable (A) [IsLocalRing A]

def HasSmallArc (E : Curve) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S) (c : A →+* S)
      (f : S →+* A⟦X⟧) (P : E.Proj S),
    f.comp c = C ∧ IsLocalHom f ∧ P.map f = E.arc A ∧
    ∀ s, map (residue A) (f s) ≠ 0 → IsRegular s

include R in
theorem hasSmallArc_of [IsNoetherianRing R] [IsLocalRing R] (E : Curve) : HasSmallArc A E := by
  let f := (small R A).val.toRingHom
  let c := algebraMap A (small R A)
  refine ⟨small R A, inferInstance, inferInstance, c, f,
    (E.arc R).map (smallLift R), ?_, ?_, ?_, ?_⟩
  · exact algebraMap_eq
  · exact ⟨fun x hu => small_unit R x (hu.map constantCoeff)⟩
  · rw [Curve.Proj.map_map]
    exact E.map_map_arc (algebraMap R A)
  · intro s hs
    have h (g : small R A) (e : s*g = 0) : g = 0 :=
      Subtype.ext (regular hs (small_fg R g) (congrArg Subtype.val e))
    exact isRegular_iff_eq_zero_of_mul.mpr ⟨h, fun x e => h x ((mul_comm _ _).trans e)⟩

public theorem exists_small_arc (E : Curve) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S) (c : A →+* S)
      (f : S →+* A⟦X⟧) (P : E.Proj S),
    f.comp c = C ∧ IsLocalHom f ∧ P.map f = E.arc A ∧
    ∀ s, map (residue A) (f s) ≠ 0 → IsRegular s := by
  let g := Int.castRingHom A
  let I := (maximalIdeal A).comap g
  have h (x : I.primeCompl) : IsUnit (g x) :=
    notMem_maximalIdeal.mp x.property
  let i : Localization.AtPrime I →+* A := IsLocalization.lift h
  let := i.toAlgebra
  exact hasSmallArc_of (Localization.AtPrime I) A E

end OAI.NumberTheory.BSD.RADCOM.SmallArc

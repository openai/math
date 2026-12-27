module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EmpyreanKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ModN
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

/-!
# Selmer cardinality formulas
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function

namespace BSD.Common

namespace Modn

private theorem index_free (M : Type) [AddCommGroup M] [i : Module ℤ M]
    [Module.Finite ℤ M] [Module.Free ℤ M] (n : ℕ) :
    (nsmulAddMonoidHom (α:=M) n).range.index = n ^ Module.finrank ℤ M := by
  have h : i = AddCommGroup.toIntModule M := Subsingleton.elim ..
  subst i
  exact AddSubgroup.index_range_nsmul _ _

private theorem index_nsmul {M : Type} [AddCommGroup M] [Module.Finite ℤ M] (n : ℕ)
    (h : ∀ x : M, n • x = 0 → x = 0) :
    (nsmulAddMonoidHom (α:=M) n).range.index = n ^ Module.finrank ℤ M := by
  let T := Submodule.torsion ℤ M
  have : Finite T := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  have kt : T.mkQ.toAddMonoidHom.ker ≤ (nsmulAddMonoidHom n).range := by
    have i : Function.Injective (nsmulAddMonoidHom (α:=T) n) := by
      rw [injective_iff_map_eq_zero]
      exact fun x hx => Subtype.ext (h x.val (congrArg Subtype.val hx))
    intro x hx
    obtain ⟨y,hy⟩ := (Finite.surjective_of_injective i)
      ⟨x,Submodule.Quotient.mk_eq_zero T |>.mp hx⟩
    exact ⟨y.val,congrArg Subtype.val hy⟩
  rw [← AddSubgroup.index_map_eq _ T.mkQ_surjective kt]
  have e : ((nsmulAddMonoidHom n).range.map T.mkQ.toAddMonoidHom) =
      (nsmulAddMonoidHom n).range := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨T.mkQ y,(map_nsmul T.mkQ n y).symm⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨y,rfl⟩ := T.mkQ_surjective z
      exact ⟨_,⟨y,rfl⟩,map_nsmul T.mkQ n y⟩
  rw [e, ← finrank_quotient_eq_of_le_torsion (M':=T) le_rfl]
  let := Submodule.Quotient.module T
  exact index_free (M ⧸ T) _

lemma card_of_no_torsion (n : ℕ) {A : Type} [AddCommGroup A] [Module.Finite ℤ A]
    (h : ∀ x : A, n • x = 0 → x = 0) :
    Nat.card (Modn n A) = n ^ Module.finrank ℤ A := by
  unfold Modn
  exact index_nsmul n h

end Modn

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.Function.Exact.card_ses
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A →+ B} {g : B →+ C} (h : Exact f g)
    (hf : Injective f) (hg : Surjective g) :
    Nat.card B = Nat.card A * Nat.card C := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv,
    h.addMonoidHom_ker_eq, ← Nat.card_congr (AddMonoidHom.ofInjective hf).toEquiv, mul_comm]

namespace GS

variable {K : Type} [Field K] [NumberField K] [Places K]
  (G : GS K) [G.FiniteType] [G.IsSmooth] [G.GeomConnected]
  {H : GS K} [H.FiniteType] [H.IsSmooth] [H.GeomConnected]

section
variable (n : ℕ) [NeZero n]

/-- Finite-level Kummer injection. -/
def selMod : Modn n (G.pts K) →+ G.SelLev n :=
  Modn.lift n (G.selKummer n) fun _ => G.smul_selLev n _

@[simp] lemma selMod_mk (x : G.pts K) : G.selMod n (Modn.mk n x) = G.selKummer n x := rfl

lemma injective_selMod : Injective (G.selMod n) := by
  rw [injective_iff_map_eq_zero]
  intro x
  induction x with
  | h =>
    rw [selMod_mk,selKummer_eq_zero,Modn.mk_eq_zero]
    exact id

lemma onSel_selMod (f : G ⟶ H) (x : Modn n (G.pts K)) :
    f.onSel (.lev n) (G.selMod n x) = H.selMod n (Modn.map n (f.onPts _) x) := by
  induction x with
  | h x => simpa using G.onSel_selKummer n f x

lemma exact_selMod : Exact (G.selMod n) (G.selObsLev n) := by
  intro x
  rw [exact_selKummer_lev]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,G.selMod_mk n y⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := Modn.mk_surjective n y
    exact ⟨_,(G.selMod_mk n z).symm⟩

lemma card_selLev :
    Nat.card (G.SelLev n) = Nat.card (Modn n (G.pts K)) * Nat.card (ntors G.Sha n) :=
  (G.exact_selMod n).card_ses (G.injective_selMod n) (G.surjective_selObsLev n)

lemma surjective_selMod (hs : ∀ x : G.Sha, n • x = 0 → x = 0) :
    Surjective (G.selMod n) := by
  intro x
  exact (G.exact_selMod n x).mp (Subtype.ext (hs _ (G.selObsLev n x).property))

variable {p : Nat.Primes} (h : Slice.lev n ≤ .pri p) (ht : NoP (G.pts K) p)

/-- Kummer classes in Sel_{p∞}, modulo n. -/
def kModPri : Modn n (G.pts K) →+ G.SelPri p :=
  (G.selRaise h).comp (G.selMod n)

@[simp] lemma kModPri_mk (x : G.pts K) : G.kModPri n h (Modn.mk n x) = G.kPri h x := rfl

include ht

lemma injective_kModPri : Injective (G.kModPri n h) :=
  (G.injective_selRaise_pri n h ht).comp (G.injective_selMod n)

include h

lemma card_ntors_selPri :
    Nat.card (ntors (G.SelPri p) n) = Nat.card (G.SelLev n) :=
  Nat.card_congr (G.selLevEquiv n h ht).symm.toEquiv

variable [Module.Finite ℤ (G.pts K)]

lemma card_selLev_noP :
    Nat.card (G.SelLev n) = n ^ Module.finrank ℤ (G.pts K) * Nat.card (ntors G.Sha n) := by
  rw [G.card_selLev, Modn.card_of_no_torsion n (ht.lev h)]

lemma card_selLev_clean (hs : NoP G.Sha p) :
    Nat.card (G.SelLev n) = n ^ Module.finrank ℤ (G.pts K) :=
  (Nat.card_congr (Equiv.ofBijective _ ⟨G.injective_selMod n, G.surjective_selMod n
    (hs.lev h)⟩).symm).trans (Modn.card_of_no_torsion n (ht.lev h))
end

variable (p : Nat.Primes)

lemma noP_sha_of_div [Finite (G.ShaPrimary p)]
    (h : Surjective fun x : G.SelPri p => p.val • x) : NoP G.Sha p := by
  let f : G.ShaPrimary p →+ _ := nsmulAddMonoidHom p.val
  have hf : Surjective f := by
    intro x
    obtain ⟨y,rfl⟩ := G.surjective_selObsPri p x
    obtain ⟨z,rfl⟩ := h y
    exact ⟨G.selObsPri p z,(map_nsmul ..).symm⟩
  intro x hx
  let y : G.ShaPrimary p := ⟨x,Slice.lev_le_pri p G.Sha hx⟩
  have : y = 0 := Finite.injective_iff_surjective.mpr hf
    (by rw [map_zero]; exact Subtype.ext hx)
  exact congrArg Subtype.val this

/-- Lifting divisibility from Sha through the divisible Kummer kernel. -/
lemma lift_sha_mul (x : G.SelPri p) (k : ℕ)
    (h : ∃ y, p.val ^ k • y = G.selObsSlice (.pri p) x) :
    ∃ z, p.val ^ k • z = x := by
  obtain ⟨y,hy⟩ := h
  have hm : y ∈ PPrimary.part G.Sha p := by
    obtain ⟨i,hi⟩ := (G.selObsPri p x).property
    exact ⟨i+k,by rw [pow_add,mul_smul,hy]; exact hi⟩
  obtain ⟨z,hz⟩ := G.surjective_selObsPri p ⟨y,hm⟩
  have e : G.selObsSlice (.pri p) z = y := congrArg Subtype.val hz
  obtain ⟨w,-,hw⟩ := G.selObsPri_div p k (x - p.val ^ k • z) (by simp [e,hy])
  exact ⟨w+z,by simp [hw]⟩

variable [Module.Finite ℤ (G.pts K)] (ht : NoP (G.pts K) p)

include ht

lemma card_selLev_noprimary (hs : NoP G.Sha p) :
    Nat.card (G.SelLev p) = p.val ^ Module.finrank ℤ (G.pts K) :=
  G.card_selLev_clean p (Slice.lev_le_pri p) ht hs

lemma card_selLev_min {r : ℕ} (hr : r ≤ Module.finrank ℤ (G.pts K)) :
    Nat.card (G.SelLev p) = p.val ^ r ↔
      Module.finrank ℤ (G.pts K) = r ∧ NoP G.Sha p := by
  constructor
  · intro e
    rw [G.card_selLev_noP p (Slice.lev_le_pri p) ht] at e
    have eq : Module.finrank ℤ (G.pts K) = r := by
      by_contra ne
      exact (Nat.pow_lt_pow_right p.prop.one_lt (lt_of_le_of_ne hr (Ne.symm ne))).not_ge
        (Nat.le_of_dvd (pow_pos p.prop.pos _) ⟨_,e.symm⟩)
    rw [eq,Nat.mul_eq_left (pow_ne_zero _ p.prop.ne_zero),Nat.card_eq_one_iff_unique] at e
    exact ⟨eq, NoP.of_lev e.1⟩
  · rintro ⟨rfl,hs⟩
    exact G.card_selLev_noprimary p ht hs

lemma rank_zero_of_finite_selPri [Finite (G.SelPri p)] :
    Module.finrank ℤ (G.pts K) = 0 := by
  by_contra hr
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (Nat.card (G.SelPri p)) p.prop.one_lt
  have h := Slice.pow_le_pri p k
  have := Nat.card_le_card_of_injective _ (G.injective_kModPri _ h ht)
  rw [Modn.card_of_no_torsion _ (ht.lev h)] at this
  apply hk.not_ge
  apply le_trans _ this
  simpa only [pow_one] using Nat.pow_le_pow_right (pow_pos p.prop.pos k) (Nat.one_le_iff_ne_zero.mpr hr)

lemma selObsPri_bijective (hr : Module.finrank ℤ (G.pts K) = 0) :
    Bijective (G.selObsPri p) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, G.surjective_selObsPri p⟩
  intro x hx
  obtain ⟨k,y,rfl⟩ := (G.selObsPri_kernel p x).mp (congrArg Subtype.val hx)
  have := Modn.card_of_no_torsion _ (ht.lev (Slice.pow_le_pri p k))
  rw [hr,pow_zero,Nat.card_eq_one_iff_unique] at this
  rw [← kModPri_mk,this.1.allEq (Modn.mk _ y) 0,map_zero]

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer

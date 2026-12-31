module

public import OAI.GroupTheory.Langlands.GC.Size
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Elementary finite duality
-/

@[expose] public section

namespace OAI.GroupTheory.Langlands.GC

variable {A B C D : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D]

def Divisible (D : Type) [AddCommGroup D] : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ x : D, ∃ y, n • y = x

theorem Divisible.extend_inj (d : Divisible D) (f : A →+ B) (hf : Function.Injective f)
    (t : A →+ D) :
    ∃ u : B →+ D, ∀ x, u (f x) = t x := by
  let := divisibleByOfSMulRightSurj D ℕ (d _)
  let : DivisibleBy D ℤ := AddGroup.divisibleByIntOfDivisibleByNat D
  obtain ⟨u,hu⟩ := (Module.Baer.of_divisible D).extension_property_addMonoidHom f hf t
  exact ⟨u, DFunLike.congr_fun hu⟩

theorem Divisible.extend (d : Divisible D) (f : A →+ B) (t : A →+ D)
    (ht : ∀ x, f x = 0 → t x = 0) :
    ∃ u : B →+ D, ∀ x, u (f x) = t x := by
  obtain ⟨v,hv⟩ := exists_factor_surj f.rangeRestrict_surjective t
    (fun x hx ↦ ht x (congrArg Subtype.val hx))
  obtain ⟨u,hu⟩ := d.extend_inj f.range.subtype Subtype.val_injective v
  exact ⟨u,fun x ↦ (hu _).trans (hv x)⟩

def pre (D : Type) [AddCommGroup D] (f : A →+ B) : (B →+ D) →+ (A →+ D) :=
  AddMonoidHom.mk' (fun t ↦ t.comp f) fun _ _ ↦ AddMonoidHom.ext fun _ ↦ rfl

@[simp] theorem pre_apply (f : A →+ B) (t : B →+ D) (x) : pre D f t x = t (f x) := rfl

theorem SES.pre {f : A →+ B} {g : B →+ C} (h : SES f g) (d : Divisible D) :
    SES (pre D g) (pre D f) where
  inj _ _ e := AddMonoidHom.ext fun x ↦ by
    obtain ⟨x,rfl⟩ := h.surj x
    exact DFunLike.congr_fun e x
  exact t := by
    constructor
    · intro ht
      obtain ⟨u,hu⟩ := h.exists_factor t (fun x ↦ DFunLike.congr_fun ht x)
      exact ⟨u,AddMonoidHom.ext hu⟩
    · rintro ⟨u,rfl⟩
      ext
      rw [pre_apply,pre_apply,h.comp_zero,map_zero]; rfl
  surj t := by
    obtain ⟨u,hu⟩ := d.extend_inj _ h.inj t
    exact ⟨u,AddMonoidHom.ext hu⟩

theorem Divisible.exists_apply (d : Divisible D) (x : A) (y : D) (hy : addOrderOf x • y = 0) :
    ∃ u : A →+ D, u x = y := by
  obtain ⟨u,hu⟩ := d.extend (AddMonoidHom.mk' (fun z : ℤ ↦ z • x) (fun _ _ ↦ add_smul _ _ _))
    (AddMonoidHom.mk' (fun z : ℤ ↦ z • y) (fun _ _ ↦ add_smul _ _ _)) (by
      intro z hz
      obtain ⟨k,rfl⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hz
      change (_ * k) • y = 0
      rw [mul_comm,mul_smul,natCast_zsmul,hy,smul_zero])

  have : u ((1 : ℤ) • x) = (1 : ℤ) • y := hu 1
  rw [one_smul,one_smul] at this
  exact ⟨u,this⟩

/-- Torsion of order dividing n is cyclic of order n. -/
def GoodTorsion (D : Type) [AddCommGroup D] (n : ℕ) : Prop :=
  ∃ x : D, addOrderOf x = n ∧ ∀ y : D, n • y = 0 → ∃ k : ℤ, k • x = y

theorem separates (d : Divisible D) (x : A)
    (good : GoodTorsion D (addOrderOf x))
    (hall : ∀ t : A →+ D, t x = 0) : x = 0 := by
  obtain ⟨y,e,_⟩ := good
  obtain ⟨t,rfl⟩ := d.exists_apply x y (by rw [← e, addOrderOf_nsmul_eq_zero])
  rw [hall t, addOrderOf_zero] at e
  have := addOrderOf_nsmul_eq_zero x
  rwa [← e,one_smul] at this

open AddSubgroup

theorem card_dual_zmultiples (d : Divisible D) (x : A)
    (good : GoodTorsion D (addOrderOf x)) :
    Nat.card (zmultiples x →+ D) = addOrderOf x := by
  obtain ⟨y,e,h⟩ := good
  let z : zmultiples x := ⟨x, mem_zmultiples x⟩
  have hz : addOrderOf x • z = 0 := Subtype.ext (addOrderOf_nsmul_eq_zero x)
  let ev (f : zmultiples x →+ D) : zmultiples y :=
    ⟨f z, h _ (by rw [← map_nsmul,hz,map_zero])⟩
  have inj : Function.Injective ev := by
    intro f g hfg
    ext u
    obtain ⟨k,hk⟩ := u.2
    rw [← show k • z = u from Subtype.ext hk,map_zsmul,map_zsmul,
      show f z = g z from congrArg Subtype.val hfg]
  have surj : Function.Surjective ev := by
    rintro ⟨u,k,rfl⟩
    obtain ⟨f,hf⟩ := d.exists_apply x (k • y)
      (by rw [← e,smul_comm,addOrderOf_nsmul_eq_zero,smul_zero])
    exact ⟨f.comp (zmultiples x).subtype,Subtype.ext hf⟩
  rw [Nat.card_congr (Equiv.ofBijective ev ⟨inj,surj⟩),Nat.card_zmultiples,e]


theorem card_dual [Finite A] (d : Divisible D) (n : ℕ)
    (hk : ∀ x : A, n • x = 0)
    (good : ∀ m, m ≠ 0 → m ∣ n → GoodTorsion D m) :
    Nat.card (A →+ D) = Nat.card A := by
  induction hsize : Nat.card A using Nat.strong_induction_on generalizing A with
  | h size ih =>
    subst size
    cases subsingleton_or_nontrivial A with
    | inl h =>
      have : Subsingleton (A →+ D) := ⟨fun _ _ ↦ AddMonoidHom.ext fun x ↦ by
        rw [Subsingleton.elim x 0,map_zero,map_zero]⟩
      simp
    | inr h =>
      obtain ⟨x,hx⟩ := exists_ne (0 : A)
      let N := zmultiples x
      have ses := SES.quotient N
      have : Nontrivial N :=
        ⟨⟨⟨x,mem_zmultiples x⟩,0,fun he ↦ hx (congrArg Subtype.val he)⟩⟩
      have hlt : Nat.card (A ⧸ N) < Nat.card A := by
        rw [ses.card]
        exact lt_mul_of_one_lt_left (Nat.card_pos) Finite.one_lt_card
      have hk' : ∀ y : A ⧸ N, n • y = 0 := by
        intro y
        obtain ⟨y,rfl⟩ := ses.surj y
        rw [← map_nsmul,hk,map_zero]
      rw [(ses.pre d).card,ses.card,ih _ hlt hk' rfl,mul_comm]
      rw [card_dual_zmultiples d x (good _ (addOrderOf_pos x).ne'
        (addOrderOf_dvd_of_nsmul_eq_zero (hk x))),Nat.card_zmultiples]

end OAI.GroupTheory.Langlands.GC

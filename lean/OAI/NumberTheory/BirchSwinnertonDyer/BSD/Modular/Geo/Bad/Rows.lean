module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.GL2
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Labels for marking slots; change of frame

See [Results](../Results.lean) for how these calculations apply to
Kummer classes at spherical, Iwahori and full level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open Matrix

abbrev Row (q : Nat.Primes) := Fin 2 → ZMod q
abbrev HQ (q : Nat.Primes) := Auto.GL2 (ZMod q)

variable {q : Nat.Primes}

def AllRows (_h : HQ q) : Prop := True

def Upper (h : HQ q) : Prop := h 1 0 = 0

section Beneath

variable {F L : Type} [CommRing F] [Algebra ℂ F] [CommRing L] [Algebra ℂ L]

/-- Geometric orbit quotient for a q-level forgetful map. -/
structure Beneath (deck : HQ q → (F ≃ₐ[ℂ] F)) (D : HQ q → Prop) (i : L →ₐ[ℂ] F) :
    Prop where
  lift : ∀ {K : Type} [Field K] [IsAlgClosed K] (φ : L →+* K),
    ∃ ψ : F →+* K, ψ.comp i.toRingHom = φ
  orbit : ∀ {K : Type} [Field K] [IsAlgClosed K] (φ ψ : F →+* K),
    φ.comp i.toRingHom = ψ.comp i.toRingHom ↔ ∃ h, D h ∧ φ.comp (deck h).toAlgHom.toRingHom = ψ

end Beneath

/-- Action used when comparing q-frames. -/
def back (h : HQ q) (r : Row q) : Row q :=
  r ᵥ* h⁻¹.mat

def lastRow : Row q := ![0,1]

lemma back_one (r : Row q) : back 1 r = r := by
  simp [back,Auto.GL2.mat_one]

lemma back_mul (h g : HQ q) (r : Row q) : back (h*g) r = back h (back g r) := by
  simp [back, vecMul_vecMul, Auto.GL2.mat_mul]

lemma back_add (h : HQ q) (r s : Row q) : back h (r+s) = back h r + back h s :=
  add_vecMul _ _ _

lemma back_zero (h : HQ q) : back h 0 = 0 :=
  zero_vecMul _

lemma back_ne_zero (h : HQ q) {r : Row q} (hr : r ≠ 0) : back h r ≠ 0 :=
  fun he => hr (by simpa [← back_mul,back_one,back_zero] using congrArg (back h⁻¹) he)

lemma back_last (h : HQ q) (i : Fin 2) : back h lastRow i = h⁻¹ 1 i := by
  simp [back, lastRow, vecMul, dotProduct, Fin.sum_univ_two]

lemma last_ne_zero : (lastRow : Row q) ≠ 0 :=
  fun he => one_ne_zero (congrFun he 1)

lemma exists_back (e : Row q ≃+ Row q) :
    ∃ h : HQ q, ∀ r, back h r = e r := by
  let m := (e.toAddMonoidHom.toZModLinearMap q).toMatrix'
  have he (r : Row q) : m *ᵥ r = e r := LinearMap.toMatrix'_mulVec _ _
  have hu : IsUnit m := mulVec_injective_iff_isUnit.mp fun r s h =>
    e.injective ((he r).symm.trans (h.trans (he s)))
  refine ⟨(Auto.GL2.mk mᵀ (by rw [det_transpose]; exact (isUnit_iff_isUnit_det _).mp hu))⁻¹,
    fun r => ?_⟩
  rw [back,inv_inv,Auto.GL2.mat_mk,vecMul_transpose,he]

lemma upper_iff (h : HQ q) :
    Upper h ↔ back h lastRow 0 = 0 := by
  rw [back_last, Auto.GL2.inv_eq]
  change h 1 0 = 0 ↔ ((h.det⁻¹ : (ZMod q)ˣ) : ZMod q) * -(h 1 0) = 0
  rw [mul_eq_zero_iff_left (Units.ne_zero _), neg_eq_zero]

lemma upper_iff' (h : HQ q) :
    Upper h ↔ ∃ a : (ZMod q)ˣ, back h lastRow = (a : ZMod q) • lastRow := by
  rw [upper_iff]
  constructor
  · intro hz
    have hn : back h lastRow 1 ≠ 0 := by
      intro hn
      apply back_ne_zero h last_ne_zero
      funext i
      fin_cases i <;> assumption
    refine ⟨Units.mk0 _ hn, ?_⟩
    funext i
    fin_cases i <;> simp [lastRow]
    exact hz
  · rintro ⟨a,ha⟩
    rw [ha]
    simp [lastRow]

lemma row_card (q : Nat.Primes) : Nat.card (Row q) = q.val ^ 2 := by
  simp [Row, Nat.card_eq_fintype_card, ZMod.card]

lemma row_smul (a : ZMod q) (r : Row q) : a.val • r = a • r := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod q),ZMod.natCast_zmod_val]

/-- Two rows on different lines generate. -/
lemma row_span {r s : Row q} (hr : r ≠ 0) (hs : ∀ a : ZMod q, s ≠ a • r)
    (t : Row q) : ∃ a b : ℕ, t = a • r + b • s := by
  let f : (ZMod q × ZMod q) →+ Row q :=
    { toFun := fun (a,b) => a • r + b • s
      map_zero' := by simp
      map_add' := by rintro ⟨a,b⟩ ⟨c,d⟩; simp [add_smul]; abel }
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨a,b⟩ (he : a • r + b • s = 0)
    by_cases hb : b = 0
    · subst b
      simpa [hr,Prod.ext_iff] using he
    · exfalso
      apply hs (b⁻¹ * -a)
      rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_right he, inv_smul_smul₀ hb]
  have hc : Nat.card (ZMod q × ZMod q) = Nat.card (Row q) := by
    simp [sq, Nat.card_eq_fintype_card, ZMod.card]
  obtain ⟨⟨a,b⟩,rfl⟩ := (hi.bijective_of_nat_card_le hc.ge).2 t
  exact ⟨a.val,b.val,by rw [row_smul a,row_smul b];rfl⟩

section

variable {F L K : Type} [CommRing F] [Algebra ℂ F] [CommRing L] [Algebra ℂ L] [CommRing K]

def Agrees (φ ψ : F →+* K) : Prop :=
  ∀ c : ℂ, φ (algebraMap ℂ F c) = ψ (algebraMap ℂ F c)

lemma agrees_comp (φ ψ : F →+* K) (i : L →ₐ[ℂ] F) :
    Agrees (φ.comp i.toRingHom) (ψ.comp i.toRingHom) ↔ Agrees φ ψ := by
  simp [Agrees,RingHom.comp_apply]

lemma Agrees.symm {φ ψ : F →+* K} (h : Agrees φ ψ) : Agrees ψ φ := fun c => (h c).symm

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad

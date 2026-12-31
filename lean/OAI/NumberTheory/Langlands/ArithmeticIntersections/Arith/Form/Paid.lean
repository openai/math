module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterForm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Term
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta
import OAI.NumberTheory.Langlands.Bind

/-!
# Paid system steps
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form
open FundamentalCurve Trop
open scoped Ac

variable {k B : Type} [Field k] [CommRing B] [Algebra k B]
variable {R : Arith} {s : k →+* R.k} {X : R.G}

/-- Step binds and total normalized price equals degree gain. -/
public structure Paid (F : Form X) (ρ : B →ₐ[k] R.End s X) (U : System k B)
    (L M : Form X) : Prop where
  left : edist L F < ⊤
  right : edist M F < ⊤
  int (b : B) : b ∈ U.sub → L.Integral M (KEnd.hom (ρ b))
  rate : (Reading.fixed ρ).beta (F.meter s).height U.term = (M.deg - L.deg) / R.rank X


namespace Paid

variable {F L M N : Form X} {ρ : B →ₐ[k] R.End s X} {U V : System k B}

public lemma trans (h : F.Paid ρ U L M) (h' : F.Paid ρ V M N) : F.Paid ρ (U * V) L N where
  left := h.left
  right := h'.right
  int := by
    suffices hsub : (U * V).sub ≤ binds ρ L N from fun _ => @hsub _
    rw [System.sub_mul, Submodule.mul_le]
    intro a ha b hb
    rw [mul_comm a b]
    change L.Integral N (KEnd.hom (ρ (b * a)))
    rw [map_mul]
    exact (h.int a ha).seq (h'.int b hb)
  rate := by rw [System.term_mul, map_add, h.rate, h'.rate]; ring

public lemma refl (hf : edist L F < ⊤) : F.Paid ρ 1 L L where
  left := hf
  right := hf
  int := by
    suffices hsub : (1 : System k B).sub ≤ binds ρ L L from fun _ => @hsub _
    rw [System.sub_one, Submodule.one_le]
    change L.Integral L (KEnd.hom (ρ 1))
    rw [map_one]
    exact integral_aid L
  rate := by simp

public lemma map [(F.meter s).Regular] [(F.meter s).Carries (F.meter s).height]
    {C : Type} [CommRing C] [Algebra k C] {σ : C →ₐ[k] R.End s X}
    (h : F.Paid ρ U L M) (f : B →ₐ[k] C) (hσ : (Reading.fixed σ).OK (F.meter s))
    (e : ∀ b, σ (f b) = ρ b) : F.Paid σ (System.map f U) L M where
  left := h.left
  right := h.right
  int := by
    rw [System.sub_map]
    rintro _ ⟨b,hb,rfl⟩
    change L.Integral M (KEnd.hom (σ (f b)))
    rw [e]
    exact h.int b hb
  rate := by
    rw [System.term_map, ← hσ.beta_comp, ← h.rate,
      ← show σ.comp f = ρ from AlgHom.ext e]
    rfl

end Paid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

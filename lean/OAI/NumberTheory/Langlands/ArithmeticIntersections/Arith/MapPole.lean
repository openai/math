module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Debit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
public import OAI.NumberTheory.Langlands.ResolutionArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Colength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Scaling of component fees
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}
variable {ℓ : R.TorsionLength} {t : S.TorsionLength} {c : ℝ}
namespace AddMap
variable (m : AddMap R S) (hc : 0 ≤ c)
variable (he : ∀ (X : R.C) [IsTorsion X], t (m.c X) = c * ℓ X)
variable {A B : R.Bundle} {f : Mor A.gen B.gen}

include he in
public theorem debit_eq (hf : A.Rat B f) :
    t.debit (m.bundle A) (m.bundle B) (m.g.map f) = c * ℓ.debit A B f := by
  have h := (m.rat hf).torsion_fee
  rw [m.domain hf] at h
  have := hf.torsion_fee
  rw [TorsionLength.debit,TorsionLength.debit,m.domain hf,← he]
  exact t.iso (m.exactC.rightExact.quotComp_isIso _).iso

include he hc

public theorem pole_bundle (hf : A.Rat B f) :
    t.pole (m.bundle A).form (m.bundle B).form (m.g.map f) =
      ENNReal.ofReal c * ℓ.pole A.form B.form f := by
  rw [t.pole_eq (m.rat hf), ℓ.pole_eq hf, m.debit_eq he hf, ENNReal.ofReal_mul hc]

public theorem pole_form {X Y : R.G} {L : Form X} {M : Form Y} {g}
    (hg : L.pole M g < ⊤) :
    t.pole (m.form L) (m.form M) (m.g.map g) =
      ENNReal.ofReal c * ℓ.pole L M g := by
  simpa [form] using m.pole_bundle hc he (Form.pole_lt_iff_rat.mp hg)

end AddMap

variable {C : Ac} {F : AF C R.B} {G : AF C S.B}

public theorem BasedAddMap.pole_arrow (m : BasedAddMap F G) (hc : 0 ≤ c)
    (he : ∀ (X : R.C) [IsTorsion X], t (m.c X) = c * ℓ X)
    {X Y} {f} (hf : (F.bundle X).Rat (F.bundle Y) f) :
    t.pole (G.bundle X).form (G.bundle Y).form (m.arrow f) =
      ENNReal.ofReal c * ℓ.pole (F.bundle X).form (F.bundle Y).form f := by
  have e Z : (m.bundle (F.bundle Z)).form.reframe (m.giso Z) = (G.bundle Z).form := by
    rw [Form.reframe_eq_iff, Bundle.integral_form, Bundle.integral_form]
    exact ⟨⟨(m.ciso Z).hom,rfl⟩, ⟨(m.ciso Z).inv,rfl⟩⟩
  rw [← e, ← e Y, arrow]
  exact (t.pole_reframe ..).trans (m.pole_bundle hc he hf)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

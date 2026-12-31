module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Tariff
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Component.FormLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-! # Consequences of tariff rules -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength

open scoped Ac
variable {R : Arith} {ℓ : TorsionLength R} {X Y Z W : R.G}
  {L : Form X} {M : Form Y} {N : Form Z} {P : Form W}

namespace Tariff

variable (h : ℓ.Tariff)
include h

public lemma zero {f} (hf : L.Integral M f) : ℓ.pole L M f = 0 :=
  le_zero_iff.mp ((h.le ..).trans (Form.pole_eq_zero.mpr hf).le)

/-- Invariance under integral isomorphisms. -/
public lemma transport {i : IsoA X Z} {j : IsoA Y W}
    (hi : L.reframe i = N) (hj : M.reframe j = P)
    {f g} (hq : f ≫ₐ j.hom = i.hom ≫ₐ g) :
    ℓ.pole L M f = ℓ.pole N P g := by
  have hi' := (L.reframe_eq_iff ..).mp hi
  have hj' := (M.reframe_eq_iff ..).mp hj
  calc
    _ = ℓ.pole L P (f ≫ₐ j.hom) := by
      apply le_antisymm
      · simpa [h.zero hj'.2] using h.seq L P M (f ≫ₐ j.hom) j.inv
      · simpa [h.zero hj'.1] using h.seq L M P f j.hom
    _ = _ := by
      rw [hq]
      apply le_antisymm
      · simpa [h.zero hi'.1] using h.seq L N P i.hom g
      · simpa [h.zero hi'.2] using h.seq N L P i.inv (i.hom ≫ₐ g)

public lemma hom_eq (i : IsoA X Y) :
    ℓ.pole L M i.hom = ℓ.pole (L.reframe i) M (Langlands.aid Y) :=
  h.transport rfl (M.reframe_refl) rfl

public lemma reframe_aid (i : IsoA X Y) (A B : Form X) :
    ℓ.pole (A.reframe i) (B.reframe i) (Langlands.aid Y) = ℓ.pole A B (Langlands.aid X) :=
  (h.transport rfl rfl (by simp)).symm

public lemma reframe_delta (i : IsoA X Y) (A B : Form X) :
    ℓ.delta (A.reframe i) (B.reframe i) = ℓ.delta A B := by simp [delta,h.reframe_aid]

public lemma sub (A B : L.Component) : ℓ.deg A - ℓ.deg B = ℓ.delta A.val B.val := by
  rw [delta,h.aid,h.aid,show max B A = max A B from sup_comm .. ]
  linarith

public lemma mono {A B : L.Component} (hle : A ≤ B) : ℓ.deg A ≤ ℓ.deg B := by
  rw [← sub_nonneg, ← show max B A = B from sup_eq_left.mpr hle, ← h.aid]
  exact ENNReal.toReal_nonneg

end Tariff

public lemma FullTariff.deg_eq (h : ℓ.FullTariff) (A : L.Component) :
    ℓ.deg A = A.deg - L.deg := by
  obtain ⟨K,hK⟩ := Form.exists_glb_of_edist_lt A.finite
  have hd := Form.domain_aid_iff.mpr hK
  rw [deg,delta,h.full,h.full,hd.pole_toReal,hd.flip.pole_toReal, Form.Component.deg]
  linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength

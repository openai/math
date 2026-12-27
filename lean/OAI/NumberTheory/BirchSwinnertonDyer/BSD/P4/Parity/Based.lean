module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Origin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Total

/-!
# Based parity products

Volumes at a finite place are measured relative to a degree-one
rational basis. The two parity products replace all summation over
degrees. In particular `Based` entails *no rational escape to the tail*
after taking products.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity
open _root_.CategoryTheory CategoryTheory Limits SharedCat Probe P3.Vol

local notation:max "F" p:max => Frac.functor (some p)
local notation:max "Q" p:max => Frac.obj (some p)

variable {P : Probe} {W : P.RAb} {p : ℕ}

def Sums (p : ℕ) (A : ℤ → P.RAb) : Prop :=
  ∀ i, Adm p (tot A i)

/-- Include a degree-one rational point into the odd product. -/
def odd (A : ℤ → P.RAb) (b : Q p W ⟶ Q p (A 1)) :
    Q p W ⟶ Q p (tot A 1) :=
  b ≫ (F p).map (tot.ι A 1 (by simp))

structure Rational (A : ℤ → P.RAb) (b : Q p W ⟶ Q p (A 1)) : Prop where
  even : IsZero (Q p (tot A 0))
  iso : IsIso (odd A b)

structure Based (A : ℤ → P.RAb) (b : Q p W ⟶ Q p (A 1)) : Prop extends Rational A b where
  sums : Sums p A

/-- Integral generator referred to the negative line of W. -/
def nu (A : ℤ → P.RAb) (b : Q p W ⟶ Q p (A 1)) : ℝ :=
  index (odd A b) - (tot A 0).entropy.toReal

namespace Rational

variable {A : ℤ → P.RAb}
variable {b : Frac.obj (some p) W ⟶ Frac.obj (some p) (A 1)} (h : Rational A b)
include h

lemma isIso_ι : IsIso ((F p).map (tot.ι (i := 1) A 1 (by simp))) := by
  let f := (F p).map (tot.ι (i := 1) A 1 (by simp))
  let g := (F p).map (tot.π (i := 1) A 1 (by simp))
  have : IsIso (b ≫ f) := h.iso
  have : Epi f := epi_of_epi b f
  have : Mono f := mono_of_mono_fac (show f ≫ g = 𝟙 _ by simp [f, g, ←Functor.map_comp])
  exact isIso_of_mono_of_epi f

lemma isIso_π : IsIso ((F p).map (tot.π (i := 1) A 1 (by simp))) := by
  have := h.isIso_ι
  exact isIso_of_hom_comp_eq_id ((F p).map (tot.ι _ _ _)) (by simp [←Functor.map_comp])

lemma isIso : IsIso b := by
  have := h.isIso_π
  have := h.iso
  rw [show b = odd A b ≫ (F p).map (tot.π (i := 1) A 1 (by simp)) by
    simp [odd, ←Functor.map_comp]]
  infer_instance

lemma zero (n : ℤ) (hne : n ≠ 1) : IsZero (Q p (A n)) := by
  have hall : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  rw [IsZero.iff_id_eq_zero]
  rcases hall n with hn | hn
  · rw [← (F p).map_id, ← tot.ι_π A n hn, Functor.map_comp,
      h.even.eq_of_src ((F p).map (tot.π A n hn)) 0, comp_zero]
  · have := h.isIso_π
    have z : (F p).map (tot.ι A n hn) = 0 := by
      rw [← cancel_mono ((F p).map (tot.π (i := 1) A 1 (by simp))),
        ← Functor.map_comp, tot.ι_π_ne _ hne, Functor.map_zero, zero_comp]
    rw [← (F p).map_id, ← tot.ι_π A n hn, Functor.map_comp, z, zero_comp]

end Rational

variable {A : ℤ → P.RAb} {b : Frac.obj (some p) W ⟶ Frac.obj (some p) (A 1)}

lemma Based.comparable (h : Based A b) (hW : Adm p W) : Comparable (odd A b) :=
  ⟨hW, h.sums _, h.iso⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity

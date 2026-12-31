module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ClockGF
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynPoints

/-! The twist of a Frobenius trace by an adic endomorphism.
Clock equation on a line ⇒ explicit formula. -/

set_option autoImplicit false

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

open CategoryTheory NumberTheory.Langlands.AG Space Site

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
    {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Spc} {n : ℕ}

@[expose] public def tone {A : Adic ℓ etale X} (f : A.Hom A)
    {x : spec Ω ⟶ X} (h : GFFixed p n x) : ℚ_[ℓ] :=
  LinearMap.trace _ _ ((f.pt (geoPt x)).Q.comp (A.gf h).Q)

public lemma tone_clock {A : Adic ℓ etale X} (f : A.Hom A)
    {x : spec Ω ⟶ X} (h : GFFixed p n x) :
    tone f h = h.clock.trace A f := by
  unfold TrCurve.Clock.trace TrCurve.Clock.action
  rw [Tower.Hom.comp_Q]; rfl

public lemma tone_pull {A : Adic ℓ etale X} (f : A.Hom A)
    {x : spec Ω ⟶ X} (h : GFFixed p n x)
    {y : spec Ω ⟶ Y} (k : GFFixed p n y) (u : Y ⟶ X) (e : y ≫ u = x) :
    tone (f.pull u) k = tone f h := by
  subst x
  unfold tone
  rw [Adic.pull_gf]; rfl

public lemma refrain [LynFacts] {A : Adic ℓ etale (Lyn X)}
    {x : spec Ω ⟶ X} (h : GFFixed p n x)
    [Fintype (GFSubfield Ω p n)]
    (f : A.Hom A)
    (he : h.clock.Equation (Lyn.π X) A f) :
    tone (f.image (Lyn.π X) 0) h - tone (f.image (Lyn.π X) 1) h +
      tone (f.image (Lyn.π X) 2) h =
        tone f (h.comp (Lyn.top X)) +
          ∑ u : GFSubfield Ω p n, tone f ((gfFixed_zeta h u).mpr u.property) := by
  let e : Option (GFSubfield Ω p n) ≃ h.clock.Fixed (Lyn.π X) := fixedEquiv h
  let := Fintype.ofEquiv _ e
  have aux (o) {y : spec Ω ⟶ Lyn X} (hy : GFFixed p n y) (eq : (e o).val = y) :
      (h.clock.atFixed (e o)).trace A f = tone f hy := by
    subst y
    exact (tone_clock f hy).symm
  unfold TrCurve.Clock.Equation at he
  rw [tone_clock, tone_clock, tone_clock, he, finsum_eq_sum_of_fintype, ← e.sum_comp,
    Fintype.sum_option]
  exact congrArg₂ (· + ·) (aux _ _ (fixedEquiv_val h none))
    (Finset.sum_congr rfl fun u _ => aux _ _ (fixedEquiv_val h (some u)))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

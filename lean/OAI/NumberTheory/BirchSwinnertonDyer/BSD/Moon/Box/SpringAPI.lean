module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedBaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pred
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Spring.Derived

/-!
# Generic stalk base change
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Moon

namespace Box

/-- There is a geometric point over the generic point such that, for **all**
finite type $X \to S$ and pullbacks $i:X' \to X$ at that point, base change
for ordinary derived push holds along $i$ for every finite type $V \to X$
and any coefficients on $V$. -/
lemma exists_geoBC' (S : Land) [AlgebraicGeometry.IsIntegral S.scm] :
    ∃ (K : Type) (_ : Field K) (_ : Countable K), IsAlgClosed K ∧ ∃ p : spec K ⟶ S,
      IsDominant p.scm ∧ ∀ {X X' : Land} {f : X ⟶ S}, Ft f →
        ∀ {i : X' ⟶ X} {g : X' ⟶ spec K}, PB i g f p →
          ∀ {V V' : Land} (v : V ⟶ X), Ft v →
            ∀ {j : V' ⟶ V} {w : V' ⟶ X'} (h : PB j w v i) (B : Box V), BC h.w B := by
  exact Spring.result S

/-- There is a geometric point over the generic point such that base change for ordinary
derived push holds along that point for every finite type map and any coefficients. -/
lemma exists_geoBC (S : Land) [AlgebraicGeometry.IsIntegral S.scm] :
    ∃ (K : Type) (_ : Field K) (_ : Countable K), IsAlgClosed K ∧ ∃ p : spec K ⟶ S,
      IsDominant p.scm ∧ ∀ {X Y : Land} {f : X ⟶ S}, Ft f →
        ∀ {i : Y ⟶ X} {g : Y ⟶ spec K} (h : PB i g f p) (B : Box X), BC h.w B := by
  obtain ⟨K, _, _, hk, p, hp, h⟩ := exists_geoBC' S
  exact ⟨K, _, _, hk, p, hp, fun {V V' v} hv =>
    h (Ft.id S) (PB.id_vert p) v hv⟩

end Box

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer

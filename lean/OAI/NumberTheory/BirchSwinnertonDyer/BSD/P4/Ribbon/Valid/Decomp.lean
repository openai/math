module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinShape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Refrain

/-!
# Individual band size comparisons via local decomposition

At arbitrary finite band endpoints, the arch slot Betti comparison
identifies *any* coefficient word with scalar copies.
No estimate claimed; in particular does not require any ghost
adjustment.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
open _root_.CategoryTheory CategoryTheory

lemma Valid.arch_decomp {X : Ribbon} {C : Context}
    (hx : X.Valid C) (k l : ℝ) :
    let v : Place ℚ := .infinite ratInf
    let E := ((X.wide C).band v).B k l
    let S := (((X.tag 1).wide C).band v).B k l
    ∃ (row : X.coeff.ι → (E ⟶ S)) (col : X.coeff.ι → (S ⟶ E)),
      (∑ i, row i ≫ col i) = 𝟙 E ∧ ∀ i j, col i ≫ row j = if i = j then 𝟙 S else 0 := by
  exact hx.arch_decomp_refrain k l


/-- On the finite bands, words differing only by cutoff parameters
yield isomorphic objects after inverting p. -/
lemma Valid.bare_eq_finite {X : Ribbon} {C : Context}
    (hx : X.Valid C) {x y : Wrd Unit} (h : x.bare = y.bare)
    (p : Nat.Primes) (k l : ℝ) :
    let v : Place ℚ := .finite (ratPlace p)
    let E := (((X.tag x).wide C).band v).B k l
    let F := (((X.tag y).wide C).band v).B k l
    ∃ (n : ℕ) (f : E ⟶ F) (g : F ⟶ E),
      f ≫ g = (p : ℕ)^n • 𝟙 _ ∧ g ≫ f = (p : ℕ)^n • 𝟙 _ := by
  exact hx.bare_eq_finite_refrain h p k l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

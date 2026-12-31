module

public import OAI.NumberTheory.Langlands.ED.Curve
public import OAI.NumberTheory.Langlands.ED.Width

/-!
# The elliptic division tower

Instead of an abstract pro-object we use the inverse limit as a space.
Concretely one point of the tower is specified by dividing the point
on each factor compatibly by arbitrary integers. This is most conveniently
expressed by one Gaussian-linear map per factor.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG

noncomputable section

instance : Algebra GaussianInt GaussRat := GaussRat.ofInt.toAlgebra

variable [Curve] {A B : CommAlgCat.{0} K0}

/-- Space of points of the division tower. -/
def TE (d : Type) : Space K0 where
  obj A := d → GaussRat →ₗ[GaussianInt] E A
  map f x i := (eMap f).comp (x i)
  map_id _ := funext fun _ => LinearMap.ext fun _ => E.map_id _
  map_comp _ _ _ := funext fun _ => LinearMap.ext fun _ => E.map_comp _ _ _

variable {d d' : Type}

@[simp] lemma TE_obj : TE d A = (d → GaussRat →ₗ[GaussianInt] E A) := rfl

/-- Project to a finite level. -/
def TE.level (n : ℕ) : TE d ⟶ EP d where
  app x i := x i (n : GaussRat)⁻¹
  naturality _ _ := rfl

/-- Evaluate the mark specified by a row. -/
def TE.eval [Fintype d] (u : d → GaussRat) : TE d ⟶ E where
  app x := ∑ i, x i (u i)
  naturality f _ := (map_sum (eMap f) _ _).symm

/-- Substitution of marks. -/
def TE.change [Fintype d'] (T : Matrix d d' GaussRat) : TE d' ⟶ TE d where
  app x i := ∑ j, (x j).comp (LinearMap.mulLeft _ (T i j))
  naturality f x := funext fun i => LinearMap.ext fun t => by
    simp [TE, map_sum]

/-- Restrict indices. -/
def TE.restrict (f : d → d') : TE d' ⟶ TE d where
  app x i := x (f i)
  naturality _ _ := rfl

@[simp] lemma TE.change_app [Fintype d'] (T : Matrix d d' GaussRat)
    (x : TE d' A) (i : d) (t : GaussRat) :
    (TE.change T).app x i t = ∑ j, x j (T i j * t) :=
  LinearMap.sum_apply _ _ _

end

end OAI.NumberTheory.Langlands.ED

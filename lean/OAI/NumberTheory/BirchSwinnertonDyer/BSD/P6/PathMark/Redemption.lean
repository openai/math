module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Pathed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Sample
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Register
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Criteria

/-!
# Reading an ordinary path symbol from a ticket
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open Common TruncPath Plate CategoryTheory
open scoped Common.Analytic TensorProduct

variable {U : Cord meshQ} {p : U.space →ₗ[ℚ] ℚ} {d : ℕ}

section
variable (X : QP ℚ) [X.AffCurve] (x y : X.space.pts ℚ)

private abbrev source := X.pathQ d (X.seat x) (X.seat y)

private noncomputable abbrev e (K : Type) [Field K] [CharZero K] :
    K ⊗[ℚ] (source (d:=d) X x y).space ≃ₗ[K] RatP X.space K d x y :=
  (isBaseChange ℚ d K (cx _ x) (cx _ y)).equiv

theorem goodFamily :
    ∃ F, GoodFil (X.space.bc incQ) d (cx _ x) F ∧
      ∀ y r, r ∈ F (cx _ y) ↔
        (isBaseChange ℚ d ℂ _ _).equiv.symm r ∈
        (X.pathQ d (X.seat x) (X.seat y)).hodge.F 0 := by
  exact ⟨_,(X.bc incQ).pathF_good d (cx _ x),X.pathRat_fil d x⟩

private theorem comparison (ℓ : Nat.Primes) (g r) :
    (e X x y ℚ_[ℓ]).symm (galQ X.space d x y ℓ g r) =
      (source X x y).gal ℓ g ((e X x y ℚ_[ℓ]).symm r) := by
  exact X.pathRat_gal d x y ℓ g r

private theorem pathed_of_hom (t)
    (ht : (source (d:=d) X x y).HomQ U t)
    (lift : ∀ z, p (t z) = aug z)
    (hu : U.Honest) : Pathed U p := by
  obtain ⟨F,hF,hf⟩ := goodFamily (d:=d) X x
  refine ⟨⟨X.space,inferInstance,d,x,y,F,hF,t,lift,?_,?_⟩⟩
  · intro r hr
    exact (ht.filtered (X.pathQ_honest ..).mh hu.mh).f _ ((hf _ _).mp hr)
  · intro ℓ g r
    change t.baseChange _ ((e X x y _).symm _) = _
    rw [comparison, ht.gal (X.pathQ_honest ..) hu]
    rfl

end

theorem Ticket.pathed (T : Ticket U p d) (hu : U.Honest) : Pathed U p := by
  obtain @⟨X,c,x,y,_,t,ht,lift⟩ := T
  obtain ⟨x,rfl⟩ := X.seat_surjective x
  obtain ⟨y,rfl⟩ := X.seat_surjective y
  exact pathed_of_hom X x y t ht lift hu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark

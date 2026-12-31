module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Leaves
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Choir

/-!
# Literal slits and local lattice decompositions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Clips Folio Arith OC
open scoped Ac NNReal PrimeCentral

variable {B : Base} {N : Type} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable (X : Roster B N) (p : Nat.Primes)

section
variable {A : Bank} {x : A.Cells (B.prime p).L}

/-- Shifted lattice biproducts, with shifts in price units. -/
def Lamps (P : Piles A x) (u : A.Weights) : Prop :=
  ∀ j, Lit (post B p) (P j) (fun i => u j i / X.f.m)

theorem lamps_exist [Compatible B.R] [SlideHN B.R]
    (hx : ∀ j i, Bundle.BoundedSlopes (x j i)) (u : A.Weights) :
    ∃ P : Piles A x, Lamps X p P u := by
  have (j : A.pos) : ∃ Q : BiproData (x j), Lit (post B p) Q (fun i => u j i / X.f.m) := by
    obtain ⟨Q⟩ := BiproData.exists_data (lamps (post B p) (x j) (fun i => u j i / X.f.m))
    exact ⟨_, lit_chandelier (post B p) (hx j) Q⟩
  exact Classical.skolem.mp this

variable {X p} in
theorem Lamps.fits (hx : ∀ j i, Bundle.BoundedSlopes (x j i)) {P : Piles A x} {u : A.Weights}
    (h : Lamps X p P u) (i : X.world p) :
    Piles.Fitting (X.localD p i).toPrice Bundle.BoundedSlopes P u :=
  fun j => Lit.fits (post B p) (s := u j) (h j) X.law (hx j) i

end

variable {X} (S : Station X) (i : X.world p)

include S in
theorem compatible :
    Literal.Compatible (X.localD p i).toPrice Bundle.BoundedSlopes (localBudget X.f p)
      (X.I p).inc :=
  (S.calibration p i).compatible (X.primeAct p)

theorem bool_bound {a b : Space X.s} {M : Mat a b (QpBar p)} (h : Boolean M)
    (he : a.grade = b.grade) :
    (B.prime p).HasBound (leafMap (X.I p).inc M) 0 := by
  apply (X.primeAct p).bound (.leaf a) (.leaf b) M ((localBudget_matrix_iff X.f).mp
    (bool_matrix (localBudget X.f p) he h))
  intro d hd
  refine .of_forall fun k y z => ?_
  rcases h k y z with h|h
  · rw [h, norm_zero]; exact (Real.exp_pos _).le
  · rw [h, norm_one]; exact Real.one_le_exp (by positivity)

theorem sheet_lit {a : Space X.s} {J : Type} [Finite J] (b : Slit a J) :
    Lit (post B p) (b.sheet (compatible p S i).incarnation) 0 where
  bounded := (compatible p S i).good _
  incl j := by
    rw [Pi.zero_apply, neg_zero]
    exact bool_bound p (b.in_bool _ j) rfl
  proj j := bool_bound p (b.out_bool _ j) rfl

theorem leaves_lamps {A : Wire X.s} (x : Leaves A) :
    Lamps X p (x.piles (compatible p S i).incarnation) 0 := by
  intro j
  have (y) (e) :
      Lit (post B p) (recast ((x.slit j).sheet (compatible p S i).incarnation) y e) 0 := by
    subst y; exact sheet_lit p S i _
  simp only [Pi.zero_apply, zero_div]
  exact this _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

module
public import OAI.NumberTheory.EllipticRank.Engine.Validity

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}
variable {i j : Owner s} {D E : Board s}

variable {U : Region s}

open Classical

@[internal] def Region.must (U : Region s) : IPred (owners s) :=
  opack fun j => truthData (∀ D : Board s, D.Closed → U ⊆ D.area → j ∈ D)

theorem Region.mem_must :
    j ∈ U.must ↔ ∀ D : Board s, D.Closed → U ⊆ D.area → j ∈ D := by
  standardize; rfl

@[internal] def Owner.collect (p : IPred (owners s)) : Board s :=
  ★(if h : Set.Finite {j | p j} then h.toFinset else ∅)

/-- Smallest closed board covering the region (for regions covered by valid boards).
In particular recovery of a valid board can be internal! -/
@[internal] def Region.home (U : Region s) := Owner.collect U.must

theorem Region.spec (p : M.Valid o D) (h : U ⊆ D.area) :
    M.Valid o U.home ∧ U ⊆ U.home.area := by
  have l (j) (v : j ∈ U.must) := Region.mem_must.mp v D p.closed h
  have m (j : Owner s) : j ∈ U.home ↔ j ∈ U.must := by
    generalize e : U.must = P at l
    unfold home
    rw [e]
    standardize with l
    have : Set.Finite {j | P j} := D.finite_toSet.subset (fun _ v => l _ v)
    rw [dite_eq_left this,Set.Finite.mem_toFinset]
    rfl
  refine ⟨p.down ?_ (fun j v => l j ((m j).mp v)), ?_⟩
  · intro j hj i hi
    refine (m i).mpr (Region.mem_must.mpr (fun E c e => ?_))
    exact c j (Region.mem_must.mp ((m j).mp hj) E c e) hi
  · exact fun x v => mem_board.mpr ((m _).mpr (Region.mem_must.mpr
      fun _ _ a => mem_board.mp (a v)))

@[internal] def Expr.footprint (x : Expr a) : Region s :=
  ★({i | ∃ k t, x ⟨k,t,i⟩ ≠ 0})

theorem Expr.footprint_sub {x : Expr a} : x.footprint ⊆ U ↔ x.On U := by
  standardize
  constructor
  · intro h k t i n
    by_contra v; exact n (h ⟨k,t,v⟩)
  · rintro h i ⟨k,t,v⟩
    by_contra n; exact v (h k t i n)

@[internal] def Guard.footprint (g : Guard s) : Region s :=
  ★({i | ∃ c ∈ g, ∃ k t, c.expr ⟨k,t,i⟩ ≠ 0})

theorem Guard.footprint_sub : g.footprint ⊆ U ↔ g.On U := by
  standardize
  constructor
  · intro h c m k t i n
    by_contra v; exact n (h ⟨c,m,k,t,v⟩)
  · rintro h i ⟨c,m,k,t,v⟩
    by_contra n; exact v (h c m k t i n)

@[internal] def Expr.home (x : Expr a) := x.footprint.home
@[internal] def Guard.home (g : Guard s) := g.footprint.home

@[legal] theorem legal_must : Legal (@Region.must s) := by
  have e : @Region.must s = fun U => opack Region.must U := by funext U; standardize; rfl
  rw [e]; legal

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.TinyPull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.Eaves

/-!
# Corestricting old embeddings to smaller row systems
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory


open Arith Harp

variable {B : Base} [Full B.R] [HaveSys] {p : Nat.Primes}
variable {D : Ac.{0}} [Tensor D] [Rows D]
variable {F : RowFun B.R.Bs D}
variable {S : LMS D} (u : S.Subsys)

theorem small_old (g : (GroundOld p B).Embedding (S.pull F))
    (h : ∀ {A : Row B.R.Bs} (x : (B.prime p).Lat A.asB.bdl),
        u.has (g.toFun (A := A) x.pt)) :
    ∃ k : (GroundOld p B).Embedding (u.system.pull F),
        ∀ {A} (x : GroundOld p B A), u.incl (k x) = g x := by
  refine ⟨(Tiny.Tables.sub F u).lift g ?_,fun x => rfl⟩
  intro A x
  exact ((B.prime p).denseRange_pt A.asB).induction_on x
    ((u.closed _).preimage (g.continuous A)) (fun _ => h _)

theorem small_fiber {e : (B.prime p).Eval}
    (g : (fiber e).Embedding (S.pull F))
    (h : ∀ {A : Row B.R.Bs} (x : (B.prime p).Lat A.asB.bdl),
        u.has (g.toFun (A := A) (e.pt x))) :
    ∃ k : (fiber e).Embedding (u.system.pull F),
        ∀ {A} (x : fiber e A), u.incl (k x) = g x := by
  refine ⟨(Tiny.Tables.sub F u).lift g ?_,fun x => rfl⟩
  intro A x
  exact (e.denseRange_pt A.asB).induction_on x
    ((u.closed _).preimage (g.continuous A)) (fun _ => h _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {C : Ac} [Tensor C] [Rows C]
variable {S T : LMS C}

/-- Read an embedding as identification with a subsystem, including in
the backwards direction. -/
theorem range_inv (e : S.Embedding T) :
    ∃ f : e.range.system.Embedding S,
      ∀ {A} (x : e.range.system A), e (f x) = e.range.incl x := by
  have h {A} (x : e.range.system A) :=
    (e.range_has.mp (e.range.has_incl x))
  let f {A} (x : e.range.system A) := (h x).choose
  have eq {A} (x : e.range.system A) : e (f x) = e.range.incl x := (h x).choose_spec
  exact ⟨{
    toFun := f
    dist_map x y := by rw [← e.dist_map, eq, eq, LMS.Embedding.dist_map]
    map_zero _ := by apply e.injective; rw [eq, LMS.Embedding.map_zero, e.map_zero]
    map_shift _ _ := by
      apply e.injective; rw [eq, LMS.Embedding.map_shift, e.map_shift, eq]
    map_act _ _ := by
      apply e.injective; rw [eq, LMS.Embedding.map_act, e.map_act, eq]
    map_sum _ _ _ := by
      apply e.injective; rw [eq, LMS.Embedding.map_sum, e.map_sum, eq, eq]
    map_mul _ _ := by
      apply e.injective; rw [eq, LMS.Embedding.map_mul, e.map_mul, eq, eq]
  }, eq⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

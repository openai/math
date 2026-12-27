module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection.Trio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Screen.Defect

/-!
# Specialization of a presentation with columns
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection

open Function Length

variable {R : Type} [CommRing R]

open Patch LocalEps
open Fintype (linearCombination)

variable {I U : Type} [Fintype I] {D : Screen R U} (y : I → D.space R)

/-- Complex obtained by adjoining the columns to the free presentation. -/
abbrev present : Trio R where
  X0 := I → R
  X1 := D.Col → R
  X2 := D.Row → R
  d0 := (D.draw R).comp (linearCombination R y)
  d1 := actL R D.D
  sq _ := D.draw_zero _

lemma mass_h1 (p : Ideal R) [p.IsPrime] :
    mass p (present y).H1 =
      mass p (D.space R ⧸ Submodule.span R (Set.range y)) := by
  let A := present y
  let e : D.space R ≃ₗ[R] A.Z := (D.spaceEquiv R).symm
  have h : Exact (linearCombination R y) (A.q1.comp e.toLinearMap) := fun _ =>
    A.q1_eq_zero'.trans (exists_congr fun _ => e.injective.eq_iff)
  rw [← Fintype.range_linearCombination]
  exact (gauge_equiv _ (Cok.equiv h (A.q1_surjective.comp e.surjective))).symm

lemma mass_h2 (p : Ideal R) [p.IsPrime] :
    mass p (present y).H2 = mass p (D.Defect R) := rfl

lemma fg_h1 [IsNoetherianRing R] : Module.Finite R (present y).H1 :=
  .of_surjective _ (present y).q1_surjective

lemma fg_h2 : Module.Finite R (present y).H2 :=
  .of_surjective _ (present y).q2_surjective

variable {S : Type} [CommRing S]

def reduce (f : R →+* S) (i : I) : (D.map f).space S :=
  ⟨f ∘ (y i).val, Screen.Accepts.map_ring (y i).property f⟩

lemma reduce_d0 (f : R →+* S) (x : I → R) :
    (present (reduce y f)).d0 (f ∘ x) = f ∘ (present y).d0 x := by
  change (D.map f).draw S (linearCombination S _ _) =
    f ∘ D.draw R (linearCombination R y x)
  have e {J : Type} (M : Matrix J D.Col R) (v : D.Col → R) :
      act (M.map f) (f ∘ v) = f ∘ act M v :=
    (funext (f.map_mulVec M v)).symm
  apply (D.map f).detect.unique ((D.map f).draw_zero _)
  · rw [Screen.map_D, e, D.draw_zero]
    exact funext fun _ => map_zero f
  rw [(D.map f).draw_read, Screen.map_read, e, D.draw_read]
  funext u; simp [Fintype.linearCombination_apply, reduce]

section Sequence

variable (S) [Algebra R S]

def drop : Trio.Hom (present y) (restrict R (present (reduce y (algebraMap R S)))) where
  f0 := LinearMap.piMap fun _ => Algebra.linearMap R S
  f1 := LinearMap.piMap fun _ => Algebra.linearMap R S
  f2 := LinearMap.piMap fun _ => Algebra.linearMap R S
  comm0 := reduce_d0 y (algebraMap R S)
  comm1 x := (funext ((algebraMap R S).map_mulVec D.D x)).symm

variable {S}

lemma sequence [IsDomain R] (h : Surjective (algebraMap R S))
    {x : R} (nz : x ≠ 0) (ker : RingHom.ker (algebraMap R S) = Ideal.span {x}) :
    Trio.Ses (times x _) (drop y S) := by
  have a (J : Type) : Injective (mul x (J → R)) :=
    fun _ _ e => funext fun j => mul_left_cancel₀ nz (congrFun e j)
  have b (J : Type) : Exact (mul x (J → R)) (LinearMap.piMap fun _ => Algebra.linearMap R S) := by
    have e : Exact (mul x R) (Algebra.linearMap R S) := fun y => by
      change y ∈ RingHom.ker (algebraMap R S) ↔ ∃ z : R, x * z = y
      rw [ker, Ideal.mem_span_singleton, Dvd.dvd]
      exact exists_congr fun _ => eq_comm
    exact exact_piMap _ _ (fun _ => e)
  have c (J : Type) : Surjective (LinearMap.piMap fun _ : J => Algebra.linearMap R S) :=
    Surjective.piMap fun _ => h
  exact ⟨a I, b I, c I, a D.Col, b D.Col, c D.Col, a D.Row, b D.Row, c D.Row⟩

end Sequence

variable [IsDomain R] [IsNoetherianRing R] [IsDomain S]

/-- Specialize the presentation’s length inequality, with two zero
lengths at the generic point of the cut. -/
theorem specialize {f : R →+* S} (h : Surjective f)
    {x : R} (nz : x ≠ 0) (ker : RingHom.ker f = Ideal.span {x})
    {v : Ideal S} [v.IsPrime] (ht : v.height = 1)
    (bound : ∀ (q : Ideal R) [q.IsPrime], q.height = 1 → q ≤ v.comap f → Enough (present y) q)
    (zero : ∀ (q : Ideal R) [q.IsPrime], q.height = 1 → q = RingHom.ker f →
      mass q (present y).H1 = 0 ∧ mass q (present y).H2 = 0) :
    Enough (present (reduce y f)) v := by
  let F := over h nz ker ht
  obtain ⟨h1,h2⟩ := zero F.cut F.one rfl
  let := f.toAlgebra
  have := fg_h1 y
  have := fg_h2 y
  exact (enough_restrict R (present (reduce y f)) h v).mpr
    (F.spec (sequence y (S := S) h nz ker) h1 h2
      fun t => bound t.ideal t.one t.lt.le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection

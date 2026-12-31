module

public import OAI.NumberTheory.Langlands.ED.Physical.Rebound

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}
variable [Division.Laws] [PencilExtension.{0}]

def glance (s : Scalar R) (X : Cargo R Bool) (a b : Bool → ℂ) :=
  vert s (liftTest X) b a

def bearing (s : Scalar R) (X : Cargo R Bool) : Label :=
  glance s X (axis false) (axis true)

def Directed (s : Scalar R) : Set (Torch R Bool) :=
  {T | Test s T.cargo ∧ glance s T.cargo T.a T.b = T.q}

variable (v : s.Valid)
include v

lemma flip_directed {T : Torch R Bool} (h : T ∈ Directed s) :
    T.back ∈ Directed s :=
  ⟨h.1,(Spark.star_vert v (h.1.vertical v) T.b T.a).symm.trans
    (congrArg star h.2)⟩

variable {X : Cargo R Bool}

lemma glance_read (x : Test s X) (a b : Bool → ℂ) :
    dxy b a X.rk 0 = (glance s X a b).z := by
  rw [← rebound (x.loaded v)]
  exact Spark.openCap v (x.vertical v) a b

variable [R.Coherent] [AnomalyAPI]

lemma directed_burning {S} (h : S ⊆ Directed s)
    {T : Torch R Bool} (ht : T ∈ S) : Burning s S T [] := by
  have x := (h ht).1
  refine ⟨x.loaded v,?_,?_⟩
  · rw [← (h ht).2]
    exact glance_read v x T.a T.b
  · intro U hu
    have y := (h hu).1
    rw [← (h ht).2, ← (h hu).2]
    change dxy _ _ (dxy _ _ (pair s T.cargo U.cargo).rk) 0 = _
    rw [← rebound_two (x.loaded v) (y.loaded v)]
    exact Spark.openGate v (x.vertical v) (y.vertical v) T.a T.b U.a U.b

lemma directed_cycles {S} (h : S ⊆ Directed s) : Cycles s S := by
  apply cycles
  intro T ht
  exact directed_burning v h ht

lemma physical_of_bearing {t : Tests R} (h : ∀ q, Test s (t q))
    (read : ∀ q, bearing s (t q) = q.val) : IsPhysical s t where
  test := h
  cycles := directed_cycles v (by
    rintro _ (⟨q,rfl⟩|⟨q,rfl⟩)
    · exact ⟨h q,read q⟩
    · exact flip_directed v ⟨h q,read q⟩)
  vertical q _ _ Y k x y := by
    rw [← (rebound_pair ((h q).loaded v) (show Loaded s Y from k.family v)).1,
      ← read q]
    exact shot_vertical v ((h q).vertical v) Y k x y
  horizontal q _ _ A k x y := by
    have l : Loaded s ⟨Set.univ,A⟩ := k.family v
    rw [← (rebound_pair ((h q).loaded v) l).2,← read q]
    exact shot_horizontal v ((h q).vertical v) k x y

end OAI.NumberTheory.Langlands.ED.Physical

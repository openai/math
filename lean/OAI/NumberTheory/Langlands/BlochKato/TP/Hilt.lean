module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Stone
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.UltraAdd

/-!
# Diagram for a finite positive-primitive test

Criterion in A: d v = f x for some x. Test the image of this submodule
in T. Use this same diagram at finite coefficients, rationally, or after
transfer, on different rings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Tower
open scoped ENNReal

structure Hilt (R : Type) [Ring R] where
  A : Ob R
  B : Ob R
  F : Ob R
  T : Ob R
  d : A →ₗ[R] B
  f : F →ₗ[R] B
  o : A →ₗ[R] T

variable {R : Type} [Ring R]

namespace Hilt

variable (D : Hilt R)

def Z : Submodule R D.A := (LinearMap.range D.f).comap D.d

lemma mem_Z {v} : v ∈ D.Z ↔ ∃ x, D.d v = D.f x :=
  exists_congr fun _ => eq_comm

def K : Submodule R D.T := D.Z.map D.o

lemma mem_K {k} : k ∈ D.K ↔ ∃ v ∈ D.Z, D.o v = k := Iff.rfl

end Hilt

structure Blades (R : Type) [Ring R] where
  A : Tower R
  B : Tower R
  F : Tower R
  T : Tower R
  d : A ⟶t B
  f : F ⟶t B
  o : A ⟶t T

abbrev Blades.stage (D : Blades R) (n : ℕ) : Hilt R where
  A := D.A.X n
  B := D.B.X n
  F := D.F.X n
  T := D.T.X n
  d := D.d.f n
  f := D.f.f n
  o := D.o.f n

abbrev Blades.L (D : Blades R) (p : ℕ) : Hilt R where
  A := D.A.L p
  B := D.B.L p
  F := D.F.L p
  T := D.T.L p
  d := D.d.L p
  f := D.f.L p
  o := D.o.L p

variable {E : Point}

structure Tower.Thin (T : Tower E.R) (p : ℕ) : Prop where
  budget : T.Budget p
  stone : T.Stone
  finite : E.length (T.X 1) ≠ ⊤

structure Blades.Valid (D : Blades E.R) (p : ℕ) : Prop where
  A : D.A.Thin p
  F : D.F.Thin p
  A_epi : D.A.Epi
  F_epi : D.F.Epi
  B_budget : D.B.Budget p
  B_stone : D.B.Stone
  T : D.T.Thin p

namespace Point.Transfer

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
  {κ : I → Cardinal.{0}}

@[instance_reducible]
def hilt (P : Transfer src u s κ) (D : ∀ i, Hilt (src i).R) : Hilt P.target.R where
  A := Ob.of _ (P.Obj fun i => (D i).A)
  B := Ob.of _ (P.Obj fun i => (D i).B)
  F := Ob.of _ (P.Obj fun i => (D i).F)
  T := Ob.of _ (P.Obj fun i => (D i).T)
  d := P.lin fun i => (D i).d
  f := P.lin fun i => (D i).f
  o := P.lin fun i => (D i).o

abbrev grindstone (P : Transfer (fun _ => E) u s κ) (D : Blades E.R) (k : I → ℕ) :=
  P.hilt (fun i => D.stage (k i))

variable (P : Transfer src u s κ) (D : ∀ i, Hilt (src i).R)

lemma hilt_Z :
    (P.hilt D).Z = P.submodule (fun i => (D i).Z) := by
  unfold Hilt.Z
  rw [P.submodule_comap _ (fun i => (D i).d), P.submodule_range (fun i => (D i).f)]
  rfl

lemma hilt_K :
    (P.hilt D).K = P.submodule (fun i => (D i).K) := by
  unfold Hilt.K
  rw [hilt_Z, P.submodule_map _ (fun i => (D i).o)]
  rfl

open Filter Topology in
lemma tendsto_length_K :
    Tendsto (fun i => s i * (src i).length (D i).K) u (𝓝 (P.target.length (P.hilt D).K)) := by
  rw [hilt_K]
  exact P.tendsto_submodule_length _

end Point.Transfer

end OAI.NumberTheory.Langlands.BlochKato.TP

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianProjective

/-!
# Specification: Selmer groups
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
open CategoryTheory

variable {K : Type} [Field K]

def Points.ntors (A : Points K) (n : ℕ) : AddSubgroup A.geom where
  carrier := { x | n • x = 0 }
  zero_mem' := smul_zero n
  add_mem' := by simp +contextual [smul_add]
  neg_mem' := by simp +contextual

def Points.primary (A : Points K) (n : ℕ) : AddSubgroup A.geom where
  carrier := { x | ∃ m : ℕ, n ^ m • x = 0 }
  zero_mem' := ⟨0, smul_zero _⟩
  neg_mem' := by simp
  add_mem' := by
    rintro x y ⟨k, hx⟩ ⟨l, hy⟩
    refine ⟨l+k, ?_⟩
    rw [smul_add, pow_add, mul_smul, hx, smul_zero, zero_add,
      mul_comm, mul_smul, hy, smul_zero]

variable [NumberField K] (A : Points K) (C : Completions K) (D : AddSubgroup A.geom)

def Sel.cocycles : AddSubgroup (Galois K → A.geom) where
  carrier := { z | LocallySplit A C z ∧ ∀ σ, z σ ∈ D }
  zero_mem' := by
    refine ⟨⟨.const _, by simp, fun v i h => ⟨0, by simp⟩⟩, fun _ => D.zero_mem⟩
  add_mem' := by
    rintro z z' ⟨hz, hm⟩ ⟨hz', hm'⟩
    refine ⟨⟨hz.continuous.add hz'.continuous, ?_, ?_⟩, fun σ => D.add_mem (hm σ) (hm' σ)⟩
    · intro σ τ
      simp only [Pi.add_apply, hz.cocycle, hz'.cocycle, map_add]
      abel
    · intro v i h
      obtain ⟨x, hx⟩ := hz.split v i h
      obtain ⟨y, hy⟩ := hz'.split v i h
      exact ⟨x+y, fun σ τ he => by
        rw [Pi.add_apply, map_add, map_add, hx σ τ he, hy σ τ he]
        abel⟩
  neg_mem' := by
    rintro z ⟨hz, hm⟩
    refine ⟨⟨hz.continuous.neg, ?_, ?_⟩, fun σ => D.neg_mem (hm σ)⟩
    · intro σ τ
      simp only [Pi.neg_apply, hz.cocycle, map_neg]
      abel
    · intro v i h
      obtain ⟨x, hx⟩ := hz.split v i h
      exact ⟨-x, fun σ τ he => by
        rw [Pi.neg_apply, map_neg, map_neg, hx σ τ he]
        abel⟩

def Sel.boundaries : AddSubgroup (Sel.cocycles A C D) where
  carrier := { z | ∃ x ∈ D, ∀ σ, z.val σ = A.act σ x - x }
  zero_mem' := ⟨0, D.zero_mem, by simp⟩
  add_mem' := by
    rintro z z' ⟨x, hx, h⟩ ⟨y, hy, h'⟩
    exact ⟨x+y, D.add_mem hx hy, fun σ => by simp [h, h']; abel⟩
  neg_mem' := by
    rintro z ⟨x, hx, h⟩
    exact ⟨-x, D.neg_mem hx, fun σ => by simp [h]; abel⟩

/-- Continuous 1-cocycles valued in D everywhere locally trivial in A,
mod D-coboundaries. Intended for Galois-stable D
(e.g. `ntors`, `primary`). For D=⊤ this is Sha with its group structure. -/
def Sel : Type :=
  (Sel.cocycles A C D) ⧸ (Sel.boundaries A C D)

instance : AddCommGroup (Sel A C D) := by unfold Sel; infer_instance

namespace Sel

variable {A C}

def cl (z : Galois K → A.geom) (hz : LocallySplit A C z) (hm : ∀ σ, z σ ∈ D) :
    Sel A C D :=
  QuotientAddGroup.mk (⟨z,hz,hm⟩ : cocycles A C D)

abbrev shaCl (z : Galois K → A.geom) (hz : LocallySplit A C z) :
    Sel A C ⊤ :=
  cl ⊤ z hz (fun _ => trivial)

variable {D}

/-- Action on cocycles: restrict along a lift j of i then apply f;
the resulting class must equal u of the input class. -/
def Maps {L : Type} [Field L] [NumberField L]
    {B : Points L} {C' : Completions L} {D' : AddSubgroup B.geom}
    (i : K →+* L) (f : A.bc i ⟶ B) (u : Sel A C D → Sel B C' D') : Prop :=
  ∀ z hz hm (j : AlgebraicClosure K →+* AlgebraicClosure L)
    (hj : j.comp (algebraMap _ _) = (algebraMap L _).comp i),
    ∃ z' hz' hm', u (cl D z hz hm) = cl D' z' hz' hm' ∧
      ∀ (σ : Galois K) (τ : Galois L),
        (∀ x, j (σ x) = τ (j x)) →
          f.app _ (A.map j hj (z σ)) = z' τ

abbrev MapsBase {B : Points K} {C' : Completions K} {D' : AddSubgroup B.geom}
    (f : A ⟶ B) (u : Sel A C D → Sel B C' D') : Prop :=
  Maps (.id _) f u

end Sel

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

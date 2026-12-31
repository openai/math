module

public import OAI.NumberTheory.Langlands.ED.Diagram.Determined
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SplitDegree

/-!
# Splitting diagram projectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}


namespace Summand

variable {C : Ac} {A : Diagram d C} (b : A.Summand)

@[simp] theorem i_proj (W) : b.i W ≫ₐ b.proj W = b.i W := by
  rw [proj, ← Mor.seq_assoc, b.id, Mor.aid_seq]

@[simp] theorem proj_p (W) : b.proj W ≫ₐ b.p W = b.p W := by
  rw [proj, Mor.seq_assoc, b.id, Mor.seq_aid]

theorem proj_idem (W) : b.proj W ≫ₐ b.proj W = b.proj W := by
  conv => lhs; lhs; rw [proj]
  rw [Mor.seq_assoc, i_proj, proj]

theorem nat_proj : A.Natural A Set.univ b.proj := b.nat_p.seq b.nat_i

end Summand

variable {A : Diagram d R.B}

theorem exists_summand {f} (nat : A.Natural A Set.univ f)
    (idem : ∀ W, f W ≫ₐ f W = f W) :
    ∃ b : A.Summand, b.proj = f := by
  choose X i p h k using fun W => Arith.split_idem (idem W)
  let B : Diagram d R.B := {
    obj := X
    map := fun {W V} a => i W ≫ₐ A.map a ≫ₐ p V }
  have hi : B.Natural A Set.univ i := by
    intro W V _ _ a
    change (i W ≫ₐ A.map a ≫ₐ p V) ≫ₐ i V = _
    rw [Mor.seq_assoc, Mor.seq_assoc, k, nat.univ, ← k W, Mor.seq_assoc,
      ← Mor.seq_assoc, h, Mor.aid_seq]
  have hp : A.Natural B Set.univ p := by
    intro W V _ _ a
    change _ = p W ≫ₐ i W ≫ₐ A.map a ≫ₐ p V
    rw [← Mor.seq_assoc, k, ← Mor.seq_assoc, ← nat.univ,
      Mor.seq_assoc, ← k, Mor.seq_assoc, h, Mor.seq_aid]
  exact ⟨⟨B,i,p,hi,hp,h⟩, funext k⟩

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable {m : A.EMeter S} {E F : Set S}

theorem Paints.projects (h : A.Paints m) (hE : MeasurableSet E) :
    A.Projects m E (A.proj m E) := by
  obtain ⟨f,hf⟩ := h E hE
  obtain ⟨b,rfl⟩ := exists_summand hf.nat hf.idem
  have ex : ∃ b : A.Summand, A.Projects m E b.proj := ⟨b, hf⟩
  change A.Projects _ _ (A.part _ _).proj
  rw [part, dite_eq_left ex]
  exact ex.choose_spec

theorem proj_idem (m : A.EMeter S) (E : Set S) (W) :
    A.proj m E W ≫ₐ A.proj m E W = A.proj m E W :=
  (A.part m E).proj_idem W

theorem nat_proj (m : A.EMeter S) (E : Set S) :
    A.Natural A Set.univ (A.proj m E) := (A.part m E).nat_proj

end OAI.NumberTheory.Langlands.ED.Diagram

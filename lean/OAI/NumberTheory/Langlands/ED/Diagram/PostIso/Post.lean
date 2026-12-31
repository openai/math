module

public import OAI.NumberTheory.Langlands.ED.Diagram.Proj
public import OAI.NumberTheory.Langlands.IsoA.RetractIso

/-!
# Event compatibility under post-composition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}

open Set

variable {R' : Arith}

/-- An isomorphism, natural at all widths, from the post-composition of
one diagram to the other diagram. -/
structure PostIso (F : AF R.B R'.B) (A : Diagram d R.B) (B : Diagram d R'.B) where
  iso W : IsoA (F (A W)) (B W)
  nat {W V} (f : Division.Arrow W V) :
    F.map (A.map f) ≫ₐ (iso V).hom = (iso W).hom ≫ₐ B.map f

namespace PostIso

variable {F : AF R.B R'.B} {A : Diagram d R.B} {B : Diagram d R'.B}

def post (F : AF R.B R'.B) (A : Diagram d R.B) : PostIso F A (A.post F) where
  iso _ := .refl _
  nat _ := (Mor.seq_aid _).trans (Mor.aid_seq _).symm

variable (i : PostIso F A B)

include i in
theorem isoOn : (A.post F).IsoOn B univ :=
  .mk (fun W _ => i.iso W) (by intros; exact i.nat _)
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable {m : A.EMeter S} {n : B.EMeter T} {E : Set S} {U : Set T}

/-- Compatibility at the base tested generically. -/
def Match (m : A.EMeter S) (n : B.EMeter T) (E : Set S) (U : Set T) : Prop :=
  R'.gen.map (F.map (A.proj m E 0)) ≫ₐ R'.gen.map (i.iso 0).hom =
    R'.gen.map (i.iso 0).hom ≫ₐ n.proj U

namespace Match

variable {i : PostIso F A B} (k : i.Match m n E U)
variable (dB : B.Determined)
include k dB

private theorem exists_proj (hU : MeasurableSet U) :
    ∃ f, B.Projects n U f ∧
      ∀ W, F.map (A.proj m E W) ≫ₐ (i.iso W).hom = (i.iso W).hom ≫ₐ f W := by
  let f W := (i.iso W).inv ≫ₐ F.map (A.proj m E W) ≫ₐ (i.iso W).hom
  have sq W : (i.iso W).hom ≫ₐ f W = F.map (A.proj m E W) ≫ₐ (i.iso W).hom := by
    unfold f
    rw [← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq]
  refine ⟨f, Projects.of_gen dB hU ?_ ?_, fun W => (sq W).symm⟩
  · intro W V _ _ a
    apply (i.iso W).hom_isIso.cancel_left.mp
    rw [← Mor.seq_assoc, ← i.nat, Mor.seq_assoc, sq,
      ← Mor.seq_assoc, ← AF.map_seq, (nat_proj m E).univ, AF.map_seq, Mor.seq_assoc,
      i.nat, ← Mor.seq_assoc, ← sq, Mor.seq_assoc]
  · have p : (R'.gen.map (i.iso 0).hom).IsIso := (R'.gen.iso (i.iso 0)).hom_isIso
    apply p.cancel_left.mp
    rw [← AF.map_seq, sq, AF.map_seq]
    exact k

theorem projects (hU : MeasurableSet U) : ∃ f, B.Projects n U f := by
  obtain ⟨f,p,-⟩ := k.exists_proj dB hU
  exact ⟨f,p⟩

variable (pn : B.Paints n) (hU : MeasurableSet U)
include pn hU

theorem sq (W) :
    F.map (A.proj m E W) ≫ₐ (i.iso W).hom = (i.iso W).hom ≫ₐ B.proj n U W := by
  obtain ⟨f,p,eq⟩ := k.exists_proj dB hU
  rw [pn.proj_eq dB hU p.nat (p.gen hU), eq]

def slice : PostIso F (A.slice m E) (B.slice n U) where
  iso W :=
    (i.iso W).retractIso
      (show F.map ((A.part m E).i W) ≫ₐ F.map ((A.part m E).p W) = aid _ by
        rw [← AF.map_seq, Summand.id, AF.map_aid])
      ((B.part n U).id W) (by erw [← AF.map_seq]; exact k.sq dB pn hU W)
  nat {W V} f := by
    let a := A.part m E
    let b := B.part n U
    change F.map (a.obj.map f) ≫ₐ F.map (a.i V) ≫ₐ (i.iso V).hom ≫ₐ b.p V =
      (F.map (a.i W) ≫ₐ (i.iso W).hom ≫ₐ b.p W) ≫ₐ b.obj.map f
    rw [← Mor.seq_assoc, ← AF.map_seq, a.nat_i.univ, AF.map_seq,
      Mor.seq_assoc, ← Mor.seq_assoc (F.map (A.map f)), i.nat]
    simp only [Mor.seq_assoc, b.nat_p.univ]

end Match
end PostIso
end OAI.NumberTheory.Langlands.ED.Diagram

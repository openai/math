module

public import OAI.NumberTheory.Langlands.BlochKato.Square.CutOp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotDivisor

/-!
# Factorization of cutter words
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {M : Age.Score G} {f : Age G}
variable {c d : Compound A}

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem Often.infinite [Uncountable ι] (ha : Often A P Q a) :
    {j | Fills A P Q a j}.Infinite := by
  intro fin
  exact Set.not_countable_univ (by rw [← Set.union_compl_self {j | Fills A P Q a j}]; exact fin.countable.union ha)

section

variable [A.DivisorAlgebra]
variable [A.DetectionLaws] [Uncountable ι] (h : A.Seams)
include h

theorem CutOp.match_twin (ha : CutOp c P Q a) (hb : CutOp c P R b) :
    Twin A Q R (a.rev ≫ₖ b) :=
  ha.toEpic.twin_factor h hb.toEpic (by rw [ha.ker,hb.ker]) ha.often.infinite
    (ha.width.trans hb.width.symm)

omit [A.DetectionLaws] [Uncountable ι] h in
theorem CutOp.ker_le (ha : CutOp c P Q a) (hb : CutOp (c+d) P R b) (hd : 0 ≤ d.1) :
    a.ker ≤ b.ker := calc
  _ = a.rev.image (Q.box A).lo := by rw [ha.hom.rel.rev.image_lo,Cut.mulVal_rev]
  _ ≤ a.rev.image (Q.compound d) := Cut.image_mono le_rfl (Q.has_compound d).1
  _ = _ := by rw [ha.preimage hd,hb.ker]

theorem CutOp.factor (ha : CutOp c P Q a) (hb : CutOp (c+d) P R b) (hd : 0 ≤ d.1) :
    CutOp d Q R (a.rev ≫ₖ b) where
  toEpic := ha.toEpic.epic_factor h hb.toEpic (ha.ker_le hb hd) ha.often.infinite
  effective := hd
  width := by rw [ha.width,hb.width,load_add,sub_sub]
  often := by
    refine (ha.often.union hb.often).mono ?_
    intro j hj
    by_cases xa : Fills A P Q a j
    · refine .inr (fun xb => hj ?_)
      intro i f
      rw [← xa, ← Cut.image_seq,ha.toEpic.epic.seq_factor hb.rel (ha.ker_le hb hd)]
      exact xb i f
    · exact .inl xa
  preimage {e} he := by
    rw [Cut.rev_seq,Cut.image_seq,Cut.rev_rev,hb.preimage he,
      add_assoc,← ha.preimage (d := d+e) (add_nonneg hd he)]
    exact ha.toEpic.epic.image_rev_image (Q.has_compound _)

end

variable [T2Space G] [SecondCountableTopology G]
variable [Uncountable ι] [DivisorTheory] [GeometryTheory]
variable (h : Payload A M)
include h

omit [DivisorTheory] in
theorem CutOp.smul (ha : CutOp c P Q a) (g : Sym) :
    CutOp c (g • P) (g • Q) (g • a) where
  toEpic := ha.toEpic.smul h.toSeams g
  effective := ha.effective
  width := by rw [Post.w_smul,Post.w_smul,ha.width]
  often := by
    refine ha.often.mono ?_
    intro j hj hj'
    refine hj (fun i f => ?_)
    rw [← P.smul_slot h.toSeams, ← Cut.smul_image,hj',Q.smul_slot h.toSeams]
  preimage hd := by
    rw [← Q.smul_compound h, ← Cut.smul_rev, ← Cut.smul_image,
      ha.preimage hd,P.smul_compound h]

section

variable [A.DivisorAlgebra]

theorem Twin.op (ha : Twin A P Q a) (hw : Q.w = P.w) :
    CutOp (0 : Compound A) P Q a where
  toEpic := ha.epic
  effective := le_rfl
  width := by rw [load_zero,sub_zero,hw]
  often := ha.often h.toSeams
  preimage _ := by rw [zero_add,ha.rev.compound_eq h]

end

theorem Epic.op (ha : Epic A P Q a) (hc : 0 ≤ c.1) (hn : M.Null c.1)
    (hw : Q.w = P.w - load c) (hq : Q.Pos) (hk : a.ker = P.compound c) :
    CutOp c P Q a := by
  let := h.toScene.divisorAlgebra
  obtain ⟨b,u⟩ := exists_op h hc hn hw hq
  have k : b.ker ≤ a.ker := by rw [u.ker,hk]
  have t := u.toEpic.twin_factor h.toSeams ha k u.often.infinite rfl
  simpa only [add_zero,u.toEpic.epic.seq_factor ha.rel k] using u.seq (t.op h rfl)

variable [A.DivisorAlgebra]

section
omit h [T2Space G] [SecondCountableTopology G] [Uncountable ι] [DivisorTheory] [GeometryTheory]

def tickets (A : Slots G ι S) [A.DivisorAlgebra] (F : Packets G ι) : Compound A :=
  (0,fun i => A.slotDivisor (F i))

@[simp] theorem tickets_zero : tickets A 0 = 0 := rfl

@[simp] theorem load_tickets (F) : load (tickets A F) = weight F := by
  funext i; simp [load,tickets,weight]

theorem tickets_add [Infinite ι] (s : A.Seams) (F L) :
    tickets A (F+L) = tickets A F + tickets A L :=
  Prod.ext (add_zero _).symm (funext (fun _ => s.mds.slotDivisor_add _ _))

end

omit [DivisorTheory] in
theorem Post.compound_tickets (P : Post G ι) (F) :
    P.compound (tickets A F) = P.kernel A F := by
  simp only [Post.compound,tickets,P.axis_slot,h.geometry.triAge_zero]
  rw [sup_eq_right.mpr (P.has_slot h.toSeams _ _).1,← P.kernel_sup_eq h.toSeams]

theorem Post.op_proj {F} (hp : (P.cut F).Pos) :
    CutOp (tickets A F) P (P.cut F) (P.proj A F) :=
  (P.epic_proj h.toSeams F).op h le_rfl M.null_zero
    (by rw [P.w_cut,load_tickets]) hp (by rw [P.compound_tickets h,P.ker_proj])

end OAI.NumberTheory.Langlands.BlochKato.Square

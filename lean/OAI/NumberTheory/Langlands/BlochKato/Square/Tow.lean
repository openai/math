module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Push
public import OAI.NumberTheory.Langlands.SeamRow

/-!
# Shifting an input on a seam
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

set_option linter.unusedSectionVars false

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}
variable [DivisorTheory] [GeometryTheory]
variable {c d : Compound A} {M : Age.Score G}
variable [Setup A]
variable {P' R' : Post G ι}
variable {F F' : Packets G ι}

structure Couple (P Q : Post G ι) : Prop where
  left : Inside P
  right : Inside Q
  pl : P.Pos
  pr : Q.Pos
  apart : Apart P Q

theorem Couple.flip (h : Couple P Q) : Couple Q P :=
  ⟨h.right,h.left,h.pr,h.pl,h.apart.symm⟩

/-- Cutter along first coordinate. -/
structure Tow (Q : Post G ι) (c : Compound A) (P R : Post G ι) (a : Cut S) : Prop extends
    CutOp c P R a where
  src : Couple P Q
  dst : Couple R Q
  inner : Inside a
  fresh : Apart a Q

theorem Tow.row (h : Tow Q c P R a) : Row Q A P R a :=
  ⟨h.toEpic,h.src.apart,h.dst.apart,h.fresh⟩

theorem Tow.seq (h : Tow Q c P R a) (k : Tow Q d R R' b) : Tow Q (c+d) P R' (a ≫ₖ b) :=
  ⟨h.toCutOp.seq k.toCutOp,h.src,k.dst,h.inner.seq k.inner,
    (h.fresh.symm.seqK k.fresh.symm).symm⟩

theorem Tow.factor (h : Tow Q c P R a) (k : Tow Q (c+d) P R' b) (hd : 0 ≤ d.1) :
    ∃ t, Tow Q d R R' t ∧ a ≫ₖ t = b :=
  ⟨_, ⟨h.toCutOp.factor bs k.toCutOp hd,h.dst,k.dst,h.inner.rev.seq k.inner,
    (h.fresh.symm.revK.seqK k.fresh.symm).symm⟩,
    h.toEpic.epic.seq_factor k.rel (h.toCutOp.ker_le k.toCutOp hd)⟩

theorem CutOp.plus (h : CutOp c P R a) : R.w + load c = P.w :=
  eq_sub_iff_add_eq.mp h.width

theorem Wide.mono {u v : Width} (h : Wide u) (k : u ≤ v) : Wide v :=
  fun i => (h i).trans_le (k i)

theorem CutOp.pos (h : CutOp c P R a) (p : R.Pos) : P.Pos :=
  Wide.mono p (by rw [← h.plus]; exact le_add_of_nonneg_right (load_nonneg h.effective))

theorem Couple.into (h : Couple R Q) (hc : Admit c) :
    ∃ P a, Tow Q c P R a := by
  obtain ⟨_,_,i,s,k,m⟩ := hc.into_apart h.left h.apart
  exact ⟨_,_,s, ⟨i,h.right,s.pos h.pl,h.pr,m.symm.fst.symm⟩,h,k,m.symm.snd.symm⟩

theorem Couple.out (h : Couple P Q) (hc : Admit c) (p : Wide (P.w - load c)) :
    ∃ R a, Tow Q c P R a := by
  obtain ⟨_,_,i,s,k,m⟩ := hc.out_apart h.left h.apart
  rw [← s.width] at p
  exact ⟨_,_,s,h,⟨i,h.right,p,h.pr,m.symm.fst.symm⟩,k,m.symm.snd.symm⟩

/-- A guide: gauge tow, for notional splitting equivalence. -/
structure Guide (Q : Post G ι) (A : Slots G ι S) [Setup A] (F : Packets G ι)
    (P R : Post G ι) (a : Cut S) : Prop extends Tow Q (tickets A F) P R a where
  wt : weight F = Q.w

theorem Wide.exists_weight (hw : Wide w) :
    ∃ F : Packets G ι, weight F = w := by
  let i : ι := Classical.ofNonempty
  choose F h _ using fun k => Post.exists_mp (G:=G) i (hw k).le
  exact ⟨F,funext h⟩

theorem Couple.guide (h : Couple R Q) (e : weight F = Q.w) :
    ∃ P a, Guide Q A F P R a :=
  let ⟨_,_,t⟩ := h.into (A:=A) (.tickets F)
  ⟨_,_,t,e⟩

theorem Couple.some_guide (h : Couple R Q) :
    ∃ F P a, Guide Q A F P R a := by
  obtain ⟨F,e⟩ := Wide.exists_weight (G:=G) (ι:=ι) h.pr
  exact ⟨_,h.guide e⟩

theorem Guide.sum (h : Guide Q A F P R a) : P.w = R.w + Q.w := by
  rw [← h.plus,load_tickets,h.wt]

theorem Guide.slide (h : Guide Q A F P R a) (s : Tow Q c R R' b) (hc : Admit c) :
    ∃ P' a' b', Guide Q A F P' R' a' ∧ Tow Q c P P' b' ∧ b' ≫ₖ a' = a ≫ₖ b := by
  have p : Wide (P.w - load c) := by
    rw [h.sum, add_sub_right_comm, ← s.width]
    exact Wide.mono s.dst.pl (le_add_of_nonneg_right (fun i => (s.src.pr i).le))
  obtain ⟨_,_,t⟩ := h.src.out hc p
  have u := h.toTow.seq s
  rw [add_comm] at u
  obtain ⟨_,v,e⟩ := t.factor u h.effective
  exact ⟨_,_,_, ⟨v,h.wt⟩, t, e⟩

theorem Guide.cut_width (h : Guide Q A F P R a) : (P.cut F).w = R.w := by
  rw [h.width,load_tickets,P.w_cut]

theorem Guide.literal (h : Guide Q A F P R a) :
    (P.cut F).Pos ∧
      ∃ t, Row Q A (P.cut F) R t ∧ Twin A (P.cut F) R t ∧
        P.proj A F ≫ₖ t = a := by
  have p : (P.cut F).Pos := by change Wide _; rw [h.cut_width]; exact h.dst.pl
  have u := Post.op_proj (A:=A) dataOk p
  have v := u.match_twin bs h.toCutOp
  have d := h.src.apart.symm.cutP F
  exact ⟨p,_, ⟨v.epic,d.symm,h.dst.apart,((d.boxP bs).identK.revK.seqK h.fresh.symm).symm⟩,
    v,u.toEpic.epic.seq_factor h.rel (by rw [u.ker,h.ker])⟩

end OAI.NumberTheory.Langlands.BlochKato.Square

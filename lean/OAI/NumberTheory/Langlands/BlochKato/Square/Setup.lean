module

public import OAI.NumberTheory.Langlands.BlochKato.Square.CutFactor
public import OAI.NumberTheory.Langlands.BlochKato.Square.Knob
public import OAI.NumberTheory.Langlands.BlochKato.Square.Padding

/-!
# Admissible compounds and internal arrows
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

class Setup (A : Slots G ι S) : Prop extends Bench A where
  algebra : A.DivisorAlgebra
  ok : ∃ M, Payload A M

attribute [instance low] Setup.algebra

theorem Payload.setup (h : Payload A M) : Setup A where
  seams := h.toSeams
  twins := h.geometry.exists_twin
  algebra := h.toScene.divisorAlgebra
  ok := ⟨_,h⟩

/-- Admissible compound. -/
structure Admit (c : Compound A) : Prop where
  eff : 0 ≤ c.1
  op {P Q : Post G ι} : Q.w = P.w - load c → ∃ a, CutOp c P Q a

variable [Setup A]

theorem dataOk : Payload A (Setup.ok (A:=A)).choose := Setup.ok.choose_spec

theorem Post.compound_full (hc : 0 ≤ c.1) (hp : ¬ Wide (P.w - load c)) :
    P.compound c = (P.box A).hi := by
  refine (P.has_compound c).2.antisymm (Cut.gap_nonpos.mp ?_)
  unfold Wide at hp
  push Not at hp
  obtain ⟨i,hp⟩ := hp
  exact (compound_cost dataOk hc P).2.trans (vol_eq_zero hp).le


theorem Post.thin (hp : ¬ P.Pos) : (P.box A).lo = (P.box A).hi := by
  simpa using compound_full (c:=(0:Compound A)) (P:=P) le_rfl (by rw [load_zero,sub_zero]; exact hp)

theorem CutOp.thin (hw : Q.w = P.w - load c) (hc : 0 ≤ c.1) (hq : ¬ Q.Pos) :
    CutOp c P Q ((P.box A).zero (Q.box A)) where
  hom := Ivl.hom_zero ..
  slot i X := by rw [Ivl.image_zero]; exact (Q.has_slot bs i X).1
  ran := by rw [Ivl.ran_zero,Post.thin hq]
  effective := hc
  width := hw
  often := Set.countable_empty.mono (fun _ hj => (hj (fun i X => by
    rw [Ivl.image_zero]
    exact (Q.has_slot bs _ _).1.antisymm ((Q.has_slot bs _ _).2.trans (Post.thin hq).symm.le))).elim)
  preimage {d} hd := by
    have h : ¬ Wide (P.w - load (c+d)) := by
      rw [load_add,← sub_sub,← hw]
      exact fun e => hq (fun i => (e i).trans_le (sub_le_self _ (load_nonneg hd i)))
    have k := Q.has_compound d
    rw [k.1.antisymm (k.2.trans (Post.thin hq).symm.le) |>.symm,
      (Ivl.hom_zero _ _).rel.rev.image_lo,Cut.mulVal_rev,Ivl.ker_zero,
      Post.compound_full (add_nonneg hc hd) h]

theorem Payload.admissible (h : Payload A M) (hc : 0 ≤ c.1) (hn : M.Null c.1) :
    Admit c where
  eff := hc
  op {P Q} hw := by
    by_cases hq : Q.Pos
    · exact exists_op h hc hn hw hq
    · exact ⟨_,.thin hw hc hq⟩

theorem CutOp.zero (t : Twin A P Q a) (e : Q.w = P.w) :
    CutOp (0 : Compound A) P Q a := t.op dataOk e

theorem CutOp.ident (P : Post G ι) : CutOp (0 : Compound A) P P (P.box A).ident :=
  .zero (P.twin_ident bs) rfl

theorem CutOp.after_twin (ha : CutOp c P Q a) (t : Twin A R P b) (e : P.w = R.w) :
    CutOp c R Q (b ≫ₖ a) := zero_add c ▸ (zero t e).seq ha

theorem CutOp.then_twin (ha : CutOp c P Q a) (t : Twin A Q R b) (e : R.w = Q.w) :
    CutOp c P R (a ≫ₖ b) := add_zero c ▸ ha.seq (zero t e)

namespace Admit

theorem of_zero (h : c.1 = 0) : Admit c :=
  dataOk.admissible (le_of_eq h.symm) (by rw [h]; exact Age.Score.null_zero _)

theorem zero : Admit (0 : Compound A) := of_zero rfl
theorem tickets (F) : Admit (tickets A F) := of_zero rfl

theorem add (hc : Admit c) (hd : Admit d) : Admit (c+d) where
  eff := add_nonneg hc.eff hd.eff
  op {P R} hw := by
    obtain ⟨Q,e⟩ := Post.exists_w (G:=G) (ι:=ι) (P.w - load c)
    rw [load_add,← sub_sub,← e] at hw
    obtain ⟨_,s⟩ := hc.op e
    obtain ⟨_,t⟩ := hd.op hw
    exact ⟨_,s.seq t⟩

theorem internal (hc : Admit c) (i : Inside P) (j : Inside Q) (e : Q.w = P.w - load c) :
    ∃ a, CutOp c P Q a ∧ Inside a := by
  obtain ⟨a,s⟩ := hc.op e
  obtain ⟨g,f,k⟩ := (i.prod j).move a.supported
  obtain ⟨f,f'⟩ := Prod.mk.inj f
  exact ⟨_, f ▸ f' ▸ s.smul dataOk g, k⟩

theorem out (hc : Admit c) (i : Inside P) :
    ∃ Q a, Inside Q ∧ CutOp c P Q a ∧ Inside a := by
  obtain ⟨Q,j,e⟩ := Post.exists_inside (G:=G) (ι:=ι) (P.w - load c)
  obtain ⟨_,h⟩ := hc.internal i j e
  exact ⟨_,_,j,h⟩

theorem into (hc : Admit c) (j : Inside Q) :
    ∃ P a, Inside P ∧ CutOp c P Q a ∧ Inside a := by
  obtain ⟨P,i,e⟩ := Post.exists_inside (G:=G) (ι:=ι) (Q.w + load c)
  obtain ⟨_,h⟩ := hc.internal i j (by rw [e,add_sub_cancel_right])
  exact ⟨_,_,i,h⟩

variable {α : Type*} [MulAction Sym α] {x : α}

theorem out_apart (hc : Admit c) (i : Inside P) (d : Apart P x) :
    ∃ Q a, Inside Q ∧ CutOp c P Q a ∧ Inside a ∧ Apart (Q,a) x := by
  obtain ⟨_,_,j,s,k⟩ := hc.out i
  obtain ⟨g,f,d⟩ := (j.prod k).relocate d
  exact ⟨_,_,j.smul g,f ▸ s.smul dataOk _,k.smul g,d⟩

theorem into_apart (hc : Admit c) (j : Inside Q) (d : Apart Q x) :
    ∃ P a, Inside P ∧ CutOp c P Q a ∧ Inside a ∧ Apart (P,a) x := by
  obtain ⟨_,_,i,s,k⟩ := hc.into j
  obtain ⟨g,f,d⟩ := (i.prod k).relocate d
  exact ⟨_,_,i.smul g,f ▸ s.smul dataOk _,k.smul g,d⟩

end Admit

section

omit [Setup A]

theorem Inside.seq (ha : Inside a) (hb : Inside b) : Inside (a ≫ₖ b) :=
  (ha.prod hb).map (fun x => x.1 ≫ₖ x.2) fun g => (Cut.smul_seq g _ _).symm

theorem Inside.rev (ha : Inside a) : Inside a.rev :=
  ha.map Cut.rev fun g => (Cut.smul_rev g _).symm

theorem Inside.ident {I : Ivl S} (h : Inside I) : Inside I.ident :=
  h.map Ivl.ident fun g => (Cut.smul_ident g _).symm

end

end OAI.NumberTheory.Langlands.BlochKato.Square

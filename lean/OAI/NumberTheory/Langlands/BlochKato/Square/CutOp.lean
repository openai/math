module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Compound
public import OAI.NumberTheory.Langlands.BlochKato.Square.Ramp
import OAI.NumberTheory.Langlands.BlochKato.Square.Triangle

/-!
# Maps implementing compound constraints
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

structure CutOp (c : Compound A) (P Q : Post G ι) (a : Cut S) : Prop
    extends Epic A P Q a where
  effective : 0 ≤ c.1
  width : Q.w = P.w - load c
  often : Often A P Q a
  preimage {d : Compound A} : 0 ≤ d.1 →
    a.rev.image (Q.compound d) = P.compound (c+d)

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem Often.seq (ha : Often A P Q a) (hb : Often A Q R b) :
    Often A P R (a ≫ₖ b) := by
  refine (ha.union hb).mono ?_
  intro j h
  by_cases h₁ : Fills A P Q a j
  · exact .inr (fun h₂ => h (h₁.seq h₂))
  · exact .inl h₁

theorem Twin.often (h : A.Seams) (ha : Twin A P Q a) : Often A P Q a :=
  Set.countable_empty.mono (fun _ hj => (hj (ha.fills h _)).elim)

section

variable [A.DivisorAlgebra]

theorem CutOp.seq (ha : CutOp c P Q a) (hb : CutOp d Q R b) :
    CutOp (c+d) P R (a ≫ₖ b) where
  toEpic := ha.toEpic.seq hb.toEpic
  effective := add_nonneg ha.effective hb.effective
  width := by rw [hb.width,ha.width,load_add,sub_sub]
  often := ha.often.seq hb.often
  preimage he := by
    rw [Cut.rev_seq,Cut.image_seq,hb.preimage he,ha.preimage (add_nonneg hb.effective he),
      add_assoc]

theorem CutOp.ker (ha : CutOp c P Q a) : a.ker = P.compound c := by
  simpa only [Post.compound_zero,add_zero,ha.hom.rel.rev.image_lo,Cut.mulVal_rev]
    using ha.preimage (d := 0) le_rfl

omit [A.DivisorAlgebra] in
private theorem preimage_preserving {I J : Ivl S} {a x y : Cut S}
    (ha : a.Epic I J) (hx : J.Has x) (hy : I.Has y) :
    a.rev.image (x ⊔ a.image y) = a.rev.image x ⊔ y := by
  have k : a.ker ≤ a.rev.image x := calc
    a.ker = a.rev.image J.lo := by rw [ha.rel.rev.image_lo,Cut.mulVal_rev]
    _ ≤ _ := Cut.image_mono le_rfl hx.1
  rw [preimage_sup ha hx (ha.rel.has_image _),ha.hom.rev_image_image hy,
    sup_comm y,← sup_assoc,sup_eq_left.mpr k]

theorem Ramp.op {D : A.Divisor} {i} (ha : Ramp A i D P Q a) :
    CutOp (singleAxis i D) P Q a where
  toEpic := ha.toEpic
  effective := le_rfl
  width := by rw [ha.width,load_singleAxis]
  often := ha.often
  preimage {d} _ := by
    have t : (singleAxis i D + d).2 i = D + d.2 i := by simp [singleAxis]
    have t' : (singleAxis i D + d).2 (!i) = d.2 (!i) := by simp [singleAxis]
    have t'' : (singleAxis i D + d).1 = d.1 := zero_add _
    rw [P.compound_eq i,Q.compound_eq i,t,t',t'',
      ← ha.passive,
      preimage_preserving ha.toEpic.epic ((Q.has_triAge ..).sup (Q.has_axis ..)) (P.has_axis ..),
      sup_comm (Q.triAge ..),← ha.tri,
      preimage_preserving ha.toEpic.epic (Q.has_axis ..) (P.has_triAge ..),ha.main,
      sup_comm (P.axis i _)]

theorem Cutter.op (g : Geometry A M) (hf : 0 ≤ f) (hn : M.Null f) (ha : Cutter A f P Q a) :
    CutOp (A := A) (f,0) P Q a where
  toEpic := ha.toEpic
  effective := hf
  width := by rw [ha.width,load_rel]
  often := Set.countable_empty.mono (fun _ hj =>
    (hj (fun _ _ => g.cutter_slot hf hn ha ..)).elim)
  preimage {d} hd := by
    have t (i) (D : A.Divisor) : Q.axis i D = a.image (P.axis i D) :=
      (g.cutter_divisor hf hn ha i D).symm
    unfold Post.compound
    rw [t true,
      preimage_preserving ha.toEpic.epic ((Q.has_triAge ..).sup (Q.has_axis ..)) (P.has_axis ..),
      t false,preimage_preserving ha.toEpic.epic (Q.has_triAge ..) (P.has_axis ..),
      g.cutter_add hf hn ha hd]
    simp

end

variable [T2Space G] [SecondCountableTopology G]
variable [Uncountable ι] [DivisorTheory] [GeometryTheory]

section
variable (h : Payload A M)
include h

omit [GeometryTheory] in
private theorem peel (hn : ∀ i, (c.2 i).deg < P.w i) :
    ∃ R a, CutOp ((0,c.2) : Compound A) P R a := by
  let := h.toScene.divisorAlgebra
  obtain ⟨Q,a,s⟩ := exists_ramp h.toScene (hn false)
  have ht : (c.2 true).deg < Q.w true := by rw [s.width]; simpa using hn true
  obtain ⟨R,b,t⟩ := exists_ramp h.toScene ht
  refine ⟨R,a ≫ₖ b,?_⟩
  have e : singleAxis false (c.2 false) + singleAxis true (c.2 true) = (0,c.2) := by
    apply Prod.ext
    · exact zero_add _
    · funext i; cases i <;> simp [singleAxis]
  rw [← e]; exact s.op.seq t.op



theorem exists_op (hc : 0 ≤ c.1) (hn : M.Null c.1)
    (hw : Q.w = P.w - load c) (hq : Q.Pos) :
    ∃ a, CutOp c P Q a := by
  let := h.toScene.divisorAlgebra
  have wide (i) : (c.2 i).deg < P.w i := by
    have hp := hq i
    rw [hw] at hp
    exact lt_of_le_of_lt (le_add_of_nonneg_left ((map_zero _).symm.le.trans
      (Surface.moment_mono hc) i)) (sub_pos.mp hp)
  obtain ⟨R,a,s⟩ := peel h wide
  have e : (0,c.2) + (c.1,0) = c := Prod.ext (zero_add _) (add_zero _)
  have wr : Q.w = R.w - Surface.moment c.1 := by
    rw [s.width,hw,sub_sub,← load_rel (A := A),← load_add,e]
  obtain ⟨b,t⟩ := h.geometry.exists_cutter hc hn wr hq
  exact ⟨_,e ▸ s.seq (t.op h.geometry hc hn)⟩

end

omit [GeometryTheory] [DivisorTheory] in
theorem pre_gap {I J : Ivl S} {a x y : Cut S} (ha : a.Epic I J)
    (hx : J.Has x) (hy : J.Has y) :
    (a.rev.image x).gap (a.rev.image y) = x.gap y := by
  have e := ha.hom.gap_image (ha.rel.rev.has_image x) (ha.rel.rev.has_image y)
  have k : a.ker ≤ a.rev.image y := calc
    a.ker = a.rev.image J.lo := by rw [ha.rel.rev.image_lo,Cut.mulVal_rev]
    _ ≤ _ := Cut.image_mono le_rfl hy.1
  rw [ha.image_rev_image hx,ha.image_rev_image hy,sup_eq_left.mpr k] at e
  exact e.symm

theorem compound_cost (h : Payload A M) (hc : 0 ≤ c.1) (P : Post G ι) :
    (P.box A).hi.gap (P.compound c) ∈
      Set.Icc (vol (P.w - load c) - M.Q c.1) (vol (P.w - load c)) := by
  let := h.toScene.divisorAlgebra
  by_cases w : ∀ i, (c.2 i).deg < P.w i
  · obtain ⟨R,a,s⟩ := peel h w
    have e : (0,c.2) + (c.1,0) = c := Prod.ext (zero_add _) (add_zero _)
    have wr : P.w - load c = R.w - Surface.moment c.1 := by
      rw [s.width,sub_sub,← load_rel (A := A),← load_add,e]
    have g := pre_gap s.toEpic.epic (R.box A).has_hi (R.has_compound (c.1,0))
    rw [s.hom.rel.rev.image_hi,Cut.ran_rev,s.hom.dom,
      s.preimage (d := (c.1,0)) hc,e,R.compound_rel] at g
    rw [wr,g,Ivl.gap_hi_eq (R.has_triAge ..),R.rk_box h.toSeams]
    constructor
    · linarith only [h.geometry.triAge_upper R hc]
    · linarith only [h.geometry.triAge_lower R hc]
  push Not at w
  obtain ⟨i,w⟩ := w
  have n : (P.w - load c) i ≤ 0 :=
    sub_nonpos.mpr (w.trans (le_add_of_nonneg_left ((map_zero _).symm.le.trans
      (Surface.moment_mono hc) i)))
  have k : (P.box A).hi ≤ P.compound c := by
    rw [P.compound_eq i,P.axis_full _ w]
    exact le_sup_right.trans le_sup_left
  rw [Cut.gap_of_le k,vol_eq_zero n]
  exact ⟨sub_le_self _ (M.Q_nonneg _),le_rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.Square

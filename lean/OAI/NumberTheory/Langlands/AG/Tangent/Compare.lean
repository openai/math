module

public import OAI.NumberTheory.Langlands.AG.Tangent.Vector
public import OAI.NumberTheory.Langlands.AG.Tangent.Ring

/-!
# Refining to compare two filtrations
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Tangent

variable {k : Type} [CommRing k]
variable {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}


namespace Bundle

variable {A B C : Bundle G}

lemma seq [Nonempty X.Pt] {i : A.obj ⟶ C.obj} {p : C.obj ⟶ B.obj} (h : EQC.BShort i p) :
    Vec.SES A.vec B.vec C.vec := by
  refine .vec ?_ h
  simpa [A.has.fiberRank, B.has.fiberRank, C.has.fiberRank]
    using (h.hom.fiberRank (Classical.arbitrary _)).symm

def kernel {F : EQC G} {i : F ⟶ A.obj} {p : A.obj ⟶ B.obj} (h : EQC.BShort i p) : Bundle G :=
  ⟨F, A.rank - B.rank, (h.left.hasRank_iff _).mpr fun t => by
    rw [← A.has.fiberRank t, ← B.has.fiberRank t, h.hom.fiberRank]; omega⟩

lemma mono_comp [Nonempty X.Pt] {D E : Bundle G}
    {i : A.obj ⟶ C.obj} {p : C.obj ⟶ B.obj}
    {j : C.obj ⟶ E.obj} {q : E.obj ⟶ D.obj}
    (h : EQC.BShort i p) (h' : EQC.BShort j q) :
    ∃ (F : Bundle G) (s : E.obj ⟶ F.obj),
       EQC.BShort (i ≫ j) s ∧ Vec.SES B.vec D.vec F.vec := by
  obtain ⟨_,a,_,_,u,v,_⟩ := h'.dual.surj_comp h.dual
  have u' : EQC.BShort a (EQC.dualMap A.bund E.bund (i ≫ j)) := u
  let K := kernel (A := E.dual) (B := A.dual) u
  refine ⟨K.dual, (EQC.bidualIso E.bund).hom ≫ EQC.dualMap K.bund E.dual.bund a, ?_, ?_⟩
  · refine u'.dual.of_iso (EQC.bidualIso A.bund).symm (EQC.bidualIso E.bund).symm
      (.refl _) ?_ ?_
    · exact (Iso.inv_comp_eq _).2 ((Iso.eq_comp_inv _).2 (EQC.bidualIso_natural
          A.bund E.bund (i ≫ j)) |>.trans
        (Category.assoc ..))
    · exact ((Iso.inv_comp_eq _).mpr (by rfl))
  · have : Vec.SES D.vec.dual B.vec.dual K.vec := seq (A := D.dual) (B := B.dual) v
    rw [← Vec.dual_dual B.vec, ← Vec.dual_dual D.vec]
    exact this.dual

variable {A' B' : Bundle G}

lemma factor [Nonempty X.Pt]
    {i : A.obj ⟶ C.obj} {p : C.obj ⟶ B.obj}
    {j : A'.obj ⟶ C.obj} {q : C.obj ⟶ B'.obj}
    (h : EQC.BShort i p) (h' : EQC.BShort j q) (e : i ≫ q = 0) :
    ∃ F, Vec.SES A.vec F A'.vec ∧ Vec.SES F B'.vec B.vec := by
  obtain ⟨_,_,_,_,_,u,v,_⟩ := h.factor h' e
  exact ⟨(kernel v).vec, seq u, seq v⟩

end Bundle

namespace Vec

variable {M : Span G}

/-- The same comparison as in State, without measuring determinants
except for one intermediate new line. -/
def Comparison (M : Span G) (b : Bool) (A T V L Q : Vec G) : Prop :=
  (∃ B, Seq b L B A ∧ Seq b B T Q) ∨
  ∃ S T' F B, wt S ∈ M ∧ Seq b (ofLine S) T' T ∧ Seq b F T' V ∧
    Seq b A (ofLine S) F ∧ Seq b L B F ∧ Seq b B T' Q

private lemma compare_aux [Nonempty X.Pt] {A T V Q : Bundle G} (L : ELine G)
    {i : T.obj ⟶ V.obj} {p : V.obj ⟶ A.obj}
    {j : Q.obj ⟶ V.obj} {q : V.obj ⟶ L.sheaf}
    (h : EQC.BShort i p) (h' : EQC.BShort j q)
    (hi : ImageLine M L (i ≫ q)) :
    Comparison M true A.vec T.vec V.vec (ofLine L) Q.vec := by
  rcases hi with e | ⟨-,S,u,v,hS,hu,e⟩
  · obtain ⟨B,hb,hc⟩ := Bundle.factor (B' := Bundle.ofLine L) h h' e
    exact .inl ⟨B,hc,hb⟩
  obtain ⟨_,k,hk⟩ := EQC.exists_kernel hu h.left S.isLine.isBundle
  let U := Bundle.kernel (B := Bundle.ofLine S) hk
  obtain ⟨F,s,hs,hf⟩ := Bundle.mono_comp (A := U) (B := Bundle.ofLine S) hk h
  obtain ⟨B,hb,hc⟩ := Bundle.factor (A := U) (B' := Bundle.ofLine L) hs h' (by
    change (k ≫ i) ≫ q = 0
    rw [Category.assoc, e, ← Category.assoc, hk.zero, Limits.zero_comp])
  exact .inr ⟨S,U.vec,F.vec,B,hS,Bundle.seq (B := Bundle.ofLine S) hk,Bundle.seq hs,hf,hc,hb⟩

variable {A T V Q : Vec G} {b : Bool}

private lemma compare_right (L : ELine G) (hL : wt L ∈ M)
    (h : SES T A V) (h' : SES Q (ofLine L) V) {z : Charge M} (hz : z ≠ 0) :
    ∃ (Y : Space k) (H : GD Y) (N : Span H) (i : Test M N),
      i.change z ≠ 0 ∧ Comparison N true (A.pull i.g) (T.pull i.g)
        (V.pull i.g) ((ofLine L).pull i.g) (Q.pull i.g) := by
  cases h with
  | @vec T A V j _ _ h =>
    induction Q with | vec Q =>
    obtain ⟨_,q,hq⟩ := SES.witness (B := Bundle.ofLine L) h'
    obtain ⟨Y,H,N,i,-,hi,hz⟩ := detect L hL (j ≫ q) h.left hz
    have : Nonempty Y.Pt := not_isEmpty_iff.mp fun he => hz (charge_empty he _)
    exact ⟨Y,H,N,i,hz, compare_aux (A := A.pull i.g) (T := T.pull i.g) (V := V.pull i.g)
      (Q := Q.pull i.g) (L.pull i.g) (h.pull i.g) (hq.pull i.g) hi⟩

lemma Comparison.dual {L : Vec G} (h : Comparison M b A T V L Q) :
    Comparison M (!b) A.dual T.dual V.dual L.dual Q.dual := by
  rcases h with ⟨_,h,j⟩|⟨S,_,_,_,hs,h,i,j,l,n⟩
  · exact .inl ⟨_,h.dual,j.dual⟩
  · exact .inr ⟨S.dual,_,_,_,by simpa using M.neg_mem hs,h.dual,i.dual,j.dual,l.dual,n.dual⟩

lemma compare (L : ELine G) (hL : wt L ∈ M)
    (h : Seq b A T V) (h' : Seq b (ofLine L) Q V) {z : Charge M} (hz : z ≠ 0) :
    ∃ (Y : Space k) (H : GD Y) (N : Span H) (i : Test M N),
      i.change z ≠ 0 ∧ Comparison N b (A.pull i.g) (T.pull i.g)
        (V.pull i.g) ((ofLine L).pull i.g) (Q.pull i.g) := by
  cases b
  · obtain ⟨Y,H,N,i,hz,h⟩ := compare_right L.dual (by simpa using M.neg_mem hL) h.dual h'.dual hz
    rw [← dual_ofLine] at h
    exact ⟨Y,H,N,i,hz,by simpa only [pull_dual, dual_dual] using! h.dual⟩
  · exact compare_right L hL h h' hz

lemma append (L S : ELine G) (hL : wt L ∈ M) (hS : wt S ∈ M)
    (h : Seq b A (ofLine S) V) (h' : Seq b (ofLine L) Q V) {z : Charge M}
    (hz : ∀ {Y : Space k} {H : GD Y} {N : Span H} (i : Test M N) (B : Vec H),
      Seq b ((ofLine L).pull i.g) B (A.pull i.g) → i.change z = 0) :
    (line S hS - line L hL) * z = 0 := by
  induction A with | vec A =>
  induction Q with | vec Q =>
  induction V with | vec V =>
  cases b
  · obtain ⟨_,p,h⟩ := SES.witness (B := Bundle.ofLine S) h
    obtain ⟨j,_,h'⟩ := SES.witness (A := Bundle.ofLine L) h'
    erw [← neg_sub, neg_mul _ z, neg_eq_zero]
    apply eliminate L S _ _ (j ≫ p)
    intro Y H N i _ e
    rcases isEmpty_or_nonempty Y.Pt with hem|_
    · exact charge_empty hem _
    obtain ⟨B,hb,_⟩ := Bundle.factor (A := (Bundle.ofLine L).pull i.g)
      (B := Q.pull i.g) (C := V.pull i.g) (A' := A.pull i.g) (B' := (Bundle.ofLine S).pull i.g)
      (h'.pull i.g) (h.pull i.g) e
    exact hz i B hb
  · obtain ⟨j,_,h⟩ := SES.witness (A := Bundle.ofLine S) h
    obtain ⟨_,p,h'⟩ := SES.witness (B := Bundle.ofLine L) h'
    apply eliminate S L _ _ (j ≫ p)
    intro Y H N i _ e
    rcases isEmpty_or_nonempty Y.Pt with hem|_
    · exact charge_empty hem _
    obtain ⟨B,_,hb⟩ := Bundle.factor (A := (Bundle.ofLine S).pull i.g)
      (B := A.pull i.g) (C := V.pull i.g) (A' := Q.pull i.g) (B' := (Bundle.ofLine L).pull i.g)
      (h.pull i.g) (h'.pull i.g) e
    exact hz i B hb

end Vec

end OAI.NumberTheory.Langlands.AG.Tangent

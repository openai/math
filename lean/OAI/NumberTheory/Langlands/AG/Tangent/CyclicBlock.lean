module

public import OAI.NumberTheory.Langlands.AG.Tangent.Orbit
public import OAI.NumberTheory.Langlands.AG.Tangent.Block
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

/-!
# Cyclic bundle changes give a tangent block
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Tangent

variable {k : Type} [CommRing k]
variable {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}

variable {M : Span G} {N : Span H} (d : Dynamics k)

/-- The dual tangent bundle is a twist of the piece remaining
after removing a line from a cyclic bundle. -/
def Tangential (r : ℕ) (x : M) (E : EQC G) : Prop :=
  ∃ (L : ELine G) (T : Bundle G) (V : Vec G) (b : Bool),
    wt L = x.1 ∧ T.rank = r ∧
    d.Cyclic M V ∧ Vec.Seq b (.ofLine L) T.vec V ∧
    Nonempty (E ≅ T.obj.tensor L.dual.sheaf)

variable {d} {r : ℕ} {x : M} {E : EQC G}

lemma Tangential.pull (h : Tangential d r x E) (i : Test M N) :
    Tangential d r (i.lin x) ((EQC.pull i.g).obj E) := by
  obtain ⟨L,T,V,b,hL,hr,c,s,⟨e⟩⟩ := h
  refine ⟨L.pull i.g,T.pull i.g,V.pull i.g,b,?_,hr,c.pull i,s.pull i.g,⟨(EQC.pull i.g).mapIso e⟩⟩
  change _ = RealCoeff.map (EPic.pull i.g) x.1
  rw [← hL]
  exact (RealCoeff.map_of (EPic.pull i.g) L.cls).symm

lemma poly_eq_ch {R : Type*} [CommRing R] (r : ℕ) (x y : R) :
    poly r x y = ch r (x ::ₘ {x+y}) := by
  induction r with
  | zero => simp [poly]
  | succ r ih =>
    rw [poly, Finset.sum_range_succ', ch_cons, ch_singleton, ← ih, poly]
    simp [pow_succ',mul_assoc,Finset.mul_sum]
    exact add_comm ..

lemma Tangential.rank (h : Tangential d r x E) : E.val.HasRank r := by
  obtain ⟨L,T,V,b,hL,rfl,c,s,⟨e⟩⟩ := h
  have ht := T.has.tensor L.dual.isLine
  rw [mul_one] at ht
  intro A t
  let f := (QC.ev t).mapIso ((EQC.forget G).mapIso e.symm)
  exact (ht t).equiv f.toLinearEquiv

lemma Tangential.pow (h : Tangential d r x E) :
    Dzero M ((SymmetricAlgebra.ι ℝ M x) ^ (r+1)) := by
  obtain ⟨L,T,V,b,hL,rfl,c,s,-⟩ := h
  have hl : wt L ∈ M := by rw [hL]; exact x.2
  have e : cls M (SymmetricAlgebra.ι ℝ M x) = line L hl :=
    congrArg (incl M) (Subtype.ext hL.symm)
  have tv : T.rank + 1 = V.rank := (add_comm ..).trans s.ranks
  rw [← cls_eq_zero,map_pow,e,tv]
  exact c.pow L hl s

lemma Tangential.poly (h : Tangential d r x E) (B : ELine G) (hb : wt B ∈ M)
    (q : E ⟶ B.sheaf) (hq : QC.Surjective q.hom) :
    Dzero M (poly r (SymmetricAlgebra.ι ℝ M x) (charLine B hb)) := by
  rcases isEmpty_or_nonempty X.Pt with he|_
  · exact .empty he
  obtain ⟨L,T,V,b,hL,rfl,c,s,⟨e⟩⟩ := h
  have hl : wt L ∈ M := by rw [hL]; exact x.2
  let K : ELine G := ⟨EQC.homObj L.dual.bund B.sheaf,
    QC.HasRank.homObj (E := L.dual.bund.val) L.dual.isLine B.isLine⟩
  have wk : wt K = wt L + wt B := by
    have : wt K = wt (L.dual.dual.mul B) :=
      wt_eq (EQC.dualTensorIso L.dual.bund B.sheaf).symm
    simpa using this
  let p : T.obj ⟶ K.sheaf := EQC.curry L.dual.bund (e.inv ≫ q)
  have hp : QC.Surjective p.hom := by
    apply (surj_iff_locus K.isLine.isBundle _).mpr
    have : QC.surjLocus p.hom = QC.surjLocus (e.inv.hom ≫ q.hom) :=
      curry_locus (L := L.dual.bund.val) L.dual.isLine B.isLine (e.inv.hom ≫ q.hom)
    rw [this, ← surj_iff_locus B.isLine.isBundle]
    exact (QC.Surjective.of_isIso ((EQC.forget G).mapIso e).inv).comp hq
  obtain ⟨_,_,hj⟩ := EQC.exists_kernel hp T.has.isBundle K.isLine.isBundle
  let U := Bundle.kernel (B := Bundle.ofLine K) hj
  have hs : Vec.Seq true (.ofLine K) U.vec T.vec :=
    Bundle.seq (A := U) (B := Bundle.ofLine K) hj
  have hk : wt K ∈ M := by rw [wk]; exact M.add_mem hl hb
  have el : cls M (SymmetricAlgebra.ι ℝ M x) = line L hl :=
    congrArg (incl M) (Subtype.ext hL.symm)
  have ek : line K hk = line L hl + line B hb := by
    unfold line
    rw [← map_add]
    exact congrArg (incl M) (Subtype.ext wk)
  have tv : T.rank = V.rank - 1 := by
    have : 1 + T.rank = V.rank := s.ranks
    omega
  rw [← cls_eq_zero,map_poly,el,cls_charLine,poly_eq_ch,← ek,tv]
  exact c.pair L K hl hk s hs

theorem Tangential.block (h : Tangential d r x E) : Block r x E where
  rank := h.rank
  pow := h.pow
  quot i := (h.pull i).poly

end OAI.NumberTheory.Langlands.AG.Tangent

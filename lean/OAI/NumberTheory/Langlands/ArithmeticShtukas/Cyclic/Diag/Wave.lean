module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial
public import OAI.NumberTheory.Langlands.AG.ChowFlat

/-!
# Waving a fixed-point intersection

A Wave is a deformation connecting the local fixed-point problem at x
to that of a constant map. The equalizer is on the nose the section.
This gives multiplicity one from the orientation identity along
the diagonal. No normalization of the orientation elsewhere is needed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Diag

open CategoryTheory AG Space

variable {k : Type} [Field k] {T X : Space k}

/-- A wave based at x. -/
structure Wave (T : Space k) (x : pt k ⟶ X) where
  U : Space k
  j : U ⟶ T ×ₛ X
  open_j : OpenImm j
  osc : U ⟶ X
  zero : T ⟶ U
  base : zero ≫ j ≫ prod.fst = 𝟙 T
  sq : IsPullback (toPt _ ≫ x) zero (diagonal X)
    (prod.lift osc (j ≫ prod.snd))

namespace Wave

variable {x : pt k ⟶ X} (w : Wave T x)

/-- At z the oscillation agrees with g. -/
def Tuned (z : pt k ⟶ T) (g : X ⟶ X) : Prop :=
  ∀ {V : Space k} (v : V ⟶ w.U), v ≫ w.j ≫ prod.fst = toPt _ ≫ z →
    v ≫ w.osc = v ≫ w.j ≫ prod.snd ≫ g

end Wave

variable [ChowBM k] [Biv (Space k)] [Orientation k]
  (ω : Op (toPt X)) (δ : Op (diagonal X))

variable {x : pt k ⟶ X} (w : Wave T x)

def imprint : A T :=
  (ω.base (prod.isPullback ..).flip).thenAs
    ((flatOp w.j).thenAs (δ.base w.sq) rfl) (by rw [Category.assoc, w.base])

omit [ChowBM k] [Biv (Space k)] [Orientation k] in
lemma end_square (z : pt k ⟶ T) :
    IsPullback (prod.lift (toPt X ≫ z) (𝟙 X)) (toPt X) prod.fst z :=
  .of_right (IsPullback.id_horiz (toPt X)) rfl (prod.isPullback T X).flip

variable [BMLaws (Space k)] [FlatBasic k] (hx : BRep (toPt X))
include hx

omit [Biv (Space k)] [Orientation k] [FlatBasic k] in
lemma ds_rep : BRep (diagonal X) :=
  (hx.base (prod.isPullback ..).flip).of_section rfl

lemma endpoint {z : pt k ⟶ T} {g : X ⟶ X} (h : w.Tuned z g)
    {F : Space k} {a b : F ⟶ X}
    (S : IsPullback a b (diagonal X) (graph g))
    (y : pt k ⟶ F) (ya : y ≫ a = x) (yb : y ≫ b = x) :
    BFlat y 0 ∧
      A.pull z (imprint ω δ w) =
        (ω.thenAs (δ.base S) (show b ≫ toPt X = toPt _ from rfl)).thenAs
          (flatOp y) rfl := by
  obtain ⟨V, i, q, I⟩ : ∃ (V : Space k) (i : V ⟶ w.U) (q : V ⟶ X),
      IsPullback i q w.j (prod.lift (toPt _ ≫ z) (𝟙 X)) :=
    ⟨_,_,_,pb.isPullback ..⟩

  have l : i ≫ w.j ≫ prod.fst = toPt _ ≫ z :=
    (Category.assoc ..).symm.trans (congrArg (· ≫ prod.fst) I.w)
  have r : i ≫ w.j ≫ prod.snd = q :=
    (Category.assoc ..).symm.trans (congrArg (· ≫ prod.snd) I.w)
  obtain ⟨s,hi,hq⟩ := I.exists_lift (z ≫ w.zero) x (by
    apply prod.hom_ext
    · rw [Category.assoc, Category.assoc, w.base]; rfl
    · have e : w.zero ≫ w.j ≫ prod.snd = toPt _ ≫ x :=
        congrArg (· ≫ prod.snd) w.sq.w.symm
      rw [Category.assoc, Category.assoc, e]; rfl)
  have U : IsPullback z s w.zero i := .of_bot
    (by rw [w.base]; exact IsPullback.id_vert z) hi.symm (I.paste_vert (end_square _))
  have e : i ≫ prod.lift w.osc (w.j ≫ prod.snd) = q ≫ graph g :=
    prod.hom_ext (show i ≫ w.osc = q ≫ g by rw [h i l, ← r]; simp)
      (show i ≫ w.j ≫ prod.snd = q from r)
  have Q : IsPullback y s b q :=
    .of_right (by rw [ya, ← e]; exact U.paste_horiz w.sq) (yb.trans hq.symm) S
  have hj := w.open_j.bsmooth.flat
  have hqf := hj.base I
  refine ⟨hqf.base Q.flip, ?_⟩

  have hd := ds_rep hx
  have G : IsPullback z x (w.zero ≫ w.j) (prod.lift (toPt X ≫ z) (𝟙 X)) := by
    simpa only [hq] using U.paste_vert I
  have ret : (ω.base (prod.isPullback ..).flip).base (end_square z) = ω := by
    rw [Op.base_base]; exact Op.base_id ω
  have inn : (δ.base w.sq).base U = (δ.base S).base Q := by
    rw [Op.base_base, Op.base_base]
    simp only [e, ya]
    rfl
  rw [A.pull_apply, imprint,
    Op.thenAs_base _ _ (hx.base (prod.isPullback ..).flip)
      ((hd.base w.sq).comp hj.rep) (end_square z) G (show x ≫ toPt _ = 𝟙 _ from rfl),
    ret, Op.thenAs_base _ _ hj.rep (hd.base w.sq) I U hq, inn,
    FlatBasic.flatOp_base hj, Op.interchange _ _ (hd.base S) hqf.rep Q yb hq,
    FlatBasic.flatOp_base hqf]
  exact (Op.assoc _ _ _ hx (hd.base S) (hqf.base Q.flip).rep _ _ _ _).symm

variable (norm : (ω.base (prod.isPullback ..).flip).thenAs δ
    (show diagonal X ≫ prod.fst = 𝟙 X from rfl) = Op.unit X)
include norm

lemma endpoint_constant {z : pt k ⟶ T} (h : w.Tuned z (toPt _ ≫ x)) :
    A.pull z (imprint ω δ w) = Op.unit _ := by
  have S : IsPullback x x (diagonal X) (graph (toPt _ ≫ x)) :=
    .of_bot (IsPullback.id_vert x) rfl (end_square x)
  have ret : (ω.base (prod.isPullback ..).flip).base (end_square x) = ω := by
    rw [Op.base_base]; exact Op.base_id ω
  have hn := congrArg (A.pull x) norm
  rw [A.pull_apply, A.pull_apply, Op.unit_base,
    Op.thenAs_base _ _ (hx.base (prod.isPullback ..).flip)
      (ds_rep hx) (end_square x) S (show x ≫ toPt _ = 𝟙 _ from rfl), ret] at hn
  rw [(endpoint ω δ w hx h S (𝟙 _) rfl rfl).2, FlatBasic.flatOp_id]
  exact (Op.thenAs_unit (ω.thenAs (δ.base S) (show x ≫ toPt _ = 𝟙 _ from rfl))
    (.id _)).trans hn

lemma multiplicity (g : X ⟶ X) (y : pt k ⟶ fixed g) (hy : y ≫ incl g = x)
    (z z' : pt k ⟶ T) (e : A.pull z = A.pull z')
    (h : w.Tuned z (toPt _ ≫ x)) (h' : w.Tuned z' g) :
    BFlat y 0 ∧
      (ω.thenAs (δ.base (fixedPB g)) (show incl g ≫ toPt _ = toPt _ from rfl)).thenAs
        (flatOp y) (show y ≫ toPt _ = 𝟙 _ from rfl) = Op.unit _ := by
  obtain ⟨f,E⟩ := endpoint ω δ w hx h' (fixedPB g) y hy hy
  rw [← e, endpoint_constant ω δ w hx norm h] at E
  exact ⟨f,E.symm⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Diag

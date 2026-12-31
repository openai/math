module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Chern
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Numerical

/-!
# Common geometry inputs

Needed on both the numerical (characteristic numbers) and arithmetic
sides of Paper IX projector trace calculations.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {K R : Type} [Field K] [Field R]

class ProjectiveFacts (K : Type) [Field K] : Prop where
  product {X Y : Over (spec K)} {d d'} (hx : SPD X d) (hy : SPD Y d')
    {Z : Over (spec K)} {a : Z ⟶ X} {b : Z ⟶ Y}
    (sq : IsPullback a.left b.left X.hom Y.hom) : SPD Z (d+d')
  change {X : Over (spec K)} {d} (hx : SPD X d)
    {L : Type} [Field L] {Y : Over (spec L)} {f g}
    (sq : IsPullback f Y.hom X.hom g) : SPD Y d
  dim_eq {X : Over (spec K)} {d} (hx : SPD X d) (ne : Nonempty X.left.Pt) :
    dim X.left = d
  emb {X : Over (spec K)} {d} (hx : SPD X d) :
    ∃ l, IsHyperplane X l
  comps {X : Over (spec K)} {d} (hx : SPD X d) :
    ∃ (ι : Type) (_ : Fintype ι) (Y : ι → Over (spec K)) (f : ∀ i, Y i ⟶ X),
      Pieces f ∧ (∀ i, SPD (Y i) d) ∧ (∀ i, ConnectedSpace (Y i).left.Pt) ∧
        (∀ i, ClosedImm (f i).left)
  dots {X : Over (spec K)} {d} (p : Front X d) : Finite p.Dots

  pb {X : Over (spec K)} (hx : SP X) {V : QC X.left} {r} (h : V.HasRank r) :
    SP (PB X V) ∧ IsPB r (pbMap X V) (ProjB.O1 V).cls
  pb_pure {X : Over (spec K)} {d} (hx : SPD X d) {V : QC X.left}
    {r} (h : V.HasRank r) : SPD (PB X V) (d + (r-1))
  pb_square {X : Over (spec K)} {L : Type} [Field L] {Y : Over (spec L)}
    {f : Y.left ⟶ X.left} {V : QC X.left} {W : QC Y.left}
    (e : (QC.pull f).obj V ≅ W) :
    ∃ g, IsPullback g (pbMap Y W).left (pbMap X V).left f ∧
      Pic.pull g (ProjB.O1 V).cls = (ProjB.O1 W).cls

variable [ProjectiveFacts K]
variable {X Y Z : Over (spec K)} {d d' : ℕ} {T : HTheory K R}

alias SPD.product := ProjectiveFacts.product
alias SPD.change := ProjectiveFacts.change
alias SPD.dim_eq := ProjectiveFacts.dim_eq
alias SPD.emb := ProjectiveFacts.emb
alias SPD.comps := ProjectiveFacts.comps

lemma Front.finite_dots (p : Front X d) : Finite p.Dots :=
  ProjectiveFacts.dots p

lemma SP.pb (hx : SP X) {V : QC X.left} {r} (h : V.HasRank r) :
    SP (PB X V) :=
  (ProjectiveFacts.pb hx h).1

alias SPD.pb := ProjectiveFacts.pb_pure

lemma Bundles.hasPower (u : T.Bundles) (hx : SP X) {V : QC X.left} {r}
    (h : V.HasRank r) (hr : 0 < r) :
    T.HasPower X V r :=
  u hr (hx.pb h) hx (ProjectiveFacts.pb hx h).2

lemma Basic.pull_ch_iso (ht : T.Basic) (u : T.Bundles) (hx : SP X) (hy : SP Y)
    (f : X ⟶ Y) {V : QC Y.left} {r} (h : V.HasRank r) {W : QC X.left}
    (hw : W.HasRank r) (e : (QC.pull f.left).obj V ≅ W) (n : ℕ) :
    T.pull f _ (T.ch Y V r n) = T.ch X W r n := by
  obtain ⟨a,sq,pic⟩ := ProjectiveFacts.pb_square (X := Y) (Y := X) e
  have w : a ≫ (PB Y V).hom = (PB X W).hom := by
    rw [← Over.w (pbMap Y V), ← Category.assoc,sq.w, Category.assoc, Over.w, Over.w]
  let g : PB X W ⟶ PB Y V := Over.homMk a w
  have s : (GAlg.Semi.of (T.pull f)).Square (GAlg.Semi.of (T.pull g))
      (T.pull (pbMap Y V)) (T.pull (pbMap X W)) := by
    intro k x
    have u' : g ≫ pbMap Y V = pbMap X W ≫ f := Over.OverMorphism.ext sq.w
    rw [GAlg.Semi.of_f,GAlg.Semi.of_f, ← T.pull_comp_apply, ← T.pull_comp_apply,u']
  have eq : (GAlg.Semi.of (T.pull g)) 2 (T.hyper Y V) = (1:R) • T.hyper X W := by
    erw [GAlg.Semi.of_f, hyper,hyper, ht.pull_c (hx.pb hw) (hy.pb h),one_smul]
    exact congrArg _ pic
  simpa using ch_transport (u.hasPower hy h) (u.hasPower hx hw)
    s (one_ne_zero : (1:R) ≠ 0) eq n

lemma Basic.pull_ch (ht : T.Basic) (u : T.Bundles) (hx : SP X) (hy : SP Y)
    (f : X ⟶ Y) {V : QC Y.left} {r} (h : V.HasRank r) (n : ℕ) :
    T.pull f _ (T.ch Y V r n) = T.ch X ((QC.pull f.left).obj V) r n :=
  ht.pull_ch_iso u hx hy f h (h.pull _) (.refl _) n

lemma Basic.ch_iso (ht : T.Basic) (u : T.Bundles) (hx : SP X)
    {V W : QC X.left} {r} (h : V.HasRank r) (h' : W.HasRank r)
    (e : V ≅ W) (n : ℕ) :
    T.ch X V r n = T.ch X W r n := by
  simpa using ht.pull_ch_iso u hx hx (𝟙 _) h h' e n

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

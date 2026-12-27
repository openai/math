module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonSize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom.BandStrict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.BandFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Sparse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Calibre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Polish

/-!
# Arch vertical estimates

All the cases we need share one pattern:

* arch-band same-endpoints estimates under an ExpLin depth condition;
* these are strictly unchanged in mirror coordinates (thanks simply
  to profile detection);
* there we can peel spectators;
* so reduce to a single axis, where in fact the fixed-arity formulas
  apply.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Vane

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P2

variable {C : Context} {I : Type} {u k l : I → ℝ} {X : I → Ribbon}

abbrev infPlace : Place ℚ := .infinite ratInf

lemma same {S : Type} {U V U' V' : S → Wide.Band (Log.Raw C.R.A)}
    {f : ∀ i, U i ⟶ V i} {g : ∀ i, U' i ⟶ V' i} {u k l : S → ℝ}
    (e : ∀ i, (f i).Same (g i))
    {fk : ∀ i, (f i).Allows (k i) (k i)} {fl : ∀ i, (f i).Allows (l i) (l i)}
    {gk : ∀ i, (g i).Allows (k i) (k i)} {gl : ∀ i, (g i).Allows (l i) (l i)}
    (h : C.tame.GoodMap u (fun i => (f i).app (fk i) (fl i))) :
    C.tame.GoodMap u (fun i => (g i).app (gk i) (gl i)) := by
  obtain rfl : U = U' := funext fun i => (e i).src
  obtain rfl : V = V' := funext fun i => (e i).tgt
  obtain rfl : f = g := funext fun i => (e i).eq
  exact h

lemma mirror_writes {X : Ribbon} (h : X.Valid C) (x) :
    BWrites ((res C ((X.mirror infPlace).tag x) (X.tag x)).localMap infPlace) (fun _ _ => 1) := by
  have hx : (X.tag x).Valid C := h.tag _
  apply (hx.mirror_link infPlace).writes.band.congr
  intro p _ _ _
  change (align x.ι x.ι).castInt _ = 1
  rw [align_self, Matrix.castInt_one]

lemma mirror_same {X : Ribbon} (h : X.Valid C) {x y}
    {m : (X.tag x).arch C ⟶ (X.tag y).arch C}
    {n : ((X.mirror infPlace).tag x).arch C ⟶ ((X.mirror infPlace).tag y).arch C}
    {φ : Signal (X.tag x) (X.tag y)} (w : BWrites m φ) (v : BWrites n φ) :
    n.Same m := by
  have a : (X.tag x).Valid C := h.tag x
  have b : (X.tag y).Valid C := h.tag y
  exact (a.mirror_eq infPlace).square (b.mirror_eq infPlace)
    ((v.comp (mirror_writes h y)).detect ((mirror_writes h x).comp w)
      (fun _ _ _ _ => (Matrix.one_mul _).trans (Matrix.mul_one _).symm))

section

variable {x y : I → Wrd Unit}

lemma energy (hx : WrdCtrl u x) (hy : WrdCtrl u y) (hk : ExpLin u k) (hl : ExpLin u l)
    (cx : Ctrl C u X)
    (m : ∀ (i : I) (Z : Ribbon), (Z.tag (x i)).arch C ⟶ (Z.tag (y i)).arch C)
    (fit : ∀ (i : I) {Z : Ribbon}, Z.Valid C → (m i Z).Fits 1)
    (reflects : ∀ (i : I) {Z : Ribbon}, Z.Valid C → (m i (Z.mirror infPlace)).Same (m i Z))
    (peel : ∀ (i : I) {Y Z : Ribbon} {D} (e : More C Y D Z),
      (e.tag (x i)).BMoves (e.tag (y i)) (𝟙 _) (m i Y) (m i Z))
    (formula : ∀ (W : WX C) [Nonempty W.α] (light : W.b.Light) (r : W.α → I)
      (a : Lin W.b.u (u ∘ r)) {p : W.Pose} {Z} (z : p.Lays Z),
      let tx := z.tag ((hx.comp r).mono a) (.inl light)
      let ty := z.tag ((hy.comp r).mono a) (.inl light)
      let b : W.Depth := ⟨_,(hk.comp r).mono a⟩
      let c : W.Depth := ⟨_,(hl.comp r).mono a⟩
      ∃ f, tx.ScribeB ty W.north b c b c (fun i => m (r i) (Z i)) f) :
    C.tame.GoodMap u (fun i => (m i (X i)).app
      ((fit i (cx.valid i)).refl (k i)) ((fit i (cx.valid i)).refl (l i))) := by
  let M i := (X i).mirror infPlace
  let cm : Ctrl C u M := cx.mirror _
  let s i := ({(X i).star.root} : Set ℝ)
  have sub (i) : ((M i).star.face : Set ℝ) ⊆ s i := by simp [M,s]
  let cy := cm.crop s
  let e i := (cm.valid i).more (sub i)
  refine same (fun i => reflects i (cx.valid i)) (fk := fun i => (fit i (cm.valid i)).refl _)
    (fl := fun i => (fit i (cm.valid i)).refl _) ?_
  refine More.BMoves.good_app (fun i => peel i (e i))
    (cm.good_specs e).id
    ((cm.tag hx).good_B (.const ..) hk.moderate hl.moderate)
    ((cm.tag hy).good_B (.const ..) hk.moderate hl.moderate)
    (hk := fun i => (fit i (cy.valid i)).refl _) (hl := fun i => (fit i (cy.valid i)).refl _) ?_
  apply TameSys.GoodMap.locally
  refine (Compact.of_crop (.ofSingle _) sub).local cy ?_
  intro V r W _ _ _ p z
  have light : W.b.Light := Log.Budget.light_basic _
  let a := W.b.v_lin
  let tx := z.tag ((hx.comp r).mono a) (.inl light)
  let ty := z.tag ((hy.comp r).mono a) (.inl light)
  obtain ⟨f,hf⟩ := formula W light r a z
  exact (hf.lifts.hom.good.goodMap (tx.strictB ..) (ty.strictB ..)).mono light.u_poly

end

variable (cx : Ctrl C u X) (hk : ExpLin u k) (hl : ExpLin u l)
include cx

section

variable {x y : I → Wrd Unit} {f : ∀ i, Matrix (y i).ι (x i).ι ℤ}

include hk hl in
lemma good_paint (g : Wrd.UnaryCtrl u x y f) :
    C.tame.GoodMap u (fun i =>
      ((paint C ((X i).tag (x i)) ((X i).tag (y i)) (f i)).localMap infPlace).app
        (((paints_unary (cx.valid i) (g.unary i)).fits _).refl (k i))
        (((paints_unary (cx.valid i) (g.unary i)).fits _).refl (l i))) := by
  refine energy g.src g.tgt hk hl cx (fun i Z =>
    (paint C (Z.tag (x i)) (Z.tag (y i)) (f i)).localMap infPlace)
    (fun i _ hz => (paints_unary hz (g.unary i)).fits _)
    (fun i _ hz => mirror_same hz (paints_unary hz (g.unary i)).writes.band
      (paints_unary (hz.mirror infPlace) (g.unary i)).writes.band)
    (fun i _ _ _ e => (e.unary_paint (g.unary i)).band _) ?_
  intro W _ light r a p Z z tx ty b c
  exact ⟨_,tx.onB_unary ty light (g.reindex r a) W.north b c⟩

public theorem tame_paint (g : Wrd.UnaryCtrl u x y f) :
    Wide.MapTame C.tame Place.sizeR u
      (fun i => paint C ((X i).tag (x i)) ((X i).tag (y i)) (f i)) := by
  let t := (cx.tag g.src).frame_tame
  let s := (cx.tag g.tgt).frame_tame
  let fit i := (paints_unary (cx.valid i) (g.unary i)).fits
  refine .of_one t s (.one ..) fit (v := fun _ => infPlace) (.const ..) ?_
  intro J v r e
  refine .of_strict (((t.reindex r).mono e).band (.const ..))
    (((s.reindex r).mono e).band (.const ..)) (fun i => fit (r i) _) ?_
  intro k l mk ml
  obtain ⟨w,p,a,b,c⟩ := ((boost_poly v).and (e.boost.and (mk.boost.and ml.boost))).exists
  exact (good_paint ((cx.comp r).mono a) b c (g.reindex r a)).mono p

end

variable (A : Primary) {c : I → ℝ} (hc : Lin u c)
include hc

include hk hl in
lemma good_Out :
    C.tame.GoodMap u (fun i => (bres C ((X i).prim A (c i)) ((X i).betti A.obj)).app
      ((bettiOut_fits (cx.valid i) A _).refl (k i)) ((bettiOut_fits (cx.valid i) A _).refl (l i))) := by
  let x := WrdCtrl.ins (.plus A) (fun _ => ()) hc
  let y := WrdCtrl.const u (.ins (.plus (.template A.obj)) () 0)
  refine energy x y hk hl cx (fun i Z => bres C (Z.prim A (c i)) (Z.betti A.obj))
    (fun _ _ hz => bettiOut_fits hz A _)
    (fun _ _ hz => mirror_same hz (bettiOut_link hz A _).writes
      (bettiOut_link (hz.mirror infPlace) A _).writes)
    (fun _ _ _ _ e => e.bettiOut A _) ?_
  intro W _ light r a p Z z tx ty b d
  exact ⟨_,tx.onB_bettiOut ty b d⟩

include hk hl in
lemma good_In (len : Poly u (fun i => max (l i - k i) 0 / Real.exp (c i))) :
    C.tame.GoodMap u (fun i => (bres C ((X i).betti A.obj) ((X i).prim A (c i))).app
      ((bettiIn_fits (cx.valid i) A _).refl (k i)) ((bettiIn_fits (cx.valid i) A _).refl (l i))) := by
  let x := WrdCtrl.ins (.plus A) (fun _ => ()) hc
  let y := WrdCtrl.const u (.ins (.plus (.template A.obj)) () 0)
  refine energy y x hk hl cx (fun i Z => bres C (Z.betti A.obj) (Z.prim A (c i)))
    (fun _ _ hz => bettiIn_fits hz A _)
    (fun _ _ hz => mirror_same hz (bettiIn_link hz A _).writes
      (bettiIn_link (hz.mirror infPlace) A _).writes)
    (fun _ _ _ _ e => e.bettiIn A _) ?_
  intro W _ light r a p Z z ty tx b d
  exact ⟨_,tx.onB_bettiIn ty b d ((len.comp r).mono a.poly)⟩

public theorem tame_out :
    Wide.Band.MapTame C.tame u (fun i => bres C ((X i).prim A (c i)) ((X i).betti A.obj)) := by
  let t := (cx.prim A hc).frame_tame
  let s := (cx.prim (.template A.obj) (.const u 0)).frame_tame
  intro J v r e
  refine .of_strict (((t.reindex r).mono e).band (.const ..))
    (((s.reindex r).mono e).band (.const ..)) (fun i => bettiOut_fits (cx.valid _) A _) ?_
  intro k l mk ml
  obtain ⟨w,p,a,b,d⟩ := ((boost_poly v).and (e.boost.and (mk.boost.and ml.boost))).exists
  exact (good_Out ((cx.comp r).mono a) b d A ((hc.comp r).mono a)).mono p

public theorem cheap_in (mk : Moderate u k) (ml : Moderate u l)
    (len : Poly u (fun i => max (l i - k i) 0 / Real.exp (c i))) :
    C.tame.GoodMap u (fun i =>
      (bres C ((X i).betti A.obj) ((X i).prim A (c i))).app
        ((bettiIn_fits (cx.valid i) A (c i)).refl (k i))
        ((bettiIn_fits (cx.valid i) A (c i)).refl (l i))) := by
  obtain ⟨w,p,a,b,d⟩ := ((boost_poly u).and ((boost_lin u).and (mk.boost.and ml.boost))).exists
  exact (good_In (cx.mono a) b d A (hc.mono a) (len.mono a.poly)).mono p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Vane

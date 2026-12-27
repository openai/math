module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EW
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinRig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpinControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Breeze

/-! # Arithmetic estimates at pond steps -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound

open Shore Wide P3.Stars Slice

namespace Pond.Step

variable {ι M : Type} [DecidableEq ι] {p : Aster ι Unit → Prop} {W : M → Window}
    {a b : Test p}

/-- Height to clear in a change of center; zero otherwise. -/
def ridge (_e : Step p W a b) :=
  Spoke.height (fun _ => b.edge a.center)

lemma ridge_same (e : Step p W a b) (h : a.center = b.center) : e.ridge = 0 := by
  rw [ridge,Test.edge_not_leaf (fun l => l.2 h)]
  exact Spoke.height_zero

lemma ridge_move (e : Step p W a b) (h : a.center ≠ b.center) :
    e.ridge = Spoke.height (fun _ => b.wind a.center) := by
  rw [ridge,Test.edge_leaf ⟨e.retained,h⟩]

lemma switch (e : Step p W a b) {q r}
    (top : e.ridge ≤ Real.exp r) (k : q + e.hi ≤ r) :
    a.val.CanSwitch b.val q r := by
  refine ⟨fun p => by simpa [e.hi_same p] using k, ?_⟩
  intro h _ t ht
  rw [e.ridge_move h] at top
  refine ⟨((Spoke.Valid.const _).le_height 1 t).trans top,
    (add_le_add le_rfl (e.mem_Icc ?_).2).trans k⟩
  rw [e.advances_move h]
  exact ht.ne'

/-- A valid cutoff choice, not optimized. -/
def hike (e : Step p W a b) (q : ℝ) :=
  max q (max (q + e.hi) (Bound.ell e.ridge))

lemma le_hike (e : Step p W a b) (q) : q ≤ e.hike q := le_max_left ..

lemma hike_switch (e : Step p W a b) (q) :
    a.val.CanSwitch b.val q (e.hike q) := by
  refine e.switch (le_trans ?_ (Real.exp_le_exp.mpr
    (le_max_of_le_right (le_max_right ..))))
    (le_max_of_le_right (le_max_left ..))
  rw [exp_ell]
  exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)

lemma lin_hike {I : Type} {p : I → Aster ι Unit → Prop} {M : I → Type}
    {W : ∀ i, M i → Window} {a b : ∀ i, Test (p i)} {u v q : I → ℝ}
    (e : ∀ i, Step (p i) (W i) (a i) (b i)) (hb : Test.Control u v b)
    (mq : Lin v q) :
    Lin v (fun i => (e i).hike (q i)) :=
  mq.max ((mq.add (lin_range e hb).2).max
    ((hb.edge _).ctrl_spoke.height.ell))

end Pond.Step

variable {C : Context} {I : Type} {u v q r : I → ℝ} {w : I → Place ℚ}
variable {a b : I → C.Coast}

namespace Slice.Test.Control

lemma rock_speed (ha : Control u v a) (s : Sounder u v) :
    Ribbon.Speed C u v (fun i => C.rock (a i)) := by
  have h := ha.card.congr (g:=fun i => ((C.rock (a i)).support C.R.ref).card) fun i => by
    simp [Context.rock,C.support_nominal (a i).property]
  exact ⟨ha.rock_geo,s.slow,fun _ => C.rock_valid _,h,s.exp h⟩

lemma ew_coeff (ha : Control u v a) (s : Sounder u v)
    {Y Z : Primary} (f : Y ⟶ Z)
    (mq : Poly u q) (mw : Moderate u (fun i => (w i).sizeR)) :
    EW u v w q q 0 0 (fun i => (C.pondCoeff f).app (a i)) :=
  (ha.cCoeff s f).ew (.zero _) mq mw

end Slice.Test.Control

namespace Context

lemma link_span {a b : C.Coast}
    (e : Pond.Step C.stars.Valid C.oars a b) :
    let w := (C.rock a).star.connector (C.rock b).star
    e.lo = w.lo ∧ e.hi = w.hi := by
  dsimp only
  by_cases h : (C.rock a).star.root = (C.rock b).star.root
  · rw [Aster.connector_same h]
    simp [e.lo_same h,e.hi_same h]
  rw [Aster.connector_move h]
  have : e.advances = ((C.rock b).star.spoke (C.rock a).star.root).times := by
    rw [e.advances_move h]; ext
    exact ⟨fun k => ⟨1, lt_of_le_of_ne (Window.nonneg ..) (Ne.symm k)⟩,fun ⟨_,k⟩ => k.ne'⟩
  rw [Pond.Step.lo,Pond.Step.hi,this]
  exact ⟨rfl,rfl⟩

private lemma ew_same
    (s : Sounder u v) (Y : Primary)
    (e : ∀ i, Pond.Step C.stars.Valid C.oars (a i) (b i))
    (hb : Test.Control u v b)
    (mq : Lin v q) (mr : Lin v r)
    (mw : ExpLin v (fun i => (w i).sizeR))
    (k : ∀ i, (a i).val.CanSwitch (b i).val (q i) (r i) ∨
      Y.obj.KTrivial ∧ q i ≤ r i)
    (c : ∀ i, (a i).center = (b i).center)
    (h : EW u v w q q 0 0 (fun i => (C.pond Y).step (e i))) :
    EW u v w q r (fun i => (e i).lo) (fun i => (e i).hi)
      (fun i => (C.pond Y).step (e i)) := by
  have le i := (k i).elim (fun t => t.same (c i)) And.right
  simp only [fun i => (e i).lo_same (c i),fun i => (e i).hi_same (c i)]
  exact h.post s.slow (hb.buoy_tame s Y) (s.poly mq) (s.poly mr) (s.mod mw) le

private lemma ew_kind
    (s : Sounder u v) (Y : Primary)
    (e : ∀ i, Pond.Step C.stars.Valid C.oars (a i) (b i))
    (ha : Test.Control u v a) (hb : Test.Control u v b)
    (hs : ∀ i, (e i).Simple)
    (hp : Paddle.Priced v (fun i => (e i).feeTag))
    (mq : Lin v q) (mr : Lin v r)
    (mw : ExpLin v (fun i => (w i).sizeR))
    (k : ∀ i, (a i).val.CanSwitch (b i).val (q i) (r i) ∨
      Y.obj.KTrivial ∧ q i ≤ r i)
    (z : Pond.Step.Kind) (hz : ∀ i, (e i).kind = z) :
    EW u v w q r (fun i => (e i).lo) (fun i => (e i).hi)
      (fun i => (C.pond Y).step (e i)) := by
  revert ha hb hs hp k
  refine Pond.Step.familyInduction e z hz ?_ ?_ ?_ ?_
  · intro a b h ha hb _ _ k
    have w' i : (C.rock (a i)).Sail (C.rock (b i)) Y (q i) (r i) :=
      (k i).imp (Aster.canSwitch_uniform .. |>.mpr) And.left
    simp only [fun e => (link_span e).1,fun e => (link_span e).2]
    exact (ha.rock_speed s).ew_ferry (hb.rock_speed s) (fun i => C.rock_via (h i)) w' (s.poly mq) (s.poly mr) mw

  · intro a t h ha _ hs _ k
    refine ew_same s Y _ ha mq mr mw k (fun i => rfl) ?_
    exact (ha.rock_speed s).ew_cut (s:=t) hs Y mq (s.mod mw)
  · intro a b t h ha hb hs _ k
    refine ew_same s Y _ hb mq mr mw k (fun i => (h i).center.symm) ?_
    exact (hb.rock_speed s).ew_unclip (ha.rock_speed s) (fun i => C.rock_clip (h i)) hs Y mq (s.mod mw)
  · intro a b m j t h ha hb _ hp k
    refine ew_same s Y _ hb mq mr mw k (fun i => (h i).center) ?_
    have h' := Paddle.Priced.some_iff.mp hp
    exact (hb.cRemove s ha h' h Y).ew (hb.fare ha h' h) (s.poly mq) (s.mod mw)

end Context

namespace Shore.EW

variable {R : P2.Realization} {X Y : I → Shore R} {l h : I → ℝ} {f : ∀ i, X i ⟶ Y i}

lemma empty [IsEmpty I] : EW u v w q r l h f :=
  let s : Span v l h := ⟨⟨0,le_rfl,isEmptyElim⟩,⟨0,le_rfl,isEmptyElim⟩,isEmptyElim⟩
  (zero s (X := X) (Y := Y) ⟨.empty,.empty⟩ ⟨.empty,.empty⟩).congr isEmptyElim

lemma cover {N : Type} [Finite N] {J : N → Type} (t : ∀ j, J j → I)
    (p : ∀ j, EW (u ∘ t j) (v ∘ t j) (w ∘ t j) (q ∘ t j) (r ∘ t j) (l ∘ t j) (h ∘ t j)
      (fun x => f (t j x)))
    (all : ∀ i, ∃ j, i ∈ Set.range (t j)) :
    EW u v w q r l h f :=
  Depth.finite_cover
    (fun e => EW (u ∘ e) (v ∘ e) (w ∘ e) (q ∘ e) (r ∘ e) (l ∘ e) (h ∘ e) (fun x => f (e x)))
    (fun k => k.reindex) .empty (fun d g k => by apply EW.glue d; exact g; exact k) t p all

end Shore.EW
namespace Context


lemma pond_ew
    (s : Sounder u v) (Y : Primary)
    (e : ∀ i, Pond.Step C.stars.Valid C.oars (a i) (b i))
    (ha : Test.Control u v a) (hb : Test.Control u v b)
    (hs : ∀ i, (e i).Simple)
    (hp : Paddle.Priced v (fun i => (e i).feeTag))
    (mq : Lin v q) (mr : Lin v r)
    (mw : ExpLin v (fun i => (w i).sizeR))
    (k : ∀ i, (a i).val.CanSwitch (b i).val (q i) (r i) ∨
      Y.obj.KTrivial ∧ q i ≤ r i) :
    EW u v w q r (fun i => (e i).lo) (fun i => (e i).hi)
      (fun i => (C.pond Y).step (e i)) := by
  let t (z : Pond.Step.Kind) := (Subtype.val : {i // (e i).kind = z} → I)
  refine EW.cover t (fun z => ?_) (fun i => ⟨_,⟨i,rfl⟩,rfl⟩)
  exact ew_kind (s.comp (t z)) Y (fun i => e (t z i)) (ha.comp _) (hb.comp _)
    (fun _ => hs _) (hp.comp _) (mq.comp _) (mr.comp _) (mw.comp _)
    (fun _ => k _) z (fun i => i.property)


lemma beach_ew {ℓ : I → ℝ} {M : I → Type} {p : ∀ i, M i → Paddle C.R.b}
    {a b : ∀ i, C.Beach (ℓ i)}
    (s : Sounder u v) (Y : Primary)
    (e : ∀ i, Pond.Step (C.stars.Short (ℓ i)) (C.oars ∘ p i) (a i) (b i))
    (ha : Test.Control u v a) (hb : Test.Control u v b)
    (hs : ∀ i, (e i).Simple)
    (hp : Paddle.Priced v (fun i => (e i).feeTag.map (p i)))
    (mq : Lin v q) (mr : Lin v r)
    (mw : ExpLin v (fun i => (w i).sizeR))
    (k : ∀ i, (a i).val.CanSwitch (b i).val (q i) (r i) ∨
      Y.obj.KTrivial ∧ q i ≤ r i) :
    EW u v w q r (fun i => (e i).lo) (fun i => (e i).hi)
      (fun i => (C.beach (ℓ i) (p i) Y).step (e i)) := by
  let l i := C.forget_short (ℓ i)
  let d i := ((e i).relabel (p i)).restrict (l i)
  exact (pond_ew s Y d (ha.incl l) (hb.incl l)
    (fun i => by simpa [d] using hs i) (hp.congr fun i => by simp only [d,Pond.Step.restrict_feeTag,Pond.Step.relabel_feeTag]) mq mr mw k).congr
    fun i => (((C.pond Y).restrict (l i)).relabel_step (p i) (e i) |>.trans
      ((C.pond Y).restrict_step _ _)).symm

end Context

lemma Paddle.Priced.labels {b : ℝ} {M : I → Type} {p : ∀ i, M i → Paddle b}
    (h : Control (fun x : Σ i, M i => v x.1) (fun x => p x.1 x.2))
    (t : ∀ i, Option (M i)) :
    Priced v (fun i => (t i).map (p i)) := by
  intro J r a e
  have d j := Option.map_eq_some_iff.mp (e j)
  choose x _ k using d
  exact (h.comp fun j => ⟨r j,x j⟩).congr k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

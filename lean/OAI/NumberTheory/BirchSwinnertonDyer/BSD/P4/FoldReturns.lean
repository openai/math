module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare.Returns.Decay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Folds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Deep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.FastPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Rectangle.Rectangle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Approx
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Depth BSD.P3.Vol BSD.P3.Dyad BSD.Bound

variable {P : BSD.Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

namespace BSD.P4.Compare.Returns

open Fold

variable {X Y : ℤ → PropCat (Ban 𝕜 P)} {s t : Speed}

theorem Swift.foldable_fast (k : Offset) {F : ∀ n, X n ⟶ Y (k.l n)}
    (h : Swift X (fun n => Y (k.l n)) s t F) (hy : Sparse Y) :
    Foldable X Y s t k F ∧ ∀ i, Fast (folded X Y s t k F i) :=
  let ⟨_,_,h⟩ := h
  fast_folded F h hy (.const _ _)

variable {F : ∀ n, X n ⟶ Y n}

theorem Swift.foldable (h : Swift X Y s t F) (hy : Sparse Y) :
    Foldable X Y s t .id F :=
  (h.foldable_fast .id hy).1

theorem Swift.fast_folded (h : Swift X Y s t F) (hy : Sparse Y) (i : ZMod 2) :
    Fast (folded X Y s t .id F i) :=
  (h.foldable_fast .id hy).2 _

theorem Swift.rollSum (h : Swift X Y s t F) (hy : Sparse Y) :
    RollSum (Y := fun n => (Y n).seq.tower) .id
      (fun n => (F n).mat.emit ((X n).seq.level s) ((Y n).seq.level t)) := by
  obtain ⟨_,_,h⟩ := h
  refine LaneStrong.rollSum (u := fun _ : Unit => 0) (w := fun _ => 0)
    (X := fun n => (X n).seq.tower) (D := depthPile hy) (k := .id)
    (fun _ n => (F n).mat.emit ((X n).seq.level s) ((Y n).seq.level t)) ?_ ()
  exact (h.preindex Prod.fst).laneStrong .id hy (by growth_bound) (.const _ _)

end BSD.P4.Compare.Returns

namespace BSD.P4.Fold

open Compare

variable {X Y : ℤ → PropCat (Ban 𝕜 P)} {s t : Speed} {k : Offset}

theorem Folds.fast {F : ∀ n, X n ⟶ Y (k.l n)} {g : ∀ i, stacked X i ⟶ stacked Y (k.p i)}
    (h : Folds X Y s t k F g) (hs : Returns.Swift X (fun n => Y (k.l n)) s t F)
    (hy : Sparse Y) (i : ZMod 2) : Fast (g i) := by
  rw [← h.folded_eq]
  exact (hs.foldable_fast k hy).2 _

theorem CutNil.L_zero {X : Ban 𝕜 P} {a : X ⟶ X} {p : ℕ → (X ⟶ X)}
    (h : CutNil a p) (hi : IsIso (𝟙 _ + a)) (hf : Fast a) :
    L (𝟙 _ + a) = 0 := by
  refine L_zero_of_approxNilpot a hi hf p (.contractive h.contract)
    (fun n => ?_) h.nilpotent h.tendsto
  have e := h.triangular n
  rw [Preadditive.sub_comp, Category.id_comp] at e
  exact (sub_eq_zero.mp e).symm

/-- Vanishing for a deep perturbation. -/
theorem Folds.L_zero {F : ∀ n, X n ⟶ X n} {g : ∀ i, stacked X i ⟶ stacked X i}
    (h : Folds X X s t .id F g) (hs : Returns.Swift X X s t F)
    (hx : Sparse X) (hn : ∀ n, (X n).seq.toShape.Nonneg)
    (hr : ∀ n, Raises _ (F n).mat)
    (i : ZMod 2) (hi : IsIso (𝟙 _ + g i)) :
    L (𝟙 _ + g i) = 0 := by
  rw [← h.folded_eq] at hi ⊢
  exact ((hs.rollSum hx).cutNil (fun n =>
    (hr n).cutNil (hn n) (hs.decays n)) i).L_zero hi (hs.fast_folded hx i)

end BSD.P4.Fold

namespace BSD.P4.Compare.Returns

open Fold BSD.P3.Paired

variable {X Y : ℤ → PropCat (Ban ℂ P)} {s t : Speed}

private theorem strong_aux {I : Type} {F : ∀ n, I → (X n ⟶ Y n)}
    {g : ∀ i, I → (stacked X i ⟶ stacked Y i)} {w : I → ℝ}
    (h : Quick (fun j : ℤ × I => X j.1) (fun j => Y j.1) s t
      (fun j => ↑j.1) (fun j => w j.2) (fun j => F j.1 j.2))
    (hy : Sparse Y)
    (hg : ∀ a, Folds X Y s t .id (fun n => F n a) (fun i => g i a))
    (i : ZMod 2) : Strong (fun _ => 0) w (fun _ => (depthPile hy).folded i) (g i) := by
  obtain ⟨_,_,h⟩ := h
  refine (strong_folded (X := X) (Y := Y) (k := .id) (w := w)
    (fun a n => F n a) h hy ?_ (.const _ _)).2 i |>.congr ?_
  · growth_bound
  · exact fun a => congrFun (hg a).folded_eq i

private theorem Swift.strong {F : ∀ n, X n ⟶ Y n} {g : ∀ i, stacked X i ⟶ stacked Y i}
    (h : Swift X Y s t F) (hy : Sparse Y) (hg : Folds X Y s t .id F g)
    (i : ZMod 2) : Rectangle.One ((depthPile hy).folded i) (g i) :=
  strong_aux (F := fun n _ => F n) (g := fun i _ => g i)
    (h.reindex Prod.fst) hy (fun _ => hg) i

private theorem SwiftTail.strong {F : ∀ n, ℕ → (X n ⟶ Y n)}
    {g : ℕ → ∀ i, stacked X i ⟶ stacked Y i}
    (h : SwiftTail X Y s t F) (hy : Sparse Y)
    (hg : ∀ a, Folds X Y s t .id (fun n => F n a) (g a)) (i : ZMod 2) :
    Rectangle.Gaussian ((depthPile hy).folded i) (fun a => g a i) :=
  strong_aux (F := F) (g := fun i a => g a i) h hy hg i

variable {S : ∀ n, End (X n)} {T : ∀ n, End (Y n)}
  {f : ∀ n, X n ⟶ Y n} {R : ∀ n, ℕ → (Y n ⟶ X n)}

namespace Package

variable (h : Package X Y s t S T f R) (hx : Sparse X) (hy : Sparse Y)
include h hx hy

private theorem good
    {A : ∀ i, End (stacked X i)} {B : ∀ i, End (stacked Y i)}
    {g : ∀ i, stacked X i ⟶ stacked Y i} {r : ℕ → ∀ i, stacked Y i ⟶ stacked X i}
    (ha : Folds X X s s .id S A) (hb : Folds Y Y t t .id T B)
    (hg : Folds X Y s t .id f g)
    (hr : ∀ k, Folds Y X t s .id (fun n => R n k) (r k)) (i : ZMod 2) :
    Rectangle.Good ((depthPile hx).folded i) ((depthPile hy).folded i)
      (A i) (B i) (g i) (fun k => r k i) where
  move := (ha.comp hg).transfer (hg.comp hb) h.move i
  s := h.swiftS.strong hx ha i
  t := h.swiftT.strong hy hb i
  compare := h.swiftf.strong hy hg i
  return0 := (h.swiftL 0).strong hx (hr 0) i
  pre := h.pre.strong hx (fun k => (ha.pow _).sub (hg.comp (hr k))) i
  post := h.post.strong hy (fun k => (hb.pow _).sub ((hr k).comp hg)) i
  nextPre := h.nextPre.strong hx (fun k => (hr (k+1)).sub (hb.comp (hr k))) i
  nextPost := h.nextPost.strong hx (fun k => (hr (k+1)).sub ((hr k).comp ha)) i

variable {x : Blocks (stacked X)} {y : Blocks (stacked Y)}
  {dx : IsDiff x} {dy : IsDiff y}

local notation "X₂" => Pair.mk _ x dx
local notation "Y₂" => Pair.mk _ y dy

/-- Entire rectangle comparison of folded recurrences. -/
theorem rect (hX : FastPair X₂) (hY : FastPair Y₂) (g : X₂ ⟶ Y₂)
    (hg : Folds X Y s t .id f g.f)
    (ha : Folds X X s s .id S (fun i => 𝟙 _ - x.p i))
    (hb : Folds Y Y t t .id T (fun i => 𝟙 _ - y.p i)) :
    FiberStats g 0 := by
  choose d hd hf hL hl hr using fun i =>
    (h.good hx hy ha hb hg (fun k => (h.swiftL k).foldable hx) i).packet
  have hp (i) :
      (Ban.bin _ _).inl ≫ d i = (Ban.bin _ _).lift (x.p i) (g.f i) := by
    simpa using hl i
  have hq (i) :
      d i ≫ (Ban.bin _ _).desc (-g.f i) (y.p i) = (Ban.bin _ _).snd := by
    simpa using hr i
  simpa [hL] using rectangle g hX hY (fun i => Ban.bin _ _) d hd hf hp hq

end Package
end BSD.P4.Compare.Returns

end OAI.NumberTheory.BirchSwinnertonDyer

module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Stack
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Equation
public import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.FunctorsLinear

/-!
# Grid transport

Laws / regularity / cuts under iso, functor and tensor.
Also a helper for transferring regularity via arbitrary edge squares.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05
open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {D : GridDom}
  {W V : Grid T C} {f g : Face → HMat ℕ → C.Arr}
  {F G : Face} {A B : HMat ℕ} {e : Grid.Edge T} {p : Wall ℤ}

/-- Active edge with specified endpoints. -/
inductive GridDom.From (D : GridDom) (e : Grid.Edge T) :
    Face → HMat ℕ → Face → HMat ℕ → Prop
  | mk : D.Active e → From D e e.srcF e.srcA e.tgtF e.tgtA

namespace GridDom.From

theorem src (h : D.From e F A G B) : D.Node F ∧ D.Valid A := by
  cases h with | mk a => exact ⟨a.srcF, a.srcA⟩

theorem tgt (h : D.From e F A G B) (d : D.Closed) : D.Node G ∧ D.Valid B := by
  cases h with | mk a => exact ⟨a.tgtF, a.tgtA d⟩

theorem on (h : D.From e F A G B) (w : W.Typed D) :
    W.arrow e :ₒ W.X F A ⟶ W.X G B := by
  cases h with | mk a => exact w a

end GridDom.From

namespace Grid

/-- Proving regularity using pullback, zero and iso constraints on edges.
Each constraint is allowed to assume validity on all regular grids. -/
theorem Regular.of_constraints [C.Linear KB] (d : D.Closed) (w : W.Laws D)
    (pb : ∀ ⦃e f g h F A G B H M I N⦄,
      D.From e F A G B → D.From f F A H M → D.From g G B I N → D.From h H M I N →
      (∀ {L : Sheet} [L.Linear KB] {Z : Grid T L}, Z.Regular D →
        IsPullback (Z.arrow e) (Z.arrow f) (Z.arrow g) (Z.arrow h)) →
      IsPullback (W.arrow e) (W.arrow f) (W.arrow g) (W.arrow h))
    (ze : ∀ ⦃e F A G B⦄, D.From e F A G B →
      (∀ {L : Sheet} [L.Linear KB] {Z : Grid T L}, Z.Regular D →
        Z.arrow e = (Z.X F A).zero (Z.X G B)) →
      W.arrow e = (W.X F A).zero (W.X G B))
    (iso : ∀ ⦃e⦄, D.Active e →
      (∀ {L : Sheet} [L.Linear KB] {Z : Grid T L}, Z.Regular D → (Z.arrow e).Iso) →
      (W.arrow e).Iso) :
    W.Regular D where
  toLaws := w
  lex {F} n A p q a s t u := by
    have k : D.From (.wall (T := T) F p (A + q.wt)) F (A + q.wt) F (A + p.wt + q.wt) := by
      rw [add_right_comm _ p.wt]
      exact .mk (.wall n (d.wall.step a t) s)
    exact pb (e := .wall F p A) (f := .wall F q A) (g := .wall F q (A+p.wt))
      (h := .wall F p (A+q.wt)) (.mk (.wall n a s)) (.mk (.wall n a t))
      (.mk (.wall n (d.wall.step a s) t)) k (fun v => v.lex n a s t u)
  markLex {F} n A H x y a b s t :=
    pb (e := .mark F H A x) (f := .mark F H A y) (g := .mark F H (A+H) y)
      (h := .mark F H (A+H) x) (.mk (.mark n a b t.left)) (.mk (.mark n a b t.right))
      (.mk (.mark n (d.valid_add a b) b t.right)) (.mk (.mark n (d.valid_add a b) b t.left))
      (fun v => v.markLex n a b s t)
  mem n a p i := ze (.mk (.wall n a p)) (fun v => v.mem n a p i)
  alt n a p i q k := iso (.wall n a q) (fun v => v.alt n a p i q k)

namespace Iso

variable (h : W.Iso D V f)

def link (h : W.Iso D V f) (n : D.Node F) (a : D.Valid A) : C.idMap.Link where
  src := W.X F A
  tgt := V.X F A
  dom := trivial
  iso := f F A
  iso_on := h.on n a
  isIso := h.iso n a

theorem link_arrow (w : W.Typed D) (v : V.Typed D)
    {n : D.Node F} {m : D.Node G} {a : D.Valid A} {b : D.Valid B}
    (s : D.From e F A G B) :
    (h.link n a).arr (h.link m b) (W.arrow e) = V.arrow e := by
  apply Map.Link.arr_eq _ _ (s.on w).src (s.on v).src
  cases s with | mk t => exact (h.comm t).symm

include h

theorem regular [C.Linear KB] [T.BasicLaws] (d : D.Closed)
    (hw : W.Regular D) (v : V.Typed D) : V.Regular D := by
  have w := hw.typed
  apply Regular.of_constraints d (h.laws d hw.toLaws v)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ a b c k pb
    have := (pb hw).mapLink
      (h.link a.src.1 a.src.2) (h.link c.src.1 c.src.2) (h.link k.src.1 k.src.2)
      (h.link (c.tgt d).1 (c.tgt d).2)
      (a.on w) (b.on w) (c.on w) (k.on w)
    rwa [h.link_arrow w v a, h.link_arrow w v b, h.link_arrow w v c, h.link_arrow w v k] at this
  · intro e F A G B a ze
    have k := h.link_arrow w v a (n := a.src.1) (a := a.src.2)
      (m := (a.tgt d).1) (b := (a.tgt d).2)
    rw [← k, ze hw]
    exact Map.Link.arr_zero ..
  · intro e a i
    have := Map.Link.iso_arr (h.link a.srcF a.srcA) (h.link a.tgtF (a.tgtA d)) (w a) (i hw)
    rwa [h.link_arrow w v (.mk a)] at this

theorem cuts (d : D.Closed) (w : W.Typed D) (v : V.Typed D) (c : W.Cuts D) : V.Cuts D := by
  intro F A p n m a s i
  have t := d.wall.back a s
  have e : D.From (Edge.wall (T := T) F p (A - p.wt)) F (A - p.wt) F A := by
    simpa using GridDom.From.mk (GridDom.Active.wall (T := T) n t s)
  have k : D.From (Edge.res (T := T) F (insert p F) A) F A (insert p F) A :=
    .mk (.res n m (Face.refines_insert ..) a)
  have mono := Map.Link.mono_arr (h.link n t) (h.link n a) (e.on w) (c n m a s i).1
  have ex := Map.Link.exact_arr (h.link n t) (h.link n a) (h.link m a) (e.on w) (k.on w)
    (c n m a s i).2
  rw [h.link_arrow w v e] at mono ex
  rw [h.link_arrow w v k] at ex
  exact ⟨mono, ex⟩

end Iso

/-! ## Transport by total functors -/

section
variable {L : Sheet} (φ : C.Map L)

theorem Typed.map (w : W.Typed D) : (W.map φ).Typed D := by
  intro e a
  rw [map_arrow]
  exact φ.arr_on (w a)

theorem freeze_map (W : Grid T C) (F A) :
    (W.map φ).freeze F A = (W.freeze F A).map φ := rfl

theorem shift_map (W : Grid T C) (A) :
    (W.map φ).shift A = (W.shift A).map φ := rfl

variable [φ.Total]

theorem Hom.functor (h : W.Hom D V f) (d : D.Closed) (w : W.Typed D) (v : V.Typed D) :
    (W.map φ).Hom D (V.map φ) (fun F A => φ.arr (f F A)) where
  on n a := φ.arr_on (h.on n a)
  comm a := by
    have := h.src a
    have := h.tgt d a
    have := w a
    have := v a
    rwₒ [map_arrow, map_arrow, ← φ.arr_compT, ← φ.arr_compT, h.comm a]

theorem Iso.functor (h : W.Iso D V f) (d : D.Closed) (w : W.Typed D) (v : V.Typed D) :
    (W.map φ).Iso D (V.map φ) (fun F A => φ.arr (f F A)) where
  toHom := h.toHom.functor φ d w v
  iso n a := φ.iso_arrT (h.iso n a)

theorem Stable.functor [φ.PP] {U} (u : W.Stable D U) (w : W.Typed D) :
    (W.map φ).Stable D (fun F A => φ.cut (U F A)) where
  le n a := φ.cut_le_fullT (u.le n a)
  map a := by
    rw [map_arrow, ← φ.cut_mapT]
    · exact φ.cut_mono (u.map a)
    · rw [(w a).src]
      exact u.le a.srcF a.srcA

theorem Cuts.map [φ.MidExact] (c : W.Cuts D) : (W.map φ).Cuts D := by
  intro F A p n m a s i
  exact ⟨φ.mono_arrT (c n m a s i).1, φ.exact_arrT (c n m a s i).2⟩

variable [C.Linear KB] [L.Linear KB] [φ.Linear KB]

theorem Word.eval_map {u : EdgeTerm T} (p : Word D F A G B @u) (w : W.Typed D) :
    u (W.map φ) = φ.arr (u W) := by
  induction p with
  | edge _ => exact map_arrow ..
  | id => exact (φ.arr_idT _).symm
  | sca _ _ x => exact (Map.Linear.sca _ (φ.dom_all _) x).symm
  | add p q k l =>
    have := p.on w
    have := q.on w
    dsimp only
    rwₒ [k, l, φ.arr_addT]
  | comp p q k l =>
    have := p.on w
    have := q.on w
    dsimp only
    rwₒ [k, l, φ.arr_compT]

variable [T.BasicLaws]

theorem Laws.map (h : W.Laws D) (d : D.Closed) : (W.map φ).Laws D := by
  apply Laws.of_equations d (h.typed.map φ)
  intro _ _ _ _ _ _ p q eq
  rw [p.eval_map φ h.typed, q.eval_map φ h.typed, eq h]

theorem Regular.map [φ.MidExact] (h : W.Regular D) (d : D.Closed) :
    (W.map φ).Regular D where
  toLaws := h.toLaws.map φ d
  lex n _ _ _ a p q e := (h.lex n a p q e).map φ
  markLex n _ _ _ _ a b s t := (h.markLex n a b s t).map φ
  mem n a p i := by rw [map_d, h.mem n a p i, φ.arr_zeroT]; rfl
  alt n a p i q k := φ.iso_arrT (h.alt n a p i q k)

end

/-! ## Tensor -/

variable [C.Tensor]

theorem tensorLeft_eq_map (W : Grid T C) (X : C.Ob) : W.tensorLeft X = W.map X.tensorLeft :=
  rfl

theorem Cuts.tensorLeft (c : W.Cuts D) (X : C.Ob) [Fact X.Flat] :
    (W.tensorLeft X).Cuts D := c.map X.tensorLeft

theorem Stable.tensorLeft [C.Rectangle] {U} (u : W.Stable D U) (w : W.Typed D)
    (X : C.Ob) [X.FlatCylinder] :
    (W.tensorLeft X).Stable D (fun F A => X.full * U F A) :=
  u.functor X.tensorLeft w

theorem tensorRight_eq_map (W : Grid T C) (X : C.Ob) : W.tensorRight X = W.map X.tensorRight :=
  rfl

theorem Cuts.tensorRight (c : W.Cuts D) (X : C.Ob) [Fact X.Flat] :
    (W.tensorRight X).Cuts D := c.map X.tensorRight

theorem Stable.tensorRight [C.Rectangle] {U} (u : W.Stable D U) (w : W.Typed D)
    (X : C.Ob) [X.FlatCylinder] :
    (W.tensorRight X).Stable D (fun F A => U F A * X.full) :=
  u.functor X.tensorRight w

variable [C.Linear KB] [C.Compatible KB] [T.BasicLaws]

theorem Laws.tensorLeft (w : W.Laws D) (d : D.Closed) (X : C.Ob) :
    (W.tensorLeft X).Laws D := w.map X.tensorLeft d

theorem Regular.tensorLeft (w : W.Regular D) (d : D.Closed) (X : C.Ob) [Fact X.Flat] :
    (W.tensorLeft X).Regular D := w.map X.tensorLeft d

theorem Laws.tensorRight (w : W.Laws D) (d : D.Closed) (X : C.Ob) :
    (W.tensorRight X).Laws D := w.map X.tensorRight d

theorem Regular.tensorRight (w : W.Regular D) (d : D.Closed) (X : C.Ob) [Fact X.Flat] :
    (W.tensorRight X).Regular D := w.map X.tensorRight d

end Grid
end OAI.NumberTheory.BSD.RADCOM.C05

/-! Stacks preserve regularity -/

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid
open Sheet Sheet.Arr Sheet.Ob

variable {C : Sheet} {ι : Type*} [Finite ι]

/-- Pullbacks of block-diagonal arrows. -/
theorem blockDiag_pullback {s t b r : C.Stack ι} {f g h k : ι → C.Arr} {x y z u : C.Arr}
    (hf : s.BlockDiag t f x) (hg : s.BlockDiag b g y)
    (hh : t.BlockDiag r h z) (hk : b.BlockDiag r k u)
    (hp : ∀ i, IsPullback (f i) (g i) (h i) (k i)) :
    IsPullback x y z u := by
  refine .of_lift_el (by wt) (by wt)
    ((hh.comp hf).eq (hk.comp hg) fun i => (hp i).comm) ?_ ?_
  · rw [Mono, ker_pair (by wt), hf.diag, hg.diag, s.ker_diag _ hf.part, s.ker_diag _ hg.part,
      ← s.box_inf, funext (fun i => (hp i).ker), s.box_bot]
  · intro a c ha hc e
    rw [hh.on.src] at ha
    rw [hk.on.src] at hc
    rw [hh.diag, hk.diag] at e
    have lifts i : ∃ p ∈ (f i).src.full, f i p = t.pr i a ∧ g i p = b.pr i c := by
      have ee := congrArg (r.pr i) e
      rw [t.pr_diag_apply _ hh.part, b.pr_diag_apply _ hk.part] at ee
      exact (hp i).lift_el (by wt) (by wt) ee
    choose p _ left right using lifts
    rw [hf.on.src]
    exact ⟨s.pack p, s.pack_mem p,
      by rw [hf.diag, s.diag_pack _ hf.part, funext left, t.pack_pr_of_mem ha],
      by rw [hg.diag, s.diag_pack _ hg.part, funext right, b.pack_pr_of_mem hc]⟩

variable {T : Tower} {D : GridDom}
  {W : Grid T C} {Z : ι → Grid T C} {S : Face → HMat ℕ → C.Stack ι}

theorem Stacked.block_from (h : W.Stacked D Z S) {F A G B} {e : Edge T}
    (a : D.From e F A G B) :
    (S F A).BlockDiag (S G B) (fun i => (Z i).arrow e) (W.arrow e) := by
  cases a with | mk b => exact h.block b

variable [C.Linear KB] [T.BasicLaws]

theorem Stacked.laws (h : W.Stacked D Z S) (d : D.Closed) (w : ∀ i, (Z i).Laws D) :
    W.Laws D := by
  apply Laws.of_joint d h.typed
  intro F A _ _ X f g tf tg e
  rw [← h.total] at tf tg
  exact (S F A).pr_ext tf tg (fun i => e (w i) (h.pr i))

theorem Stacked.regular (h : W.Stacked D Z S) (d : D.Closed)
    (w : ∀ i, (Z i).Regular D) : W.Regular D := by
  apply Regular.of_constraints d (h.laws d fun i => (w i).toLaws)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ a b c k pb
    exact blockDiag_pullback (h.block_from a) (h.block_from b)
      (h.block_from c) (h.block_from k) fun i => pb (w i)
  · intro e F A G B a ze
    rw [← h.total, ← h.total]
    apply (h.block_from a).eq (.zero _ _)
    intro i
    rw [h.part, h.part]
    exact ze (w i)
  · intro e a iso
    exact (h.block a).iso (fun i => iso (w i))

theorem Laws.stack (s : C.StackShape ι) (d : D.Closed) (w : ∀ i, (Z i).Laws D) :
    (stack s Z).Laws D :=
  (stack_stacked s fun i => (w i).typed).laws d w

theorem Regular.stack (s : C.StackShape ι) (d : D.Closed) (w : ∀ i, (Z i).Regular D) :
    (stack s Z).Regular D :=
  (stack_stacked s fun i => (w i).typed).regular d w

end OAI.NumberTheory.BSD.RADCOM.C05.Grid

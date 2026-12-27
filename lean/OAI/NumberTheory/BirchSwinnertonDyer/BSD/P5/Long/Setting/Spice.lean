module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Turns

/-!
# Expressions for leaf operations

Some syntax and size bounds for our small fixed-center operations:
the endpoint preparation, and entering, leaving and paying at the market.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting

open CategoryTheory P3.Stars P4

variable (g : Setting)

abbrev Form {c} (a b : g.Local c) :=
  Expr (g.StepAt c) a b

variable {g} {C : Type*} [Category* C] [Preadditive C]

section
variable {c : ℝ} {a b : g.Local c}

def see (Y : g.fixed c C) (p : g.Form a b) : Y.obj a ⟶ Y.obj b :=
  p.eval Y.val

namespace Form

def stay (a : g.Local c) : g.Form a a := .one .nil
def arr (h : a ≤ b) : g.Form a b := .single (.arr h)
def cut (a : g.Local c) {s} (hs : RectSector a.face s) : g.Form a a := .single (.cut s hs.isSector)
def inv {s} (h : a.Clip b s) : g.Form b a := .single (.inv s h)
def rel {j i m} (h : a.Cover b j i (g.W m)) : g.Form b a := .single (.remove m j i h)

def sub (p q : g.Form a b) : g.Form a b := p + q.neg

end Form
open Form


section
variable (Y : g.fixed c C)

@[simp] lemma see_zero : see Y (0 : g.Form a b) = 0 := Expr.eval_zero ..
@[simp] lemma see_stay : see Y (stay a) = 𝟙 _ := Expr.eval_one ..
@[simp] lemma see_arr (h : a ≤ b) : see Y (arr h) = Y.arr h := Expr.eval_single ..
@[simp] lemma see_cut {s} (hs : RectSector a.face s) : see Y (cut a hs) = Y.cut a s :=
  Expr.eval_single ..
@[simp] lemma see_inv {s} (h : a.Clip b s) : see Y (inv h) = Y.inv h :=
  Expr.eval_single ..
@[simp] lemma see_rel {j i m} (h : a.Cover b j i (g.W m)) :
    see Y (rel h) = Y.remove m h :=
  Expr.eval_single ..

@[simp] lemma see_comp {d} (p : g.Form a b) (q : g.Form b d) :
    see Y (p.comp q) = see Y p ≫ see Y q := Expr.eval_comp ..
@[simp] lemma see_add (p q : g.Form a b) :
    see Y (p + q) = see Y p + see Y q := Expr.eval_add ..
@[simp] lemma see_neg (p : g.Form a b) : see Y p.neg = -see Y p := Expr.eval_neg ..
@[simp] lemma see_sub (p q : g.Form a b) : see Y (sub p q) = see Y p - see Y q := by
  rw [sub,see_add,see_neg,sub_eq_add_neg]

@[simp] lemma see_sum {ι : Type*} (s : Finset ι) (p : ι → g.Form a b) :
    see Y (∑ i ∈ s, p i) = ∑ i ∈ s, see Y (p i) := Expr.eval_sum ..
end


namespace Size
variable {n : ℤ}

lemma stay (ha : g.Stock n a) {l} : g.Size n l (stay a) := (nil ha).mono l.zero_le

lemma arr (ha : g.Stock n a) (hb : g.Stock n b) {h : a ≤ b} :
    g.Size n 1 (arr h) := single ha hb _ (by simp) trivial

lemma cut (ha : g.Stock n a) {s} {hs : RectSector a.face s} :
    g.Size n 1 (cut a hs) := single ha ha _ (by simpa) trivial

lemma inv (ha : g.Stock n a) (hb : g.Stock n b) {s} (hs : RectSector a.face s)
    (pad : g.Collar a b s)
    {h : a.Clip b s} :
    g.Size n 1 (inv h) := single hb ha _ (by simpa) pad

lemma rel (ha : g.Stock n a) (hb : g.Stock n b)
    {j i m} {h : a.Cover b j i (g.W m)} :
    g.Size n 1 (rel h) := single hb ha _ (by simp) trivial

lemma sub {l} {p q : g.Form a b} (h : g.Size n l p) (k : g.Size n l q) :
    g.Size n (l+1) (sub p q) := h.add k.neg
end Size

variable {n : ℤ}

lemma stock_back {j} (h : a.Graft b j) (hb : g.Stock n b) : g.Stock n a where
  axes := h.restrict.sub.trans hb.axes
  admit k l := by
    rw [← h.wind l]
    exact hb.admit k (h.restrict.leaf l)


lemma stock_sprig {j i U G} (h : g.Ok j i U G b) (hb : g.Stock n b)
    (hj : j ∈ Relay.initial (n+1)) (hu : g.Admit U.w) :
    g.Stock n (g.sprig b j U) :=
  ⟨by rw [h.sprig.face]; exact Finset.insert_subset (g.roster_aux hj) hb.axes,
    sprig_color h.sprig (S := {w | g.Admit w}) hb.admit hu⟩
end

open SharedCat Form

/-! ### Endpoint -/

variable (g) {n : ℤ}
section
variable (i : Rope.Center n)

/-- k a leaf. -/
abbrev bud (k : ℕ) : Prop := (g.P.cell 0 n i).Leaf k

open Classical in
def foil (k : ℕ) : g.Form (g.pinned n i) (g.pinned n i) :=
  if hk : g.bud i k then
    let h := g.head_ok rfl hk (g.P.F_window _)
    let f := g.lift_graft (Rope.Test.erase_graft hk) rfl
    sub (stay _) <|
      (arr h.sprig.le).comp <|
        (rel (h.outer f)).comp <|
          (rel (h.inner f)).comp (arr f.le)
  else stay _

def foils : ℕ → g.Form (g.pinned n i) (g.pinned n i)
  | 0 => stay _
  | k+1 => (foils k).comp (g.foil i k)

lemma pinned_rect : RectSector (g.pinned n i).face (g.zone (Relay.initial n) i) :=
  (g.rectZone i.property).rename g.ordinary

def foilPre : g.Form (g.pinned n i) (g.pinned n i) :=
  (g.foils i n.toNat).comp (cut _ (g.pinned_rect i))

lemma size_foil (k) : g.Size n 5 (g.foil i k) := by
  have sx := g.pinned_stock n i
  unfold foil
  split

  · rename_i hk
    have h := g.head_ok rfl hk (g.P.F_window _)
    have f := g.lift_graft (Rope.Test.erase_graft hk) rfl
    have sb := stock_sprig h sx (in_next n hk.1) (.job _)
    have sa := stock_back (h.outer f).toGraft sb
    have su := stock_back f sx
    exact (Size.stay sx).sub <|
      (Size.arr sx sb).comp <|
        (Size.rel sa sb).comp <|
          (Size.rel su sa).comp (Size.arr su sx)
  · exact Size.stay sx

lemma size_foils (k) : g.Size n (5*k) (g.foils i k) := by
  induction k with
  | zero => rw [foils]; exact Size.stay (g.pinned_stock n i)
  | succ k ih => rw [foils,Nat.mul_succ]; exact ih.comp (g.size_foil i k)

lemma size_foilPre : g.Size n (5*n.toNat+1) (g.foilPre i) :=
  (g.size_foils i n.toNat).comp (Size.cut (g.pinned_stock n i))

variable {g} {Y : g.fixed (g.ordinary i) C}

lemma see_foil (l : Y.Laws) {k} (hk : g.bud i k) :
    let f := g.lift_graft (Rope.Test.erase_graft hk) rfl
    see Y (g.foil i k) =
      𝟙 _ - Rack.Chain.run Y (g.head_ok rfl hk (g.P.F_window _)) f ≫ Y.arr f.le := by
  dsimp only
  rw [foil,_root_.dite_eq_left hk]
  dsimp only
  erw [see_sub, see_stay, see_comp, see_comp, see_comp, see_arr,
    see_rel, see_rel, see_arr, run_all l, Category.assoc, Category.assoc]

  rfl

lemma see_foil_no {k} (hk : ¬ g.bud i k) : see Y (g.foil i k) = 𝟙 _ := by
  rw [foil,_root_.dite_eq_right hk,see_stay]

variable {X : g.Brine C} (l : X.Laws)
include l

lemma see_foil_global (k) :
    see (g.localize _ X) (g.foil i k) = (g.splice.sys X).factor 0 n i k := by
  rw [Rope.Sys.factor]
  split
  · rename_i hk
    erw [see_foil i (g.fixed_laws _ l) hk]
    dsimp only
    rw [g.rm_eq l _ rfl]
    rfl
  · exact see_foil_no _ ‹_›

lemma see_foilPre_global :
    see (g.localize _ X) (g.foilPre i) = (g.splice.sys X).active 0 n i := by
  have h (k) : see (g.localize _ X) (g.foils i k) = (g.splice.sys X).factors 0 n i k := by
    induction k with
    | zero => erw [foils, Rope.Sys.factors, see_stay]; rfl
    | succ k ih => erw [foils, Rope.Sys.factors, see_comp, ih, see_foil_global i l]
  erw [foilPre,see_comp,h,see_cut]
  rfl
end


/-! ### Paying -/

variable {I J : Plaza} {j r : ℕ}

abbrev stall (I) (r) := g.wetGate.test (g.market I) (g.ordinary r)

lemma stall_clip (hr : r ∈ I) :
    (g.market I).Clip (g.stall I r) (g.wet r) :=
  g.wetGate.test_clip _ (g.here hr)

lemma stall_wind (I r) :
    (g.stall I r).wind (g.ordinary r) = g.wetGate.wind g.shape.V :=
  g.wetGate.test_wind ..

lemma stall_other (I r) {k} (ne : k ≠ g.ordinary r) :
    (g.stall I r).wind k = g.shape.V :=
  g.wetGate.test_ne _ ne

lemma stall_collar (I r) : g.Collar (g.market I) (g.stall I r) (g.wet r) := by
  intro k _
  by_cases e : k = g.ordinary r
  · subst k
    exact .inr ⟨_,_, g.stall_wind I r,fun _ hz => hz⟩
  · exact .inl (g.stall_other I r e)

lemma stall_ok (e : Adds j I J) (hr : r ∈ I) :
    g.Ok j (g.ordinary r) g.middle .all (g.stall J r) := by
  have ne : g.ordinary r ≠ g.ordinary j :=
    fun h => ne_of_mem_of_not_mem hr e.notMem (g.ordinary.injective h)
  have clip := g.stall_clip (e.subset hr)
  refine .at_leaf (clip.leaf (g.market_leaf e.mem)) (g.sheet_aux J j)
    (clip.leaf (g.market_leaf (e.subset hr))) ne ?_ ?_
  · rw [Rack.Gate.wind_all,g.stall_wind]
    exact g.middle_head
  · rw [g.stall_other _ _ ne.symm]
    exact g.middle_tail

lemma stall_graft (e : Adds j I J) (r) :
    (g.stall I r).Graft (g.stall J r) (g.ordinary j) :=
  g.wetGate.test_graft (g.market_graft e) _


abbrev Message (I J) := g.Form (g.market I) (g.market J)

/-- Pay via clipped market stars. -/
def bill (e : Adds j I J) (hr : r ∈ I) : g.Message J I :=
  let h := g.stall_ok e hr
  let f := g.stall_graft e r
  (arr (g.stall_clip (e.subset hr)).le).comp <|
    (arr h.sprig.le).comp <|
      (rel (h.outer f)).comp <|
        (rel (h.inner f)).comp <|
          (cut _ (g.rect_wet hr)).comp (inv (g.stall_clip hr))

/-- Face size bound for market operations. -/
def Small (n : ℤ) (I : Plaza) : Prop := I ⊆ Relay.initial (n+1)

namespace Small
lemma sub (s : Small n J) (h : I ⊆ J) : Small n I :=
  h.trans s

lemma card (s : Small n I) : I.card ≤ 2^(n.toNat+1) :=
  (Finset.card_le_card s).trans <| by
    rw [Relay.initial_card]
    exact le_trans (by omega : _ ≤ n.toNat+1) Nat.lt_two_pow_self.le

variable {g}

lemma stock (s : Small n I) : g.Stock n (g.market I) :=
  g.market_stock s

lemma stall (s : Small n I) (r) : g.Stock n (g.stall I r) where
  axes := s.stock.axes
  admit k _ := by
    by_cases e : k = g.ordinary r
    · rw [e,g.stall_wind]
      exact .clip _ _ ⟨2*g.T, le_rfl,
        by linarith [g.large], by linarith, by linarith [g.large]⟩
    · rw [g.stall_other _ _ e]
      exact .probe
end Small


lemma size_bill (e : Adds j I J) (hr : r ∈ I) (s : Small n J) :
    g.Size n 6 (g.bill e hr) := by
  have q := s.sub e.subset
  have h := g.stall_ok e hr
  have f := g.stall_graft e r
  have sb := stock_sprig h (s.stall r) (s e.mem) .aux
  have sa := stock_back (h.outer f).toGraft sb
  exact (Size.arr s.stock (s.stall r)).comp <|
    (Size.arr (s.stall r) sb).comp <|
      (Size.rel sa sb).comp <|
        (Size.rel (q.stall r) sa).comp <|
          (Size.cut (q.stall r)).comp (Size.inv q.stock (q.stall r) (g.rect_wet hr) (g.stall_collar I r))

variable {g}

namespace Venue
variable {Y : g.Venue C} (l : Y.Laws)
include l

@[reassoc]
lemma pay_clip (e : Adds j I J) (hr : r ∈ I) :
    Y.pay e hr ≫ Y.arr (g.stall_clip hr).le =
      Y.arr (g.stall_clip (e.subset hr)).le ≫
        Rack.Chain.run Y (g.stall_ok e hr) (g.stall_graft e r) ≫
          Y.cut (g.stall I r) (g.wet r) :=
  run_clip l (g.market_job e hr) (g.stall_ok e hr) (g.market_graft e)

lemma see_bill (e : Adds j I J) (hr : r ∈ I) :
    see Y (g.bill e hr) = Y.pay e hr := by
  rw [← pay_wet l e hr, pr, ← l.arr_inv (g.stall_clip hr), pay_clip_assoc l, run_all l]
  simp [bill]

end Venue


/-! ### Market generators -/

namespace Message
variable (g)

def unit (I) : g.Message I I := sub (stay _) (cut _ (g.rect_dry _))

def root (hr : r ∈ I) : g.Message I I := cut _ (g.rect_floor hr)

def ins (e : Adds j I J) : g.Message I J :=
  (unit g _).comp (arr (g.market_graft e).le)

def swap (e : Adds j I J) : g.Message I J :=
  (ins g e).comp (root g e.mem)

def leaf (e : Adds j I J) : g.Message I J :=
  sub (ins g e) (swap g e)

def rm (e : Adds j I J) : g.Message J I :=
  ∑ r : I, (g.bill e r.property).comp (root g r.property)

lemma size_unit (s : Small n I) : g.Size n 2 (unit g I) :=
  (Size.stay s.stock).sub (Size.cut s.stock)

lemma size_root (hr : r ∈ I) (s : Small n I) : g.Size n 1 (root g hr) :=
  Size.cut s.stock

lemma size_ins (e : Adds j I J) (s : Small n J) : g.Size n 3 (ins g e) :=
  (size_unit g (s.sub e.subset)).comp (Size.arr (s.sub e.subset).stock s.stock)

lemma size_swap (e : Adds j I J) (s : Small n J) : g.Size n 4 (swap g e) :=
  (size_ins g e s).comp (size_root g e.mem s)

lemma size_leaf (e : Adds j I J) (s : Small n J) : g.Size n 5 (leaf g e) :=
  ((size_ins g e s).mono (by decide : 3 ≤ 4)).sub (size_swap g e s)


lemma size_rm (e : Adds j I J) (s : Small n J) :
    g.Size n (7+(n.toNat+1)) (rm g e) :=
  Size.sum _ _ s.stock (s.sub e.subset).stock
    (by simpa using (s.sub e.subset).card)
    (fun _ _ => (g.size_bill _ _ s).comp (size_root g _ (s.sub e.subset)))

end Message

namespace Venue

variable {Y : g.Venue C} (l : Y.Laws)
include l

lemma unit_eq (I) :
    (packet l).unit I = Y.pr I (g.openCut I) :=
  Y.keep_univ I

lemma root_eq (hr : r ∈ I) :
    (packet l).root I r = Y.pr I (g.floor I r) :=
  keep_floor l hr

lemma see_unit (I) : see Y (Message.unit g I) = (packet l).unit I := by
  rw [Message.unit, see_sub, see_stay, see_cut, unit_eq l]
  exact (pr_compl l (g.rect_dry I).isSector).symm

lemma see_root (hr : r ∈ I) : see Y (Message.root g hr) = (packet l).root I r := by
  rw [Message.root,see_cut,root_eq l hr]
  rfl

lemma see_ins (e : Adds j I J) : see Y (Message.ins g e) = (packet l).ins e := by
  rw [Message.ins,see_comp,see_unit l,see_arr,unit_eq]
  rfl

lemma see_swap (e : Adds j I J) : see Y (Message.swap g e) = (packet l).swap e := by
  rw [Message.swap,see_comp,see_ins l,see_root l]
  rfl


lemma see_leaf (e : Adds j I J) : see Y (Message.leaf g e) = (packet l).leaf e := by
  rw [Message.leaf,see_sub,see_ins l,see_swap l]
  exact sub_eq_iff_eq_add.mpr ((packet l).ins_eq e)

lemma rm_eq (e : Adds j I J) : (packet l).rm e =
    ∑ r : I, Y.pay e r.property ≫ (packet l).root I r := rfl

lemma see_rm (e : Adds j I J) : see Y (Message.rm g e) = (packet l).rm e := by
  rw [Message.rm,see_sum,rm_eq l]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [see_comp,see_bill l,see_root l]

end Venue
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Lines

/-! # Fixed-window recurrence transfer to germs -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Paired

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Preadditive C]
  {D : Type*} [Category D] [Preadditive D]


open Rope

variable {P : Config}

/-- The structure used to transfer a recurrence from meromorphic sections to
step germs. Only involves the steps of the recurrence, not its script. -/
structure Transfer (X Y : Sys P C) where
  star : ∀ a, Scan (X.obj a) (Y.obj a)
  step {a b} (e : Step P a b) : (star a).Link (star b) (X.step e) (Y.step e)

namespace Transfer

variable {X Y : Sys P C} (T : Transfer X Y) {a b : Test P}

section
omit [Preadditive C]
lemma arr (g : a ≤ b) : (T.star a).Link (T.star b) (X.arr g) (Y.arr g) := T.step (.arr g)

lemma cut {s} (h : IsSector a.face s) :
    (T.star a).Link (T.star a) (X.cut a s) (Y.cut a s) := T.step (.cut _ h)

lemma direct {j} (h : a.Direct b j) :
    (T.star b).Link (T.star a) (X.direct h) (Y.direct h) := T.step (.direct _ h)

lemma branch {j r k} (h : a.Branch b j r k) :
    (T.star b).Link (T.star a) (X.branch h) (Y.branch h) := T.step (.branch _ _ _ h)

end

include T in
lemma laws (h : X.Laws) : Y.Laws where
  arr_refl a := (T.arr le_rfl).transfer (T.star a).link_id (h.arr_refl a)
  arr_trans f g := (T.arr _).transfer ((T.arr f).comp (T.arr g)) (h.arr_trans _ _)
  cut_empty a := (T.cut .empty).transfer ((T.star a).link_zero _) (h.cut_empty a)
  cut_univ a := (T.cut .univ).transfer (T.star a).link_id (h.cut_univ a)
  cut_inter g f := (T.cut (g.inter f)).transfer ((T.cut g).comp (T.cut f)) (h.cut_inter g f)
  cut_compl g := (T.cut g.compl).transfer ((T.star _).link_id.sub (T.cut g)) (h.cut_compl g)
  support g d := (T.cut g).transfer ((T.star _).link_zero _) (h.support g d)
  arr_cut f _ g := ((T.arr f).comp (T.cut (g.mono f.1))).transfer
    ((T.cut g).comp (T.arr f)) (h.arr_cut f g)
  arr_inv g :=
    ((T.arr _).comp (T.step (.inv _ g))).transfer (T.cut g.sector) (h.arr_inv g)
  inv_arr g :=
    ((T.step (.inv _ g)).comp (T.arr _)).transfer (T.cut g.sector') (h.inv_arr g)
  section_direct g := ((T.arr _).comp (T.direct g)).transfer (T.star _).link_id
    (h.section_direct g)
  direct_arr g j f k e := ((T.direct g).comp (T.arr f)).transfer
    ((T.arr k).comp (T.direct j)) (h.direct_arr g j f k e)
  direct_cut f _ g := ((T.direct f).comp (T.cut g)).transfer
    ((T.cut (g.mono f.le.1)).comp (T.direct f)) (h.direct_cut f g)
  direct_comm g j f k := ((T.direct j).comp (T.direct f)).transfer
    ((T.direct k).comp (T.direct g)) (h.direct_comm g j f k)
  branch_cut f _ g := ((T.branch f).comp (T.cut g)).transfer
    ((T.cut (g.mono f.le.1)).comp (T.branch f)) (h.branch_cut f g)
  arr_branch g j f k e r b c z :=
    ((T.arr f).comp (T.branch g)).transfer
      ((T.arr _).comp ((T.direct b).comp (T.arr j))) (h.arr_branch g j f k e r b c z)

lemma active (k n i) :
    (T.star _).Link (T.star _) (X.active k n i) (Y.active k n i) := by
  suffices ∀ m, (T.star _).Link (T.star _) (X.factors k n i m) (Y.factors k n i m) from
    (this _).comp (T.cut (P.sector_zone _ _))
  intro m
  induction m with
  | zero => exact (T.star _).link_id
  | succ m ih =>
    rw [Sys.factors, Sys.factors]
    apply ih.comp
    unfold Sys.factor
    split
    · apply (T.star _).link_id.sub
      exact ((T.arr _).comp (T.direct _)).comp (T.arr _)
    · exact (T.star _).link_id

lemma eval (p : Expr (Step P) a b) :
    (T.star a).Link (T.star b) (X.eval p) (Y.eval p) := by
  unfold Sys.eval
  induction p using Multiset.induction with
  | empty =>
    rw [Expr.eval_zero, Expr.eval_zero]
    exact (T.star a).link_zero _
  | cons x p ih =>
    rw [Expr.eval_cons, Expr.eval_cons]
    refine Scan.Link.add ?_ ih
    suffices ∀ w : Word (Step P) a b,
        (T.star a).Link (T.star b) (w.eval X.val) (w.eval Y.val) by
      cases x.1; exact (this _).neg; exact this _
    clear ih x p
    intro w
    induction w with
    | nil => exact (T.star _).link_id
    | snoc p e ih => exact ih.comp (T.step e)

variable {R K : ℤ → C}

/-- Also transfer the lane coordinates. -/
structure Route (L : Lines X R) (M : Lines Y K) where
  lane : ∀ n, Scan (R n) (K n)
  give (n i) : (T.star _).Link (lane n) (L.give n i) (M.give n i)
  take (n i) : (lane n).Link (T.star _) (L.take n i) (M.take n i)

namespace Route
variable {T} {L : Lines X R} {M : Lines Y K} (r : T.Route L M) (s : Script P)

include r in
lemma fits (h : L.Fits) : M.Fits where
  diag n i := ((r.give _ _).comp ((r.take _ _).comp (T.active ..))).transfer (T.active ..)
    (h.diag n i)
  off ne := ((r.give _ _).comp ((r.take _ _).comp (T.active ..))).transfer
    ((T.star _).link_zero _) (h.off ne)

lemma perturbation (t n) :
    (r.lane n).Link (r.lane _) ((s.perturbation L).get t n) ((s.perturbation M).get t n) := by
  rw [Script.perturbation_get, Script.perturbation_get]
  refine Scan.Link.sum _ fun _ => Scan.Link.sum _ fun _ => ?_
  exact (r.take _ _).comp ((T.eval _).comp (r.give _ _))

lemma blocks (t n) :
    (r.lane n).Link (r.lane _) ((s.blocks L).get t n) ((s.blocks M).get t n) := by
  rw [Script.blocks, Script.blocks, Blocks.add_get, Blocks.add_get]
  refine Scan.Link.add ?_ (r.perturbation ..)
  cases t <;> first | exact (r.lane n).link_id | exact (r.lane n).link_zero _

end Route
end Transfer

/-! ### Preparing the germ system -/

variable {X K Y L : C}

def Scan.Mobile (S : Scan X K) (T : Scan Y L) (f : X ⟶ Y) : Prop := ∃ o d D, S.Gain T f o d D

lemma Scan.Mobile.exists_link {S : Scan X K} {T : Scan Y L} {f : X ⟶ Y}
    (h : S.Mobile T f) : ∃ g, S.Link T f g := by
  obtain ⟨_,_,_,h⟩ := h
  exact h.exists_link

/-- Inputs for building the new system, with its objects and test arrows
given (to compare its face completion with an existing one). Other
components can be defined arbitrarily subject to linking. -/
structure Kit (X : Sys P C) (K : Test P → C) where
  arr {a b} : a ≤ b → (K a ⟶ K b)
  star : ∀ a, Scan (X.obj a) (K a)
  arr_link {a b} (f : a ≤ b) : (star a).Link (star b) (X.arr f) (arr f)
  step {a b} (e : Step P a b) : (star a).Mobile (star b) (X.step e)

namespace Kit

variable {X : Sys P C} {K : Test P → C} (k : Kit X K)

open Classical in
@[instance_reducible]
def germSys : Sys P C where
  obj := K
  arr := k.arr
  cut a s := if h : IsSector a.face s then (k.step (.cut _ h)).exists_link.choose else 0
  inv h := (k.step (.inv _ h)).exists_link.choose
  direct h := (k.step (.direct _ h)).exists_link.choose
  branch h := (k.step (.branch _ _ _ h)).exists_link.choose

@[instance_reducible]
def transfer : Transfer X k.germSys where
  star := k.star
  step e := by
    cases e with
    | arr f => exact k.arr_link f
    | cut s h =>
      simp only [germSys, Sys.step, _root_.dite_eq_left h]
      exact (k.step (.cut _ h)).exists_link.choose_spec
    | inv s h => exact (k.step (.inv _ h)).exists_link.choose_spec
    | direct j h => exact (k.step (.direct _ h)).exists_link.choose_spec
    | branch j r n h => exact (k.step (.branch _ _ _ h)).exists_link.choose_spec

end Kit

namespace Transfer
variable {X Y : Sys P C} (T : Transfer X Y) {R K : ℤ → C}

structure Plan (L : Lines X R) (K : ℤ → C) where
  lane : ∀ n, Scan (R n) (K n)
  give (n i) : (T.star _).Mobile (lane n) (L.give n i)
  take (n i) : (lane n).Mobile (T.star _) (L.take n i)

namespace Plan
variable {T} {L : Lines X R} (p : T.Plan L K)

@[instance_reducible]
def lines : Lines Y K where
  give n i := (p.give n i).exists_link.choose
  take n i := (p.take n i).exists_link.choose

@[instance_reducible]
def route : T.Route L p.lines where
  lane := p.lane
  give n i := (p.give n i).exists_link.choose_spec
  take n i := (p.take n i).exists_link.choose_spec

end Plan
end Transfer
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer

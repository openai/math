module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard.Strip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard.Gauge

/-!
# Matching generators
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard

open Pulse Mat
open scoped Classical

variable {J K I : Type} [Field K] {m : Hub J K} {r : Pulse m}
  {P Q R P' Q' : Slot} {A B C D : Shape J}
  {F : Col m A} {G : Col m B} {H : Col m C} {L : Col m D}

namespace Sheet

/-- Old coefficient times a matching sheet. -/
abbrev withOld {c} (h : r.FiniteBid F G c) (x : Sheet r I P) : Sheet r I P :=
  ⟨_,_,fun s => c ⍟ x s,h.cross x.sound⟩

@[simp] theorem withOld_cl {c} (h : r.FiniteBid F G c) (x : Sheet r I P) :
    (withOld h x).cl = (old h).cl * x.cl := by
  rw [← cl_join]; symm
  refine align _ _ (Slot.erase P) (Slot.erase P)
    (Col.free_one _) (Col.free_one _) (by simp) (by simp) ?_
  intro; rw [Stitch.cat_zero,join_cat,one_mm,tr_one,mm_one]

end Sheet

namespace Strip

open Sheet

/-- Old price, in degree zero. -/
inductive Priced : Strip r I → ℝ → Prop
  | get {A B : _} {F : Col m A} {G : Col m B} {a} (h : r.FiniteBid F G a) :
    Priced (old h).cl (r.val F G a)

variable {x y : Strip r I} {v w : ℝ}

theorem Priced.old (h : Priced x v) : x.degree = 0 := by cases h; simp

theorem price_unit : Priced (1 : Strip r I) 1 :=
  r.val_unit ▸ (show Priced (1 : Strip r I) (r.val _ _ _) from .get r.finite_unit)

theorem Priced.mul (h : Priced x v) (k : Priced y w) : Priced (x*y) (v*w) := by
  obtain ⟨h⟩ := h; obtain ⟨k⟩ := k
  rw [← withOld_cl,← h.val_kron k]
  exact Priced.get (h.kron k)

theorem Priced.add (h : Priced x v) (k : Priced y w) :
    ∃ z, Priced z (v+w) ∧ Stair x y z := by
  obtain ⟨h⟩ := h; obtain ⟨k⟩ := k; rw [← h.val_bidi k]
  exact ⟨_,.get (h.bidi k),.of ..⟩

theorem degree_of_le (h : x ≤ y) : x.degree = y.degree := by
  induction x using Strip.ind; induction y using Strip.ind; exact Cut.card h

/-- Degreewise zero. -/
inductive Blank : Strip r I → Prop
  | of {P : Slot} (x : Sheet r I P) (h : ∀ s, x s = 0) : Blank x.cl

theorem Blank.le (h : Blank x) (e : x.degree = y.degree) : x ≤ y := by
  obtain ⟨x,h⟩ := h
  induction y using Strip.ind
  let a := Fintype.equivOfCardEq (show Fintype.card _ = Fintype.card _ from e)
  exact cut.mpr (.route a.symm a.symm (Col.free_zero ..) (Col.free_zero ..) (by simp [h]))

theorem Blank.eq (h : Blank x) (k : Blank y) (e : x.degree = y.degree) : x = y :=
  le_antisymm (h.le e) (k.le e.symm)

theorem Blank.mul (h : Blank x) (y) : Blank (x*y) := by
  obtain ⟨x,h⟩ := h
  induction y using Strip.ind
  rw [← cl_join]; constructor; intro s
  by_contra k; obtain ⟨_,_,_,n,_⟩ := support _ _ k
  exact n (h _)

theorem price_blank : ∃ x : Strip r I, Priced x 0 ∧ Blank x := by
  rw [← r.val_zero (root m) (root m)]
  exact ⟨_,.get (r.finite_zero ..),.of _ (fun _ => rfl)⟩

end Strip

open Sheet Strip

/-- Matching resources have the supply structure. -/
def supply (r : Pulse m) (I : Type) : Stock (Strip r I) where
  deg := degree
  deg_le := degree_of_le
  deg_mul := degree_mul
  Price := Priced
  nn h := by cases h; exact r.val_nonneg ..
  old := Priced.old
  one := price_unit
  mul := Priced.mul
  diag := Stair
  same h := by cases h; exact ⟨rfl,rfl⟩
  distrib := Stair.times
  pack := by
    intro x y z a b t u w h ht hu hx hy
    obtain ⟨v,hv,p⟩ := ht.add hu
    rw [mul_comm w] at hx hy
    exact ⟨v,hv,by rw [mul_comm]; exact h.mono (p.times w) hx hy⟩

abbrev Make (g : Strip r I) := (supply r I).Reach g

theorem degree_pow (g : Strip r I) (n : ℕ) : (g^n).degree = n*g.degree := by
  induction n with
  | zero => simp [price_unit.old]
  | succ n ih => rw [pow_succ,degree_mul,ih,Nat.succ_mul]

variable {g : Strip r I}

theorem make_blank (hg : g.degree = 1) {x} (h : Blank x) : Make g x :=
  ⟨_,_,price_unit,by
    rw [mul_one]
    exact h.le (by change _ = (g^x.degree).degree; rw [degree_pow,hg,mul_one])⟩

abbrev Sheet.dot {a} (h : r.FiniteBid F G a) (s : Stitch I P) : Sheet r I P :=
  ⟨F,G,fun t => if t = s then a else 0,⟨by intro; split; exact h; exact r.finite_zero ..⟩⟩

abbrev leaf (r : Pulse m) (i : I) : Sheet r I 1 :=
  dot r.finite_unit (.line (fun _ => i))

private theorem dot_cat {a b} (h : r.FiniteBid F G a) (k : r.FiniteBid H L b)
    (s : Stitch I P) (t : Stitch I Q) (u) :
    (dot h s).join (dot k t) u = if u = s.cat t then a ⍟ b else 0 := by
  by_cases e : ∃ s t, Stitch.cat s t = u
  · obtain ⟨_,_,rfl⟩ := e; rw [join_cat]; simp [ite_and]; split_ifs <;> simp
  rw [join_zero _ _ e,_root_.ite_eq_right (fun p => e ⟨_,_,p.symm⟩)]

private theorem make_dot (gen : ∀ i, Make g (leaf r i).cl)
    {a} (h : r.FiniteBid F G a) (s : Stitch I P) (n : ℕ) (card : Fintype.card P = n) :
    Make g (dot h s).cl := by
  induction n generalizing P with
  | zero =>
    let e : P ≃ (0 : Slot) := Fintype.equivOfCardEq (by simp [card])
    have : (dot h s).cl = (old h).cl := by
      refine align _ _ e e F.free_one G.free_one (by simp) (by simp) ?_
      intro t; simp [Subsingleton.elim t (s.via e.symm e.symm)]
    rw [this]; exact (supply r I).reach_price (Priced.get h)
  | succ n ih =>
    let Q : Slot := ⟨Fin n⟩
    have q : Fintype.card Q = n := Fintype.card_fin _
    let e : (1+Q : Slot) ≃ P := Fintype.equivOfCardEq (by
      rw [show Fintype.card (1+Q : Slot) = Fintype.card (1 : Slot) + Fintype.card Q from
        Fintype.card_sum]; simp [q,card,add_comm])
    let f := e.trans s.wire
    let i := s.color (e (.inl ()))
    let t : Stitch I Q := .line fun c => s.color (e (.inr c))
    have cat : (Stitch.line (P:=1) (fun _ => i)).cat t = s.via e f := by
      ext c
      · have : (s.via e f).wire c = c := f.symm_apply_apply c
        rw [this]; cases c <;> rfl
      · cases c <;> rfl
    have : (leaf r i).cl * (dot h t).cl = (dot h s).cl := by
      rw [← cl_join]
      refine perm _ _ e f _ _ (F.free_unitL _) (G.free_unitL _) ?_
      intro u; rw [dot_cat,cat]
      simp [Stitch.via_eq]
      split <;> simp [Reindex.unitL_nat]
    rw [← this]
    exact Stock.Reach.mul (gen i) (ih t q)

/-- If every one-edge unit-coefficient sheet can be reached (say, by selecting the
corresponding edge from the generator), so can every sheet. -/
theorem make [Finite I] (hg : g.degree = 1) (gen : ∀ i, Make g (leaf r i).cl)
    (x : Strip r I) : Make g x := by
  induction x using Strip.ind; rename_i P x
  let := Fintype.ofFinite (Stitch I P)
  suffices ∀ s : Finset (Stitch I P), ∀ x : Sheet r I P, (∀ t, t ∉ s → x t = 0) →
      Make g x.cl from this Finset.univ x (by simp)
  intro s; induction s using Finset.induction_on with
  | empty => intro x h; exact make_blank hg (.of x (fun t => h t (by simp)))
  | @insert t s ht ih =>
    intro x h
    let d := dot (x.sound.at_i t) t
    let y : Sheet r I P := ⟨x.F,x.G,_,x.sound.add d.sound.neg⟩
    have md := make_dot gen (x.sound.at_i t) t _ rfl
    have my : Make g y.cl := by
      refine ih _ (fun s hs => ?_)
      by_cases e : s = t
      · simp [e,y,d]
      simp [y,d,e,h s (by simp [e,hs])]
    refine Stock.Reach.mono (Stock.Reach.diag md my (Stair.of d y)) (cut.mpr ?_)
    refine .plain (x.F.free_one.cols x.F.free_one) (x.G.free_one.rows x.G.free_one) ?_
    simp [y]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard

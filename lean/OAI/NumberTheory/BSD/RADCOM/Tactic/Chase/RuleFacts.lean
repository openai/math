module
public import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase.LinearFacts
public import OAI.NumberTheory.BSD.RADCOM.Cat.Arr

/-! Proof constructors for the chase engine: inference rules and front end. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Chase.Cert

open Sheet

variable (C : Sheet)

/-! ## Arrow typing and object projections -/

def value (f : C.Arr) (x : C.El) : C.El := f x

theorem generate (f : C.Arr) (x : C.El) : G C f x (value C f x) := ⟨rfl⟩

theorem target (f : C.Arr) (T : C.Cut) (et : T = f.tgt.full)
    (x y : C.El) (hf : G C f x y) : M C T.sg y := by
  rw [et, ← hf.eq]
  exact ⟨f.apply_mem x⟩

theorem via_proj (f p : C.Arr) (ep : p = f.src.id) (x y z : C.El)
    (hf : G C f x y) (hp : G C p x z) : G C f z y :=
  ⟨by rw [← hp.eq, ep, Arr.apply_id rfl, hf.eq]⟩

theorem proj_self (X : C.Ob) (T : C.Cut) (p : C.Arr)
    (et : T = X.full) (ep : p = X.id) (x : C.El) (hx : M C T.sg x) : G C p x x := by
  rw [et] at hx
  rw [ep]
  exact ⟨Ob.id_apply hx.mem⟩

theorem proj_stable (X : C.Ob) (p : C.Arr) (ep : p = X.id) (U : C.Cut)
    (x y : C.El) (hx : M C U.sg x) (hp : G C p x y) :
    M C U.sg y := by
  rw [← hp.eq, ep]
  exact ⟨X.id_mem_of_mem hx.mem⟩

theorem proj_ne (X Y : C.Ob) (hne : X ≠ Y)
    (p : C.Arr) (T : C.Cut) (ep : p = X.id) (et : T = Y.full)
    (x : C.El) (hx : M C T.sg x) : G C p x (zz C) := by
  rw [ep]
  rw [et] at hx
  exact ⟨Ob.id_apply_of_ne hne hx.mem⟩

/-! ## Arrow operations -/

theorem zero_out (f : C.Arr) (X Y : C.Ob) (e : f = X.zero Y)
    (x y : C.El) (hf : G C f x y) : E C y :=
  ⟨by rw [← hf.eq, e, Ob.zero_apply]⟩

theorem comp_in (f g h : C.Arr) (e : f = g ⊚ h)
    (x y z : C.El) (hh : G C h x y) (hg : G C g y z) : G C f x z :=
  ⟨by rw [e, Arr.comp_apply, hh.eq, hg.eq]⟩

theorem comp_out (f g h : C.Arr) (e : f = g ⊚ h)
    (x z y : C.El) (hf : G C f x z) (hh : G C h x y) : G C g y z :=
  ⟨by rw [← hh.eq, ← hf.eq, e, Arr.comp_apply]⟩

theorem neg_in (f g : C.Arr) (e : f = -g)
    (x y z : C.El) (m : Mix C (zz C) (-1) y z) (hg : G C g x y) : G C f x z :=
  ⟨by rw [e, Arr.neg_apply, hg.eq, ← m.eq, zz, zero_add, neg_one_zsmul]⟩

theorem neg_out (f g : C.Arr) (e : f = -g)
    (x y z : C.El) (m : Mix C (zz C) (-1) y z) (hf : G C f x y) : G C g x z :=
  ⟨by rw [← m.eq, ← hf.eq, e, Arr.neg_apply, zz, zero_add, neg_one_zsmul, neg_neg]⟩

structure SumRule (f g h : C.Arr) : Prop where
  add : ∀ x, f x = g x + h x

theorem sum_par (f g h : C.Arr) (e : f = g + h) (s : g.src = h.src) (t : g.tgt = h.tgt) :
    SumRule C f g h :=
  ⟨fun x => by rw [e, Arr.add_apply ⟨s, t⟩]⟩

theorem sum_general (f g h : C.Arr) (e : f = g + h) (p q : C.Arr)
    (ep : p = g.src.id) (eq : q = g.tgt.id) :
    SumRule C f g (q ⊚ h ⊚ p) :=
  ⟨fun x => by rw [e, ep, eq]; rfl⟩

theorem sum_in (f g h : C.Arr) (e : SumRule C f g h)
    (x y z w : C.El) (m : Mix C y 1 z w)
    (hg : G C g x y) (hh : G C h x z) : G C f x w :=
  ⟨by rw [e.add, hg.eq, hh.eq, ← m.eq, one_zsmul]⟩

theorem sum_right (f g h : C.Arr) (e : SumRule C f g h)
    (x w y z : C.El) (m : Mix C w (-1) y z)
    (hf : G C f x w) (hg : G C g x y) : G C h x z :=
  ⟨by
    rw [← m.eq, ← hf.eq, ← hg.eq, e.add, neg_one_zsmul, add_comm (g x),
      add_assoc, add_neg_cancel, add_zero]⟩

theorem sum_left (f g h : C.Arr) (e : SumRule C f g h)
    (x w z y : C.El) (m : Mix C w (-1) z y)
    (hf : G C f x w) (hh : G C h x z) : G C g x y :=
  ⟨by rw [← m.eq, ← hf.eq, ← hh.eq, e.add, neg_one_zsmul, add_assoc, add_neg_cancel, add_zero]⟩

/-! ## Cut operations -/

theorem incl (P Q : C.Cut) (le : P ≤ Q) (x : C.El) (h : M C P.sg x) : M C Q.sg x :=
  ⟨le h.mem⟩

theorem bot_out (P : C.Cut) (e : P = ⊥) (x : C.El) (h : M C P.sg x) :
    E C x := by
  rw [e] at h
  exact ⟨h.mem⟩

theorem inf_in (P U V : C.Cut) (e : P = U ⊓ V)
    (x : C.El) (u : M C U.sg x) (v : M C V.sg x) : M C P.sg x := by
  rw [e]; exact ⟨u.mem, v.mem⟩

theorem inf_left (P U V : C.Cut) (e : P = U ⊓ V)
    (x : C.El) (p : M C P.sg x) : M C U.sg x := by
  rw [e] at p; exact ⟨p.mem.1⟩

theorem inf_right (P U V : C.Cut) (e : P = U ⊓ V)
    (x : C.El) (p : M C P.sg x) : M C V.sg x := by
  rw [e] at p; exact ⟨p.mem.2⟩

theorem sup_left (P U V : C.Cut) (e : P = U ⊔ V)
    (x : C.El) (u : M C U.sg x) : M C P.sg x := by
  rw [e]; exact ⟨Cut.mem_sup_left u.mem⟩

theorem sup_right (P U V : C.Cut) (e : P = U ⊔ V)
    (x : C.El) (v : M C V.sg x) : M C P.sg x := by
  rw [e]; exact ⟨Cut.mem_sup_right v.mem⟩

def splitVal (U V : C.Cut) (x : C.El) : C.El :=
  Classical.epsilon (fun y => y ∈ V ∧ x + -y ∈ U)

private theorem split_spec (U V : C.Cut) (x : C.El) (h : x ∈ U ⊔ V) :
    splitVal C U V x ∈ V ∧ x + -(splitVal C U V x) ∈ U := by
  apply Classical.epsilon_spec (p := fun y => y ∈ V ∧ x + -y ∈ U)
  obtain ⟨a, ha, b, hb, rfl⟩ := Cut.mem_sup.mp h
  exact ⟨b, hb, by rw [add_assoc, add_neg_cancel, add_zero]; exact ha⟩

theorem split_left (P U V : C.Cut) (e : P = U ⊔ V)
    (x z : C.El) (m : Mix C x (-1) (splitVal C U V x) z)
    (p : M C P.sg x) : M C U.sg z := by
  rw [e] at p
  rw [← m.eq, neg_one_zsmul]
  exact ⟨(split_spec C U V x p.mem).2⟩

theorem split_right (P U V : C.Cut) (e : P = U ⊔ V)
    (x : C.El) (p : M C P.sg x) : M C V.sg (splitVal C U V x) := by
  rw [e] at p
  exact ⟨(split_spec C U V x p.mem).1⟩

/-! ## Image and preimage -/

theorem map_in (P : C.Cut) (f : C.Arr) (U : C.Cut) (e : P = f.map U)
    (x y : C.El) (u : M C U.sg x) (hf : G C f x y) : M C P.sg y := by
  rw [e, ← hf.eq]
  exact ⟨f.mem_map_of_mem u.mem⟩

def liftVal (f : C.Arr) (U : C.Cut) (y : C.El) : C.El :=
  Classical.epsilon (fun x => x ∈ f.src.full ∧ x ∈ U ∧ f x = y)

private theorem lift_spec (P : C.Cut) (f : C.Arr) (U : C.Cut) (e : P = f.map U)
    (y : C.El) (p : M C P.sg y) :
    liftVal C f U y ∈ f.src.full ∧ liftVal C f U y ∈ U ∧ f (liftVal C f U y) = y := by
  rw [e] at p
  exact Classical.epsilon_spec (Arr.mem_map'.mp p.mem)

theorem lift_src (P : C.Cut) (f : C.Arr) (U : C.Cut) (e : P = f.map U)
    (S : C.Cut) (es : S = f.src.full) (y : C.El) (p : M C P.sg y) :
    M C S.sg (liftVal C f U y) := by
  rw [es]; exact ⟨(lift_spec C P f U e y p).1⟩

theorem lift_mem (P : C.Cut) (f : C.Arr) (U : C.Cut) (e : P = f.map U)
    (y : C.El) (p : M C P.sg y) : M C U.sg (liftVal C f U y) :=
  ⟨(lift_spec C P f U e y p).2.1⟩

theorem lift_eq (P : C.Cut) (f : C.Arr) (U : C.Cut) (e : P = f.map U)
    (y : C.El) (p : M C P.sg y) : G C f (liftVal C f U y) y :=
  ⟨(lift_spec C P f U e y p).2.2⟩

def wide (f : C.Arr) (U : C.Cut) : AddSubgroup C.El :=
  U.sg.comap f.run

theorem wide_in (f : C.Arr) (U : C.Cut)
    (x y : C.El) (hf : G C f x y) (u : M C U.sg y) : M C (wide C f U) x := by
  rw [← hf.eq] at u
  exact ⟨u.mem⟩

theorem comap_in (P : C.Cut) (f : C.Arr) (U : C.Cut) (e : P = f.comap U)
    (S : C.Cut) (es : S = f.src.full)
    (x : C.El) (w : M C (wide C f U) x) (s : M C S.sg x) : M C P.sg x := by
  rw [e]
  rw [es] at s
  exact ⟨s.mem, w.mem⟩

theorem comap_src (P : C.Cut) (f : C.Arr) (U : C.Cut) (e : P = f.comap U)
    (S : C.Cut) (es : S = f.src.full)
    (x : C.El) (p : M C P.sg x) : M C S.sg x := by
  rw [es]
  rw [e] at p
  exact ⟨p.mem.1⟩

theorem comap_out (P : C.Cut) (f : C.Arr) (U : C.Cut) (e : P = f.comap U)
    (x y : C.El) (p : M C P.sg x) (hf : G C f x y) : M C U.sg y := by
  rw [← hf.eq]
  rw [e] at p
  exact ⟨p.mem.2⟩


/-! ## The input and goals

We also extract templates for the canonical operations from the definitions
here, so that it's easy to construct the same instance projections as in
the proof constructors. -/

@[expose] def cutLE : C.Cut → C.Cut → Prop := LE.le
@[expose] def cutGE : C.Cut → C.Cut → Prop := GE.ge
@[expose] def cutMem : C.Cut → C.El → Prop := Membership.mem

@[expose] def cutBot : C.Cut := ⊥
@[expose] def cutInf : C.Cut → C.Cut → C.Cut := min
@[expose] def cutSup : C.Cut → C.Cut → C.Cut := max

@[expose] def obZero : C.Ob := 0
@[expose] def obPlus : C.Ob → C.Ob → C.Ob := HasPlus.plus

@[expose] def arrNeg : C.Arr → C.Arr := Neg.neg
@[expose] def arrAdd : C.Arr → C.Arr → C.Arr := HAdd.hAdd
@[expose] def arrSub : C.Arr → C.Arr → C.Arr := HSub.hSub
@[expose] def arrPlus : C.Arr → C.Arr → C.Arr := HasPlus.plus

@[expose] def elZero : C.El := 0
@[expose] def elNeg : C.El → C.El := Neg.neg
@[expose] def elAdd : C.El → C.El → C.El := HAdd.hAdd
@[expose] def elSub : C.El → C.El → C.El := HSub.hSub
@[expose] def runHom : (C.El →+ C.El) → C.El → C.El := DFunLike.coe

theorem asEq (α : Type 1) (x y : α) (h : x = y) : x = y := h

theorem cong (α β : Type 1) (f g : α → β) (e : f = g) (x y : α) (h : x = y) : f x = g y :=
  congr e h

theorem le_in (r : C.Cut → C.Cut → Prop) (e : r = LE.le) (U V : C.Cut)
    (h : r U V) : U ≤ V :=
  e ▸ h

theorem le_out (r : C.Cut → C.Cut → Prop) (e : r = LE.le) (U V : C.Cut)
    (h : U ≤ V) : r U V :=
  e.symm ▸ h

theorem ge_in (r : C.Cut → C.Cut → Prop) (e : r = GE.ge) (U V : C.Cut)
    (h : r U V) : V ≤ U := by
  subst r; exact h

theorem ge_out (r : C.Cut → C.Cut → Prop) (e : r = GE.ge) (U V : C.Cut)
    (h : V ≤ U) : r U V := by
  subst r; exact h

theorem mem_in (r : C.Cut → C.El → Prop) (e : r = Membership.mem) (U : C.Cut) (x : C.El)
    (h : r U x) : M C U.sg x := by
  subst r; exact ⟨h⟩

theorem mem_out (r : C.Cut → C.El → Prop) (e : r = Membership.mem) (U : C.Cut) (x : C.El)
    (h : M C U.sg x) : r U x := by
  subst r; exact h.mem

theorem le_move (U U' : C.Cut) (s : U = U') (V V' : C.Cut) (t : V = V') (h : U ≤ V) :
    U' ≤ V' := by subst U'; subst V'; exact h

theorem m_move (U U' : C.Cut) (s : U = U') (x y : C.El) (t : x = y) (h : M C U.sg x) :
    M C U'.sg y := by subst U'; subst y; exact h

theorem e_zero (x : C.El) (h : x = 0) : E C x := ⟨h⟩

theorem e_neg (z x : C.El) (e : z = -x) (w : C.El)
    (m : Mix C z 1 x w) : E C w :=
  ⟨by rw [← m.eq, one_zsmul, e, neg_add_cancel]⟩

theorem e_add (z x y : C.El) (e : z = x + y) (v w : C.El)
    (a : Mix C x 1 y v) (b : Mix C v (-1) z w) : E C w :=
  ⟨by rw [← b.eq, ← a.eq, one_zsmul, neg_one_zsmul, ← e, add_neg_cancel]⟩

theorem e_sub (z x y : C.El) (e : z = x - y) (v w : C.El)
    (a : Mix C x (-1) y v) (b : Mix C v (-1) z w) : E C w :=
  ⟨by rw [← b.eq, ← a.eq, neg_one_zsmul, neg_one_zsmul, ← sub_eq_add_neg x y, ← e, add_neg_cancel]⟩

theorem app (y : C.El) (f : C.Arr) (x : C.El) (e : y = f x) : G C f x y := ⟨e.symm⟩

theorem eqGoal (x y z : C.El) (m : Mix C x (-1) y z) (h : E C z) : x = y :=
  sub_eq_zero.mp (by rw [sub_eq_add_neg, ← neg_one_zsmul y, m.eq, h.eq])

theorem leGoal (U V : C.Cut) (h : ∀ x, M C U.sg x → M C V.sg x) : U ≤ V :=
  fun x hx => (h x ⟨hx⟩).mem

theorem leRefl (U : C.Cut) : U ≤ U := le_rfl

theorem cutGoal (U V : C.Cut) (h : U ≤ V) (h' : V ≤ U) : U = V :=
  le_antisymm h h'

theorem arrGoal (f g : C.Arr) (s : f.src = g.src) (t : f.tgt = g.tgt)
    (U : C.Cut) (e : U = f.src.full)
    (h : ∀ x, M C U.sg x → value C f x = value C g x) :
    f = g := by
  subst U
  apply Arr.ext_mem ⟨s,t⟩
  intro x hx
  exact h x ⟨hx⟩

theorem zero_ob : (0 : C.Ob).full = ⊥ :=
  Cut.sg_injective C.fiber_zero

theorem neg_on (f : C.Arr) : (-f).src = f.src ∧ (-f).tgt = f.tgt := ⟨rfl,rfl⟩

theorem add_on (f g : C.Arr) : (f + g).src = f.src ∧ (f + g).tgt = f.tgt := ⟨rfl,rfl⟩

theorem expand_sub (f g : C.Arr) : f - g = f + -g := rfl

theorem to_full (X : C.Ob) (U : C.Cut) (e : U = X.full) (Y : C.Ob) (h : Y = X) :
    U = Y.full := by subst Y; exact e

theorem to_proj (X : C.Ob) (f : C.Arr) (e : f = X.id) (Y : C.Ob) (h : Y = X) :
    f = Y.id := by subst Y; exact e

theorem trans_l (α : Type 1) (x y z : α) (p : y = x) (q : y = z) : x = z :=
  p.symm.trans q

theorem trans_r (α : Type 1) (x y z : α) (p : x = y) (q : z = y) : x = z :=
  p.trans q.symm

theorem arg (α β : Type 1) (f : α → β) (x y : α) (p : x = y) : f x = f y :=
  congrArg _ p

end OAI.NumberTheory.BSD.RADCOM.Chase.Cert

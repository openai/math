module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Closed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CtrlTwist

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist

open P2 Log

variable {α β γ : Type} {I J P S : Type*}
  [AddCommGroup P] [PartialOrder P] [Controls P]
  [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Controls S] [ControlsFlip S]
  {b : Budget α} {c : Budget β} {d : Budget γ}

abbrev Family (b : Budget α) (I P S : Type*)
    [AddCommGroup P] [Controls P] [AddCommGroup S] [PartialOrder S]
    [SeamFlip S] [Controls S] [ControlsFlip S] :=
  LegTwist I (Ctrl b.u P) (Ctrl b.u S) (ClosedLeg b)

def evalHom (b : Budget α) (a : α) : Family b I P S →+o LegTwist I P S Leg :=
  mkHom (Twist.evalHom b.u a) (piComp (ClosedLeg.eval b a))

def eval (D : Family b I P S) (a : α) : LegTwist I P S Leg :=
  evalHom b a D

@[simp] theorem evalHom_apply (D : Family b I P S) (a : α) :
    evalHom b a D = D.eval a := rfl

@[simp] theorem twist_eval (D : Family b I P S) (a : α) :
    (D.eval a).twist = D.twist.eval a := rfl

@[simp] theorem leg_eval (D : Family b I P S) (a : α) (i : I) :
    (D.eval a).leg i = D.leg i a := rfl

theorem le_iff_eval {D E : Family b I P S} :
    D ≤ E ↔ ∀ a, D.eval a ≤ E.eval a := by
  refine ⟨fun h a => (evalHom b a).monotone' h, fun h => ⟨?_,fun i a => (h a).2 i⟩⟩
  exact Twist.le_iff_eval.mpr fun a => (h a).1

theorem ext_eval {D E : Family b I P S} (h : ∀ a, D.eval a = E.eval a) : D = E :=
  le_antisymm (le_iff_eval.mpr fun a => (h a).le) (le_iff_eval.mpr fun a => (h a).ge)

section
variable (a : α) (D E : Family b I P S)
@[simp] theorem eval_zero : (0 : Family b I P S).eval a = 0 := rfl
@[simp] theorem eval_add : (D+E).eval a = D.eval a + E.eval a := rfl
@[simp] theorem eval_sub : (D-E).eval a = D.eval a - E.eval a := rfl
@[simp] theorem eval_neg : (-D).eval a = -D.eval a := rfl
@[simp] theorem eval_nsmul (n : ℕ) : (n • D).eval a = n • D.eval a := rfl
@[simp] theorem eval_zsmul (n : ℤ) : (n • D).eval a = n • D.eval a := rfl
@[simp] theorem eval_sum {κ : Type*} (s : Finset κ) (f : κ → Family b I P S) :
    (∑ i ∈ s, f i).eval a = ∑ i ∈ s, (f i).eval a := map_sum (evalHom b a) f s
end

section
variable (r : β → α) (hr : (b.comp r).LinLe c)

def reindexHom : Family b I P S →+o Family c I P S :=
  mkHom (Twist.reindexHom r hr.lin) (piComp (ClosedLeg.reindex r hr))

def reindex (D : Family b I P S) : Family c I P S :=
  reindexHom r hr D

variable (D : Family b I P S)

@[simp] theorem reindexHom_apply : reindexHom r hr D = D.reindex r hr := rfl
@[simp] theorem twist_reindex : (D.reindex r hr).twist = D.twist.reindex r hr.lin := rfl
@[simp] theorem leg_reindex (i : I) :
    (D.reindex r hr).leg i = ClosedLeg.reindex r hr (D.leg i) := rfl
@[simp] theorem eval_reindex (a : β) : (D.reindex r hr).eval a = D.eval (r a) := rfl
end

section
variable (hb : b.Light)

def constHom : LegTwist I P S Leg →+o Family b I P S :=
  mkHom (Twist.constHom b.u) (piComp (ClosedLeg.const hb))

def const (D : LegTwist I P S Leg) : Family b I P S := constHom hb D

variable (D : LegTwist I P S Leg)

@[simp] theorem constHom_apply : constHom hb D = D.const hb := rfl
@[simp] theorem twist_const : (D.const hb).twist = D.twist.const b.u := rfl
@[simp] theorem leg_const (i : I) :
    (D.const hb).leg i = ClosedLeg.const hb (D.leg i) := rfl
@[simp] theorem eval_const (a : α) : (D.const hb).eval a = D := rfl

end


section
variable (D : Family b I P S) (a : α)

@[simp] theorem eval_plain (x : Twist I (Ctrl b.u P) (Ctrl b.u S)) :
    (plain (L := ClosedLeg b) x).eval a = plain (x.eval a) := rfl

@[simp] theorem eval_legs (l : I → ClosedLeg b) :
    (legs l : Family b I P S).eval a = legs (fun i => l i a) := rfl

@[simp] theorem eval_oneLeg (i : I) (l : ClosedLeg b) :
    (oneLeg i l : Family b I P S).eval a = oneLeg i (l a) := by
  refine LegTwist.ext rfl (funext fun j => ?_)
  simp only [leg_eval, leg_oneLeg]; split <;> rfl

@[simp] theorem eval_restrict (e : J → I) :
    (D.restrict e).eval a = (D.eval a).restrict e := LegTwist.ext (by simp) rfl

private theorem eval_extendLeg (e : I ↪ J) (j : J) :
    (Function.extend e D.leg 0 j) a = Function.extend e (D.eval a).leg 0 j := by
  simp only [Function.extend]; split <;> rfl

@[simp] theorem eval_extend (e : I ↪ J) :
    (D.extend e).eval a = (D.eval a).extend e :=
  LegTwist.ext (by simp) (funext (D.eval_extendLeg a e))

@[simp] theorem eval_inflate (x : Ctrl b.u P) (e : I ↪ J) :
    (D.inflate x e).eval a = (D.eval a).inflate (x a) e :=
  LegTwist.ext (by simp) (funext (D.eval_extendLeg a e))

@[simp] theorem eval_base (x : Ctrl b.u P) :
    (base x : Family b I P S).eval a = base (x a) := LegTwist.ext (by simp) rfl

@[simp] theorem eval_boxplus (x : Ctrl b.u P) (E : Family b I P S) :
    (boxplus x D E).eval a = boxplus (x a) (D.eval a) (E.eval a) :=
  LegTwist.ext (by simp) rfl

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist

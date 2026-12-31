module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorState
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra

/-!
# Arithmetic for state bounds

The API mirrors `Fourth.View.Basic` and `Algebra`, with some additional
lemmas for field embeddings and the `Tiny` (all value bounds) predicate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

open scoped Est

namespace View

variable {K : Scale} {E F : Type} [NormedAddCommGroup F]
variable {d d' : View K E} {u v : ℋ (E → F)} {a b : ℝ}

lemma Bd.zero : d.Bd b (fun _ => (0 : F)) := fun _ _ => .zero

lemma Bd.add (h : d.Bd b u) (g : d.Bd b v) : d.Bd b (fun x => u x + v x) :=
  fun x hx => (h x hx).add (g x hx)

lemma Bd.sub (h : d.Bd b u) (g : d.Bd b v) : d.Bd b (fun x => u x - v x) :=
  fun x hx => (h x hx).sub (g x hx)

@[est] lemma Bd.neg (h : d.Bd b u) : d.Bd b (fun x => -u x) :=
  fun x hx => (h x hx).neg

@[est] lemma Bd.add_max (h : d.Bd a u) (g : d.Bd b v) :
    d.Bd (max a b) (fun x => u x + v x) :=
  (h.mono (le_max_left ..)).add (g.mono (le_max_right ..))

@[est] lemma Bd.sub_max (h : d.Bd a u) (g : d.Bd b v) :
    d.Bd (max a b) (fun x => u x - v x) :=
  (h.mono (le_max_left ..)).sub (g.mono (le_max_right ..))

variable {A : Type} [NormedAddCommGroup A] [SMulZeroClass A F] [IsBoundedSMul A F]
variable {r : ℋ A}

@[est] lemma Bd.const_smul (h : d.Bd b u) (g : K.Bd a r) :
    d.Bd (a + b) (fun x => r • u x) := by
  intro x hx
  refine (g.dom.smul (h x hx)).congr_right ?_
  evt []
  rw [Real.rpow_add K.pos, mul_left_comm]

attribute [estimate f +d] Tiny

@[est_weaken]
lemma Tiny.restrict (h : d.Tiny u) (s : d'.Sub d) : d'.Tiny u :=
  fun c => (h c).restrict s

lemma Tiny.congr (h : d.Tiny u) (e : Ev (u = v)) : d.Tiny v :=
  fun c => (h c).congr e

lemma Tiny.zero : d.Tiny (fun _ => (0 : F)) := fun _ => .zero

@[est] lemma Tiny.add (h : d.Tiny u) (g : d.Tiny v) : d.Tiny (fun x => u x + v x) :=
  fun c => (h c).add (g c)

@[est] lemma Tiny.sub (h : d.Tiny u) (g : d.Tiny v) : d.Tiny (fun x => u x - v x) :=
  fun c => (h c).sub (g c)

@[est] lemma Tiny.neg (h : d.Tiny u) : d.Tiny (fun x => -u x) :=
  fun c => (h c).neg

lemma Tiny.const_smul (h : d.Tiny u) (g : K.Modt r) :
    d.Tiny (fun x => r • u x) := by
  obtain ⟨a, ha⟩ := g
  exact fun c => ((h (c-a)).const_smul ha).mono (add_sub_cancel ..).le

end View

namespace Ep.State

variable [Epoch] {ι : Type}

lemma field_add (f g : X 4 → ι → ℝ) : field (f + g) = field f + field g := by
  exact Prod.ext rfl (Prod.ext (add_zero _).symm (add_zero _).symm)

lemma field_sub (f g : X 4 → ι → ℝ) : field (f - g) = field f - field g := by
  exact Prod.ext rfl (Prod.ext (sub_zero _).symm (sub_zero _).symm)

lemma field_smul (c : ℝ) (f : X 4 → ι → ℝ) : field (c • f) = c • field f := by
  exact Prod.ext rfl (Prod.ext (smul_zero _).symm (smul_zero _).symm)

end Ep.State

namespace Ep.SView

attribute [estimate s +d -c] Bd
attribute [estimate s +d +n +x -c] Band
attribute [estimate s +d +x] Cap
attribute [estimate s +d] Null

variable {d e : SView}

lemma Sub.refl : d.Sub d := ⟨.refl, .refl, .refl⟩

lemma Sub.trans {f : SView} (h : d.Sub e) (g : e.Sub f) : d.Sub f :=
  ⟨h.bulk.trans g.bulk, h.frame.trans g.frame, h.scale.trans g.scale⟩

meta section
open Lean Lean.Elab.Tactic

/-- As in `Fourth.View.Algebra`, discharge reflexive restriction steps in `est`. -/
scoped elab &"guard_sview_sub" : tactic => do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Sub && !t.hasExprMVar do failure

macro_rules
  | `(tactic| est_side) =>
    `(tactic| (guard_sview_sub; exact Sub.refl))

end

variable [Epoch] {ι : Type} [Fintype ι]
variable {u v : ℋ (State ι)} {a b x y : ℝ} {n k : ℕ}
variable {f : ℋ (X 4 → ι → ℝ)} {r : ℋ ℝ}

/-! ### Weakening -/

lemma Bd.mono (h : d.Bd a u) (le : a ≤ b) : d.Bd b u :=
  ⟨h.h.mono le, h.F.mono le, h.M.mono le⟩

lemma Band.mono (h : d.Band n x a u) (hn : k ≤ n) (hx : x ≤ y) (le : a ≤ b) :
    d.Band k y b u :=
  ⟨h.h.mono hn hx le, h.F.mono le, h.M.mono le⟩

lemma Band.lower (h : d.Band n x a u) (hn : k ≤ n) : d.Band k x a u :=
  h.mono hn le_rfl le_rfl

lemma Band.widen (h : d.Band n x a u) (hx : x ≤ y) : d.Band n y a u :=
  h.mono le_rfl hx le_rfl

lemma Band.grow (h : d.Band n x a u) (le : a ≤ b) : d.Band n x b u :=
  h.mono le_rfl le_rfl le

lemma Cap.mono (h : d.Cap x u) (hx : x ≤ y) : d.Cap y u :=
  h.elim fun _ hu => ⟨_, hu.widen hx⟩

lemma Band.trade (h : d.Band n x a u) (k : ℕ) :
    d.Band k x (a + ((k - n : ℕ) : ℝ) * max x 0) u := by
  have le : a ≤ a + ((k - n : ℕ) : ℝ) * max x 0 :=
    le_add_of_nonneg_right <| mul_nonneg (Nat.cast_nonneg _) (le_max_right ..)
  exact ⟨h.h.trade k, h.F.mono le, h.M.mono le⟩

lemma Band.bd (h : d.Band n x a u) : d.Bd a u :=
  ⟨h.h.bd, h.F, h.M⟩

lemma Band.cap (h : d.Band n x a u) : d.Cap x u := ⟨_, h.lower (Nat.zero_le _)⟩

lemma Cap.band (h : d.Cap x u) (n : ℕ) : ∃ c, d.Band n x c u :=
  h.elim fun _ hu => ⟨_, hu.trade n⟩

lemma Cap.h (h : d.Cap x u) : d.bulk.Cap x u.h :=
  h.elim fun _ hu => hu.h.cap

lemma Null.band (h : d.Null u) : d.Band n x a u :=
  ⟨h.h.band, h.F _, h.M _⟩

lemma Null.cap (h : d.Null u) : d.Cap x u := ⟨0, h.band⟩

lemma Null.bd (h : d.Null u) : d.Bd a u := (h.band (n := 0) (x := 0)).bd

/-! ### Restriction -/

lemma Bd.restrict (h : d.Bd a u) (s : e.Sub d) : e.Bd a u :=
  ⟨h.h.restrict s.bulk, h.F.restrict s.frame, h.M.restrict s.scale⟩

lemma Band.restrict (h : d.Band n x a u) (s : e.Sub d) : e.Band n x a u :=
  ⟨h.h.restrict s.bulk, h.F.restrict s.frame, h.M.restrict s.scale⟩

lemma Cap.restrict (h : d.Cap x u) (s : e.Sub d) : e.Cap x u :=
  h.elim fun _ hu => ⟨_, hu.restrict s⟩

lemma Bd.weaken (h : d.Bd a u) (s : e.Sub d) (le : a ≤ b) : e.Bd b u :=
  (h.restrict s).mono le

lemma Band.weaken (h : d.Band n x a u) (s : e.Sub d)
    (hn : k ≤ n) (hx : x ≤ y) (le : a ≤ b) : e.Band k y b u :=
  (h.restrict s).mono hn hx le

lemma Cap.weaken (h : d.Cap x u) (s : e.Sub d) (hx : x ≤ y) : e.Cap y u :=
  (h.restrict s).mono hx

lemma Null.restrict (h : d.Null u) (s : e.Sub d) : e.Null u :=
  ⟨h.h.restrict s.bulk, h.F.restrict s.frame, h.M.restrict s.scale⟩

attribute [est_weaken] Bd.weaken Band.weaken Cap.weaken Null.restrict

/-! ### Arithmetic -/

lemma Bd.congr (h : d.Bd a u) (eq : Ev (u = v)) : d.Bd a v :=
  ⟨h.h.congr (eq.mono fun e => congrArg State.h e),
   h.F.congr (eq.mono fun e => congrArg State.F e),
   h.M.congr (eq.mono fun e => congrArg State.M e)⟩

lemma Bd.zero : d.Bd a (0 : ℋ (State ι)) := ⟨.zero, .zero, .zero⟩

@[est] lemma Bd.field (h : d.bulk.Bd a f) : d.Bd a (State.field f) :=
  ⟨h, .zero, .zero⟩

@[est] lemma Bd.neg (h : d.Bd a u) : d.Bd a (-u) :=
  ⟨h.h.neg, h.F.neg, h.M.neg⟩

lemma Bd.add (h : d.Bd a u) (g : d.Bd a v) : d.Bd a (u + v) :=
  ⟨h.h.add g.h, h.F.add g.F, h.M.add g.M⟩

@[est] lemma Bd.add_max (h : d.Bd a u) (g : d.Bd b v) :
    d.Bd (max a b) (u + v) :=
  ⟨h.h.add_max g.h, h.F.add_max g.F, h.M.add_max g.M⟩

lemma Bd.sub (h : d.Bd a u) (g : d.Bd a v) : d.Bd a (u - v) :=
  ⟨h.h.sub g.h, h.F.sub g.F, h.M.sub g.M⟩

@[est] lemma Bd.sub_max (h : d.Bd a u) (g : d.Bd b v) :
    d.Bd (max a b) (u - v) :=
  ⟨h.h.sub_max g.h, h.F.sub_max g.F, h.M.sub_max g.M⟩

-- Here and below, infer without an expected type (otherwise very slow defeq).

@[est] lemma Bd.const_smul (h : d.Bd b u) (hr : K.Bd a r) :
    d.Bd (a + b) (r • u) :=
  ⟨(h.h.const_smul hr :), (h.F.const_smul hr :), (h.M.const_smul hr :)⟩

lemma Band.congr (h : d.Band n x a u) (eq : Ev (u = v)) : d.Band n x a v :=
  ⟨h.h.congr (eq.mono fun e => congrArg State.h e),
   h.F.congr (eq.mono fun e => congrArg State.F e),
   h.M.congr (eq.mono fun e => congrArg State.M e)⟩

lemma Band.zero : d.Band n x a (0 : ℋ (State ι)) := ⟨.zero, .zero, .zero⟩

@[est] lemma Band.field (h : d.bulk.Band n x a f) : d.Band n x a (State.field f) :=
  ⟨h, .zero, .zero⟩

@[est] lemma Band.neg (h : d.Band n x a u) : d.Band n x a (-u) :=
  ⟨h.h.neg, h.F.neg, h.M.neg⟩

lemma Band.add (h : d.Band n x a u) (g : d.Band n x a v) : d.Band n x a (u + v) :=
  ⟨h.h.add g.h, h.F.add g.F, h.M.add g.M⟩

@[est] lemma Band.add_max (h : d.Band n x a u) (g : d.Band n x b v) :
    d.Band n x (max a b) (u + v) :=
  ⟨h.h.add_max g.h, h.F.add_max g.F, h.M.add_max g.M⟩

lemma Band.sub (h : d.Band n x a u) (g : d.Band n x a v) : d.Band n x a (u - v) :=
  ⟨h.h.sub g.h, h.F.sub g.F, h.M.sub g.M⟩

@[est] lemma Band.sub_max (h : d.Band n x a u) (g : d.Band n x b v) :
    d.Band n x (max a b) (u - v) :=
  ⟨h.h.sub_max g.h, h.F.sub_max g.F, h.M.sub_max g.M⟩

@[est] lemma Band.const_smul (h : d.Band n x b u) (hr : K.Bd a r) :
    d.Band n x (a + b) (r • u) :=
  ⟨(h.h.const_smul hr :), (h.F.const_smul hr :), (h.M.const_smul hr :)⟩

lemma Null.congr (h : d.Null u) (eq : Ev (u = v)) : d.Null v :=
  ⟨h.h.congr (eq.mono fun e => congrArg State.h e),
   h.F.congr (eq.mono fun e => congrArg State.F e),
   h.M.congr (eq.mono fun e => congrArg State.M e)⟩

lemma Null.zero : d.Null (0 : ℋ (State ι)) := ⟨.zero, .zero, .zero⟩

@[est] lemma Null.field (h : d.bulk.Null f) : d.Null (State.field f) :=
  ⟨h, .zero, .zero⟩

@[est] lemma Null.neg (h : d.Null u) : d.Null (-u) :=
  ⟨h.h.neg, h.F.neg, h.M.neg⟩

@[est] lemma Null.add (h : d.Null u) (g : d.Null v) : d.Null (u + v) :=
  ⟨h.h.add g.h, h.F.add g.F, h.M.add g.M⟩

@[est] lemma Null.sub (h : d.Null u) (g : d.Null v) : d.Null (u - v) :=
  ⟨h.h.sub g.h, h.F.sub g.F, h.M.sub g.M⟩

lemma Null.const_smul (h : d.Null u) (hr : K.Modt r) :
    d.Null (r • u) :=
  ⟨(h.h.const_smul hr :), (h.F.const_smul hr :), (h.M.const_smul hr :)⟩

lemma Cap.congr (h : d.Cap x u) (eq : Ev (u = v)) : d.Cap x v :=
  h.elim fun _ hu => ⟨_, hu.congr eq⟩

lemma Cap.zero : d.Cap x (0 : ℋ (State ι)) := Null.zero.cap

@[est] lemma Cap.field (h : d.bulk.Cap x f) : d.Cap x (State.field f) :=
  h.elim fun _ hf => ⟨_, .field hf⟩

@[est] lemma Cap.neg (h : d.Cap x u) : d.Cap x (-u) :=
  h.elim fun _ hu => hu.neg.cap

@[est] lemma Cap.add (h : d.Cap x u) (g : d.Cap x v) : d.Cap x (u + v) :=
  h.elim fun _ hu => g.elim fun _ hv => (hu.add_max hv).cap

@[est] lemma Cap.sub (h : d.Cap x u) (g : d.Cap x v) : d.Cap x (u - v) :=
  h.elim fun _ hu => g.elim fun _ hv => (hu.sub_max hv).cap

lemma Cap.const_smul (h : d.Cap x u) (hr : K.Modt r) : d.Cap x (r • u) :=
  h.elim fun _ hu => hr.elim fun _ hb => (hu.const_smul hb).cap

lemma Band.of_sub (h : d.Band n x a (u - v)) (g : d.Band n x a v) : d.Band n x a u :=
  (h.add g).congr (Ev.all (sub_add_cancel ..))

lemma Cap.of_sub (h : d.Cap x (u - v)) (g : d.Cap x v) : d.Cap x u :=
  (h.add g).congr (Ev.all (sub_add_cancel ..))

lemma Null.of_sub (h : d.Null (u - v)) (g : d.Null v) : d.Null u :=
  (h.add g).congr (Ev.all (sub_add_cancel ..))

end Ep.SView

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

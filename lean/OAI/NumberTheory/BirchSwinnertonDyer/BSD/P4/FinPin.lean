module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Repay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Toll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight

/-!
# Scaled inversion on finite pins
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {u : α → ℝ}

/-- Family of primes of controlled size. -/
@[ext]
structure PinPrime (u : α → ℝ) where
  p : α → Nat.Primes
  bound : ExpLin u (fun i => p i)


namespace PinPrime

def const (u : α → ℝ) (p : Nat.Primes) : PinPrime u :=
  ⟨fun _ => p, ExpLin.const ..⟩

@[simp] lemma p_const (q : Nat.Primes) (i : α) : (const u q).p i = q := rfl

variable (P : PinPrime u)

def place (i : α) : Place ℚ := .finite (ratPlace (P.p i))

lemma place_bound : ExpLin u (fun i => (P.place i).size) :=
  P.bound

def ray : Ctrl u ℝ →+o Ctrl u Pole where
  toFun w := ⟨_, (Controlled.pole_atBase P.place_bound).pole_smul w.controlled⟩
  map_zero' := Ctrl.ext <| funext fun _ => zero_smul ..
  map_add' _ _ := Ctrl.ext <| funext fun _ => add_smul ..
  monotone' := fun _ _ h _ => smul_le_smul_of_nonneg_right (h _) (Pole.atBase_nonneg _)

def pole : Cut (Ctrl u ℝ) →+o Cut (Ctrl u Pole) :=
  (TMap.ofHom P.ray).cut

def cut (x : I) :
    Cut (Ctrl u ℝ) →+o Cut (Twist I (Ctrl u Pole) (Ctrl u Seam)) :=
  ((TMap.ofHom (Twist.unaryHom x)).cut).comp P.pole

variable (s : Cut (Ctrl u ℝ)) (x : I) (i : α)

@[simp] lemma ray_val (w : Ctrl u ℝ) :
    P.ray w i = w i • Pole.atBase (P.place i) := rfl

@[simp] lemma coe_pole : (P.pole s : Ctrl u Pole) = P.ray s := rfl

lemma atIndex_pole :
    (P.pole s).atIndex i = WKey.duration (P.place i) (s.atIndex i) := rfl

lemma cut_def : P.cut x s = unaryCut x (P.pole s) := rfl

@[simp] lemma coe_cut : (P.cut x s).val = Twist.unary x (P.ray s) := rfl

lemma eval_cut :
    (TMap.ofHom (Twist.evalHom u i)).cut (P.cut x s) =
      unaryCut x (WKey.duration (P.place i) (s.atIndex i)) := by
  apply Subtype.ext
  simp
  rfl

section
variable {β : Type} {v : β → ℝ}
variable (r : β → α) (hr : Lin v (u ∘ r))

def reindex : PinPrime v :=
  ⟨P.p ∘ r, (P.bound.comp r).mono hr⟩

@[simp] lemma p_reindex (j : β) : (P.reindex r hr).p j = P.p (r j) := rfl
@[simp] lemma place_reindex (j : β) : (P.reindex r hr).place j = P.place (r j) := rfl

lemma reindex_pole :
    (P.pole s).onIndex r hr = (P.reindex r hr).pole (s.onIndex r hr) := rfl

lemma reindex_cut :
    (TMap.ofHom (Twist.reindexHom r hr)).cut (P.cut x s) =
      (P.reindex r hr).cut x (s.onIndex r hr) := by
  apply Subtype.ext
  simp
  rfl

end
end PinPrime

/-- Duration admissible for scaled inversion. -/
structure Affordable (b : Budget α) (c d : α → ℝ) (s : Cut (Ctrl b.u ℝ)) : Prop where
  light : b.Light
  lin_c : Lin b.u c
  lin_d : Lin b.u d
  poly : Poly b.u (fun i => s.val i / Real.exp (min (c i) (d i)))

namespace Affordable

variable {c d : α → ℝ} {s : Cut (Ctrl b.u ℝ)}
variable (h : Affordable b c d s) (P : PinPrime b.u)

include h

def toll : Toll b :=
  ⟨fun i => (P.p i : ℤ) ^ repay (P.p i) (c i) (d i) (s.val i),
    h.light.scaledModerate_iff.mpr <|
      (moderate_pow_repay h.lin_c h.lin_d h.poly P.bound).congr (fun _ => by simp)⟩

@[simp] lemma toll_val (i : α) :
    (h.toll P).val i = (P.p i : ℤ) ^ repay (P.p i) (c i) (d i) (s.val i) := rfl

lemma toll_pos (i : α) : 0 < (h.toll P).val i :=
  pow_pos (Int.natCast_pos.mpr (P.p i).property.pos) _

lemma symm : Affordable b d c s :=
  ⟨h.light,h.lin_d,h.lin_c,h.poly.congr fun _ => by rw [min_comm]⟩

lemma toll_symm : h.symm.toll P = h.toll P :=
  Subtype.ext <| funext fun i => by rw [toll_val, toll_val, repay_symm]

section
variable {β : Type} {a : Budget β} (r : β → α) (hr : (b.comp r).LinLe a)

lemma reindex : Affordable a (c ∘ r) (d ∘ r) (s.onIndex r hr.lin) :=
  ⟨h.light.reindex hr.le, hr.lin.trans (h.lin_c.comp r), hr.lin.trans (h.lin_d.comp r),
    hr.lin.poly.trans (h.poly.comp r)⟩

lemma pull_toll :
    (h.toll P).pull r hr.le = (h.reindex r hr).toll (P.reindex r hr.lin) := rfl

end
end Affordable

namespace Station

variable [Finite I] [LinearOrder I] {D : Dial b I T}
variable (S : Station R B D)

/-- A global integral lift, admitting scaled inverse on a quotient slot. -/
structure Repays (ps : List (Cut T)) (z : Toll b) {x y : α → Wrd I}
    (f : ∀ i, WOp (x i) (y i)) : Prop where
  has : S.Has [] 0 f
  inv : z.sh.Invertible (QSlot.map ps (S.evalX 0 f).nat)

end Station

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

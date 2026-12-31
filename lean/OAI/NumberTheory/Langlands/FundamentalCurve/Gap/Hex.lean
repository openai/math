module

public import OAI.NumberTheory.Langlands.Recording.Wire

/-!
# Integral phases of order six
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Gap

open scoped BigOperators

namespace Hex

open bipro Recording
open scoped Ac

variable {C : Ac} [Abel C] (E : C)

abbrev Two (E : C) := copies Bool E
omit [Abel C] in
abbrev pr (b : Bool) : Mor (Two E) E := proj (fun _ => E) b

def rot : IsoA (Two E) (Two E) where
  hom := lift fun
    | false => -pr E true
    | true => pr E false + pr E true
  inv := lift fun
    | false => pr E false + pr E true
    | true => -pr E false
  hom_inv := Mor.ext fun x => el_ext fun b => by cases b <;> simp [pr]
  inv_hom := Mor.ext fun x => el_ext fun b => by cases b <;> simp [pr]

@[simp] theorem rot_false (x : El (Two E)) :
    pr E false ((rot E).hom x) = -pr E true x := by simp [pr, rot]
@[simp] theorem rot_true (x : El (Two E)) :
    pr E true ((rot E).hom x) = pr E false x + pr E true x := by simp [pr, rot]

def iterate : ℕ → IsoA (Two E) (Two E)
  | 0 => .refl _
  | n+1 => (iterate n).trans (rot E)

theorem iterate_add (m n : ℕ) :
    iterate E (m+n) = (iterate E m).trans (iterate E n) := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => rw [← add_assoc, iterate, ih, IsoA.trans_assoc, iterate]

theorem iterate_three (x : El (Two E)) :
    (iterate E 3).hom x = -x := by
  apply el_ext
  intro b
  change pr E b _ = pr E b _
  cases b <;> simp [iterate]

theorem iterate_six : iterate E 6 = .refl _ := by
  rw [iterate_add _ 3 3]
  exact IsoA.ext (Mor.ext fun x => by simp [iterate_three])

abbrev Z := ZMod 6

def phase (z : Z) : IsoA (Two E) (Two E) := iterate E z.val

theorem phase_add (z w : Z) : phase E (z+w) = (phase E z).trans (phase E w) := by
  unfold phase
  rw [← iterate_add]
  rcases lt_or_ge (z.val + w.val) 6 with h|h
  · rw [ZMod.val_add_of_lt h]
  rw [← Nat.sub_add_cancel h, iterate_add, iterate_six, IsoA.trans_refl, ZMod.val_add_of_le h]

@[simp] theorem phase_zero : phase E 0 = .refl _ := rfl
@[simp] theorem phase_one : phase E 1 = rot E := IsoA.refl_trans _

theorem induction_phase {P : Z → Prop} (hz : P 0) (hs : ∀ k, P k → P (k+1))
    (k : Z) : P k := by
  rw [← ZMod.natCast_zmod_val k]
  induction k.val with
  | zero => simpa
  | succ n ih => simpa using hs _ ih

theorem phase_sends (A : Sb E) (z : Z) :
    (phase E z).hom.Sends (Sb.prodPi fun _ => A) (Sb.prodPi fun _ => A) := by
  induction z using induction_phase with
  | hz => intro x hx; simpa using hx
  | hs z ih =>
    intro x hx b
    change pr E b _ ∈ A
    cases b <;> simp only [phase_add, phase_one, IsoA.trans_hom, Mor.seq_apply, rot_false, rot_true]
    · exact A.neg_mem (ih hx true)
    · exact A.add_mem (ih hx false) (ih hx true)

variable {S : Type*} [Finite S] (X : S → C)

def spin (z : S → Z) : IsoA (Two (bipro X)) (Two (bipro X)) :=
  (copies.mix Bool X).symm.trans
    ((iso fun s => phase (X s) (z s)).trans (copies.mix Bool X))

/-- Sector coordinate on doubled object. -/
def sec (s : S) : Mor (Two (bipro X)) (Two (X s)) :=
  (copies.mix Bool X).inv ≫ₐ proj _ s

@[simp] theorem pr_sec (s : S) (x : El (Two (bipro X))) (b : Bool) :
    pr (X s) b (sec X s x) = proj X s (pr (bipro X) b x) := by
  let y := fun b s => proj X s (pr (bipro X) b x)
  have : tuple (fun b => tuple (y b)) = x := by simp [y,pr]
  rw [← this]
  simp [sec, pr]

theorem sec_ext {x y : El (Two (bipro X))} (h : ∀ s, sec X s x = sec X s y) :
    x = y := (copies.mix Bool X).inv_monic (el_ext (by simpa [sec] using h))

@[simp] theorem sec_phase (s : S) (x : El (Two (bipro X))) (z : Z) :
    sec X s ((phase (bipro X) z).hom x) = (phase (X s) z).hom (sec X s x) := by
  induction z using induction_phase with
  | hz => simp
  | hs z ih =>
    apply el_ext
    intro b
    change pr (X s) b _ = pr (X s) b _
    cases b <;> simp [phase_add, ←ih]

@[simp] theorem sec_spin (s : S) (x : El (Two (bipro X))) (z : S → Z) :
    sec X s ((spin X z).hom x) = (phase (X s) (z s)).hom (sec X s x) := by
  simp [spin, sec]

theorem spin_add (z w : S → Z) : spin X (z+w) = (spin X z).trans (spin X w) :=
  IsoA.ext (Mor.ext fun x => sec_ext _ fun s => by simp [phase_add])

@[simp] theorem spin_zero : spin X 0 = .refl _ :=
  IsoA.ext (Mor.ext fun x => sec_ext _ fun s => by simp)

end Hex

end OAI.NumberTheory.Langlands.FundamentalCurve.Gap

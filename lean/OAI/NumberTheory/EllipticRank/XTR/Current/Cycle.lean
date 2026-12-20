module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Mask

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

abbrev Toss (n : ℕˢ) := Draw n Bit
abbrev Route (n : ℕˢ) (J : NSA.Obj.{0}) := Draw n J ×ᵢ Toss n

variable {n : ℕˢ} {I J : NSA.Obj.{0}} [Nonempty J]
variable (g : Net I J)

open scoped Classical

@[internal] def walk (t : ℕˢ) (x : Draw n J) (y : Toss n) : HPerm I :=
  ★(@Nat.rec (fun _ => Equiv.Perm I) 1 (fun i p =>
    if h : i < n then p * (if y ⟨i,h⟩ = false then 1 else g (x ⟨i,h⟩)) else p) t)

omit [Nonempty J] in
@[simp] theorem walk_zero (x : Draw n J) (y) : walk g 0 x y = 1 := by standardize; rfl

theorem walk_succ {t} (l : t < n) (x : Draw n J) (y : Toss n) :
    walk g (t+1) x y = walk g t x y * (if peek t y = std false then 1 else g (peek t x)) := by
  standardize with l
  rw [show t + ((1:ℕ):ℕ) = t.succ from rfl]
  simp only [dite_eq_left l]
  rfl

omit [Nonempty J] in
theorem walk_wipe (t) (x : Draw n J) (y : Toss n) :
    walk g t x (wipe t y) = walk g t x y := by
  suffices ∀ u, t ≤ u → walk g t x (wipe u y) = walk g t x y from this _ le_rfl
  standardize
  intro u l
  induction t with
  | zero => rfl
  | succ t ih => simp only; rw [ih (by omega)]; simp [show t < u from l]

theorem walk_mean [Testable (Toss n)] {t} (l : t < n) (x : Draw n J) (i : I)
    (f : I → G.R) (lf : Legal f := by legal) :
    ravg (fun y => f (walk g (t+1) x y i)) =
    (ravg (fun y => f (walk g t x y i)) +
      ravg (fun y => f (walk g t x y (g (peek t x) i)))) / 2 := by
  simp only [walk_succ g l]
  rw [refresh l (fun y b => f ((walk g t x y *
    (if b = std false then 1 else g (peek t x))) i)) (by simp [walk_wipe])]
  focus_sum; intro y
  have a : (std true : Bit) ≠ std false := by standardize; decide
  rw [ravg_bit _]
  simp [a]

/-- Walk net. -/
def power [Testable (Route n J)] : Net I (Route n J) :=
  (show Legal (fun z : Route n J => walk g n (ifst z) (isnd z)) from by legal).internal.choose

omit [Nonempty J] in
theorem power_eq [Testable (Route n J)] (z : Route n J) :
    power g z = walk g n (ifst z) (isnd z) :=
  congrFun (show Legal (fun z : Route n J => walk g n (ifst z) (isnd z)) from by legal
    ).internal.choose_spec.symm z

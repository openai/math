module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Signature

/-!
# Numerals

Special syntax node so we can transfer numerals efficiently.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

namespace Core

open Filter Trace

universe u

-- Internal implementation. The API uses Nat.cast.

def start (w : World) : (simple w ℕ).T :=
  operation w emp (fun v _ => simple v ℕ) (fun _ => (0 : ℕ))
    (fun _ _ => simple_ne ℕ inferInstance _) ()

def step (w : World) : (simple w ℕ).T → (simple w ℕ).T :=
  operation w (fun v => simple v ℕ) (fun v _ => simple v ℕ)
    Nat.succ (fun _ _ => simple_ne ℕ inferInstance _)

/-- Numerals. Special transfer node when n a literal. -/
def num : ∀ w, ℕ → (simple w ℕ).T
  | .std => fun n => n
  | .small m h =>
    let w := World.small m h
    Nat.rec (motive := fun _ => _) (start w) (fun _ => step w)

theorem num_zero (w : World) : num w 0 = start w := by cases w <;> rfl
theorem num_succ (w : World) (n : ℕ) : num w (n+1) = step w (num w n) := by cases w <;> rfl

theorem num_ok (Γ : Ctx.{u}) (hc : HasCtx Γ) (n : ℕ) :
    HasVal Γ (fun w _ => simple w ℕ) (fun w _ => num w n) := by
  induction n with
  | zero =>
    simp only [num_zero,start]
    exact operation_ok Γ hc _ (fun v _ => simple v ℕ) _ _ _ (HasVal.unit Γ) (simple_ok Γ ℕ)
  | succ n ih =>
    simp only [num_succ,step]
    exact operation_ok Γ hc _ (fun v _ => simple v ℕ) _ _ _ ih (simple_ok Γ ℕ)

def pos (w : World) : (simple w ℕ).T → (simple w ℤ).T :=
  operation w (fun v => simple v ℕ) (fun v _ => simple v ℤ)
    (fun n : ℕ => (n : ℤ)) (fun _ _ => simple_ne ℤ inferInstance _)

def neg (w : World) : (simple w ℕ).T → (simple w ℤ).T :=
  operation w (fun v => simple v ℕ) (fun v _ => simple v ℤ)
    Int.negSucc (fun _ _ => simple_ne ℤ inferInstance _)

def znum : ∀ w, ℤ → (simple w ℤ).T
  | .std => fun z => z
  | .small m h =>
    let w := World.small m h
    fun
    | .ofNat n => pos w (num w n)
    | .negSucc n => neg w (num w n)

theorem znum_pos (w : World) (n : ℕ) : znum w n = pos w (num w n) := by
  cases w <;> rfl

theorem znum_neg (w : World) (n : ℕ) : znum w (Int.negSucc n) = neg w (num w n) := by
  cases w <;> rfl

theorem znum_ok (Γ : Ctx.{u}) (hc : HasCtx Γ) (z : ℤ) :
    HasVal Γ (fun w _ => simple w ℤ) (fun w _ => znum w z) := by
  cases z with
  | ofNat n =>
    change HasVal _ _ (fun w _ => znum w (n : ℤ))
    simp only [znum_pos,pos]
    exact operation_ok Γ hc _ (fun v _ => simple v ℤ) _ _ _ (num_ok Γ hc n) (simple_ok Γ ℤ)
  | negSucc n =>
    simp only [znum_neg,neg]
    exact operation_ok Γ hc _ (fun v _ => simple v ℤ) _ _ _ (num_ok Γ hc n) (simple_ok Γ ℤ)

end Core
end OAI.AlgebraicGeometry.ZilberPink.Nonstandard

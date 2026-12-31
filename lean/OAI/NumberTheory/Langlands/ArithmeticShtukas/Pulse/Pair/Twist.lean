module

public import OAI.ArithmeticGeometry.Langlands.AinfBrackets
public import OAI.NumberTheory.Langlands.PlaceTower.Lens

/-! Effect of a shifted theta on lens constants. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair

open ArithmeticGeometry.Langlands

variable {E : GField}

open _root_.OAI.NumberTheory.Langlands.Witt
variable {p : Nat.Primes} {T : PlaceTower} {v : AbovePrime E p}

local notation "Q" => ℚ_[p.val]
local notation "A" => AinfC p.val
local notation "Ω" => Cp p.val
local notation "W" => AinfQ p.val Ω

def turn (n : ℤ) : W →+* Ω :=
  (Ainf.thetaQ p.val Ω).comp (Laurent.frob ^ n).toRingHom

private lemma orb (x : W) (f : ℤ → W) (h : x = f 0)
    (s : ∀ n, Laurent.frob (f n) = f (n + 1)) (n : ℤ) :
    turn n x = Ainf.thetaQ p.val Ω (f n) := by
  have succ k : (Laurent.frob ^ (k + 1 : ℤ)) x =
      Laurent.frob ((Laurent.frob ^ k) x) := by
    rw [add_comm, zpow_add, zpow_one]; rfl
  refine congrArg (Ainf.thetaQ p.val Ω) (show (Laurent.frob ^ n) x = f n from ?_)
  induction n using Int.induction_on with
  | zero => rw [zpow_zero]; exact h
  | succ n ih => rw [succ, ih, s]
  | pred n ih =>
    apply Laurent.frob.injective
    rwa [← succ, s, sub_add_cancel]

lemma turn_rat (n : ℤ) (x : Q) :
    turn n (algebraMap Q W x) = algebraMap Q Ω x := by
  rw [orb _ (fun _ => algebraMap Q W x) rfl (fun _ => Laurent.frob_algebraMap x),
    Ainf.thetaQ_algebraMap]

def test (n : ℤ) : A →+* unitBall Ω :=
  (Ainf.theta p.val Ω).comp (boxPhi p.val n).toRingHom

lemma turn_of (n : ℤ) (x : A) :
    turn n (Laurent.of x) = test n x := by
  let f (m : ℤ) : W := Laurent.of (boxPhi p.val m x)
  refine (orb _ f ?_ ?_ n).trans (Ainf.thetaQ_of _)
  · unfold f; rw [boxPhi_zero]; rfl
  · intro m
    unfold f
    rw [laurent_frob_of, add_comm, boxPhi_add_apply, boxPhi_eq _ 1, zpow_one]

def up (l : T.Lens E v) : v.val.Comp →ₐ[Q] W :=
  (CpUnram.toAinfQ p.val).comp l.nr

lemma turn_up (l : T.Lens E v) (n : ℤ) (x : E) :
    turn n (up l (algebraMap _ _ x)) =
      algebraMap _ Ω (T.cast E v ((v.val.arFrob ℚ ^ n) x)) := by
  let f (m : ℤ) := up l (algebraMap _ _ ((v.val.arFrob ℚ ^ m) x))
  refine (orb _ f ?_ ?_ n).trans (l.theta _)
  · unfold f; rw [zpow_zero]; rfl
  · intro m
    unfold f
    simp only [up, AlgHom.comp_apply, ← CpUnram.toAinfQ_frob, l.frob]
    rw [add_comm, zpow_add, zpow_one]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair

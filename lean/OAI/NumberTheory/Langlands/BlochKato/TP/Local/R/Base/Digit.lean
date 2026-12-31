module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Contact
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Action

/-!
# Passing from higher coefficients to residue
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}



abbrev higher (e) (m t d) : B.H a e m t d →ₗ[B.E.R] B.H a e (m+1) t d :=
  B.coeff a e t d (digit.up p m 1)

abbrev lower (e) (m t d) : B.H a e (m+1) t d →ₗ[B.E.R] B.H a e 1 t d :=
  B.coeff a e t d (digit.down p (Nat.succ_pos m))

lemma digit_ses (he : Fray e) (m) (ht : 0 ≤ t) (hd : B.Hot a d) :
    SES (B.higher a e m t d) (B.lower a e m t d) :=
  let w := B.vertical.slot_ses _ _ (digit.up_injective p m 1)
    (digit.exact p m 1) (digit.down_surjective p _) (B.reg a he 1 ht) d
  (Short.ofSES w).ses_cycles 0 (B.warm a he m ht hd _ (by norm_num))

lemma kill (n s d) : p^n • (1 : End ((B.F n).slot s d)) = 0 := by
  let u := AddMonoidHom.id (digit p n)
  have : p^n • u = 0 := by
    ext x
    change p^n • x = 0
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have h := B.S.spools.slot_nsmul (M:=digit p n) (N:=digit p n) (p^n) u s d
  rw [this, Spools.slot_zero, show u = AddMonoidHom.id (digit p n) from rfl, Spools.slot_id] at h
  exact h.symm

lemma kill_op (n t d) :
    (p : Module.End B.E.R (B.H a e n t d))^n = 0 := by
  have h := congrArg (End.cyclesRing _ 0) (B.kill n (B.cuts a e t) d)
  rwa [map_nsmul,map_one,map_zero,nsmul_eq_mul,mul_one,Nat.cast_pow] at h

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

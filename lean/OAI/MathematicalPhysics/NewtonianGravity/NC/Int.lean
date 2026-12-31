module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter

variable {α : Type*} {m : Mode} {C : Ctx α}
variable {x y : α → ℤ} {u v : α → ℕ}

namespace Runs

/-! ## Signed encoding -/

@[nc] theorem intNatCast (hu : Runs m C u) : Runs m C (fun a => (u a : ℤ)) :=
  hu.double

@[nc] theorem intOfNat (hu : Runs m C u) : Runs m C (fun a => Int.ofNat (u a)) :=
  hu.intNatCast

@[nc] theorem intNegSucc (hu : Runs m C u) : Runs m C (fun a => Int.negSucc (u a)) :=
  hu.double.succ

/-- Compute on an integer by handling the two constructor cases separately. -/
theorem intCases {β : Type*} [Encode β] (hx : Runs m C x) (f : α → ℤ → β)
    (hp : ∀ u : α → ℕ, Runs m C u → Runs m C (fun a => f a (Int.ofNat (u a))))
    (hn : ∀ u : α → ℕ, Runs m C u → Runs m C (fun a => f a (Int.negSucc (u a)))) :
    Runs m C (fun a => f a (x a)) := by
  have h := hx.encode
  refine ((h.mod_two.eq (const 0)).ite (hp _ h.div_two) (hn _ h.div_two)).congr
    (Eventually.of_forall fun a => ?_)
  cases x a with
  | ofNat n =>
    rw [show code (Int.ofNat n) = 2*n from rfl, ite_eq_left (by omega), show 2*n/2 = n by omega]
  | negSucc n =>
    rw [code_int_negSucc, ite_eq_right (by omega), show (2*n+1)/2 = n by omega]

@[nc] theorem intToNat (hx : Runs m C x) : Runs m C (fun a => (x a).toNat) :=
  hx.intCases (fun _ z => z.toNat) (fun _ => id) (fun _ _ => const 0)

@[nc] theorem intNatAbs (hx : Runs m C x) : Runs m C (fun a => (x a).natAbs) :=
  hx.intCases (fun _ z => z.natAbs) (fun _ => id) (fun _ hu => hu.succ)

@[nc] theorem intNegOfNat (hu : Runs m C u) : Runs m C (fun a => Int.negOfNat (u a)) := by
  refine ((hu.eq (const 0)).ite (const 0) hu.pred.intNegSucc).congr
    (Eventually.of_forall fun a => ?_)
  cases u a <;> rfl

@[nc] theorem intSubNatNat (hu : Runs m C u) (hv : Runs m C v) :
    Runs m C (fun a => Int.subNatNat (u a) (v a)) := by
  refine (((hv.sub hu).eq (const 0)).ite (hu.sub hv).intOfNat
    (hv.sub hu).pred.intNegSucc).congr (Eventually.of_forall fun a => ?_)
  unfold Int.subNatNat
  cases v a - u a <;> rfl

/-! ## Addition and order -/

@[nc] theorem intNeg (hx : Runs m C x) : Runs m C (fun a => -x a) :=
  hx.intCases (fun _ z => -z) (fun _ hu => hu.intNegOfNat) (fun _ hu => hu.succ.intOfNat)

@[nc] theorem intAdd (hx : Runs m C x) (hy : Runs m C y) : Runs m C (fun a => x a + y a) := by
  apply hx.intCases (fun a z => z + y a)
  · intro u hu
    apply hy.intCases (fun a z => Int.ofNat (u a) + z)
    · exact fun _ hv => (hu.add hv).intOfNat
    · exact fun _ hv => hu.intSubNatNat hv.succ
  · intro u hu
    apply hy.intCases (fun a z => Int.negSucc (u a) + z)
    · exact fun _ hv => hv.intSubNatNat hu.succ
    · exact fun _ hv => (hu.add hv).succ.intNegSucc

@[nc] theorem intSub (hx : Runs m C x) (hy : Runs m C y) : Runs m C (fun a => x a - y a) :=
  hx.intAdd hy.intNeg

@[nc] theorem intLE (hx : Runs m C x) (hy : Runs m C y) : Runs m C (fun a => x a ≤ y a) :=
  ((hx.intSub hy).intToNat.eq (const 0)).iff_congr
    (Eventually.of_forall fun _ => Int.toNat_eq_zero.trans sub_nonpos)

@[nc] theorem intLT (hx : Runs m C x) (hy : Runs m C y) : Runs m C (fun a => x a < y a) :=
  (hy.intLE hx).not.iff_congr (Eventually.of_forall fun _ => not_le)

@[nc] theorem intGE (hx : Runs m C x) (hy : Runs m C y) : Runs m C (fun a => x a ≥ y a) :=
  hy.intLE hx

@[nc] theorem intGT (hx : Runs m C x) (hy : Runs m C y) : Runs m C (fun a => x a > y a) :=
  hy.intLT hx

@[nc] theorem intMin (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => min (x a) (y a)) :=
  (hx.intLE hy).ite hx hy

@[nc] theorem intMax (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => max (x a) (y a)) :=
  (hx.intLE hy).ite hy hx

@[nc] theorem intAbs (hx : Runs m C x) : Runs m C (fun a => |x a|) :=
  hx.intMax hx.intNeg

@[nc] theorem intSign (hx : Runs m C x) : Runs m C (fun a => (x a).sign) := by
  apply hx.intCases (fun _ z => z.sign)
  · intro u hu
    refine ((hu.eq (const 0)).ite (const 0) (const (1 : ℤ))).congr
      (Eventually.of_forall fun a => ?_)
    cases u a <;> rfl
  · exact fun _ _ => const (-1)

/-! ## Multiplication and division -/

@[nc] theorem intMul (hx : Runs m C x) (hy : Runs m C y) : Runs m C (fun a => x a * y a) := by
  apply hx.intCases (fun a z => z * y a)
  · intro u hu
    apply hy.intCases (fun a z => Int.ofNat (u a) * z)
    · exact fun _ hv => (hu.mul hv).intOfNat
    · exact fun _ hv => (hu.mul hv.succ).intNegOfNat
  · intro u hu
    apply hy.intCases (fun a z => Int.negSucc (u a) * z)
    · exact fun _ hv => (hu.succ.mul hv).intNegOfNat
    · exact fun _ hv => (hu.succ.mul hv.succ).intOfNat

@[nc] theorem intDiv (hx : Runs m C x) (hy : Runs m C y) : Runs m C (fun a => x a / y a) := by
  apply hx.intCases (fun a z => z / y a)
  · intro u hu
    apply hy.intCases (fun a z => Int.ofNat (u a) / z)
    · exact fun _ hv => (hu.div hv).intOfNat
    · exact fun _ hv => (hu.div hv.succ).intNegOfNat
  · intro u hu
    apply hy.intCases (fun a z => Int.negSucc (u a) / z)
    · intro v hv
      refine ((hv.eq (const 0)).ite (const 0) (hu.div hv).intNegSucc).congr
        (Eventually.of_forall fun a => ?_)
      cases v a <;> rfl
    · exact fun _ hv => (hu.div hv.succ).succ.intOfNat

@[nc] theorem intMod (hx : Runs m C x) (hy : Runs m C y) : Runs m C (fun a => x a % y a) :=
  (hx.intSub (hy.intMul (hx.intDiv hy))).congr
    (Eventually.of_forall fun _ => (Int.emod_def _ _).symm)

@[nc] theorem intDvd (hx : Runs m C x) (hy : Runs m C y) : Runs m C (fun a => x a ∣ y a) :=
  ((hy.intMod hx).eq (const 0)).iff_congr
    (Eventually.of_forall fun _ => Int.dvd_iff_emod_eq_zero.symm)

end Runs

/-! ## Sums and products -/

theorem natAbs_size_le (x : ℤ) : x.natAbs.size ≤ (code x).size :=
  Nat.size_le_size (natAbs_le_code _)

theorem size_code_int_add (x y : ℤ) :
    (code (x+y)).size ≤ max (code x).size (code y).size + 2 :=
  (size_code_int _).trans (Nat.succ_le_succ <|
    (Nat.size_le_size (Int.natAbs_add_le _ _)).trans <| (size_add _ _).trans <|
      Nat.succ_le_succ <| max_le_max (natAbs_size_le _) (natAbs_size_le _))

theorem size_code_int_mul (x y : ℤ) :
    (code (x*y)).size ≤ (code x).size + (code y).size + 1 := by
  apply (size_code_int _).trans
  rw [Int.natAbs_mul]
  exact Nat.succ_le_succ <| (size_mul _ _).trans
    (Nat.add_le_add (natAbs_size_le _) (natAbs_size_le _))

theorem linearSize_add_int : LinearSize (fun x y : ℤ => x + y) :=
  ⟨2, fun x y => (size_code_int_add x y).trans (by omega)⟩

theorem linearSize_mul_int : LinearSize (fun x y : ℤ => x * y) :=
  ⟨2, fun x y => (size_code_int_mul x y).trans (by omega)⟩

namespace Runs

variable {len : α → ℕ} {f : α → ℕ → ℤ}

@[nc] theorem sum_int (hl : Runs m C len) (bl : C.Poly len) (hf : Each m C len f) :
    Runs m C (fun a => ∑ i ∈ Finset.range (len a), f a i) :=
  hl.sum_range bl hf intAdd linearSize_add_int

@[nc] theorem prod_int (hl : Runs m C len) (bl : C.Poly len) (hf : Each m C len f) :
    Runs m C (fun a => ∏ i ∈ Finset.range (len a), f a i) :=
  hl.prod_range bl hf intMul linearSize_mul_int

@[nc] theorem intPow (hx : Runs m C x) (hu : Runs m C u) (bu : C.Poly u) :
    Runs m C (fun a => x a ^ u a) := by
  simpa only [Finset.prod_const, Finset.card_range] using
    hu.prod_int bu (f := fun a _ => x a) (fun e _ _ _ => hx.lift e)

end Runs
end OAI.MathematicalPhysics.NewtonianGravity.NC

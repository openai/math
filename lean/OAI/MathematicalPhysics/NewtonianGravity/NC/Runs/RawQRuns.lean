module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.RawQ
public import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonCore
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridges
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int

/-! # Computational closure for the unreduced-fraction encoding -/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC.Runs

variable {α : Type*} {m : Mode} {C : Ctx α}
variable {x y : α → RawQ} {i : α → ℤ} {n : α → ℕ}

theorem raw_pair_iff :
    Runs m C x ↔ Runs m C (fun a => ((x a).num, (x a).den)) :=
  Iff.rfl

theorem raw (hn : Runs m C (fun a => (x a).num)) (hd : Runs m C (fun a => (x a).den)) :
    Runs m C x := by
  rw [raw_pair_iff]
  nc

@[nc]
theorem rawMk (hi : Runs m C i) (hn : Runs m C n) (h : ∀ a, 0 < n a) :
    Runs m C (fun a => RawQ.mk (i a) (n a) (h a)) :=
  .raw hi hn

@[nc]
theorem rawNum (hx : Runs m C x) : Runs m C (fun a => (x a).num) :=
  (raw_pair_iff.mp hx).fst

@[nc]
theorem rawDen (hx : Runs m C x) : Runs m C (fun a => (x a).den) :=
  (raw_pair_iff.mp hx).snd

@[nc]
theorem rawHeight (hx : Runs m C x) : Runs m C (fun a => (x a).height) := by
  unfold RawQ.height
  nc

@[nc]
theorem rawIntCast (hi : Runs m C i) :
    Runs m C (fun a => (i a : RawQ)) := by
  exact .raw hi (.const 1)

@[nc]
theorem rawNatCast (hn : Runs m C n) :
    Runs m C (fun a => (n a : RawQ)) := by
  change Runs _ _ (fun a => ((n a : ℤ) : RawQ))
  nc

@[nc]
theorem rawNeg (hx : Runs m C x) :
    Runs m C (fun a => -(x a)) := by
  apply raw
  · simp only [RawQ.num_neg]
    nc
  · simp only [RawQ.den_neg]
    nc

@[nc]
theorem rawAdd (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a + y a) := by
  apply raw
  · simp only [RawQ.num_add]
    nc
  · simp only [RawQ.den_add]
    nc

@[nc]
theorem rawMul (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a * y a) := by
  apply raw
  · simp only [RawQ.num_mul]
    nc
  · simp only [RawQ.den_mul]
    nc

@[nc]
theorem rawSub (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a - y a) := by
  exact hx.rawAdd hy.rawNeg

@[nc]
theorem rawPow (hx : Runs m C x) (hn : Runs m C n) (hp : C.Poly n) :
    Runs m C (fun a => x a ^ n a) := by
  apply raw
  · simp only [RawQ.num_pow]
    nc
  · simp only [RawQ.den_pow]
    nc

@[nc]
theorem rawInv (hx : Runs m C x) :
    Runs m C (fun a => (x a)⁻¹) := by
  simp only [RawQ.inv_def]
  nc [hx.pull (Subtype.val : {a // ¬ (x a).num = 0} → α)]

@[nc]
theorem rawDiv (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a / y a) := by
  exact hx.rawMul hy.rawInv

@[nc]
theorem rawLE (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => (x a).toRat ≤ (y a).toRat) := by
  simp only [RawQ.toRat_le_toRat]
  nc

@[nc]
theorem rawLT (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => (x a).toRat < (y a).toRat) := by
  simp only [RawQ.toRat_lt_toRat]
  nc

@[nc]
theorem rawEq (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => (x a).toRat = (y a).toRat) := by
  simp only [RawQ.toRat_eq_toRat]
  nc

end OAI.MathematicalPhysics.NewtonianGravity.NC.Runs

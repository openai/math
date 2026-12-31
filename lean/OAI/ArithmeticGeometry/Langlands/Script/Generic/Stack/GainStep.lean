module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Stack
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Stack.CornerPower
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Primitive
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Stack.CornerRank
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Primitive layer rank gain
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {X Y Z B B' B'' : C}

namespace Stack

open CategoryTheory.Langlands

open Leg

variable [Abel C] [Measured C]

omit [Tensor C] in
theorem primitive_pow (p : Mor B B) (k : ℕ) :
    (len C).rk ((p^(k+1)).ker.incl ≫ₐ (p^k) ≫ₐ (p^(k+1)).range.proj) =
      (len C).rk (p^k) - 2*(len C).rk (p^(k+1)) + (len C).rk (p^(k+2)) := by
  have h := primitive (len C) (p^k) p
  rw [pow_next, show p ≫ₐ (p^k) = _ from (pow_succ p k).symm, pow_next] at h
  rw [h, two_mul, sub_add_eq_sub_sub]

open ED
open scoped Scalar

variable [Scalar C]

omit [Tensor C] in
private theorem rank_nsmul (k : ℕ) (f : Mor X Y) :
    (len C).rk f ≤ (len C).rk ((k+1) • f) := by
  have hk : (((k+1 : ℕ) : K0)) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have h := inv_smul_smul₀ hk f
  rw [Nat.cast_smul_eq_nsmul, Scalar.smul_mor] at h
  exact le_trans (congrArg (len C).rk h).ge ((len C).rk_seq_le_left ..)

omit [Tensor C] [Abel C] [Measured C] [Scalar C] in
private theorem seq_nsmul (n : ℕ) (a : Mor X Y) (b : Mor Y Z) :
    a ≫ₐ (n • b) = n • (a ≫ₐ b) := by
  induction n with
  | zero => simp
  | succ _ ih => rw [succ_nsmul, succ_nsmul, Mor.seq_add, ih]

variable [TensorMeasured C] {D : C}

private theorem gain
    (p : Mor B B) (k : ℕ) (a : Leg B X Y) (b : Leg B Y D) (m : Mor X D)
    (ha : X ◁ₐ p ≫ₐ a = a ≫ₐ Y ◁ₐ p)
    (hb : Y ◁ₐ (p^(k+1)) ≫ₐ b = b ≫ₐ D ◁ₐ (p^(k+1)))
    (hm : a ≫ₐ b = m ▷ₐ B) :
    (len C (bip X Y)) * (len C).rk (p^(k+1)) +
        (len C).rk m * ((len C).rk (p^k) - 2*(len C).rk (p^(k+1)) + (len C).rk (p^(k+2))) ≤
      (len C).rk ((bip X Y ◁ₐ p + rise a)^(k+1)) := by
  rw [power _ _ ha, ← primitive_pow, ← rk_tensor_map]
  let q := p^(k+1)
  have hu : (X ◁ₐ q.ker.incl) ≫ₐ X ◁ₐ q = 0 := by
    rw [← wl_seq, Mor.le_ker_iff.mp le_rfl]; simp
  have hv : Y ◁ₐ q ≫ₐ b ≫ₐ D ◁ₐ q.range.proj = 0 := by
    rw [← Mor.seq_assoc, hb, Mor.seq_assoc, ← wl_seq]
    rw [show q ≫ₐ q.range.proj = 0 from
      Mor.range_le_ker_iff.mp (by rw [Sb.ker_proj])]
    simp
  refine le_trans (add_le_add le_rfl ?_) (corner_rank q _ _ _ hu hv)
  rw [nsmul_seq, seq_nsmul, Mor.seq_assoc, ← Mor.seq_assoc a, hm]
  simp only [tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]
  exact rank_nsmul _ _

variable [TensorScalar C] {R : Type} [CommRing R] [Algebra K0 R]
variable {r : Rep R B}

/-- A central move with pure recovery. -/
def Bounce (r : Rep R B) (a : Leg B X Y) (m : Mor X D) : Prop :=
  r.Central a ∧ ∃ b : Leg B Y D, r.Central b ∧ a ≫ₐ b = m ▷ₐ B

theorem gain_step {a : Leg B X Y} {m : Mor X D} (bounce : Bounce r a m)
    (p : Leg B Z Z) (hp : r.Own p) (k : ℕ) :
    (len C (bip X Y)) * (len C).rk (p^(k+1)) +
        (len C).rk m * ((len C).rk (p^k) - 2*(len C).rk (p^(k+1)) + (len C).rk (p^(k+2))) ≤
      (len C).rk ((step a p)^(k+1)) := by
  obtain ⟨ha,b,hb,hm⟩ := bounce
  have hpow : r.Own (p^(k+1)) :=
    fun u => ((show Commute p (r.left Z u) from hp u).pow_left _).eq
  rw [step, pack_power, pack, (len C).rk_epic_seq (IsoA.hom_epic _),
    (len C).rk_seq_monic _ (IsoA.inv_monic _)]
  exact gain p k (slide Z a) (slide Z b) m (ha.swap p hp) (hb.swap _ hpow)
    (by rw [← slide_seq, hm, slide_pure])

end Stack

end OAI.ArithmeticGeometry.Langlands.Script.Generic

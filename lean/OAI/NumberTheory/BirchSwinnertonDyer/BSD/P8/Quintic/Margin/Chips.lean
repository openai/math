module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.MarginsPrior
import OAI.NumberTheory.BirchSwinnertonDyer.ModLev
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ShortExact

/-!
# Four binary chips

Once we have exhaustion, the injection from B modulo two into
Sha(A) identifies it with the four binary chips in our code.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin

open BSDSpec.Quintic BSDSpec.Quintic.Margins
open Common CategoryTheory Wheel

attribute [local instance] quad field

open BSDSpec.Abelian in
attribute [local instance_reducible] Common.Weil.BC Common.Weil.BC.left Common.Weil.BC.right Common.Weil.BC.map RingPushout.desc
  Points.WR.Tensor Points.WR.left Points.WR.right Points.WR.desc

open P6.Three89 (F1 R)
open Opening hiding L

attribute [local instance] Opening.field

public abbrev A := Opening.A

lemma sequence_exact : GS.SmoothExact left.k turns.aug :=
  turns.absolute.tr_exact.of_iso left.lift.symm (.refl _) (.refl _)
    (by simp [Twist.k]) rfl

def τ₂ : B.pts ℚ →+ A.Sha :=
  sequence_exact.boundary.codRestrict _ fun z =>
    (sequence_exact.boundary_mem_sha z).mpr fun v => places v _

lemma τ₂_zero (z) : τ₂ z = 0 ↔ ∃ w, (2:ℕ) • w = z := by
  refine Subtype.ext_iff.trans ((sequence_exact.exact_boundary_left z).trans
    ((Twist.trace_iff surj z).trans (exists_congr fun w => ?_)))
  rw [two_smul,eq_comm]

lemma τ₂_two (z) : (2:ℕ) • τ₂ z = 0 := by rw [← map_nsmul,τ₂_zero]; exact ⟨_,rfl⟩

lemma τ₂_pay (a) : τ₂ (pay a) = setup.visible (0,a) :=
  Subtype.ext ((sequence_exact.boundary_eq_mk_iff _ (setup.z (0,a))).mpr
    ⟨_,Twist.aug_wind p (pay a), B_delta a⟩)

lemma no_two (empty : ∀ a : A.pts ℚ, a = 0) (x : B.pts ℚ) (hx : (2:ℕ) • x = 0) :
    x = 0 := by
  obtain ⟨a,ha⟩ := ((D.left.kernel _ (algebraMap ℚ ℚ)).2 (turns.diag.onPts ℚ x)).mp
    ((Twist.trace_diag x).trans ((two_smul ℕ x).symm.trans hx))
  rw [empty a,map_zero] at ha
  apply B.extend_injective ℚ L
  rw [← evalPts_diag B key lamp x, ←ha,map_zero,map_zero]

abbrev Chips := Modn 2 (B.pts ℚ)
def pack : Chips →+ A.Sha := Modn.lift 2 τ₂ τ₂_two

lemma pack_inj : Function.Injective pack := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨z,rfl⟩ := Modn.mk_surjective 2 x
  rw [Modn.mk_eq_zero]
  exact (τ₂_zero z).mp

def decode (i : Fiber.Bits) : Chips := Modn.mk 2 (pay (Fiber.Binary.expand i))

lemma read (i) : pack (decode i) = setup.showClass (0,i) :=
  (τ₂_pay _).trans (by
    rw [← setup.showClass_label]
    simp [Fiber.label,Fiber.Binary.reduce_expand])

variable (all : Function.Surjective setup.visible)

include all

lemma reach (x : A.Sha) (h : (2:ℕ) • x = 0) : ∃ i, pack (decode i) = x := by
  obtain ⟨d,hd⟩ := all x
  rw [← setup.showClass_label] at hd
  generalize Fiber.label d = k at hd
  obtain ⟨a,i⟩ := k
  have e : (2:ℕ) • (a,i) = 0 := setup.showClass_injective (by rw [map_nsmul,hd,h,map_zero])
  obtain rfl : a = 0 := (by decide : ∀ a : Five, (2:ℕ) • a = 0 → a = 0) a (congrArg Prod.fst e)
  exact ⟨_, (read i).trans hd⟩

lemma decode_bijective : Function.Bijective decode := by
  constructor
  · intro a b h
    have := congrArg pack h
    rw [read,read] at this
    exact congrArg Prod.snd (setup.showClass_injective this)
  · intro x
    obtain ⟨z,rfl⟩ := Modn.mk_surjective 2 x
    obtain ⟨i,h⟩ := reach all _ (τ₂_two z)
    exact ⟨i, pack_inj h⟩

public lemma four (empty : ∀ a : A.pts ℚ, a = 0) : B.rank = 4 := by
  have := B.mordellWeil
  refine (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective ?_
  exact (Modn.card_of_no_torsion 2 (no_two empty)).symm.trans
    ((Nat.card_congr (Equiv.ofBijective _ (decode_bijective all)).symm).trans Fiber.Binary.card)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin

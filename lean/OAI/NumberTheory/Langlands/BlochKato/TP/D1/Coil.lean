module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Coffee
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Gimbal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Reprice

/-!
# Rebalancing the return fee
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio ENV Filter Function
open Real (log exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Point}
variable {p : ℕ} [Fact p.Prime] {X : Warp E.R (Paint K)} {T : ENV.Staff X Unit}
    {L : Shader p Unit} (O : Coat L T)

variable {O} {S : Finset (Place ℚ)} {k : ℝ}
variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {q : Floor K}
local notation "today" => (Day.mk (K := K) (E := E) p X T)

open Fabric

namespace Coffee
variable (o : Coffee O q S k)
include o

lemma spin_grant (f : Flint K) {a c} (h : Hop f a c)
    {x y} (n : x ≠ y) {r} (big : transferFee S (k*4) * 2 ≤ r) :
    (((today).bulb y a).F 1).Grants {f.mark x y} (toll K S x (r*c) - toll K S y (k*f.spin c * 2)) := by
  rw [← f.flipMark,show k*f.spin c * 2 = k*4*(exp f.h*c) by unfold Flint.spin; ring]
  refine (o.silk y h.source 1).grantsStampY ((o.bulb y h.source).woven 1).toLoom n.symm
    (f.sash.mono h.high.le).flip S (by linarith [o.pos]) ?_
  rw [← mul_assoc (exp _),← Real.exp_add,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ?_ (transferFee_nonneg ..)).trans big) h.pos.le
  rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
  linarith [f.sash.short]

lemma toll_float (f : Flint K) {x y} (n : x ≠ y) (z) {a} (p : 0 ≤ a) (t) (v) (nv : 0 ≤ v) (m) :
    (((today).bulb z a).F m).Floating {f.mark x y} (toll K S t v) :=
  (((o.bulb z p).weft m).monic (.mark_seam n (mark_nonneg.mp (toll_nn t nv))
    f.sash.nonneg f.sash.compact)).floating

end Coffee

lemma round_free {R P : Type} [Ring R] [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    {A B : Fabric R P} {J} {r s} (f : A.Op B J 0) (g : B.Op A J r) (nn : 0 ≤ r)
    (left : g.putR f = (Op.id _ _).pay nn)
    (right : f.putL g = (Op.id _ _).pay nn)
    (le : r ≤ s) :
    Round f (g.pay le) := by
  constructor
  · intro u i j
    have su : s ≤ u := (zero_add _).symm.le.trans i
    have e := congrArg (fun a => Op.pay a (le.trans su)) left
    simpa [Op.putR,Op.pay_comp] using e
  · intro u i j
    have su : s ≤ u := (add_zero _).symm.le.trans i
    have e := congrArg (fun a => Op.pay a (le.trans su)) right
    simpa [Op.putL,Op.comp_pay] using e

end OAI.NumberTheory.Langlands.BlochKato.TP.D1

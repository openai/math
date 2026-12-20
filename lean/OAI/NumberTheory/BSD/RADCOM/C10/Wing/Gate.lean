module

public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Mark
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Transit
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Critical
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenSheet

/-!
# Rank transfer through an installation

Pins P, additional list R, installation obtaining Q; a joint pin
exit, with which we'll transfer arbitrary constraints before
installation into constraints upstairs. The formula can be evaluated
at different covariance pairs with different conversion factors.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Wing
open Sheet Term

variable {I : Type} [Fintype I]

structure Gate (s : Kit) (P R Q : Pins I) where
  t : PinSplit P R Q
  α : R.J ↪ ℕ
  W : s.N.Ob
  p : s.N.Arr
  on : p :ₒ s.plate R (pinTint α) ⟶ W

namespace Gate

variable {s : Kit} {P R Q : Pins I}
  (g : Gate s P R Q) {A B C Y : s.N.Ob} {X : HMat I}

abbrev up (U : Term s P A) : Term s Q A := U.lift g.t.left

/-- Given constraint U within V downstairs, impose it upstairs on
the lifted V by the exit test. -/
def carry (V U : Term s P A) : Term s Q A :=
  g.up V ⊓ g.t.promote g.α
    ((U.lamp g.W).comap _ (g.p * A.id))

abbrev ker (M : Term s Q A) : Term s Q A :=
  M.ker g.t g.α g.p

def rate (X : HMat I) : ℝ :=
  g.W.rk / (R.res X).det ^ s.a

theorem carry_le (V U : Term s P A) : g.carry V U ≤ g.up V :=
  inf_le_left

variable [s.Law]

theorem up_le_carry {V U : Term s P A} (h : U ≤ V) :
    g.up U ≤ g.carry V U := by
  rw [← demote_le_demote_iff g.t g.α, carry, demote_inf_promote]
  refine le_inf (demote_mono _ _ (lift_mono h _)) ?_
  rw [← map_le_iff_le_comap]
  exact exit_lift_le g.t g.α U g.on

theorem carry_mono (V : Term s P A) {U U' : Term s P A} (h : U ≤ U') :
    g.carry V U ≤ g.carry V U' := by
  rw [← demote_le_demote_iff g.t g.α, carry, carry, demote_inf_promote,
    demote_inf_promote]
  exact inf_le_inf le_rfl (comap_mono (lamp_mono h _) _ _)

variable (hx : P.Legal X) (hr : (R.res X).PosDef)
include hx hr

local notation "X'" => R.after X

private theorem demoteKer (M : Term s Q A) :
    ((M.demote g.t g.α).lost (g.W * A) (g.p * A.id)).rk X =
      (R.res X).det ^ s.a * (g.ker M).rk X' := by
  rw [← g.on.tgt, ← rk_demote g.t g.α (M.ker g.t g.α g.p) hx hr, demote_ker]
  rfl

theorem carry_upper (V U : Term s P A) :
    (g.carry V U).rk X' ≤ g.rate X * U.rk X + (g.ker (g.up V)).rk X' := by
  have pos := pow_pos hr.det_pos s.a
  apply le_of_mul_le_mul_left _ pos
  rw [← rk_demote g.t g.α _ hx hr, carry, demote_inf_promote]
  apply (rk_inf_comap_upper hx ..).trans
  rw [rk_lamp hx, g.demoteKer hx hr, mul_add, ← mul_assoc, rate,
    mul_div_cancel₀ _ pos.ne']

theorem carry_lower {V U : Term s P A} (h : U ≤ V) :
    (g.up V).rk X' - g.rate X * (V.rk X - U.rk X) ≤ (g.carry V U).rk X' := by
  have pos := pow_pos hr.det_pos s.a
  apply le_of_mul_le_mul_left _ pos
  rw [← rk_demote g.t g.α _ hx hr, carry, demote_inf_promote]
  refine le_trans ?_ (rk_inf_comap_lower hx (exit_lift_le g.t g.α V g.on) (lamp_mono h _))
  rw [rk_demote g.t g.α _ hx hr, rk_lamp hx, rk_lamp hx, ← mul_sub, mul_sub,
    ← mul_assoc, rate, mul_div_cancel₀ _ pos.ne']

theorem ker_lamp (M : Term s Q A) (Y : s.N.Ob) :
    (g.ker (M.lamp Y)).rk X' = Y.rk * (g.ker M).rk X' := by
  have e : ((M.lamp Y).exit g.t g.α g.W g.p).rk X =
      (M.exit g.t g.α g.W g.p).rk X * Y.rk := by
    rwₒ [lamp, exit_map _ _ _ (Ob.swap_on ..) g.on, rk_map_of_mono hx,
      exit_amp _ _ _ _ g.on, rk_cast, rk_amp hx]
  rw [rk_exit _ _ _ hx hr g.on.tgt, rk_exit _ _ _ hx hr g.on.tgt,
    rk_lamp (g.t.legal_after hx hr), mul_assoc] at e
  replace e := mul_left_cancel₀ (pow_pos hr.det_pos s.a).ne' e
  unfold ker
  linarith only [e]

end Gate

/-! ## Two-window transfer

Let U be input on Y and V an auxiliary section with long exit f to B
and short exit b to C (the two related only by sharing a source).

Carry upstairs the constraint that long exit of V is in cylinder U
(the mark). Define the transformation: take short exit of this carried
constraint, adjoin the lifted U cylinder.

Each transfer (estimate at each compatible pair X, X') costs at most
the rank errors recorded below. This uses one further witness: the
intersection U zip V upstairs already covers the U cylinder
in the short exit at negligible cost (when room V has the expected
rank and covariance split).
-/

namespace Gate
variable {s : Kit} {P R Q : Pins I} (g : Gate s P R Q)
  {A Y : s.N.Ob} (U : Term s P Y) (V : Term s P A)
  (B : s.N.Ob) (f : s.N.Arr) (C : s.N.Ob) (b : s.N.Arr)

def parcel : Term s Q (Y * A) :=
  g.carry (V.lamp Y) (U.mark V B f)

def transfer : Term s Q (Y * C) :=
  (g.parcel U V B f).map (Y * C) (Y.id * b) ⊔ (g.up U).amp C

theorem le_transfer : (g.up U).amp C ≤ g.transfer U V B f C b :=
  le_sup_right

variable [s.Law]

theorem transfer_mono {U U' : Term s P Y} (h : U ≤ U') :
    g.transfer U V B f C b ≤ g.transfer U' V B f C b :=
  sup_le_sup
    (map_mono (g.carry_mono _ (mark_mono h V B f)) _ _)
    (amp_mono (lift_mono h _) _)

variable {X : HMat I} (hx : P.Legal X) (hr : (R.res X).PosDef)
local notation "X'" => R.after X
include hx hr

theorem lower_transfer {C : s.N.Ob} {b : s.N.Arr} (hb : b :ₒ A ⟶ C) :
    Y.rk * (g.up V).rk X' -
      g.rate X * (Y.rk * V.rk X - (U.mark V B f).rk X) -
      Y.rk * ((g.up V).lost C b).rk X' ≤
    (g.transfer U V B f C b).rk X' := by
  have hx' := g.t.legal_after hx hr
  let M := g.parcel U V B f
  have lo : Y.rk * (g.up V).rk X' -
      g.rate X * (Y.rk * V.rk X - (U.mark V B f).rk X) ≤ M.rk X' := by
    rw [← rk_lamp hx', ← rk_lamp hx]
    exact g.carry_lower hx hr (mark_le U V B f)
  have le : M ≤ (g.up V).lamp Y := g.carry_le _ _
  rw [← rk_lost_lamp hx' _ hb]
  apply le_trans _ (rk_mono hx' le_sup_left)
  change _ ≤ (M.map _ _).rk _
  linarith only [lo, balance hx' M (Y * C) (Y.id * b),
    rk_mono hx' (lost_mono le (Y * C) (Y.id * b))]

omit hx hr in
private theorem aux {C : s.N.Ob} {M Z : Term s Q A} {L : Term s Q C}
    {b : s.N.Arr} (hx : Q.Legal X)
    (h : Z ≤ M) (hm : Z.map C b ≤ L) :
    (M.map C b ⊔ L).rk X ≤ M.rk X + (L.rk X - Z.rk X) := by
  have k := rk_mono hx (le_inf h (map_le_iff_le_comap.mp hm))
  rw [rk_inf_comap hx] at k
  linarith only [k, balance hx M C b, rk_val hx (M.map C b) L]

theorem upper_transfer {B C : s.N.Ob} {f b : s.N.Arr}
    (hf : f :ₒ A ⟶ B) (hb : b :ₒ A ⟶ C) :
    (g.transfer U V B f C b).rk X' ≤
      g.rate X * (U.mark V B f).rk X +
      Y.rk * (g.ker (g.up V)).rk X' +
      ((g.up U).rk X' * C.rk - ((g.up U).zip (g.up V)).rk X') := by
  have hx' := g.t.legal_after hx hr
  have z : (g.up U).zip (g.up V) ≤ g.parcel U V B f :=
    (lift_mono (zip_le_mark U V hf) g.t.left).trans (g.up_le_carry (mark_le U V B f))
  unfold transfer
  refine (aux hx' z ?_).trans ?_
  · exact (map_mono (zip_le_amp _ _) _ _).trans (map_id_mul_amp_le _ hb)
  · rw [rk_amp hx', ← g.ker_lamp hx hr]
    exact add_le_add (g.carry_upper hx hr (V.lamp Y) (U.mark V B f)) le_rfl

end Gate
end OAI.NumberTheory.BSD.RADCOM.C10.Wing

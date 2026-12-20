module

public import OAI.NumberTheory.BSD.C07.Profile.Raw
public import OAI.NumberTheory.BSD.C07.Profile.Generic
import OAI.NumberTheory.BSD.C03.Sat
import OAI.NumberTheory.BSD.C03.Place.Spec

/-!
# Zero multiplier

Triviality lemmas, e.g. off-width slots.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj HeckeWeil.AR AC

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {x : RDiag A pr}
    {V : PlaceEnv A pr}

namespace BDiag.Pre

omit [A.Tensor] in
private theorem bot {U : A.Bundle} (hu : U.rank = 0) (L : U.Cut) : L = ⊥ :=
  le_bot_iff.mp (le_top.trans (HeckeWeil.AR.len_eq_zero.mp hu).le)

variable (hx : x.Pre V) (hz : x.rho = 0)
include hx hz

theorem tape_eq_bot (w : ℝ) (L : (x.tape w).Cut) : L = ⊥ :=
  bot (by rw [hx.tape_rank, hz, zero_mul]) _

theorem slot_eq_bot (B : Box) (w : ℝ) (L : (x.slot B w).Cut) : L = ⊥ :=
  bot (by rw [hx.slot_rank, hz, zero_mul]) _

theorem slot_mass_zero (B : Box) (w : ℝ) : (x.slot B w).mass = 0 := by
  rw [← Bundle.price_top, hx.slot_eq_bot hz B w ⊤, Bundle.price_bot]

end BDiag.Pre

namespace Masks

variable {G : PhaseGroup}
variable (M : Masks x G) (hx : x.Pre V) (hz : x.rho = 0)
include hx hz

theorem slotGood_of_zero (B : Box) (P : Profile G) : M.SlotGood B P := by
  intro w
  rw [hx.slot_eq_bot hz B w (M.slotKer ..)]
  exact Bundle.good_bot _

theorem slotCost_of_zero (B : Box) (w : ℝ) (P : Profile G) :
    M.slotCost B w P = 0 := by
  rw [slotCost, hx.slot_mass_zero hz, hx.slot_eq_bot hz B w (M.slotKer ..),
    Bundle.price_bot, sub_self]

theorem special_of_zero : M.Special V where
  pre := hx
  res _ _ _ _ := (hx.slot_eq_bot hz _ _ _).le.trans bot_le
  srad _ _ _ _ _ _ _ := (hx.slot_eq_bot hz _ _ _).le.trans bot_le
  len_part B w F _ := by rw [hz, zero_mul, hx.slot_eq_bot hz B w (M.part ..), len_bot]
  split_spec p B w d F _ := by
    rw [hx.slot_eq_bot hz B w (M.part ..), (V.place p).spec_bot, bot_inf_eq]

theorem raw_of_zero (R : Rot V G) : M.Raw R where
  toSpecial := M.special_of_zero hx hz
  align p i d B C _ w e F _ := by
    unfold specMask
    rw [hx.slot_eq_bot hz B w (M.mask ..), (V.place p).spec_bot, Hom.map_bot]
    simp [Slice.gap_eq]

theorem candidate_of_zero [GenericAPI] (R : Rot V G) : M.Candidate R :=
  ⟨M.raw_of_zero hx hz R, (M.special_of_zero hx hz).cost.sep_of_zero hz⟩

theorem respects_of_zero {y : RDiag A pr} (N : Masks y G) (f : x ⟶ᴰ y) : M.Respects N f := by
  intro B w s _
  rw [hx.slot_eq_bot hz B w ((M.label B w).ev s), Hom.map_bot]
  exact bot_le

theorem respects_of_target_zero {y : RDiag A pr} (N : Masks y G) (f : y ⟶ᴰ x) : N.Respects M f :=
  fun B w _ _ => (hx.slot_eq_bot hz B w _).le.trans bot_le

end Masks
end OAI.NumberTheory.BSD

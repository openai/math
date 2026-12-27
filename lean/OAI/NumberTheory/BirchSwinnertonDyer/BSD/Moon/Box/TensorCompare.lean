module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Tensor

/-!
# Comparison from raw cotensor to derived tensor

This is natural in all raw maps (cycles); also in derived arrows when
the target in the varying slot is divisible and we use the localized
action on raw cotensor. On divisible inputs the comparison is an iso;
one input may even be raw primary if the other remains divisible.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory Plate
open boxdot (qR qL)

variable {X Y : Land} {p : Nat.Primes}
variable {A A' B B' : Box X}

section

variable (p A B)

/-- Canonical comparison from raw to derived tensor. -/
def fromRaw : boxdot p A B ⟶ A ⊙[p] B :=
  dcl (boxdot.map p A.infIn B.infIn)

theorem fromRaw_dcl :
    fromRaw p A B = dcl (boxdot.map p A.infIn B.infIn) := by rfl

@[simp] theorem deg_fromRaw : Deg 0 (fromRaw p A B) :=
  (boxdot.closed_map A.closed_infIn B.closed_infIn).deg_dcl

@[simp] theorem pb_fromRaw (f : Y ⟶ X) :
    pb f (fromRaw p A B) = fromRaw p (pull f A) (pull f B) := by
  erw [fromRaw_dcl,pb_dcl _ (boxdot.closed_map A.closed_infIn B.closed_infIn).cyc,
    boxdot.rp_map,rp_infIn,rp_infIn]
  rfl

@[reassoc] theorem fromRaw_q :
    fromRaw p A B = qL p A (dcl B.infIn) ≫ qR p B.inflate (dcl A.infIn) := by
  rw [boxdot.qL_dcl B.divisible_inflate B.closed_infIn.cyc,
    boxdot.qR_dcl A.divisible_inflate A.closed_infIn.cyc]
  exact (boxdot.closed_whiskerRight A.closed_infIn).dcl_comp
    (boxdot.closed_whiskerLeft B.closed_infIn)

@[reassoc] theorem fromRaw_q' :
    fromRaw p A B = qR p B (dcl A.infIn) ≫ qL p A.inflate (dcl B.infIn) := by
  rw [boxdot.q_exchange_s A.divisible_inflate B.divisible_inflate (deg_infIn A)]
  exact fromRaw_q ..

end

variable (p)

theorem isIso_fromRaw_of_left (a : A.IsDivisible) (b : B.IsDivMod p) :
    IsIso (fromRaw p A B) :=
  ((boxdot.qi_whiskerRight a A.divisible_inflate A.qi_infIn).comp
    (boxdot.qi_whiskerLeft' b B.divisible_inflate.divMod a B.qi_infIn)).iso

theorem isIso_fromRaw_of_right (a : A.IsDivMod p) (b : B.IsDivisible) :
    IsIso (fromRaw p A B) :=
  ((boxdot.qi_whiskerRight' a A.divisible_inflate.divMod B.divisible_inflate A.qi_infIn).comp
    (boxdot.qi_whiskerLeft b B.divisible_inflate B.qi_infIn)).iso

theorem isIso_fromRaw (a : A.IsDivisible) (b : B.IsDivisible) :
    IsIso (fromRaw p A B) :=
  isIso_fromRaw_of_left p a b.divMod

variable {p}

theorem fromRaw_right (s : A ⟶ A') :
    fromRaw p A B ≫ s ▷[p] B =
      qR p B (s ≫ dcl A'.infIn) ≫ qL p A'.inflate (dcl B.infIn) := by
  erw [tensorR, fromRaw_q_assoc,
    ← boxdot.qR_comp A.divisible_inflate A'.divisible_inflate,
    infIn_infMap]
  exact (boxdot.q_exchange_t A'.divisible_inflate B.divisible_inflate _ (deg_infIn B)).symm

theorem fromRaw_left (t : B ⟶ B') :
    fromRaw p A B ≫ A ◁[p] t =
      qL p A (t ≫ dcl B'.infIn) ≫ qR p B'.inflate (dcl A.infIn) := by
  erw [tensorL, fromRaw_q'_assoc,
    ← boxdot.qL_comp B.divisible_inflate B'.divisible_inflate,
    infIn_infMap]
  exact boxdot.q_exchange_s A.divisible_inflate B'.divisible_inflate (deg_infIn A) _

@[reassoc] theorem fromRaw_qR (a' : A'.IsDivisible) (s : A ⟶ A') :
    fromRaw p A B ≫ s ▷[p] B = qR p B s ≫ fromRaw p A' B := by
  erw [fromRaw_right, boxdot.qR_comp_assoc a' A'.divisible_inflate, fromRaw_q']

@[reassoc] theorem fromRaw_qL (b' : B'.IsDivisible) (t : B ⟶ B') :
    fromRaw p A B ≫ A ◁[p] t = qL p A t ≫ fromRaw p A B' := by
  erw [fromRaw_left, boxdot.qL_comp_assoc b' B'.divisible_inflate, fromRaw_q]

variable {u : A.raw A'} {v : B.raw B'}

@[reassoc] theorem fromRaw_whiskerRight (hu : (A.raw A').Cycle u) :
    fromRaw p A B ≫ dcl u ▷[p] B =
      dcl (boxdot.whiskerRight p B u) ≫ fromRaw p A' B := by
  have h := A'.closed_infIn.cyc
  erw [fromRaw_right, fromRaw_q', ← dcl_comp h hu,
    boxdot.qR_dcl A'.divisible_inflate (raw.cycle_comp h hu),
    boxdot.whiskerRight_comp,
    dcl_comp_assoc ((boxdot.whiskerRight ..).cycle h) ((boxdot.whiskerRight ..).cycle hu),
    boxdot.qR_dcl A'.divisible_inflate h]

@[reassoc] theorem fromRaw_whiskerLeft (hv : (B.raw B').Cycle v) :
    fromRaw p A B ≫ A ◁[p] dcl v =
      dcl (boxdot.whiskerLeft p A v) ≫ fromRaw p A B' := by
  have h := B'.closed_infIn.cyc
  erw [fromRaw_left, fromRaw_q, ← dcl_comp h hv,
    boxdot.qL_dcl B'.divisible_inflate (raw.cycle_comp h hv),
    boxdot.whiskerLeft_comp,
    dcl_comp_assoc ((boxdot.whiskerLeft ..).cycle h) ((boxdot.whiskerLeft ..).cycle hv),
    boxdot.qL_dcl B'.divisible_inflate h]

@[reassoc] theorem fromRaw_tensorHom (hu : (A.raw A').Cycle u) (hv : (B.raw B').Cycle v) :
    fromRaw p A B ≫ tensorHom p (dcl u) (dcl v) =
      dcl (boxdot.map p u v) ≫ fromRaw p A' B' := by
  rw [tensorHom, fromRaw_whiskerLeft_assoc hv, fromRaw_whiskerRight hu, boxdot.map,
    dcl_comp_assoc ((boxdot.whiskerRight ..).cycle hu) ((boxdot.whiskerLeft ..).cycle hv)]

/-- Comparison evaluated on inflated representatives is just whiskering
the inflations; recall its domain is defeq A ⊙ B. -/
theorem fromRaw_inflate :
    fromRaw p A.inflate B.inflate = tensorHom p (dcl A.infIn) (dcl B.infIn) := by
  erw [fromRaw_q, tensorHom, tensorR, tensorL]
  simp only [infMap_apply, IsIso.inv_hom_id_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

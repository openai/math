module

public import OAI.NumberTheory.EllipticRank.Inv.API.Functor
public import OAI.NumberTheory.EllipticRank.Inv.Lock.Score
public import OAI.NumberTheory.EllipticRank.Inv.Lock.Peel
public import OAI.NumberTheory.EllipticRank.Inv.Atom

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

/-- Snapshot prepared for the whole book:
abundance, split correlations and calm cold atom prices over a large ball;
moderate potential nearly minimal under gap-zero transitions. -/
structure Seal (W : Bank E) (B : P.Book) where
  mask : P.Mask
  base : State W
  tower : Tower B.toCabinet mask base ((P.s.T : ℝ)^300)
  low : base.pot ≤ (P.s.R : ℝ)^30
  calm {A} : A ∈ B.atoms none → Calm mask base ((P.s.T : ℝ)^300) A
  minimum {x : State W} : base.w.Gap 0 x.w → base.pot ≤ x.pot + 1

namespace Seal
variable {B : P.Book}

/-- Wide working envelope. The main route itself will be much narrower. -/
def Near (s : Seal W B) (x : State W) : Prop :=
  s.base.Below ((P.s.T : ℝ)^200) x

theorem near_base (s : Seal W B) : s.Near s.base :=
  s.base.below_refl.mono (by pay)

variable {s : Seal W B} {x y : State W}

namespace Near

variable (h : s.Near x)
include h

theorem below : s.base.Below ((P.s.T : ℝ)^200) x := h

theorem safe : x.Safe := by
  unfold State.Safe
  pay [s.low,h.below.pot]

theorem full : s.base.Below ((P.s.T : ℝ)^300) x := h.below.mono (by pay)

theorem ready : Ready B.toCabinet s.mask x ((P.s.T : ℝ)^300) := s.tower.below h.full

theorem value_le {A} (a : A ∈ B.atoms none) (g : s.Near y) :
    x.value s.mask A ≤ y.value s.mask A + (P.s.F : ℝ)⁻¹ :=
  s.calm a h.full g.full

/-- Peel lower bound from prices in the full envelope. -/
theorem peel {ι : Type} [Fintype ι] (A : ι → Cold P)
    (rich : x.w.Rich ((P.s.T : ℝ)^300) (Block.pi A).slots)
    (size : (Block.pi A).slots.size ≤ P.s.T^170)
    (f : ι → ℝ)
    (price : ∀ i y, s.base.Below ((P.s.T : ℝ)^300) y → f i ≤ y.w.cold (A i)) :
    ∑ i, f i ≤ x.w.cold (.pi A) :=
  h.safe.peel_pi (d := (P.s.T : ℝ)^170) (r := (P.s.T : ℝ)^180) A
    (rich.mono (by pay)) (by pay [size]) (by pay) (by pay) f
    (fun i z c => price i z ((h.below.trans c).mono (by pay)))

/-- Near-additivity on cold atoms. Lower bound by peeling using calmness. -/
theorem atoms {ι : Type} [Fintype ι] {A : ι → P.QueryBlock}
    (atom : ∀ i, A i ∈ B.atoms none)
    (card : Fintype.card ι ≤ P.s.T^150) :
    |x.value s.mask (.pi A) - ∑ i, x.value s.mask (A i)| ≤ 1 / (P.s.T : ℝ)^400 := by
  let a i := (A i).map s.mask.play
  have e := Block.map_pi s.mask.play A
  have rich := (h.ready.rich (B.pi_fits atom)).sub e.symm.bag.le
  have size : (Block.pi a).slots.size ≤ P.s.T^170 :=
    Nat.le_trans (SlotList.size_mono e.symm.bag.le)
      (show (Block.pi A).slots.size ≤ _ by pay [card,B.pi_size atom])
  have lo := h.peel a rich size (fun i => x.w.cold (a i) - (P.s.F : ℝ)⁻¹)
    (fun i _ c => sub_le_iff_le_add.mpr (s.calm (atom i) h.full c))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at lo
  have up := x.sound.cold_pi a (rich.has (by pay [size]))

  unfold State.value
  rw [x.sound.cold_same e]
  change |x.w.cold (.pi a) - ∑ i, x.w.cold (a i)| ≤ _
  pay [lo,up,card]

end Near

end Seal

end OAI.NumberTheory.EllipticRank.Inv.Palette

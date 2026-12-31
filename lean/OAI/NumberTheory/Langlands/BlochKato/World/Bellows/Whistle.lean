module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.PayAPI
public import OAI.NumberTheory.Langlands.BlochKato.World.Bellows.Fund
public import OAI.NumberTheory.Langlands.BlochKato.World.Bellows.Chime
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GraphZero
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.SlotLossAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.TicksCredible
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid.ScreenBasic
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# How winding funds a charge on the arithmetic row
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Bellows

open ArithmeticGeometry.Langlands

open ArithmeticIntersections EN Lab GaloisReciprocity Winding

open Meters Mixed Price Passive

variable {E : Base} [Arith.HaveSun] [E.R.Full] {T : PlaceTower}
variable {N : Sky finiteKit E.R} {s : Spindle E.R}
variable (g : GLift N) {Y Z : ALab finiteKit} {F : GField}
variable {M : Sky.Screen E N (Physical.script T)}


abbrev sheet (Y Z : ALab finiteKit) : E.R.Bundle :=
  (g.row 1 (Y.prod Z).lab).bdl

def trail (a : F.G → (Y →+ Z)) (i : F.G) : Score2 (sheet g Y Z).Cut :=
  (markers g).mark (graph Y Z (a i))

def level (Y Z : ALab finiteKit) : Score2 (sheet g Y Z).Cut :=
  (markers g).mark (Piece.snd Y.lab Z.lab)

variable {g} {p ℓ : Nat.Primes} {k : ℕ} {t : ℝ} {a : F.G → (Y →+ Z)}
variable [g.Good] [Digit.API] [SensorAPI] [GraphZeroAPI]

theorem chime_free (hm : M.Valid Set.univ Physical.rate 1)
    (hk : 0 < k) (ht : 0 < t) (hy : Killed (ℓ.val ^ k) Y)
    (X : Row E.R.B) (i : F.G) (x : ℝ → X.bdl.Cut) :
    chime g M X ℓ k Y Z p t ((Sb.pair X.bdl.gen (sheet g Y Z).gen).wound
      x (trail g a i).toScore) = 0 := by
  have : N.Blue := g.blue
  have valid := Physical.valid (hm.good_prime (Set.mem_univ p)) one_pos (hm.rate_loc _)
  have caps := (SensorAPI.ok _ valid hk ht).caps hy
  simp_rw [IndepPair.wound,Sb.rect_eq_tensor]
  exact GraphZeroAPI.ticks_graph_zero g _ (E.prime p).canSun (g.loc 1 _)
    Y Z (a i) _ caps.low X x (fun i => i)

variable [E.Regular] [Arith.ReadKit] [SlotLossAPI]

theorem funding_wind
    {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ZpMatRep ℓ.val (AbsGal ℚ) ι}
    {c w L : ℝ} (hs : s.Valid E.pal Set.univ 1)
    (hm : M.Valid Set.univ Physical.rate 1) (hw : 0 < w) (hx : 0 < (s.X w).rank)
    (h : PaymentLaw ρ c s g M) (safe : Safe ρ c p F k t L Y Z (fun i => a (i⁻¹))) :
    Funding p (s.X w) (sheet g Y Z) (s.slot w F) (trail g a)
      (chime g M ((s.X w).row hx) ℓ k Y Z p t) w L := by
  have act := (hs.holds hw.le).active (Set.mem_univ F)
  refine ⟨act.lossSlots p,?_,?_,?_,?_⟩
  · exact Arith.Specialization.CanRead.pair ((E.prime p).canSpec.can_read .total) act.neutral
      (g.neutral ..) hx (one_pos.trans_eq (g.dim ..).symm)
  · intro b I
    have z := (h p F hw hx k t Y Z).1 safe I
    simp only [inv_inv] at z
    exact z
  · exact (E.prime p).canSpec.credible_ticks _ _
  · exact chime_free hm safe.m_pos safe.T_pos safe.killD ((s.X w).row hx)

end OAI.NumberTheory.Langlands.BlochKato.World.Bellows

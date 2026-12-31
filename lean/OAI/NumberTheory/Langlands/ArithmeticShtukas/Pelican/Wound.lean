module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Lanyard.Turn

/-!
Track the JD permutations under three kinds of movement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Galley Galley.Brine Podium

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U} {z : Bow x} {r : S.Routes} {F G : Face}
  {σ τ : Type} {d : σ → ℕ} {d' : τ → ℕ}

open Lanyard Lanyard.Turn

namespace Address

variable (u : Address z F G (joint r)) (d : Disjoint F.slots G.slots)

theorem splitS_inv : (u.splitS d).Inverts U :=
  Latch.unpack_inverts _ _ _ _ ((u.apart d).mono fun _ h => deg_union h)

theorem splitT_inv : (u.splitT d).Inverts U :=
  Latch.unpack_inverts _ _ _ _ ((u.apart d).mono fun _ h => deg_union h)

theorem lossT_inv (e : z.Cell F (small r)) : (u.lossT e).Inverts U := by
  rcases u with ⟨_ | v, w⟩
  · exact ((Latch.void_inverts _ _ (.of_forall fun _ => deg_empty)).wl _).trans
      (Latch.rib_inverts _)
  · exact (Latch.unpack_inverts _ _ _ _
      ((e.y.apart_roles v.y Layout.disjoint₁₂).mono fun _ h => deg_union h)).symm

/-- The split latch is the one used by Oar.row to transport the drifted shot. -/
theorem lossT_turn {e e' : z.Cell F (small r)} (j : z.Arrow F (small r) e e') :
    Turn U (u.lossT e) (u.lossT e')
      ((j.drift (boost r)).tape.wr _)
      (u.tWinch.turn j).shoot.tape := by
  rcases u with ⟨_ | v, w⟩
  · exact (Turn.left ..).trans (letR _)
  · exact forward (lossT_inv ..) (lossT_inv ..) _

end Address

namespace Tusk

variable (a : Tusk z r F G d d') (u : Address z F G (joint r))
  (e : z.Cell F (small r)) (t : Line ℚ d) (s : Line ℚ d')

theorem lossS_inv : (a.lossS u t).Inverts U := by
  rcases u with ⟨_ | v, w⟩
  · exact ((Latch.void_inverts _ _ (.of_forall fun _ => deg_empty)).wr _).trans
      (Latch.rib_inverts _)
  · exact Latch.rib_inverts _

theorem patchS_inv : (a.patchS u t).Inverts U :=
  ((u.splitS_inv _).wr _).trans ((rake_inv ..).trans ((lossS_inv ..).wr _))

theorem patchT_inv : (a.patchT u).Inverts U :=
  ((u.splitT_inv _).wl _).trans (hoe_inv ..)

theorem aftS_inv : (a.aftS u e t).Inverts U :=
  (slip_inv ..).trans (((patchS_inv ..).wl _).trans (bend_inv ..).symm)

theorem aftT_inv : (a.aftT u e s).Inverts U :=
  ((patchT_inv ..).wr _).trans ((slip_inv ..).trans
    (((swap_inv ..).trans (u.lossT_inv _)).wr _))

theorem foreS_inv : (a.foreS u e t s).Inverts U :=
  (((swap_inv ..).wr _).wr _).trans (fender_inv ..)

theorem foreT_inv : (a.foreT u e t s).Inverts U :=
  ((rake_inv ..).wl _).trans (fender_inv ..)

theorem rudderS_inv : (a.rudderS u e t s).Inverts U :=
  (((aftS_inv ..).symm.wl _).wr _).trans (foreS_inv ..).symm

theorem rudderT_inv : (a.rudderT u e t s).Inverts U :=
  (((aftT_inv ..).symm.wl _).wr _).trans (foreT_inv ..).symm

theorem bendS_inv : (a.bendS u e t s).Inverts U :=
  (Latch.rib_inverts _).symm.trans (rudderS_inv ..)

theorem bendT_inv : (a.bendT u e t s).Inverts U :=
  (Latch.rib_inverts _).symm.trans (rudderT_inv ..)

/-! The input arrow -/

section

variable {e} {e' : z.Cell F (small r)} (j : z.Arrow F (small r) e e')

theorem rudderS_pay :
    Turn U (a.rudderS u e t s) (a.rudderS u e' t s)
      ((((a.billTape u j t).wr _).wl _).wr _)
      ((a.testTape j t s).wl _) := by
  let p := ((j.drift (boost r)).tape.wr (a.X.reel.packet t)).wl
    (a.X.stamp.mul (Bow.inside (u.cell a.split)).box)
  have aft : Turn U (a.aftS u e t) (a.aftS u e' t) p ((a.billTape u j t).wr _) :=
    (slip3 ..).trans ((Turn.left ..).trans (bend1 ..).symm)
  have fore : Turn U (a.foreS u e t s) (a.foreS u e' t s)
      ((a.testTape j t s).wl _) ((p.wl _).wr _) :=
    (Turn.right ..).trans (fender45 ..)
  exact ((aft.symm.wl _).wr _).trans fore.symm


theorem rudderT_pay :
    Turn U (a.rudderT u e t s) (a.rudderT u e' t s)
      ((((u.tWinch.turn j).shoot.tape.wr _).wl _).wr _)
      ((a.testTape j t s).wl _) := by
  let p := ((j.drift (boost r)).tape.wr (a.Y.reel.packet s)).wl
    (a.Y.stamp.mul (Bow.inside (u.cell a.split)).box)
  have aft : Turn U (a.aftT u e s) (a.aftT u e' s)
      p ((u.tWinch.turn j).shoot.tape.wr _) :=
    (Turn.right ..).trans ((slip3 ..).trans (((swap2 ..).trans (u.lossT_turn j)).wr _))
  have fore : Turn U (a.foreT u e t s) (a.foreT u e' t s)
      ((a.testTape j t s).wl _) ((p.wl _).wr _) :=
    ((rake1 ..).wl _).trans (fender45 ..)
  exact ((aft.symm.wl _).wr _).trans fore.symm

end

/-! The ticking arrow (S). -/

section

variable {t} {t' : Line ℚ d} (k : t ⟶ t')

abbrev pip (X : Aperture z F d) (k : t ⟶ t') := (X.reel.map k).tape (fun _ => ())

theorem lossS_turn :
    Turn U (a.lossS u t) (a.lossS u t')
      ((pip a.X k).wl _) (pip (a.XS u) k) := by
  rcases u with ⟨_ | v, w⟩
  · exact (Turn.right ..).trans (letL _)
  · exact halt _

theorem patchS_turn :
    Turn U (a.patchS u t) (a.patchS u t')
      ((pip a.X k).wl _) ((pip (a.XS u) k).wr _) :=
  (Turn.right ..).trans ((rake3 ..).trans ((a.lossS_turn u k).wr _))

theorem rudderS_tick :
    Turn U (a.rudderS u e t s) (a.rudderS u e t' s)
      ((((a.tickTape u e k).wr _).wl _).wr _)
      ((a.testTick e k s).wl _) := by
  let p := ((pip a.X k).wl (Bow.inside e).box).wl
    (a.X.stamp.mul (Bow.inside (u.cell a.split)).box)
  have aft : Turn U (a.aftS u e t) (a.aftS u e t') p ((a.tickTape u e k).wr _) :=
    (slip4 ..).trans (((a.patchS_turn u k).wl _).trans (bend2 ..).symm)
  have fore : Turn U (a.foreS u e t s) (a.foreS u e t' s)
      ((a.testTick e k s).wl _) ((p.wl _).wr _) :=
    (Turn.right ..).trans (fender45 ..)
  exact ((aft.symm.wl _).wr _).trans fore.symm

end

/-! Address-curried movements -/

variable {u} {u' : Address z F G (joint r)}
  (j : z.Arrow _ (joint r) (u.cell a.split) (u'.cell a.split))

/-- Change of the center bay before unpacking. -/
def spinS : Tape z.M (a.knotS u e t) (a.knotS u' e t) :=
  (j.shoot.tape.wl _).wr _

def spinT : Tape z.M (a.knotT u e s) (a.knotT u' e s) :=
  (j.shoot.tape.wl _).wr _

/-- On separated (dynamic box × static) slots, independent of dynamic tick. -/
def tailS :=
  (a.aftS u e t).symm.cast (a.aftS u' e t).symm (a.spinS e t j)

def tailT :=
  (a.aftT u e s).symm.cast (a.aftT u' e s).symm (a.spinT e s j)

theorem rudderS_curl :
    Turn U (a.rudderS u e t s) (a.rudderS u' e t s)
      (((a.tailS e t j).wl _).wr _) (a.curlTape e t s j) := by
  have aft := forward (a.aftS_inv u e t) (a.aftS_inv u' e t) (a.spinS e t j)
  have fore : Turn U (a.foreS u e t s) (a.foreS u' e t s)
      (a.curlTape e t s j) (((a.spinS e t j).wl _).wr _) :=
    ((Turn.right ..).wr _).trans (fender3 ..)
  exact ((aft.symm.wl _).wr _).trans fore.symm

theorem rudderT_curl :
    Turn U (a.rudderT u e t s) (a.rudderT u' e t s)
      (((a.tailT e s j).wl _).wr _) (a.curlTape e t s j) := by
  have aft := forward (a.aftT_inv u e s) (a.aftT_inv u' e s) (a.spinT e s j)
  have fore : Turn U (a.foreT u e t s) (a.foreT u' e t s)
      (a.curlTape e t s j) (((a.spinT e s j).wl _).wr _) :=
    (Turn.left ..).trans (fender3 ..)
  exact ((aft.symm.wl _).wr _).trans fore.symm

private theorem shoot_uses : j.shoot.tape.Uses U (fun _ => seed r) :=
  j.legal.supports.mono fun _ h _ _ => h.mono (gap_seed r)

theorem tailS_uses : (a.tailS e t j).Uses U (fun _ => seed r) :=
  Latch.cast_uses _ _ (((a.shoot_uses j).wl _).wr _)

theorem tailT_uses : (a.tailT e s j).Uses U (fun _ => seed r) :=
  Latch.cast_uses _ _ (((a.shoot_uses j).wl _).wr _)

end Tusk

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

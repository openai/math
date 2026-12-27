module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Blow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.PinTurn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Currents

/-!
# The roll of a star

At a fixed cabin. Only restrictions at a fixed root are asserted
to preserve turns. Via the endpoint projector this suffices to
descend rolls to lanes.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Opposite
namespace BSD.P3.Raw.Cabin
open P4

variable {C : Context}

abbrev Seats (r : Cabin C) (a : C.Coast) :=
  (a.val.face : Set ℝ) ⊆ r.range

variable {r : Cabin C} {a : C.Coast}

lemma Seats.covers (e : r.Seats a) : r.Covers (.base C) a.val.uniform :=
  ⟨r.room_base, e, a.property.1, fun _ => IsLocallyConstant.const _⟩

abbrev waveHull (a : C.Coast) (Y : Primary) (p : Nat.Primes) (c) (n : ℕᵒᵖ) :
    ((Sheet.base C).hull a.val.uniform Y c p n.unop).L ⟶
      ((C.buoy Y a).toShore.wave p (.finite p)).obj n :=
  ((C.buoy Y a).toShore.waveι p (.finite p) c).app n
namespace Seats

variable (e : r.Seats a) (Y : Primary) (p : Nat.Primes)

private def blow : Shore.Blow (C.buoy Y a).toShore p where
  act k c n := e.covers.turn Y c p n.unop k
  iso _ _ _ := e.covers.turn_iso ..
  zero _ _ := e.covers.turn_zero ..
  add _ _ _ _ := e.covers.turn_add ..
  lift k n c _ h := (e.covers.turn_res Y c p n.unop e.covers k le_rfl le_rfl rfl h).symm
  red k c _ _ f := (e.covers.turn_melt Y c p k f).symm
  gain _ _ _ _ := e.covers.turn_gain ..
  loss _ _ _ _ := e.covers.turn_loss ..
  height := Y.height
  descent _ _ := e.covers.turn_step ..

def roll : Splice.Roll p ((C.buoy Y a).toShore.shingle p (.finite p)) :=
  (e.blow Y p).roll

lemma roll_height : (e.roll Y p).height = Y.height := by
  rw [roll,Shore.Blow.roll_height]
  rfl

@[reassoc] lemma waveι_roll (k c n) :
    waveHull a Y p c n ≫
      ((e.roll Y p).x k).app n =
    (e.covers.turn Y c p n.unop k).mapL ≫
      waveHull a Y p c n :=
  (e.blow Y p).waveι_roll k c n

variable {b : C.Coast} (g : r.Seats b)

/-- Equivariance for a same-root restriction. -/
lemma roll_res (i : a ≤ b) (j : a.center = b.center)
    (k) {n} {f : ((C.buoy Y a).toShore.wave p (.finite p)).obj n ⟶
      ((C.buoy Y b).toShore.wave p (.finite p)).obj n}
    (sq : ∀ c,
      waveHull a Y p c n ≫ f =
        (((Sheet.base C).deckRes (.base C) a.val.uniform b.val.uniform
          Y c c p n.unop).localMap (.finite p)).mapL ≫
          waveHull b Y p c n) :
    ((e.roll Y p).x k).app n ≫ f =
      f ≫ ((g.roll Y p).x k).app n := by
  refine Shore.wave_ext _ _ fun c => ?_
  change waveHull a Y p c n ≫ _ = waveHull a Y p c n ≫ _
  rw [waveι_roll_assoc, sq, reassoc_of% sq, waveι_roll,
    ← Wide.Band.Hom.mapL_comp_assoc, ← Wide.Band.Hom.mapL_comp_assoc,
    e.covers.turn_res _ _ _ _ g.covers k le_rfl (C.rock_star i) j le_rfl]

@[reassoc]
lemma roll_cArr (i : a ≤ b) (j : a.center = b.center) (k) :
    (e.roll Y p).x k ≫ (C.cArr Y i j).carry.mapWave p (.finite p) =
      (C.cArr Y i j).carry.mapWave p (.finite p) ≫ (g.roll Y p).x k := by
  apply NatTrans.ext
  funext n
  exact e.roll_res Y p g i j k (fun c =>
    ((C.cArr Y i j).rep c).waveι_smooth p (.finite p) n)

end Seats
end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer

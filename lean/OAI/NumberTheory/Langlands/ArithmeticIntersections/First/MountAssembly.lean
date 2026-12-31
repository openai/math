module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Haberdash

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate.Control
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey.Trip.Arrive
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.MountBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.BenchDistantMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Scalar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Pilot.Dry
import OAI.NumberTheory.Langlands.RamPrimes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Rich
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate.Run
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Read
import OAI.NumberTheory.Langlands.Medium

/-! # Mounted pairings -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands Geometry.Langlands

open Survey Arith Search

section
variable [HaveSun] [Fire] [RecognitionAPI.{0}]
    [HaveTiltTrick] [HaveMinimize] [GLift.CompartmentAPI]
    [GoodModelAPI] [LimitSpecAPI] [Win.RoomAPI] [HeatResults]
    [Pave.Theory] [PNT.Chebotarev] [LowerResults] [UpperResults]
    [ChargeTensorAPI] [ScoutTheory]
    (h : ThresholdRule)

    {o : OrdFrame} {B : Base} {T : PlaceTower} {C : GField → ℝ}
    {N : Sky o.kit B.R} [B.Valid] [N.Good] (P : Plate N T C)
    (G : GLift N) [G.Good]
    (k : ℕ) {m : o.Axes} {W : o.Width} {r : ℝ}

local notation "X" => tape (T.K k) m W
local notation "S" => P.machine.Slab (T.K k) m W


local notation "Q" => P.machine.simple (T.K k) m W

include h

private theorem scalar [DistantMassAPI] (hm : 0 < m.ρ) (hw : 0 < W.w)
    (hs : P.machine.Medium) (hr : 0 < r)
    (D : Base) [Full D.R] (s : Base.Relay dockU (fun _ => B) D) [s.p.T.IsDense]
    (τ) (ht : Tailor τ) :
    ∃ A : Register P G s k m W, A.Valid r ∧ A.Dry ∧
      ∀ i, Tagged (A.c i) τ (r * den S) := by
  have hpos : 0 < den S := (P.machine.mass ..).trans_gt <| mul_pos (m.r_pos hm _) hw
  choose t H hh he using fun i : DockIndex => P.control X G hpos
    (((fuel 0).cfg i).Λ_pos (fuel 0).c_pos)
  let A i := G.row (t i) (o.plan.label X).lab
  have p : (Q).Trip A H := {
    valid := Machine.simple_valid hs.toSlots (DistantMassAPI.mass hs) hm hw (finite_ramPrimes _)
    base := P.active X G hpos
    post := hh
  }
  obtain ⟨_,F,e,tagged,ret,_⟩ := p.arrives (r := s) h hm (ScoutTheory.period hs)
    (hs.toSlots.valid hm hw) r hr ht
  have eq (f : Score2 S) (i) :
      (Q).issued A H i f = (G.flag (t i) (face P f)).toScore := by
    erw [Survey.issued,manifest,Machine.simple_copy]
    exact he _ f
  refine ⟨⟨t,F.harvest,F.Y,F.q,e.accord⟩,
    ⟨ret,fun i => (F.c i).neutral,
    fun {f _} hf => Pilot.recovers hf _ (.of_forall (eq f)),
    fun j v {f _} hf => ?_⟩,
    fun {f _} hf => Pilot.dry hf (eq f) (fun i => (G.flag (t i) (face P f)).l2),
    tagged⟩
  let z (i) : (B.place _ v.toPlace).Total (A i) :=
    ⟨G.loc (t i) _ (N.sun _ (face P f))⟩
  refine @(p.resolves e j v ((P.machine.ar j).rooms (P.machine.shift j) v _) hf z ?_).1
  intro i
  unfold z
  rw [eq,← G.solar]
  rfl


include G in
open Cardinal in
private theorem survey [Base.HaveHome] (hm : 0 < m.ρ) (hw : 0 < W.w)
    (hs : P.machine.Medium) (hr : 0 < r)
    {g : ℕ} (Z : Survey P.machine (T.K k) m W g) (hz : Z.Valid) :
    ∃ Y pair, P.machine.Return B k m W r Y pair ∧ ∀ f, Z.Tested f → ∃ y, pair.rel f y := by
  have act (F : GField) := P.active (tape F m W) G
    ((P.machine.mass ..).trans_gt (mul_pos (m.r_pos hm _) hw))
  choose A H hpost using fun w : (fuel g).Ω =>
    act (Z w.2).K _ (((fuel g).cfg w).Λ_pos (fuel g).c_pos)
  have p : Z.Trip A H := ⟨hz,act _,hpost⟩
  obtain ⟨s,_⟩ := B.exists_dense_home (fuel g).W
    ((mk_le_aleph0_iff.mpr inferInstance).trans aleph0_le_continuum)
  obtain ⟨_,ht⟩ := exists_tailor (R := B.R)
  obtain ⟨_,_,_,_,ret⟩ := p.arrives (r := s) h hm (ScoutTheory.period hs)
    (hs.toSlots.valid hm hw) r hr ht
  exact ⟨_,_,ret⟩

end

public theorem haberdashAPI [BoxBranchAPI]
    [HaveGroupingKit] [Base.HaveHome] [DistantMassAPI]
    [HaveTiltTrick] [HaveMinimize] [GLift.CompartmentAPI]
    [GoodModelAPI] [LimitSpecAPI] [Win.RoomAPI] [HeatResults]
    [Pave.Theory] [PNT.Chebotarev] [LowerResults] [UpperResults]
    [ChargeTensorAPI] [ScoutTheory] (h : ThresholdRule) : HaberdashAPI where
  mount {_ _ _ B _ _ _ _ _ _ _} P G _ k _ _ _ hm hw hr := by
    have := G.blue
    have := readTheory
    have hs := P.medium (ScoutTheory.flashes ..) (rich _)
    refine ⟨⟨?_, survey h P G k hm hw hs hr⟩, scalar h P G k hm hw hs hr⟩
    intro D _ r _
    obtain ⟨_,ht⟩ := exists_tailor (R := B.R)
    obtain ⟨_,v,_⟩ := scalar h P G k hm hw hs hr D r _ ht
    exact ⟨_,v⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

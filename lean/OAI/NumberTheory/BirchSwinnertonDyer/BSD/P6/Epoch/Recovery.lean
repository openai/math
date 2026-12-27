module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Recon.Inversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Cast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Switch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Retreat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Solar

/-!
# Recovery: inverting rises of cutoff

* Stair retreat: division in precision gives inverses on the bare
  words, paying an archimedean depth gap. The same holds on
  our spoke slots.
* At each paid depth pair, spell it: this gives an inverse with
  the depth drop. Reconstruction then gives the desired recovery.

-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}

namespace P6.Epoch
open P3.Stars Cable

variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
variable {b : Bgt I} {c : Bgt J} {r : J → I}
variable {k : I → Docking}
namespace Roster
variable {X Y : e.Roster hs b k} {p : Spend b}
variable {d t d' t' : Rise b.u}

open Recon

/-- Change only cutoff. -/
structure Lift (X : e.Roster hs b k) where
  q : I → ℝ
  bound : b.Cut q
  le : X.q ≤ q

namespace Lift
variable (l : Lift X)

abbrev tgt := X.offset l.bound

def pull (h : b.Change c r) : Lift (X.pull h) where
  q := l.q ∘ r
  bound := (l.tgt.pull h).good.cut
  le _ := l.le _

abbrev move : X.Move l.tgt :=
  Move.same rfl le_rfl l.le

lemma ps : l.tgt.ps = X.ps := rfl

@[instance_reducible] def stair : (hs.wx b.u).Stair where
  x := X.rx
  q := X.cutoff
  r := l.tgt.cutoff
  light := Budget.light_basic _
  lq := X.cutoff_lin.mono (hs.wx b.u).b.v_lin
  lr := l.tgt.cutoff_lin.mono (hs.wx b.u).b.v_lin
  le i := by rw [cutoff_eq, cutoff_eq]; exact add_le_add (l.le i) le_rfl

/-- The go operation at zero charge. -/
abbrev jump := (hs.wx b.u).realizeX 0 (X.pose.go l.tgt.pose X.band l.tgt.band)

lemma exchange :
    ∃ g, (hs.wx b.u).Exchange 0 (e.V.height • l.stair.cut).val (X.pose.go l.tgt.pose X.band l.tgt.band) g := by
  have recipe : X.pose.go l.tgt.pose X.band l.tgt.band =
      WX.stampRecipe (W := hs.wx b.u) (fun _ => 1) := by
    funext i
    unfold WX.Pose.go
    erw [Spoke.go_same, Ribbon.align_self]
    rfl
  rw [recipe]
  exact (l.stair.bid_height e.V).exchange

lemma free : X.charge l.tgt = 0 := charge_zero rfl

lemma go_jump :
    l.move.go = (l.jump.qslot X.ps).relax l.free.ge := by
  obtain ⟨_,h⟩ := l.exchange
  rw [jump, WX.qslot_realizeX _ h.works.has X.lay.solid l.tgt.lay.solid]
  unfold Move.go WX.Pose.Lays.goSat
  have he : X.lay.first l.tgt.lay (fun i => (l.move.switch i).star) = 𝟙 _ :=
    QSlot.res_self ..
  rw [he]
  have g := X.lay.has_of_glob h.works.has
  refine Eq.trans ?_ (g.eval_relax l.free.ge)
  exact Sat.ext fun _ _ _ => Category.id_comp _

lemma staged (p : Spend b) : (p.rail.paint hs).Staged p.N :=
  @WX.Paint.staged _ _ _ _ _ _ _ ((p.atZone e s).base.static.functor)
    (inferInstanceAs (p.atZone e s).base.static.functor.Additive) ⟨rfl⟩

open LegTwist

lemma inverse {w : (hs.wx b.u).Depth} (hw : 0 ≤ w)
    (pay : ∀ i, l.stair.per i * p.N i ≤ w i) :
    ∃ g : l.tgt.Op X p (X.arch w), ((p.rail.paint hs).push l.move.go).InvertedBy g := by
  let v := ((Places.const _ e.station.z).single w).uniform
  have v_eq (i) : v i = w i • Pole.H := Pole.uniform_single ..
  let c : Cut (hs.wx b.u).P := ⟨v,fun i => (smul_nonneg (hw i) Pole.H_nonneg).trans (v_eq i).ge⟩
  have q := l.stair.retreat' p.nonneg (p := c)
    (fun i => (smul_le_smul_of_nonneg_right (pay i) Pole.H_nonneg).trans (v_eq i).ge) e.V.height

  obtain ⟨_,h⟩ := l.exchange
  obtain ⟨k,hk⟩ := (staged p).invert q h.src h.tgt
    ((p.rail.paint hs).push_inv (ps := []) (qs := []) h.inverted)
  have hx := (hk.qslot X.ps).relax l.free.ge le_rfl
  erw [l.go_jump, WX.Paint.push_relax, WX.Paint.push_slot]
  exact ⟨_,hx⟩

lemma turns (hd : d' ≤ d)
    (u : X.head ≤ d') (v : l.tgt.head ≤ d')
    (pay : ∀ i, l.stair.per i * p.N i ≤ X.room d d' i) :
    Turns p l.move.raw d d' := by
  cases isEmpty_or_nonempty I
  · exact .empty
  obtain ⟨g,hg⟩ := l.inverse (room_nonneg.mpr hd) pay
  let t := (X.override d ⊔ l.tgt.override d) ⊔ (X.override d' ⊔ l.tgt.override d')
  have x : X.Gate d t := X.gate (u.trans hd) (le_sup_of_le_left le_sup_left)
  have y : l.tgt.Gate d t := l.tgt.gate (v.trans hd) (le_sup_of_le_left le_sup_right)
  have x' : X.Gate d' t := X.gate u (le_sup_of_le_right le_sup_left)
  have y' : l.tgt.Gate d' t := l.tgt.gate v (le_sup_of_le_right le_sup_right)
  have f := l.move.stencil_same x y rfl le_rfl le_rfl p
  have f' := l.move.stencil_same x' y' rfl le_rfl le_rfl p
  obtain ⟨a,ha⟩ := Spell.exists_of g y x' (room_paid rfl hd le_rfl le_rfl)
  refine ⟨f.stable,f'.stable,a,?_,?_⟩
  · have h := f.spell.comp ha
    rw [hg.left] at h
    exact h.of_relax.unique (Spell.id _ _ _ hd le_rfl)
  · have h := ha.comp f'.spell
    rw [hg.right] at h
    exact h.of_relax.unique (Spell.id _ _ _ hd le_rfl)

lemma cost :
    ∃ C, 1 ≤ C ∧ ∀ {J : Type} {c : Bgt J} {r : J → I} {h : b.Change c r}
      {p : Spend c} {d d' : Rise c.u}, Paid C h p d d' →
        (X.pull h).head ≤ d' ∧ (l.pull h).tgt.head ≤ d' ∧
        ∀ j, (l.pull h).stair.per j * p.N j ≤ (X.pull h).room d d' j := by
  obtain ⟨a,_,ha⟩ := X.head_bound
  obtain ⟨z,_,hz⟩ := l.tgt.head_bound
  obtain ⟨w,_,hw⟩ := l.bound.bound
  let q := e.toContext.bulkRate
  have hq : 0 ≤ q := le_trans zero_le_one e.toContext.one_le_bulkRate
  let C := max (max a z) (max 1 (q*w))
  have ha' : a ≤ C := (le_max_left ..).trans (le_max_left ..)
  have hz' : z ≤ C := (le_max_right ..).trans (le_max_left ..)
  have hw' : q*w ≤ C := (le_max_right ..).trans (le_max_right ..)
  have one : 1 ≤ C := (le_max_left ..).trans (le_max_right ..)
  refine ⟨C,one,?_⟩
  intro J c r h p d d' H
  refine ⟨?_,?_,?_⟩
  · exact fun j => Nat.cast_le.mp <| (ha (r j)).trans
      ((mul_le_mul_of_nonneg_right ha' (b.rate_pos _).le).trans (H.high j))
  · exact fun j => Nat.cast_le.mp <| (hz (r j)).trans
      ((mul_le_mul_of_nonneg_right hz' (b.rate_pos _).le).trans (H.high j))
  intro j
  rw [room_val]
  change q * Real.exp (l.tgt.cutoff (r j)) * p.N j ≤ X.scale (r j) * _
  rw [l.tgt.cutoff_eq, Real.exp_add, Docking.exp_logLen]
  erw [← X.scale_eq, ← mul_assoc q, mul_comm _ (X.scale _), mul_assoc]

  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_sub_iff_add_le'.mpr (H.wide j))) (X.scale_pos _).le
  apply mul_le_mul _ (le_add_of_nonneg_right zero_le_one) (p.nonneg j)
    (mul_nonneg (by positivity) (b.rate_pos _).le)
  refine (mul_le_mul_of_nonneg_left (hw (r j)) hq).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw' (b.rate_pos _).le

theorem turnsAt : ∃ C, TurnsAt l.move.raw C := by
  obtain ⟨C,one,f⟩ := l.cost
  refine ⟨C,one,?_⟩
  intro J c r h p d d' H
  obtain ⟨heads, heads', pay⟩ := f H
  exact (l.pull h).turns (H.le one) heads heads' pay

end Lift
end Roster

/-- Undo rises in a family. -/
theorem stellar_recovery (e : Epoch) (hs : e.Zone s) : Recovery e hs := by
  intro I _ b k q r A lo hi le t y L
  let l : (L.roster hs lo).Lift := ⟨r,hi.cut,le⟩
  obtain ⟨_,h⟩ := l.turnsAt
  exact h.inverse

end P6.Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SyntheticRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Cameo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Twin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RealTrained
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-! Commuting masks between slots via a spectator jet. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open P3 Jets P4 Masks Splice SharedCat Filter

variable (R : Realization) [R.World] (x : ℝ) (s t : PencilSlot)
variable {I J : Type} [Fintype I] [Fintype J]
variable {A : Table s.P s.a I} {C : Table t.P t.a J}

public lemma mask_commute_aux (hs : s.P.Fit) (ht : t.P.Fit) (hne : s ≠ t)
    (hA : A.Valid) (hC : C.Valid) (a : Set I) (c : Set J) :
    Commute (R.mask x s A a) (R.mask x t C c) := by
  obtain ⟨p,l,r⟩ : ∃ p, A.Admissible p ∧ C.Admissible p := by
    obtain ⟨p,l⟩ := hA
    obtain ⟨q,r⟩ := hC
    have pin := l.pin.sup r.pin
    exact ⟨_,l.mono le_sup_left pin, r.mono le_sup_right pin⟩
  let D : Twin := ⟨s,t,hs,ht,hne⟩
  let v : Place ℚ := (Classical.ofNonempty : AbsPlace).base
  let w : PlaceOver v := ⟨Classical.ofNonempty,rfl⟩
  let U := Pane.band v 0 1
  apply sub_eq_zero.mp
  apply R.perform_ext
  intro n hn
  obtain ⟨F,lprod,rprod,res,⟨P,rfl⟩,⟨Q,rfl⟩⟩ :=
    ((R.eventually_production x n s hs l U).and
      ((R.eventually_production x n t ht r U).and ((eventually_res U p).and
        ((Plate.eventually_plate D.program false l.valid).and
          (Plate.eventually_plate D.program true r.valid))))).exists
  have hx : w ∈ (active U).U := by
    change 0 < (Pane.band v 0 1).depth w.lab
    simp [Pane.band_depth]
  let k : Cells U F := ⟨_,(active U).res_mem_places F hx⟩
  have hz : (sector U k).U ≠ ⊥ := by
    intro e; have := mem U k; rw [e] at this; exact this
  specialize lprod k
  specialize rprod k
  have below : (sector U k).Below (p+p) (val p k + val p k) :=
    fun y hy => add_le_add (res k |>.below y hy) (res k |>.below y hy)
  have m := R.mask_admits x s hs l a
  have u := R.mask_admits x t ht r c
  rw [map_zero]
  refine (R.mirrors x n ((m.mul u).sub (u.mul m)) below).detect hz ?_
  intro h d
  have af := lprod.costs a
  have cf := rprod.costs c
  rw [map_sub, map_mul, map_mul, cue_sub (af.mul cf) (cf.mul af) le_rfl,
    sub_eq_zero, ← add_assoc, cue_mul af cf le_rfl le_rfl, cue_mul cf af le_rfl le_rfl]
  apply lprod.action.commute rprod.action
  intro j
  have tr := R.trained x n
  let W := tr.local D.program ((active U).places_below k.property)
  exact P.can_spectator (show (pt U k).val.res F = k.val from mem U k)
    (P.pairing (P.reg tr) W) lprod.sound.detects (by decide : true ≠ false)
    (hb := Q.good j) ((Q.pairing (Q.reg tr) W).jet j) _ (l.affordable ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Color

/-!
# Two switch formulas

At fixed root and band (with any spoke restriction,
sheet increase, cutoff increase). Also for root change,
from low to high cap with length guard.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.WX.Pose.Lays
open P3.Stars

variable {C : Context} {W : WX C} [Nonempty W.α]
variable {p q : W.Pose} {X Y : W.α → Ribbon}
variable (hx : p.Lays X) (hy : q.Lays Y)

lemma ferry_same (s : W.Probe) {a : W.Cap} (v : W.Plc) {k : W.Depth} (l : W.Depth)
    (ha : v.get a = -k) (e : p.root = q.root) (h : ∀ i, (X i).Switch (Y i)) :
    hx.Ferry hy s v l l ha ha
      ((Ribbon.res C (X s.i) (Y s.i)).localMap (v s.i)) (p.go q X Y s.i) := by
  have r (i) : (X i).star.root = (Y i).star.root := by rw [← hx.root,← hy.root,e]
  have z : hx.twist ≤ hy.twist :=
    (hx.twist_le_iff hy.toSample).mpr (fun i => (h i).base)
  apply hx.ferry_switch hy s v l l ha ha h
  · exact fun i => (Aster.buys_same (r i)).mpr le_rfl
  · exact fun i => (Ribbon.pays_same (r i)).mpr le_rfl
  · intro i
    apply (Aster.buys_same (r i)).mpr
    simp [Ribbon.charge_same (r i)]
  · rw [charge,hx.ticket_same hy e,map_zero,add_zero,top,top,e]
    exact add_le_add_left z _

end BSD.P4.WX.Pose.Lays

namespace BSD.P3.Raw.Cabin.Covers
open P4 P2 Pin

variable {C : Context} {b : Cabin C} {D E : Sheet C} {a a' : Spokes}
variable (h : b.Covers D a) (j : b.Covers E a') (A : Primary)
variable {c d : ℝ} (p : Nat.Primes) (n : ℕ)
variable {o r : Ceiling} {v : Place ℚ} {k k' : ℝ} (l l' : ℝ)
variable (eo : o v = -k) (er : r v = -k')

private lemma cross
    (hf : (h.lays (A.pitch c)).Ferry (j.lays (A.pitch d)) (b.micProbe p n) (b.plc0 v)
      (b.dp0 l) (b.dp0 l') (b.get0 eo) (b.get0 er)
      ((Ribbon.res C (D.insert a A c) (E.insert a' A d)).localMap v)
      (h.pose.go j.pose (fun _ => D.insert a A c) (fun _ => E.insert a' A d) ()))
    {f : WOp (b.timbre a.root (A.pitch c)) (b.timbre a'.root (A.pitch d))}
    (e : h.pose.go j.pose (fun _ => D.insert a A c) (fun _ => E.insert a' A d) () = f) :
    h.Relay j (A.pitch c) (A.pitch d) p n l l' eo er
      ((D.deckRes E a a' A c d p n).localMap v) f := by
  subst f
  exact h.relay_of_ferry j _ _ p n l l' eo er hf

local instance cross_unit : Nonempty b.W.α := ⟨()⟩

lemma relay_same (de : D ≤ E) (le : a ≤ a') (root : a.root = a'.root) (cd : c ≤ d) :
    h.Relay j (A.pitch c) (A.pitch d) p n l l eo eo
      ((D.deckRes E a a' A c d p n).localMap v)
      (WAtom.coeff (.ins (.plus A) (b.axis a.root) c)
        (.ins (.plus A) (b.axis a'.root) d) 1).op := by
  have s : (D.insert a A c).Switch (E.insert a' A d) :=
    .primary le de (Stars.Aster.canSwitch_same root cd) A
  have e : h.pose.root = j.pose.root := congrArg b.axis root
  exact h.cross j A p n l l eo eo
    ((h.lays (A.pitch c)).ferry_same (j.lays (A.pitch d))
      (b.micProbe p n) _ (b.dp0 l) (b.get0 eo) e (fun _ => s))
    (WX.Pose.go_primary_same (X := fun _ => D.ribbon a) (Y := fun _ => E.ribbon a')
      (c := fun _ => c) (d := fun _ => d) () e)

lemma relay_move (de : D ≤ E) (le : a ≤ a') (root : a.root ≠ a'.root)
    (cd : a.CanSwitch a' c d) (low : o ≤ 0) (high : a.cost a' A ≤ r)
    (guard : a.Buys a' v (-(l-k)) (-(l'-k'))) :
    h.Relay j (A.pitch c) (A.pitch d) p n l l' eo er
      ((D.deckRes E a a' A c d p n).localMap v)
      (WAtom.tran A (b.axis a'.root) (b.axis a.root) d c
        (revCut (a.connector a').seamCut) true (Pole.uniform (a.cost a' A))).op := by
  have s : (D.insert a A c).Switch (E.insert a' A d) := .primary le de cd A
  have e : h.pose.root ≠ j.pose.root := fun f => root (b.axis_inj h.root j.root f)
  exact h.cross j A p n l l' eo er
    ((h.lays (A.pitch c)).ferry_low (j.lays (A.pitch d))
      (b.micProbe p n) _ (b.dp0 l) (b.dp0 l') (b.get0 eo) (b.get0 er)
      (fun _ => s) (fun _ => guard) (fun _ => low) (fun _ => high))
    (WX.Pose.Lays.go_primary_move (X := fun _ => D.ribbon a) (Y := fun _ => E.ribbon a')
      (c := fun _ => c) (d := fun _ => d) (h.lays (A.pitch c)) () e le)

end BSD.P3.Raw.Cabin.Covers

end OAI.NumberTheory.BirchSwinnertonDyer

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mooring
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.TailCosts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.DecayLemmas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.TestZero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotSh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotPre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian

/-! # Attaining the marker fee

Project a map to a physical-duration window. If it comes from
every shorter duration, these are factorizations through the
tails of the window. Their length tends to zero, so this projection
is zero. Thus we can divide by that window cut.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 Selvage SharedCat _root_.CategoryTheory CategoryTheory Limits Filter
open scoped SharedCat.Cut Topology

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

open STw (width)

variable {x y : Wrd I} (i : I) (ps : List (Cut (SBase p I)))

lemma small_windows
    (hy : ∀ t, QSlot.Regular (S.X y) (width p i t :: ps.map STw.plainCut))
    (d : STw p I) :
    Tendsto (fun t => S.len ((Γ (S.slot y (width p i t :: ps.map STw.plainCut))).obj
      (d + (width p i t).val))) (𝓝[>] 0) (𝓝 0) := by
  let τ : TMap (SBase p I) (STw p I) := LegTwist.slice d.leg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((S.pin_decay y d.leg i).total ps d.twist) (fun _ => bot_le) (fun t => ?_)
  let qs := physPin p i t :: ps
  let a := d.twist + (physPin p i t).val
  have ta : τ a = d + (width p i t).val := τ.add ..
  dsimp only
  rw [← ta]
  have h := QRel.iso ((KSlot.precomp τ (RΓ (S.X y)) qs).app a)
  have e := S.len.len_iso ((h.trans ((hy t).slot_rel.app (τ a))).homologyIso 0 ≪≫ Γzero _ _)
  exact e.ge.trans (len_le_amount ..)

open QSlot

public theorem window_zero
    (hx : Regular (S.X x) (ps.map STw.plainCut))
    (hy : ∀ t, Regular (S.X y) (width p i t :: ps.map STw.plainCut))
    (d : STw p I)
    (f : Sat (S.slot x (ps.map STw.plainCut)) (S.slot y (ps.map STw.plainCut))
      (d + (width p i 1).val))
    (h : ∀ (t : NNReal), 0 < t → (ht : t ≤ 1) →
      ∃ g : Sat _ _ (d + (width p i t).val),
        g.relax (add_le_add_right (show (width p i t).val ≤ (width p i 1).val from
          (width p i).monotone' ht) d) = f) :
    f.qslot [width p i 1] = 0 := by
  let Y := S.slot y (ps.map STw.plainCut)
  suffices f.append (QSlot.π Y [width p i 1]) = 0 from
    (f.qslot_eq_zero_iff _).mpr fun a b e => congrArg (fun k => Sat.app k a b e) this
  refine S.zero_of_rk ((S.isPMat x).qslot hx) ((S.isPMat y).qslot (hy 1)) (fun a => ?_)
  refine le_antisymm (ge_of_tendsto (S.small_windows i ps hy (a+d)) ?_) bot_le
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  obtain ⟨g,hg⟩ := h t ht.1 ht.2
  let b := a + d + (width p i t).val
  let c := a + (d + (width p i 1).val)
  let q := width p i (1-t)
  have eq : width p i t + q = width p i 1 := by rw [← map_add, add_tsub_cancel_of_le ht.2]
  have le : b + q.val ≤ c := by
    unfold b c
    rw [← eq, add_assoc (a+d), add_assoc]
    exact le_rfl
  have fac : (f.append (QSlot.π Y [width p i 1])).app a c le_rfl =
      ((g.append (QSlot.π Y [width p i t])).app a b (add_assoc a d _).ge) ≫
      (tailTo Y _ q _ eq.ge).app b c le := by
    rw [← hg, Sat.append_app, Sat.relax_app, Sat.append_app,
      Category.assoc, π_tailTo, Sat.post_assoc]
  erw [fac, CategoryTheory.Functor.map_comp]
  exact (S.len.rk_comp_le_left ..).trans (S.len.rk_le_len_target _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

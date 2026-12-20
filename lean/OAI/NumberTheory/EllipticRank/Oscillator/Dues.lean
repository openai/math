module
public import OAI.NumberTheory.EllipticRank.HX.Fares
public import OAI.NumberTheory.EllipticRank.Oscillator.Outrigger
public import OAI.NumberTheory.EllipticRank.Oscillator.Weigh

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Square Igneous NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

namespace Square.Station.Scope

variable {z : Station} (p : z.Scope)

theorem height_head {M} (m : z.Thin M) (U : p.tape.Sub) :
    z.height ((p.head M).image U).zone + z.height ((p.head M).dusk U).zone ≤
      z.height U.zone := by
  have i := image_strut m p.width p.width (by trop)
  have e : p.head M = (z.v _).map _ _ i := by
    ext x
    rw [← Zone.val_inj,Zone.val_map]
    exact (p.head_thin m x).symm
  rw [e,Zone.map,Descends.zone_image,Hom.dusk,Sub.zone_inf,Hom.ker,Descends.zone_preimage]
  change z.height (U.zone.image (z.strut M) ⊔ ⊥) +
    z.height (U.zone ⊓ p.tape.num.whereIn (z.strut M) ⊥) ≤ _
  have a : U.zone ⊓ p.tape.num.whereIn (z.strut M) ⊥ = U.zone.ker (z.strut M) := by
    ext; simp
    exact fun h _ => U.hi h
  rw [a,sup_bot_eq,add_comm]
  exact z.Q.ht_isWeight.grade ..

end Square.Station.Scope

namespace Archive
open Butterfly

variable (z : Archive) {s : Slot} (a : s.Good z.main.u)

theorem tariff :
    (z.rigAt a).Tariff (fun U => z.main.height U.zone) := by
  have := z.main.g_small
  exact {
    legal := by legal
    lip := ⟨z.main.Q.lip,fun u v => by simpa only [Sub.leak_zone] using z.main.Q.ht_change u.zone v.zone⟩
    sup _ _ := z.main.Q.ht_isWeight.sup_le ..
    split _ _ := Station.Scope.height_head _ (z.main.slat_thin _) _
    perm _ u := le_trans (le_add_of_nonneg_right (z.main.Q.ht_isWeight.nonneg _))
      (Station.Scope.height_head _ (z.main.prism_thin _) u) }

/-- Paving before swap, from restrictions of fine cuts: zero height. -/
theorem dues [z.main.C.FullStock] (F : z.craft a) (h : z.Afloat a F) :
    z.main.height (z.armada _ F).zone = 0 := by
  have := z.main.g_small
  refine le_antisymm ((z.tariff a).bound (z.win ..) |>.trans_eq ?_) (z.main.Q.ht_isWeight.nonneg _)
  have e i : z.main.height ((z.wake a F).val i).zone = 0 := by
    let j := z.mouth (z.marina.send i)
    obtain ⟨u,b,w⟩ := h j
    change z.main.height (F.val.val j).zone = _
    rw [← w]
    change z.main.height (u ⊓ z.main.v _ ⊔ ⊥) = _
    rw [sup_bot_eq]
    exact z.main.Q.ht_isWeight.inf_zero b.ht (z.main.ht_v _)
  exact (congrArg ravg (funext e)).trans (ravg_const _)

end Archive
end OAI.NumberTheory.RankCircuits

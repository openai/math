module

import Mathlib.Tactic.FieldSimp
public import OAI.NumberTheory.Langlands.BlochKato.Cart.Loft.LoftHall
import OAI.NumberTheory.Langlands.BlochKato.Passive
public import OAI.NumberTheory.Langlands.EN.Calorific
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.Mark.Register
import OAI.NumberTheory.Langlands.Mark.Exists

/-!
# Site interaction on stabilization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato


open Section ArithmeticIntersections.Packet Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]


namespace Cart.Loft

open Langlands

variable {C : Cart F} {R : Scope F.Generic F.Model} {P : R.Pool}
  (h : C.Loft R P)
variable [Scope.RoomAPI] [Scope.SunAPI] [Fam.SweepAPI] [StabilizeAPI]
variable {A A' : Lab finiteKit}

open _root_.Filter _root_.Topology

include h

omit [Scope.RoomAPI] [StabilizeAPI] in
theorem bar_line (p : Place A) : IsGeoLine (C.bar R p.wires) :=
  fun a b => by rw [h.dist_bar p.isReg,h.bar_zero p.isReg]

theorem hall_heat (p : Place A) :
    Calorific (h.hall p) (C.bar R p.wires) where
  dist_le _ _ := (h.hall_dist ..).le
  norm _ := by rw [← h.hall_zero p,h.hall_dist]
  anchor_eq := h.hall_anchor p
  line := h.bar_line p

omit [Scope.RoomAPI] in
theorem draw_heat (p : Place A) :
    Calorific (fun x => R.sun (C.draw p x)) (C.bar R p.wires) where
  dist_le x y := (h.valid.sf.sun_dist ..).trans (h.cart.dist_draw p x y).le
  norm x := by rw [h.valid.sf.sun_norm, ← h.cart.draw_zero p, h.cart.dist_draw]
  anchor_eq _ := by rw [h.cart.draw_anchor]; rfl
  line := h.bar_line p

theorem limit_pair (p : Place A) (x y) :
    Tendsto (fun u =>
      pairing (R.sun (C.draw p (dilate u x))) (h.hall p y) / u)
      atTop (𝓝 (h.j x y)) := by
  rw [h.value p,h.valid.sf.J_eq]
  simp only [h.cart.draw_dilate, ← h.valid.sf.dir_ray]
  exact Tits.tendsto_neg_busemann ..

theorem warm_left (x : State C.X A) (y t) : h.j (warm x t) y = h.j x y + t * lon y := by
  have := h.cart.cone
  obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
  refine tendsto_nhds_unique (h.limit_pair p ..) (((h.limit_pair p x y).add_const _).congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  rw [dilate_warm _ _ hu.le, (h.draw_heat p).warm_pair (h.hall_heat p)]
  field_simp

theorem warm_right (x : State C.X A) (y t) : h.j x (warm y t) = h.j x y + t * lon x := by
  have := h.cart.cone
  obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
  refine tendsto_nhds_unique (h.limit_pair p ..) (((h.limit_pair p x y).add_const _).congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  rw [pairing_comm _ (h.hall p (warm ..)), (h.hall_heat p).warm_pair (h.draw_heat p),
    lon_dilate _ hu.le, pairing_comm (h.hall ..)]
  field_simp

open scoped Pointwise

theorem law : h.j.Law where
  zero_left {A} y := by
    obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
    rw [h.value p,h.cart.draw_zero,h.valid.sf.J_zero_left]
  zero_right {A} x := by
    obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
    rw [h.value p,h.hall_zero,h.valid.sf.J_zero_right]
  lip {A} x y z w := by
    obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
    simp only [h.value p]
    rw [mul_comm, ← h.cart.dist_draw p, ← h.hall_dist p, sub_sub_sub_comm]
    exact h.valid.sf.J_lip ..
  dilate_left {A} x y t ht := by
    obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
    rw [h.value p,h.value p,h.cart.draw_dilate,h.valid.sf.J_dilate _ _ ht]
  concave {A} x := by
    obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
    refine ⟨fun _ _ _ _ _ _ _ => trivial, ?_⟩
    intro _ _ _ _ _ i k
    simp only [h.value p,(h.hall_iso p).interp]
    exact (h.valid.sf.J_concave _).2 trivial trivial i k
  push_both {A A'} g x y := by
    obtain ⟨p⟩ : Nonempty (Place A') := inferInstance
    rw [h.value p,h.cart.draw_push,h.hall_push, ← h.value]
  warm_left := h.warm_left
  warm_right := h.warm_right
  passive_left {A A'} x y z := by
    obtain ⟨q⟩ : Nonempty (Place A') := inferInstance
    obtain ⟨p,d⟩ := Place.exists_disjoint A q.isReg.local'
    rw [h.value (A := A.prod A') (p.prod q d), h.value p, h.cart.draw_tens,h.hall_tens,
      h.hall_zero,h.pool.tensor_zero (h.hall_mem p z)]
    exact h.passive_left (C.mean_draw ..)
      ((apart_of_on (h.cart.draw_on q y) (h.cart.draw_on p x) d.symm).prod
       (apart_of_on (h.cart.draw_on q y) (h.hall_on p z) d.symm)) (h.hall_mem ..)
  passive_right {A A'} x z w := by
    obtain ⟨q⟩ : Nonempty (Place A') := inferInstance
    obtain ⟨p,d⟩ := Place.exists_disjoint A q.isReg.local'
    rw [h.value (A := A.prod A') (p.prod q d), h.value p, h.cart.draw_tens,h.hall_tens,
      h.cart.draw_zero, add_zero]
    have i := p.isReg.local'
    exact h.passive_right i (h.cart.draw_on p x).2.1 (C.mean_draw ..) (h.hall_on p z).2.1
      (h.hall_mem ..) ⟨h.hall_mem ..,
        i.apart_set.mpr ⟨_,q.isReg.local',(h.hall_on q w).2.1,d.symm⟩⟩
  sector {A A' A''} x y z w := by
    obtain ⟨q⟩ : Nonempty (Place A') := inferInstance
    obtain ⟨p,d⟩ := Place.exists_disjoint A q.isReg.local'
    obtain ⟨r,e⟩ := Place.exists_disjoint A'' (p.prod q d).isReg.local'
    have k := Set.disjoint_union_left.mp e.symm
    let pq : Place (A.prod A') := p.prod q d
    simp only [h.value (A := (A.prod A').prod A'') (pq.prod r e.symm),
      h.cart.draw_tens]
    simp only [pq,h.cart.draw_tens,h.cart.draw_dilate,h.cart.draw_zero,add_zero,zero_add]
    have i := h.cart.draw_on p x
    have j := h.cart.draw_on q y
    have l := h.cart.draw_on r z
    exact h.unfold.sector (apart_of_on i j d) (apart_of_on i l k.1) (apart_of_on j l k.2) _

theorem covers : h.site.Covers P where
  toRealizes := h.realizes
  law := h.law
  swap := h.venue_law.swap
  mem := h.hall_mem
  tens := h.hall_tens
  surj := h.hall_surj

end Cart.Loft

end OAI.NumberTheory.Langlands.BlochKato

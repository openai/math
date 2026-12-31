module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotJoin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TestTransport
import OAI.NumberTheory.Langlands.Profile.Jordan.JordanOps

/-!
# Pairs of charts and triangle joins
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} {S : Space}

namespace Slots

/-- Charts on distinct wires, with interpolation and mobility. -/
structure Pair (A : Slots G ι S) (P Q : Chart G ι) : Prop where
  mds : A.MDS
  mobile : A.Mobile
  sep : P.wire ≠ Q.wire

variable {A : Slots G ι S} {P Q : Chart G ι}

theorem Generated.pair (h : A.Generated) (sep : P.wire ≠ Q.wire) : A.Pair P Q :=
  ⟨h.mds, h.mobile, sep⟩

namespace MDS

variable (h : A.MDS)
include h

theorem slot_eq_of_dist {X Y} (e : dist X Y = 0) (P : Chart G ι) :
    A.slot P X = A.slot P Y := by
  have b := (h.slot_interp P).dist_le X Y
  rw [one_mul, e] at b
  exact dist_le_zero.mp b

/-- Slot property stable under finite joins can be proved locally. -/
theorem slot_join {r : Cut S → Prop} (l : r (A.obj P).lo)
    (s : ∀ {D D'}, r D → r D' → r (D ⊔ D')) :
    SlotJoin (fun X => r (A.slot P X)) where
  zero := by rwa [A.slot_zero]
  sup x y := by rw [h.slot_sup]; exact s x y
  change e x := by rwa [← h.slot_eq_of_dist e]

theorem atPack_join (p : Pack) {r : Cut S → Prop} (l : r ⊥)
    (s : ∀ {D D'}, r D → r D' → r (D ⊔ D')) :
    SlotJoin (fun X => r (A.atPack p X)) := by
  simp_rw [← A.slot_chart]
  exact h.slot_join (by rw [h.obj_chart]; exact l) s

end MDS

namespace Pair

open Langlands

variable (h : A.Pair P Q)
include h

theorem symm : A.Pair Q P :=
  ⟨h.mds, h.mobile, h.sep.symm⟩

theorem cut (X Y) : A.Pair (P.cut X) (Q.cut Y) :=
  ⟨h.mds, h.mobile, h.sep⟩

theorem apart : Apart P Q := Chart.apart_iff.mpr h.sep

theorem apart_obj : Apart (A.obj P) (A.obj Q) :=
  h.mobile.apart_obj (h.mobile.apart_obj h.apart.symm).symm

theorem apart_slot (X Y) : Apart (A.slot P X) (A.slot Q Y) :=
  h.mobile.apart_slot (h.mobile.apart_slot h.apart.symm X).symm Y

theorem apart_obj_slot (X Y) : Apart (A.obj P, A.slot P X) (A.obj Q, A.slot Q Y) := by
  have e := ((h.mobile.apart_obj h.apart.symm).prod (h.mobile.apart_slot h.apart.symm X)).symm
  exact (h.mobile.apart_obj e).prod (h.mobile.apart_slot e Y)

theorem rk_box : (A.box P Q).rk = max P.width 0 * max Q.width 0 := by
  rw [box, Ivl.rk_tensor (A.bare_obj _) h.apart_obj.symm,
    h.mds.rk_obj, h.mds.rk_obj]

theorem size_rect (X Y) :
    (A.box P Q).size (A.rect P Q X Y) =
      min (max P.width 0) X.mass * min (max Q.width 0) Y.mass := by
  rw [box, rect, Ivl.size_rect (h.mds.has_slot P X) (h.mds.has_slot Q Y)
    (A.bare_obj _) (h.apart_obj_slot X Y).symm, h.mds.size_slot, h.mds.size_slot]

theorem rect_zero_left (Y) : A.rect P Q 0 Y = (A.box P Q).lo := by
  rw [rect, A.slot_zero, Ivl.rect_lo_left _ (h.mds.has_slot Q Y)]; rfl

theorem rect_zero_right (X) : A.rect P Q X 0 = (A.box P Q).lo := by
  rw [A.rect_comm, h.symm.rect_zero_left, A.box_comm]

theorem rect_sup_left (X X' Y) :
    A.rect P Q (X ⊔ X') Y = A.rect P Q X Y ⊔ A.rect P Q X' Y := by
  rw [rect, h.mds.slot_sup, Ivl.rect_sup_left _ _
    (A.bare_slot Q Y) (h.apart_slot X Y).symm (h.apart_slot X' Y).symm]
  rfl

theorem rect_sup_right (X Y Y') :
    A.rect P Q X (Y ⊔ Y') = A.rect P Q X Y ⊔ A.rect P Q X Y' := by
  simp only [A.rect_comm P Q, h.symm.rect_sup_left]

theorem rect_mono {X X' Y Y'} (e : X ≤ X') (f : Y ≤ Y') :
    A.rect P Q X Y ≤ A.rect P Q X' Y' :=
  sup_le_sup (Cut.tensor_mono (h.mds.slot_mono P e) (h.mds.slot_mono Q f)) le_rfl

variable {r : Cut S → Prop} (l : r (A.box P Q).lo) (u : ∀ {D D'}, r D → r D' → r (D ⊔ D'))
include l u

theorem rect_join_left (Y) : SlotJoin (fun X => r (A.rect P Q X Y)) where
  zero := by rwa [h.rect_zero_left]
  sup x y := by rw [h.rect_sup_left]; exact u x y
  change e x := by rw [rect, ← h.mds.slot_eq_of_dist e]; exact x

theorem rect_join_right (X) : SlotJoin (fun Y => r (A.rect P Q X Y)) := by
  simp_rw [A.rect_comm P Q]
  exact h.symm.rect_join_left (by rwa [A.box_comm]) u X

variable [T2Space G]

theorem tile_local (i) (s t : Strip G)
    (g : ∀ x ∈ closure s.cell.set, ∀ y ∈ closure t.cell.set,
      ∀ᶠ c in t.cell.micro y, ∀ᶠ d in s.cell.micro x,
        r (A.tile P Q i (s.onCell d) (t.onCell c))) :
    r (A.tile P Q i s t) :=
  SlotJoin.pair_local (h.rect_join_left l u) (h.rect_join_right l u) s t i i g

end Pair
end Slots

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem TestAt.eventually {f : Profile G} {a b : ℝ} {z : TimeGroup G}
    (h : TestAt f a b z) : ∀ᶠ z' in 𝓝 z, TestAt f a b z' := by
  obtain ⟨c, hc, h⟩ := h
  have k : Continuous (fun z : TimeGroup G => b+a/scale z) :=
    continuous_const.add (continuous_const.div continuous_scale (fun _ => (scale_pos _).ne'))
  filter_upwards [k.continuousAt.eventually (gt_mem_nhds hc), eventually_eventually_nhds.mpr h]
    with z' e e' using ⟨c, e, e'⟩

theorem TestAt.micro {f : Profile G} {s t : Strip G} {x y}
    (h : TestAt f s.age t.age (y*x⁻¹)) :
    ∀ᶠ c in t.cell.micro y, ∀ᶠ d in s.cell.micro x,
      Test f (s.onCell d) (t.onCell c) := by
  have k : ContinuousAt (fun p : TimeGroup G × TimeGroup G => p.2*p.1⁻¹) (x, y) := by
    fun_prop
  obtain ⟨U, hU, V, hV, f⟩ := mem_nhds_prod_iff.mp (k.eventually h.eventually)
  filter_upwards [t.cell.small_micro hV] with c hc
  filter_upwards [s.cell.small_micro hU] with d hd
  intro u hu v hv
  exact f (a := (u, v)) ⟨hd hu, hc hv⟩

namespace Slots

variable [T2Space G] {A : Slots G ι S} {P Q : Chart G ι} {f g : Profile G}

namespace Pair
variable (h : A.Pair P Q)
include h

/-- If each positive strict test level can be reached by some triangle already
contained in D (may vary pointwise), the triangle is contained in D. -/
theorem triOn_le_local {D} {E}
    (l : (A.box P Q).lo ≤ D)
    (k : ∀ (z : TimeGroup G) (r : ℝ), 0 < r → r < f.lower z →
      ∃ g : Profile G, r < g.lower z ∧ A.triOn P Q g E ≤ D) :
    A.triOn P Q f E ≤ D := by
  refine A.triOn_le_of P Q l fun i hi s t ht => ?_
  refine h.tile_local (r := (· ≤ D)) l sup_le i s t ?_
  intro x hx y hy
  obtain ⟨g, hg, le⟩ := k _ _ (add_pos t.pos (div_pos s.pos (scale_pos _)))
    ((testAt_iff_lt_lower ..).mp (ht x hx y hy))
  have test := TestAt.micro (s := s) (t := t) ((testAt_iff_lt_lower ..).mpr hg)
  exact test.mono fun c f => f.mono fun d e => (A.tile_le_triOn P Q hi e).trans le

theorem triOn_sup_lsc (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) (E) :
    A.triOn P Q (f ⊔ g) E = A.triOn P Q f E ⊔ A.triOn P Q g E := by
  refine le_antisymm (h.triOn_le_local ((A.has_triOn ..).1.trans le_sup_left) ?_)
    (sup_le (A.triOn_mono P Q le_sup_left Subset.rfl)
      (A.triOn_mono P Q le_sup_right Subset.rfl))
  intro z r _ hr
  have e : r < max (f z) (g z) := hr.trans_le (Profile.lower_le _ z)
  rcases lt_max_iff.mp e with t | t
  · exact ⟨f, by rwa [Profile.lower_eq hf], le_sup_left⟩
  · exact ⟨g, by rwa [Profile.lower_eq hg], le_sup_right⟩

theorem tri_sup_lsc (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) :
    A.tri P Q (f ⊔ g) = A.tri P Q f ⊔ A.tri P Q g :=
  h.triOn_sup_lsc hf hg univ

end Pair

namespace Seams
variable (u : A.Seams) (hpq : P.wire ≠ Q.wire)
include u hpq

omit [T2Space G] in
theorem tri_mono_ae (hf : f.Jordan) (hg : g.Jordan)
    (e : f.toFun ≤ᵐ[kappa G] g.toFun) :
    A.tri P Q f ≤ A.tri P Q g := by
  have eq : A.tri P Q g = A.tri P Q (f ⊔ g) := by
    refine Ivl.eq_of_le_of_size_ge (A.tri_mono P Q le_sup_right) (I := A.box P Q) ?_
    rw [u.size hpq, u.size hpq]
    refine (u.market.congr (hf.sup hg) hg ?_ _ _).le
    rw [Profile.dist_eq_zero_iff]
    exact e.mono fun _ hz => max_eq_right hz
  exact (A.tri_mono P Q (le_sup_left (b := g))).trans eq.ge

omit [T2Space G] in
theorem tri_congr (hf : f.Jordan) (hg : g.Jordan) (e : dist f g = 0) :
    A.tri P Q f = A.tri P Q g := by
  rw [Profile.dist_eq_zero_iff] at e
  exact le_antisymm (u.tri_mono_ae hpq hf hg e.le) (u.tri_mono_ae hpq hg hf e.ge)

theorem tri_sup_jordan (hf : f.Jordan) (hg : g.Jordan) :
    A.tri P Q (f ⊔ g) = A.tri P Q f ⊔ A.tri P Q g := by
  rw [← A.tri_lower P Q f, ← A.tri_lower P Q g,
    ← (u.pair hpq).tri_sup_lsc f.lowerSemicontinuous_lower g.lowerSemicontinuous_lower]
  refine u.tri_congr hpq (hf.sup hg) (hf.lower.sup hg.lower) ?_
  rw [Profile.dist_eq_zero_iff]
  exact (hf.lower_ae_eq.sup hg.lower_ae_eq).symm

end Seams
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

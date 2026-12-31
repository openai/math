module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutCore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWrap
import OAI.NumberTheory.Langlands.RawPP.Model.RelModel

/-!
# Matrix graphs and coordinate projections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Pt
namespace Cut

variable {S : PP Mat} {a b c : Mat} {x y : Pt S}
variable (e : Frame a) (f : Frame b) (u : Mor a b)

theorem pair_mem_graph :
    pair x y ∈ graph e f u ↔ ∃ z, e.pack z = x ∧ f.pack (S.model.act u z) = y := by
  simp [graph, pair_mem_place]

@[simp] theorem pack_mem_graph (z : S.model.El a) (y : Pt S) :
    pair (e.pack z) y ∈ graph e f u ↔ f.pack (S.model.act u z) = y := by
  simp [pair_mem_graph]

theorem pair_mem_graph_iff :
    pair x y ∈ graph e f u ↔ x.In e.range ∧ f.pack (S.model.act u (e.read x)) = y := by
  constructor
  · rw [pair_mem_graph]
    rintro ⟨z, rfl, rfl⟩
    rw [Frame.read_pack]
    exact ⟨e.pack_in z, rfl⟩
  · rintro ⟨hx, hy⟩
    exact (pair_mem_graph ..).mpr ⟨_, Frame.pack_read hx, hy⟩

@[simp] theorem dom_graph : (graph e f u : Cut S).dom = place e ⊤ := by
  ext; simp [mem_dom, pair_mem_graph_iff]

@[simp] theorem mulVal_graph : (graph e f u : Cut S).mulVal = ⊥ := by
  ext
  rw [mem_mulVal, ← e.pack_zero, pack_mem_graph, map_zero, Frame.pack_zero, mem_bot, eq_comm]

theorem image_graph (p : S.pred a) :
    (graph e f u).image (place e p) = place f (S.map u p) := by
  ext
  simp [mem_image, mem_place, S.model.mem_map]

theorem pre_graph (q : S.pred b) :
    (graph e f u).rev.image (place f q) = place e (S.pre u q) := by
  ext
  simp [mem_image, mem_place, S.model.mem_pre, pair_mem_graph]

theorem ran_graph :
    (graph e f u : Cut S).ran = place f (S.map u ⊤) := by
  rw [← image_dom, dom_graph, image_graph]

theorem ker_graph :
    (graph e f u : Cut S).ker = place e (S.pre u ⊥) := by
  rw [← pre_graph e f, place_bot, image_bot, mulVal_rev]

theorem hom_graph :
    (graph e f u : Cut S).Hom (place e ⊤).ivl (place f ⊤).ivl where
  rel := Rel.mk (dom_graph ..).le ((ran_graph ..).le.trans (place_le_place.mpr le_top)) bot_le bot_le
  dom := dom_graph ..
  mulVal := mulVal_graph ..

open scoped Ac in
theorem seq_graph (g : Frame c) (v : Mor b c) :
    (graph e f u : Cut S) ≫ₖ graph f g v = graph e g (u ≫ₐ v) := by
  refine ext_pair fun x y => ?_
  simp [pair_mem_seq, pair_mem_graph]

theorem graph_aid :
    (graph e e (aid _) : Cut S) = (place e ⊤).diag := by
  refine ext_pair fun x y => ?_
  rw [pair_mem_diag, mem_place_top, pair_mem_graph_iff, S.model.act_aid]
  exact and_congr_right fun hx => by rw [Frame.pack_read hx]

variable (K : Finset Key) (k l : Key)

theorem pair_mem_axTo :
    pair x y ∈ axTo k ↔ x ∈ unit ∧ (Frame.single k).pack (x 0) = y := by
  rw [axTo, pair_mem_graph_iff, S.model.act_aid, Frame.range_single, Frame.read_single, mem_unit]

theorem pair_mem_axFrom :
    pair x y ∈ axFrom K k ↔ x ∈ axis K ∧ (Frame.single 0).pack (x k) = y := by
  rw [axFrom, pair_mem_graph_iff, axis, mem_place_top, Frame.act_change]
  exact and_congr_right fun hx => by rw [Frame.pack_read hx, Frame.read_single]

theorem hom_axTo :
    (axTo k : Cut S).Hom Ivl.unit (axis {k}).ivl := by
  rw [axis_singleton]; exact hom_graph ..

theorem hom_axFrom :
    (axFrom K k : Cut S).Hom (axis K).ivl Ivl.unit :=
  hom_graph ..

@[simp] theorem dom_axTo : (axTo k : Cut S).dom = unit := (hom_axTo _).dom

@[simp] theorem dom_axFrom : (axFrom K k : Cut S).dom = axis K := (hom_axFrom ..).dom

@[simp] theorem mulVal_axTo : (axTo k : Cut S).mulVal = ⊥ := (hom_axTo _).mulVal

@[simp] theorem mulVal_axFrom : (axFrom K k : Cut S).mulVal = ⊥ := (hom_axFrom ..).mulVal

@[simp] theorem put_place_single (p : S.pred Mat.one) :
    put k (place (.single 0) p) = place (.single k) p := by
  rw [put, axTo, image_graph]
  congr 1
  rw [S.eq_iff]; simp [S.model.mem_map]

@[simp] theorem put_unit : put k unit = (axis {k} : Cut S) := by
  rw [unit, put_place_single, axis_singleton]

@[simp] theorem ran_axTo : (axTo k : Cut S).ran = axis {k} := by
  rw [← image_dom, dom_axTo]; exact put_unit k

@[simp] theorem ker_axTo : (axTo k : Cut S).ker = ⊥ := by
  ext
  simp [mem_ker, axTo, pair_mem_graph]
  exact eq_comm

theorem iso_axTo : (axTo k : Cut S).Iso Ivl.unit (axis {k}).ivl :=
  (hom_axTo k).iso (ker_axTo k) (ran_axTo k)

theorem mem_put {X : Cut S} :
    y ∈ put k X ↔ y.In {k} ∧ (Frame.single 0).pack (y k) ∈ X := by
  simp only [put, mem_image, pair_mem_axTo, mem_unit]
  constructor
  · rintro ⟨x, hx, hx', rfl⟩
    rw [Frame.pack_single_same, Frame.pack_single_self hx']
    exact ⟨Frame.in_single k _, hx⟩
  · rintro ⟨hy, hx⟩
    exact ⟨_, hx, Frame.in_single 0 _, by rw [Frame.pack_single_same, Frame.pack_single_self hy]⟩

@[simp] theorem axTo_zero : (axTo 0 : Cut S) = unit.diag := graph_aid _

@[simp] theorem put_zero (X : Cut S) : put 0 X = X ⊓ unit := by
  ext
  simp [put, mem_image, axTo_zero, and_comm]

variable {K k l}

theorem hom_axTo' (h : k ∈ K) : (axTo k : Cut S).Hom Ivl.unit (axis K).ivl where
  rel := Rel.mk (dom_axTo k).le ((ran_axTo k).le.trans
    (axis_mono (Finset.singleton_subset_iff.mpr h))) bot_le bot_le
  dom := dom_axTo k
  mulVal := mulVal_axTo k

theorem axTo_seq_axFrom (h : k ∈ K) :
    (axTo k : Cut S) ≫ₖ axFrom K k = Ivl.unit.ident := by
  refine ((hom_axTo' h).seq (hom_axFrom ..)).eq_of_le (Ivl.unit.hom_ident) (le_pair.mpr ?_)
  intro x z
  simp only [pair_mem_seq, pair_mem_axTo, pair_mem_axFrom, Ivl.pair_mem_ident,
    Ivl.unit_hi, Ivl.unit_lo, mem_bot, sub_eq_zero]
  rintro ⟨_, ⟨hx, rfl⟩, _, rfl⟩
  rw [Frame.pack_single_same, Frame.pack_single_self (mem_unit.mp hx)]
  exact ⟨hx, rfl⟩

theorem axTo_seq_axFrom_ne (h : k ∈ K) (hne : k ≠ l) :
    (axTo k : Cut S) ≫ₖ axFrom K l = Ivl.unit.zero Ivl.unit := by
  refine ((hom_axTo' h).seq (hom_axFrom ..)).eq_zero_of_ran_le ?_
  intro z
  simp only [mem_ran, pair_mem_seq, pair_mem_axTo, pair_mem_axFrom, Ivl.unit_lo, mem_bot]
  rintro ⟨_, _, ⟨_, rfl⟩, _, rfl⟩
  rw [Frame.pack_single_other hne.symm, Frame.pack_zero]

end Cut

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

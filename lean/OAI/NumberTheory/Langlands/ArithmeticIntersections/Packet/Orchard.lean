module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Primary
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rent
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Soft
import OAI.NumberTheory.Langlands.CopiesCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutGraph

/-!
# Packing prize optimizers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped ENNReal
open Cut

namespace Space.Gauge.Opt

variable {S : Space} {h : S.Gauge} {a b : ℝ} {X Y U V B C : Cut S}

lemma sup (u : h.Opt a b X U) (v : h.Opt a b Y V)
    (f : h.Flat B) (g : h.Flat C) (d : Disjoint B C)
    (x : X ≤ B) (y : Y ≤ C) : h.Opt a b (X ⊔ Y) (U ⊔ V) := by
  refine ⟨u.na,u.nb,le_antisymm ?_ (h.soft_le_penalty ..)⟩
  refine (le_self_add.trans (h.penalty_submod u.na u.nb X Y U V)).trans ?_
  rw [u.eq,v.eq,h.soft_sup u.na u.nb f g d x y,
    ENNReal.ofReal_add (h.soft_nonneg ..) (h.soft_nonneg ..)]

lemma flat (ha : 0 ≤ a) (hb : 0 ≤ b) (f : h.Flat X) : h.Opt a b X X :=
  ⟨ha,hb,le_antisymm (by rw [h.penalty_self,f.eq]; exact zero_le) (h.soft_le_penalty ..)⟩

variable {k : Mat} {e : Frame k} {p q : S.pred k}

private lemma img (e f : Frame k) (p : S.pred k) :
    (graph e f (aid k)).image (place e p) = place f p := by
  rw [image_graph, place_inj, S.eq_iff]
  simp [S.model.mem_map]
lemma move (u : h.Opt a b (place e p) (place e q)) (f : Frame k) :
    h.Opt a b (place f p) (place f q) := by
  refine ⟨u.na,u.nb,le_antisymm ?_ (h.soft_le_penalty ..)⟩
  have l := h.penalty_image u.na u.nb (h.flat_graph e f (aid k)) (place e p) (place e q)
  have r := h.soft_image_le u.na u.nb (h.flat_graph f e (aid k)) (place f p)
  rw [img,img,u.eq] at l
  rw [img] at r
  exact l.trans (ENNReal.ofReal_le_ofReal r)

lemma pack {e : Frame Mat.one} {p q : S.pred Mat.one}
    (u : h.Opt a b (place e p) (place e q)) (K : Finset Key) :
    h.Opt a b (copies K p) (copies K q) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
      simpa [copies] using flat u.na u.nb h.flat_bot
  | insert k K d ih =>
      have f r : copies (insert k K) r = (place (.single k) r ⊔ copies K r : Cut S) := by
        simp [copies]
      rw [f,f]
      refine (u.move _).sup ih (h.flat_axis {k}) (h.flat_axis K) ?_
        (place_single_le_axis (by simp) p) (copies_le ..)
      rw [disjoint_iff, ← axis_inter,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr d),axis_empty]

end Space.Gauge.Opt
namespace Slots

open Langlands

open Langlands.TimeGroup _root_.Filter
open scoped Topology

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space} {A : Slots G ι S} {P Q R : Chart G ι} {z : TimeGroup G}
variable {X Y : MP G ι} {x y : Cut S}

lemma prize_pack (m : A.MDS) (mob : A.Mobile) (h : S.Gauge)
    {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : Pack) (X : MP G ι) :
    ∃ u, A.Prize p.chart h a b X (copies p.keys u) := by
  let e : Frame Mat.one := .single 0
  have fix (g : Sym) : g • e = e := by simp [e]
  obtain ⟨w,opt,s,lo⟩ := h.soft_exists ha hb (place e (A.core p X))
  obtain ⟨u,rfl⟩ := (le_place_top.mp
    (lo _ h.flat_unit (place_le_place.mpr le_top))).exists_place
  refine ⟨u,?_,?_,?_⟩
  · rw [m.obj_chart]
    exact ⟨bot_le,copies_le ..⟩
  · have sc : Supports {p.wire} (place e (A.core p X)) := by
      intro g hg
      rw [smul_place,fix,mob,p.supports g hg]
    intro g hg
    have su := s _ sc g hg
    rw [smul_place,fix,place_inj] at su
    rw [smul_copies,Pack.rename_keys,p.supports g hg,su]
  rw [A.slot_chart]
  exact (show h.Opt _ _ _ _ from ⟨ha,hb,opt⟩).pack _
omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma copies_cover {p : Pack} {u : S.pred Mat.one}
    (h : A.slot p.chart X ≤ copies p.keys u) : A.core p X ≤ u := by
  rw [A.slot_chart, atPack, ← sup_eq_right, ← copies_sup, ← dist_eq_zero,
    dist_copies,p.card_keys] at h
  exact sup_eq_right.mp (dist_eq_zero.mp
    ((mul_eq_zero.mp h).resolve_left p.size_pos.ne'))

open Space.Gauge

private lemma price (p : Pack) (u : S.pred Mat.one) (h : S.Gauge) :
    h.cut (copies p.keys u) = ENNReal.ofReal p.size * h u := by
  rw [h.cut_copies,p.card_keys,Pack.size,ENNReal.ofReal_natCast]

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
private lemma penalty (h : S.Gauge)
    {a b L} (la : a ≤ L) (lb : b ≤ L) (p : Pack) (X : MP G ι) (v : S.pred Mat.one) :
    h.penalty a b (A.slot p.chart X) (copies p.keys v) ≤
      ENNReal.ofReal p.size * (h v + ENNReal.ofReal (L * dist (A.core p X) v)) := by
  rw [penalty_def,A.slot_chart,atPack,price,mul_add,← ENNReal.ofReal_mul p.size_pos.le]
  refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
  apply (add_le_add
    (mul_le_mul_of_nonneg_right la (Cut.gap_nonneg ..))
    (mul_le_mul_of_nonneg_right lb (Cut.gap_nonneg ..))).trans
  rw [add_comm,← mul_add,← Cut.dist_eq_gap,dist_copies,p.card_keys,mul_left_comm]
  exact le_rfl
lemma prize_budget (m : A.MDS) (mob : A.Mobile) {h : S.Gauge}
    {a b L r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (la : a ≤ L) (lb : b ≤ L)
    (hr : 0 ≤ r) {p : Pack} {X : MP G ι} (fit : X.mass ≤ p.size)
    (pay : ∃ v, h v + ENNReal.ofReal (L * dist (A.core p X) v) ≤ ENNReal.ofReal r) :
    ∃ u, A.Prize p.chart h a b X (copies p.keys u) ∧ h u ≤ ENNReal.ofReal r ∧
      a * (p.size * S.len u - X.mass) ≤ p.size * r ∧
      b * (A.slot p.chart X).gap (copies p.keys u) ≤ p.size * r := by
  obtain ⟨u,k⟩ := prize_pack m mob h ha hb p X
  obtain ⟨v,pay⟩ := pay
  have l := ((k.opt.better _).trans (penalty h la lb p X v)).trans
    (mul_le_mul_right pay (ENNReal.ofReal p.size))
  rw [penalty_def,price] at l
  have ll := (le_self_add.trans l)
  rw [ENNReal.mul_le_mul_iff_right (by simpa using p.size_pos) ENNReal.ofReal_ne_top] at ll
  rw [← ENNReal.ofReal_mul p.size_pos.le] at l
  have d := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg p.size_pos.le hr)).mp (le_add_self.trans l)
  refine ⟨u,k,ll,?_, (le_add_of_nonneg_left (mul_nonneg ha (Cut.gap_nonneg ..))).trans d⟩
  have eq := m.size_slot p.chart X
  simp [m.obj_chart,min_eq_right (fit.trans (le_max_left ..))] at eq
  have sub := Cut.sub_le_gap (copies p.keys u) (A.slot p.chart X)
  rw [rk_copies,p.card_keys,eq] at sub
  exact (mul_le_mul_of_nonneg_left sub ha).trans
    ((le_add_of_nonneg_right (mul_nonneg hb (Cut.gap_nonneg ..))).trans d)

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

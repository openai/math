module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Passenger
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Recovery

/-!
# Compatibility with a passenger

On a product with an idle passenger we define 'fair' by negligible
bill. Crucially each triangle (active-passenger) is fair.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open _root_.Filter Topology
open scoped Pointwise

variable {S : Space}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι α : Type} {A : Slots G ι S}
variable {h : A.Seams} {p : Leaf A} {g : Sym} {l : Filter α} {b : α → Strip G}

namespace Session

/-- Compatibility on the product with the passenger. -/
structure Fair (s : Session h p g l b) (Q : Chart G ι) (x : Cut S) : Prop
    extends Load {p.P.wire} {Q.wire} (A.obj p.P) (A.obj Q) x where
  cheap : Tiny l (fun i => (s.mirror i).mass)
    (fun i => (s.mirror i).bill (A.obj Q) x)

variable (s : Session h p g l b) {Q : Chart G ι}
variable (k : Passenger g {p.P.wire} {Q.wire} (A.obj Q))
variable {x y : Cut S}

include k

lemma inf (hx : s.Fair Q x) (hy : s.Fair Q y) : s.Fair Q (x ⊓ y) where
  has := hx.has.inf hy.has
  supp := hx.supp.infK hy.supp
  cheap := (hx.cheap.add hy.cheap).mono fun i =>
    (s.mirror i).bill_inf k hx.toLoad hy.toLoad

lemma sup (hx : s.Fair Q x) (hy : s.Fair Q y) : s.Fair Q (x ⊔ y) where
  has := hx.has.sup hy.has
  supp := hx.supp.supK hy.supp
  cheap := by
    have d := s.tiny_loss.mul_const (A.obj Q).rk_nonneg (fun _ => Mirror.mass_nonneg _)
    exact (d.add (hx.cheap.add hy.cheap)).mono fun i =>
      (s.mirror i).bill_sup k hx.toLoad hy.toLoad


lemma fair_limit (hx : Load {p.P.wire} {Q.wire} (A.obj p.P) (A.obj Q) x)
    {β : Type} {u : Filter β} [NeBot u] {f : β → Cut S}
    (t : Tendsto f u (𝓝 x)) (hf : ∀ i, s.Fair Q (f i)) :
    s.Fair Q x := by
  refine ⟨hx, ?_⟩
  intro ε he
  obtain ⟨j,d⟩ := (Metric.tendsto_nhds.mp t _ (half_pos he)).exists
  rw [dist_comm] at d
  filter_upwards [(hf j).cheap _ (half_pos he)] with i a
  refine ((s.mirror i).bill_lip k hx (hf j).toLoad).trans ?_
  simpa only [←add_mul,add_halves] using add_le_add a
    (mul_le_mul_of_nonneg_right d.le (s.mirror i).mass_nonneg)

lemma fair_corect (F : MP G ι) (hy : (A.obj Q).Has y) (sy : Supports {Q.wire} y) :
    s.Fair Q ((A.obj p.P).corect (A.obj Q) (A.slot p.P F) y) := by
  have hx := h.mds.has_slot p.P F
  have sx := h.mobile.supports_slot p.P F
  refine ⟨⟨hx.corect hy, ((h.mobile.supports_obj p.P).mono
    Set.subset_union_left).corectK (k.supp.mono Set.subset_union_right)
    (sx.mono Set.subset_union_left) (sy.mono Set.subset_union_right)⟩, ?_⟩
  apply ((s.tiny_toll_slot F).mul_const (Cut.gap_nonneg (A.obj Q).hi y)
    (fun _ => Mirror.mass_nonneg _)).mono
  exact fun i => ((s.mirror i).bill_corect k hx hy sx sy).le

lemma fair_lo : s.Fair Q (A.box p.P Q).lo := by
  have z := s.fair_corect k 0 (A.obj Q).has_lo k.supp.loK
  rw [Slots.slot_zero] at z
  exact z

lemma fair_rect (F G) : s.Fair Q (A.rect p.P Q F G) := by
  have a := h.mds.has_slot p.P F
  have d := h.mds.has_slot Q G
  have sep : Apart (A.obj p.P) (A.obj Q) :=
    ⟨_,_,Local.singleton _,k.loc,h.mobile.supports_obj _,k.supp,
      k.disj.mono_left Set.subset_union_left⟩
  rw [Slots.rect,Ivl.rect_eq a d k.bare sep.symm,
    ← Ivl.corect_lo_right a, ← Ivl.corect_lo_left _ d, ← A.slot_zero p.P]
  exact s.inf k (s.fair_corect k F (A.obj Q).has_lo k.supp.loK)
    (s.fair_corect k 0 d (h.mobile.supports_slot Q G))

private lemma fair_span {κ : Type} (f : κ → Cut S) (c : ∀ i, s.Fair Q (f i))
    (hx : Load {p.P.wire} {Q.wire} (A.obj p.P) (A.obj Q)
      ((A.box p.P Q).lo ⊔ Cut.span f)) :
    s.Fair Q ((A.box p.P Q).lo ⊔ Cut.span f) := by
  classical
  have bd : BddAbove (Set.range f) := ⟨_, by rintro _ ⟨i,rfl⟩; exact (c i).has.2⟩
  apply s.fair_limit k hx (tendsto_const_nhds.sup_nhds (Cut.tendsto_span bd))
  intro u
  induction u using Finset.induction_on with
  | empty => simpa using s.fair_lo k
  | @insert i u _ ih =>
    rw [Finset.sup_insert,sup_left_comm]
    exact s.sup k (c i) ih

theorem fair_tri (f) : s.Fair Q (A.tri p.P Q f) := by
  refine s.fair_span k _ (fun i => s.fair_rect k _ _) ?_
  exact ⟨A.has_tri .., Supports.tri h.mobile
    (p.P.supports.mono Set.subset_union_left)
    (Q.supports.mono Set.subset_union_right) f⟩

end Session
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

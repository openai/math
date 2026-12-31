module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Counter.Tariff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize

/-!
# Vertical samples

`stamp` is the test rectangle: vertical region crossed with
horizontal crop at epoch i. The sample will be the special case of
vertical slot at i, chosen to nearly fill the pool, uniformly in
widths. It then excludes a vertical divisor clear at i.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Motif.Counter

open ArithmeticIntersections.Packet _root_.Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {J : Type} {S : Space}

section
variable (M : Motif G (Cut S)) (A : Slots G J S) (Q : Chart G J)
    (i : J) (z : Profile G) (p : Pack)

/-- Test region within the crop, over any vertical cut x. -/
abbrev stamp (x : Cut S) : Cut S :=
  (A.obj p.chart).rect (A.obj Q) x (crop A Q i z)

abbrev sample (u : Profile G) : Cut S :=
  stamp A Q i z p (crop A p.chart i u)

/-- Sum of once-cropped kernels on individual caps. -/
def pool : Cut S :=
  (box A Q p).lo ⊔ Finset.univ.sup (fun l =>
    kern A Q i z p (edge A Q p (M.lane l).cap))

end

variable {A : Slots G J S} {Q : Chart G J} {i : J} {z : Profile G} {p : Pack}

lemma stamp_le (h : A.MDS) (Q : Chart G J) (i : J) (z : Profile G)
    {x} (hx : (A.obj p.chart).Has x) :
    stamp A Q i z p x ≤ row p (crop A Q i z) := by
  rw [row_cyl h _ (h.has_slot _ (.single i z)), ← Ivl.rect_hi_left]
  exact Ivl.rect_mono _ _ hx.2 le_rfl

lemma sample_size (h : A.Pair p.chart Q) (hz : z.mass ≤ Q.width)
    (i : J) (u : Profile G) (hp : u.mass ≤ p.size) :
    (box A Q p).size (sample A Q i z p u) = z.mass * u.mass := by
  have w := h.size_rect (.single i u) (.single i z)
  rw [MP.mass_single, MP.mass_single, Chart.width_chart,
    min_eq_right (hp.trans (le_max_left _ _)), min_eq_right (hz.trans (le_max_left _ _)),
    mul_comm] at w
  exact w

lemma stamp_inf_sample (h : A.Pair p.chart Q) (z : Profile G) (Y : A.Divisor)
    (d : ClearOf Y i) (u : Profile G) (hp : Y.deg + u.mass < p.size) :
    stamp A Q i z p (Y p.chart) ⊓ sample A Q i z p u = (box A Q p).lo := by
  have gap (P R : Chart G J) (ne : P.wire ≠ R.wire) {x : Cut S}
      (hx : Supports {R.wire} x) : Apart (A.obj P) x :=
    ⟨_, _, .singleton _, .singleton _, h.mobile.supports_obj P, hx, by simpa using ne⟩
  have a := gap p.chart Q h.sep (h.mobile.supports_slot _ (.single i z))
  have hs := h.mds.has_slot Q (.single i z)
  have e := Ivl.rect_inf (Y.has p.chart) (h.mds.has_slot _ (.single i u)) hs hs
    (A.bare_obj Q) h.apart_obj.symm (gap _ _ h.sep.symm (Y.supports _))
    (gap _ _ h.sep.symm (h.mobile.supports_slot _ _)) a a
  rw [d p.chart u (by rwa [Chart.width_chart]), inf_idem, Ivl.rect_lo_left _ hs] at e
  exact e.symm

variable {M : Motif G (Cut S)}

/-- A vertical sample attesting to near independence, uniformly all widths. -/
def Samples (M : Motif G (Cut S)) (A : Slots G J S) (z : Profile G) (η : ℝ) : Prop :=
  ∃ u : Profile G, M.cap.V - η ≤ u.mass ∧
    ∀ (Q : Chart G J) (i : J) (p : Pack), A.Pair p.chart Q →
      sample A Q i z p u ≤ pool M A Q i z p

lemma Samples.rank {η} (e : Samples M A z η)
    (h : A.Generated) (hz : z.mass ≤ Q.width) (i : J) (s : Set Wire) :
    ∀ᶠ p in wide s Q, z.mass * (M.cap.V - η) ≤ (box A Q p).size (pool M A Q i z p) := by
  obtain ⟨u, m, sm⟩ := e
  filter_upwards [locations s Q, (growth s Q).eventually (eventually_ge_atTop u.mass)] with p hp hm
  have pair : A.Pair p.chart Q := ⟨h.mds, h.mobile, hp.ne⟩
  apply le_trans _ ((box A Q p).size_mono (sm Q i p pair))
  rw [sample_size pair hz i u hm]
  exact mul_le_mul_of_nonneg_left m z.mass_nonneg

lemma Samples.loss {η} (e : Samples M A z η)
    (h : A.Generated) (hz : z.mass ≤ Q.width)
    (s : Set Wire) (Y : A.Divisor) (d : ClearOf Y i) :
    ∀ᶠ p in wide s Q, ∀ t : Cut S, pool M A Q i z p ≤ t →
      (box A Q p).size (t ⊓ stamp A Q i z p (Y p.chart)) ≤
        (box A Q p).size t - z.mass * (M.cap.V - η) := by
  obtain ⟨u, m, sm⟩ := e
  filter_upwards [locations s Q,
    (growth s Q).eventually (eventually_gt_atTop (Y.deg + u.mass))] with p hp hy t ht
  have pair : A.Pair p.chart Q := ⟨h.mds, h.mobile, hp.ne⟩
  have r := Cut.gap_mono_left ((sm Q i p pair).trans ht) (stamp A Q i z p (Y p.chart))
  change Y.deg + u.mass < p.size at hy
  rw [(box A Q p).gap_eq_size_sub_size, (box A Q p).gap_eq_size_sub_size,
    sample_size pair hz i u (by linarith [Y.nonneg]),
    inf_comm, stamp_inf_sample pair z Y d u hy, Ivl.size_lo] at r
  linarith [mul_le_mul_of_nonneg_left m z.mass_nonneg]

end OAI.NumberTheory.Langlands.BlochKato.Motif.Counter

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Festive
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.D

/-!
# Casting catalog performances: bulk, fares
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands
open LatticeModifications Lab _root_.Filter Topology _root_.CategoryTheory DG

namespace Price

variable {C D : DGCat.{0}} [Stable C] [Stable D]

lemma Factor.fare {p : Price C.triCat} {q : Price D.triCat} {f : Enh C D} {r}
    (g : p.Factor q f.ob r) (X) : q.fare (f.ob X) = r • p.fare X := by
  rcases g.nonneg.eq_or_lt with e|e
  · subst r
    have z := Factor.zero.mp g X
    refine Fare.ext (g.mass _) (g.charge _) (fun a => ?_)
    rw [fare_r,q.r_low (q.low_zero _ z),Fare.smul_r,zero_mul]
  · exact (q.fare_iso (DMap.objMk f X).symm).trans ((g.mk_shows e).fare X)

variable {ι : Type} {L : Lab ι} {P : L.Chart C.triCat} {d : ℕ}

lemma Factor.with_fare {z} {f : Enh C C} {r} (b : P.Bench d) (hz : z ∈ L.tube) (w : 0 ≤ r)
    (g : ∀ X, P.fare z (f.ob X) = r • P.fare z X) :
    (P.price z).Factor (P.price z) f.ob r := by
  rcases w.eq_or_lt with e|e
  · subst r
    refine Factor.zero.mpr fun X => ?_
    have h := congrArg Fare.m (g X)
    rw [b.fare_eq hz,fare_m,Fare.smul_m,zero_mul] at h
    exact (P.price z).mass_eq_zero_iff.mp h
  · have m : P.Quotes P (DMap.mk f).obj z z r := (Chart.Quotes.mk_iff f).mpr ⟨e,g⟩
    exact Factor.of_mk (m.shows b b hz hz)

end Price

namespace LatticeModifications.Lab

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {I ι : Type} {L : Lab ι} {V : L.Venue} {d : ℕ}

lemma Venue.Festive.fare {e : Performance V.C N} (h : V.Festive e) (b : V.P.Bench d)
    (a) {z} (hz : z ∈ L.ctube) (X) :
    V.P.fare z (e.action X a) = len N a • V.P.fare z X := by
  have := neBot_tube hz
  apply tendsto_nhds_unique_of_eventuallyEq (b.tendsto_fare hz _)
    ((b.tendsto_fare hz _).const_smul (len N a))
  filter_upwards [eventually_mem_nhdsWithin] with w hw
  exact Price.Factor.fare (f := e.actor a) (h.factor a hw) X

namespace Catalog
variable {U : UFrame I} {B : Catalog U L} {P : Press B.C}
    {s : ∀ i, Performance (B.C i) N}
    (h : B.InPrint d P)
    (g : ∀ᶠ i in U.f, (B.A i).Festive (s i))
include h g

lemma bid_festive (a) {z} (hz : z ∈ L.ctube) :
    ∀ᶠ i in U.f, ∀ X, B.bid z i ((s i).action X a) = len N a • B.bid z i X := by
  filter_upwards [g,h.stock.lot] with i u b X
  erw [bid,bid,u.fare b.bench a (b.safe.maps_closed hz),smul_comm]

lemma safe_festive : (B.K P).Safe s := by
  have m (a) := bid_festive h g a (L.tube_subset_ctube L.base_mem)
  have t (a) (X : (B.K P).pre.Obj) : P.Bulk (fun i => (s i).action (X.1 i) a) := by
    have b := (h.accepts.bulk _).mp X.2
    obtain ⟨u,v,w⟩ := b.band
    obtain ⟨k,d⟩ := b.mass
    refine (h.accepts.bulk _).mpr ⟨⟨u,v,?_⟩,len N a * k,?_⟩
    · filter_upwards [g,w] with i e x
      have f := e.factor a (B.M i).base_mem
      exact ⟨f.high x.1,f.low x.2⟩
    · filter_upwards [m a,d] with i e x
      erw [e,Fare.smul_m]
      exact mul_le_mul_of_nonneg_left x ((len N).nonneg a)
  refine ⟨t,fun a X x => (h.accepts.neg _ (t a X)).mpr ?_⟩
  have x' := Tendsto.const_mul (len N a) ((h.accepts.neg _ X.2).mp x)
  rw [mul_zero] at x'
  exact x'.congr' ((m a).mono fun i e => congrArg Fare.m (e (X.1 i)).symm)

lemma factor_cast [BookLaw] [Stable (B.K P).pre] {e : Performance (B.K P).cat N}
    (r : (B.K P).SeriesMove (fun i => (s i).action) e.action) (a) {z} (hz : z ∈ L.tube) :
    let Q := (B.print P).P.price z
    Q.Factor Q (fun X => e.action X a) (len N a) := by
  refine Price.Factor.with_fare (f := e.actor a) h.bench hz ((len N).nonneg _) fun X => ?_
  have hz' := L.tube_subset_ctube hz
  obtain ⟨x,⟨u⟩⟩ := h.valid.exists_rep X
  let v : (B.K P).ob (r.pre x a) ≅ (e.actor a).ob X :=
    (r.quot.some.app x a).symm.untri ≪≫ (e.actor a).h.mapIso u
  rw [← (B.print P).P.fare_iso _ u, ← (B.print P).P.fare_iso _ v]
  refine tendsto_nhds_unique_of_eventuallyEq (h.fare hz' _) ((h.fare hz' _).const_smul _) ?_
  filter_upwards [bid_festive h g a hz'] with i q
  let j := ((r.eval i).some.app x a).symm.untri
  exact (congrArg (B.scale i • ·) ((B.A i).P.fare_iso _ j)).trans (q _)

end Catalog
end LatticeModifications.Lab
end OAI.NumberTheory.Langlands

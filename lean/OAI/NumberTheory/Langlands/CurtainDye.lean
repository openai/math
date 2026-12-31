module

public import OAI.NumberTheory.Langlands.LatticeModifications.PerformanceCurtain
public import OAI.NumberTheory.Langlands.Calibration.DyeAPI
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet
import OAI.NumberTheory.Langlands.BenchFare

/-! # Dyed performances: continuity and closure -/

public section

namespace OAI.NumberTheory.Langlands
open DG Calibration _root_.Filter _root_.CategoryTheory Topology

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N] [Law.Calc]

namespace Calibration.Dyed

variable {C : TriCat.{0}} {S : ActionA C.ac N} {P Q : Price C}

lemma near (c : Dyed S Q) (lt : edist P Q < ENNReal.ofReal (1/10)) :
    dir S Q ≤ dir S P := by
  obtain ⟨r,d,h⟩ := Price.edist_lt_iff.mp lt
  have hr : r ≤ 1/10 := le_of_not_gt fun g => h.not_ge (ENNReal.ofReal_le_ofReal g.le)
  exact fun _ => c.dir_wobble C.exact_id (.refl _) (d.disp.mono hr).sends d.mass

lemma constant {G : Set (Price C)} (g : IsPreconnected G)
    (d : ∀ p ∈ G, Dyed S p) (x : P ∈ G) (y : Q ∈ G) :
    dir S P = dir S Q := by
  refine g.induction₂ (fun p q => dir S p = dir S q) ?_
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) x y
  intro a ha
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  refine ⟨Metric.eball a (ENNReal.ofReal (1/10)),Metric.eball_mem_nhds _ (by positivity), ?_⟩
  rintro b ⟨lt,hb⟩
  exact le_antisymm ((d _ ha).near lt) ((d _ hb).near (by rw [edist_comm]; exact lt))

end Calibration.Dyed

namespace LatticeModifications.Lab.Venue.Festive

variable {ι : Type} {L : Lab ι} {V : L.Venue} {e : Performance V.C N}
    [DyeAPI N] (h : V.Festive e) (v : V.Staffed)

include h

omit [TensorMeasured N] [Law.Calc] in
lemma dyed {z} (hz : z ∈ L.tube) : Dyed e.action (V.P.price z) :=
  DyeAPI.dyed _ h.regular (fun a => h.factor a hz) (h.lit hz)

include v

lemma curtain {z} (hz : z ∈ L.tube) {q} (a : Admits e.action (V.P.price z) q) : q ∈ V.curtain e := by
  intro w hw
  unfold Admits
  rw [Dyed.constant (L.convex_tube.isPreconnected.image _ v.bench.cont)
    (by rintro _ ⟨_,g,rfl⟩; exact h.dyed g) ⟨w,hw,rfl⟩ ⟨z,hz,rfl⟩]
  exact a

lemma closed {z} (hz : z ∈ L.tube) (k) :
    IsClosed {q | q ∈ V.curtain e ∧ V.Funds z k q} := by
  let T := {q // q ∈ V.curtain e ∧ V.Funds z k q}
  apply isClosed_of_closure_subset
  intro y hy
  let F : Filter T := comap Subtype.val (𝓝 y)
  have : F.NeBot := mem_closure_iff_comap_neBot.mp hy
  have t (X) : Tendsto (fun i : T => i.val X) F (𝓝 (y X)) :=
    tendsto_pi_nhds.mp tendsto_comap X
  refine ⟨h.curtain v hz ((h.dyed hz).admits_limit (fun i => i.property.1 z hz)
    (k := k) (fun i X => ?_) t),fun X =>
      le_of_tendsto (t X).norm (.of_forall fun i => i.property.2 X)⟩
  have r := i.property.2 X
  rw [v.bench.fare_eq hz] at r
  exact r

end LatticeModifications.Lab.Venue.Festive
end OAI.NumberTheory.Langlands

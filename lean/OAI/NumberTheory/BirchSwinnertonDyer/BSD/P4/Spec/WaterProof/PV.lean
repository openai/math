module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Evaluates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.DiskScalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Lift.Outcome
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.BridgeGrid.Wide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.PriceDisk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Recurrent.Value


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof

open _root_.CategoryTheory CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal
open Ports

open Ports.Disk Exact P3 P3.Vol BridgeGrid

variable {S : Probe.{0}} [S.Saturated] {B : S.Stone} {q : B.Privacy}

namespace Lift

variable {F : Family (canvas q)} (L : Lift F) (hr : P3.PV.Recurrent L.pair)

private abbrev fold (z : ℂ) : F.Fold := gGrid q (hr.fiber z)

private lemma folded (z : ℂ) : Folded F z (L.fold hr z) where
  a i j := by
    erw [← (L.a j).eval]
    exact (hr.steps_fiber z).a.comm _ _ j.2
  b i j := by
    erw [← (L.b j).eval]
    exact (hr.steps_fiber z).b.comm _ _ j.2
  c i j := by
    erw [← (L.c j).eval]
    exact (hr.steps_fiber z).c.comm _ _ j.2
  p i j := by
    erw [← (L.p j).eval]
    exact (hr.steps_fiber z).p.comm _ _ j.2

include hr in
private lemma values (hb : P3.PV.Regularity L.pair) : Values F (L.MassOf hb) := by
  refine ⟨L.fold hr, L.folded hr, fun z ac ⟨s,hs,h⟩ => ?_⟩
  have ha := (acyclic q (hr.fiber z)).mp ac
  have hw : P3.Dyad.WidePair (fun w : s => hr.fiber w) := by
    have e : (fun w : s => hr.fiber w) = back q ∘ (fun w : s => L.fold hr w) := rfl
    rw [e]
    exact (wide_iff ..).mp h
  have hv : Near z F.rows.Φ (P3.Dyad.τ (hr.fiber z)) := by
    rw [L.Φ_eq, near_iff]
    exact hr.value hb ha hs hw
  obtain ⟨h0,hm⟩ := exp_mean (L.curve hb) hv
  refine ⟨h0, _, doneWide q _ (hw.reindex (fun _ => ⟨z,mem_of_mem_nhds hs⟩)) ha ?_, hv, hm⟩
  obtain ⟨a,hs⟩ := hr.approximations hb ha hs hw
  exact ⟨fun n => gGrid q (hr.fiber (a n)), (approachesWide ..).mpr hs⟩

end Lift

open MeasureTheory

@[expose] public def Endpoints (q : B.Privacy) (F : Family (spray q).C) : Prop :=
  ∃ μ : Mass, Curvature F.rows.Φ μ ∧
    (∀ i d, Plain F ((spray q).germ i) d (μ.val d.set)) ∧
    (∀ d U g, Substitution d U g →
      Counts d U g μ ∧ ∀ i, Pulled F ((spray q).germ i) d U g (μ.integral (countZeros g d))) ∧
    Values F μ

private lemma endpoints {F : Family (canvas q)} (L : Lift F)
    (hr : P3.PV.Recurrent L.pair) (hb : P3.PV.Regularity L.pair) : Endpoints q F := by
  refine ⟨_, L.curve hb, fun i d => L.plain i d hb,
    fun d U g hg => ⟨counts hg _, fun i => L.pulled i d hg ?_⟩,
    L.values hr hb⟩
  exact hb.toAdmissible.length_pull (substitution hg) _ _ _

public theorem endpoints_of_area (q : B.Privacy) (F : Family (spray q).C)
    (fm : ∀ d : Closed, 0 < d.r → Formal F d)
    (ga : Good F.a) (gb : Good F.b) (gc : Good F.c) (gk : Good F.k)
    (hi : ∀ s : Set ℂ, IsCompact s → (∫⁻ z in s, F.rows.absSum z) < ∞) :
    Endpoints q F := by
  obtain ⟨L,hr⟩ := lift_entries F fm ga gb gc gk
  rw [L.absSum_eq] at hi
  exact endpoints L hr (P3.PV.regularity_of_area (hr.nCol .p) hi)

public theorem result (q : B.Privacy) : Exact.Result (spray q) := by
  intro F h
  obtain ⟨L,hl⟩ := lift F h
  have hb := hl.bounds.toRegularity
  exact ⟨L.stable h hl.bounds, endpoints L hl.toRecurrent hb⟩

public theorem pv : Ports.PV := by
  intro T
  obtain ⟨S, _, B, h⟩ := P3.Spec.fromSite T
  exact ⟨_, _, _, spray (⊤ : B.Privacy), h, widthRule _, result _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof

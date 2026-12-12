module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FlagCoordinates

/-!
# Interpolating the wild direction with a lens
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG
namespace FlagLine.Lens

variable {s : PureDomain} {L : FlagLine s} {τ : (L.m → ℂ) → s.D} {d : s.D}
    {J : Type} [Fintype J] {q : s.D → J → ℂ}

lemma compose (h : L.Lens τ d) (hq : HolAt q d)
    {v} (hv : v ∈ L.line d) (hn : v ≠ 0) :
    AnalyticAt ℂ (q ∘ τ) v :=
  holAt_iff.mp ((show HolAt q (τ v) by rw [(h.read hv hn).1]; exact hq).comp (h.read hv hn).2)

lemma radial (h : L.Lens τ d) (hq : HolAt q d)
    {v} (hv : v ∈ L.line d) (hn : v ≠ 0) {w} (hw : w ∈ L.line d) :
    fderiv ℂ (q ∘ τ) v w = 0 := by
  obtain ⟨c,rfl⟩ := L.line_mul hv hn hw
  rw [map_smul]
  suffices fderiv ℂ (q ∘ τ) v v = 0 by rw [this,smul_zero]
  have hd : HasDerivAt (fun t : ℂ => t • v) v 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1:ℂ)).smul_const v
  apply (HasFDerivAt.comp_hasDerivAt 1 (l := q ∘ τ)
    (by rw [one_smul]; exact (h.compose hq hv hn).differentiableAt.hasFDerivAt) hd).unique
  apply (hasDerivAt_const 1 (q d)).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds one_ne_zero] with t ht
  exact congrArg q (h.read (Submodule.smul_mem _ t hv) (smul_ne_zero ht hn)).1

variable {I : Type} [Fintype I] {z : s.D → I → ℂ}
    {δ : CDer} {u : s.D → Slot δ (L.m → ℂ)}
    {f : s.D → L.m → ℂ}

lemma predict (h : L.Lens τ d) (hz : HolIsoAt z d)
    (hf : HolAt f d) (hm : ∀ y, f y ∈ L.line y) (hn : f d ≠ 0)
    (hact : (u d).act (f d) ∈ L.line d) (hq : HolAt q d) :
    chartDeriv z q d (δ ∘ z d) = -fderiv ℂ (q ∘ τ) (f d) (coefficientDeriv z u f d) := by
  rw [coefficientDeriv,map_sub,h.radial hq (hm _) hn hact,zero_sub,neg_neg]
  obtain ⟨c,rfl,hc,hd⟩ := curve hz (δ ∘ z d)
  apply (along hz hc hd hq).unique
  apply ((h.compose hq (hm _) hn).differentiableAt.hasFDerivAt.comp_hasDerivAt
    (l := q ∘ τ) (f := fun t => f (c t)) 0 (along hz hc hd hf)).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually
    (h.eventually.and (hf.continuousAt.eventually_ne hn))] with t ht
  exact congrArg q (ht.1.read (hm _) ht.2).1.symm

lemma hol_readout (h : L.Lens τ d)
    (hf : HolAt f d) (hm : f d ∈ L.line d) (hn : f d ≠ 0)
    (hq : HolAt q d) {g : s.D → L.m → ℂ} (hg : HolAt g d) :
    HolAt (fun y => fderiv ℂ (q ∘ τ) (f y) (g y)) d := by
  have a := (h.compose hq hm hn).fderiv
  have p : AnalyticAt ℂ (fun v : (L.m → ℂ) × (L.m → ℂ) =>
      fderiv ℂ (q ∘ τ) v.1 v.2) (f d,g d) :=
    (((a.comp (f := Prod.fst) (x := (f d,g d)) analyticAt_fst).contDiffAt (n := ⊤)).clm_apply contDiffAt_snd).analyticAt
  exact (holAt_iff.mpr p).comp (f := fun y => (f y,g y)) (hf.prodMk hg)

end FlagLine.Lens
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod

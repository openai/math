module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Drift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult.Coat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult.Costs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Edge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Local.Scalar

/-!
# Drift result
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult
open _root_.CategoryTheory CategoryTheory Limits Filter BSDSpec BSDSpec.Ports
open Appendix TopologicalSpace
open scoped ENNReal Topology
open Ports.Disk Exact
open Vol ArcCat P4.Spec

variable {S : Probe.{0}} [S.Saturated] {B : S.Stone} {q : B.Privacy}

open Germ.Impl Jensen Jensen.JImpl Potential
variable {X Y W : Ban ℂ S}

omit [S.Saturated] in
private lemma incline_one (b : Series X Y) : incline b 1 = b := by
  funext k
  simp [incline]

variable (q) {d : ℂ → EReal} {a : Series X X}

private lemma drifts (h : Frame d 0 (𝟙 _ + a) 1) (e : Y ≅ X) (r : ℝ)
    (hr : 0 < r) (hr' : r ≤ 1) :
    Drifting (B := gBoard q ℂ) a e (Potential.increment d 0) r := by
  let f : Frame d 0 (𝟙 _ + a) r := { h with
    pos := hr
    mark := h.formula hr hr'
    contains := (Metric.ball_subset_ball hr').trans h.contains }
  let b : Series X X := radial (B := gBoard q ℂ) a r
  have jet n : slotMap e b n = slopeJet (𝟙 _ + a) r e n := by
    have eq : incline (𝟙 _ + a) r = 𝟙 _ + b := by
      funext k
      change (r : ℂ)^k • ((if k = 0 then 𝟙 _ else 0) + a k) =
        (if k = 0 then 𝟙 _ else 0) + (r : ℂ)^k • a k
      by_cases hk : k = 0 <;> simp [hk]
    unfold slotMap slopeJet
    rw [eq]
  have iso (n) : IsIso (slotMap e b n) := jet n ▸ f.iso e hr le_rfl n
  have cost n t : jetCost (B := gBoard q ℂ) e b n t =
      Det.liftCost (slopeJet (𝟙 _ + a) r e n) t := by rw [jetCost_eq,jet]
  have fee n t : driftCost (B := gBoard q ℂ) a e r n t =
      price (slopeJet (𝟙 _ + a) r e) n t := congrArg (· / (n : ℝ≥0∞)) (cost n t)
  constructor
  · intro n
    exact exists_jet q e b n
  · filter_upwards [f.finite e] with t ht n
    exact (cost n t).trans_ne (ht n)
  · intro lt t ht
    simp only [fee]
    exact f.interior e (h.smaller lt) ht
  · intro t s ht hs
    have p : Germ.Impl.Drift r s id t := ⟨tendsto_id,ht,hs⟩
    simp only [fee]
    exact ⟨fun hs => f.limit p e (h.smaller hs), f.upper p e, fun _ => f.boundary_lower p e⟩

public theorem drift : Appendix.Drift (gBoard q ℂ) where
  inside {X Y W} a g _ _ ha := by
    obtain ⟨f,hf,hv,hc⟩ := thin_inside 0 zero_lt_one a
      ⟨W,g,((e9_iff q ..).mp ⟨_,ha⟩).2.marked.recurs⟩
    obtain ⟨b,hb⟩ := describe q f
    refine ⟨b,hb.expanded hf,fun z hz => ?_,fun r hr lt => ?_⟩
    · have h : z ∈ inside 0 1 := by simpa [inside]
      rw [← hb.eval z h,← value_mem,hv h]
      simp only [sub_zero,Complex.ofReal_one,div_one]
    · rw [← hb.coeff ⟨0,r,hr.le⟩ (Metric.closedBall_subset_ball lt) hr]
      rw [incline_one] at hc
      rw [← hc]
      rfl
  law {X Y W} a g _ _ ha hc e r hr hr' := by
    obtain ⟨h,hm⟩ := (e9_iff q ..).mp ⟨_,ha⟩
    obtain ⟨s,f,_,eq⟩ := edge_frame h hm zero_lt_one
      (fun z _ => by
        unfold seriesDet; rw [logDet_eq,Complex.ofReal_one,one_mul,zero_add]; rfl) hc
    rw [incline_one] at eq
    subst s
    rw [Local.increment_spec]
    exact ⟨f.nonneg hr.le hr',drifts q f e r hr hr'⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Evaluates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.BridgeGrid.Support
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Local.Scalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.HasCurvature.ExpMean
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.GenericGrid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Price
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.SpecScalar

/-!
# Center result
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult
open _root_.CategoryTheory CategoryTheory Limits Filter BSDSpec BSDSpec.Ports
open Appendix TopologicalSpace
open scoped ENNReal Topology
open Ports.Disk Exact
open Vol ArcCat P4.Spec

variable {S : Probe.{0}} [S.Saturated] {B : S.Stone} {q : B.Privacy}

open WaterProof BridgeGrid Paired PV Metric

private abbrev lanes (F : Family (canvas q)) := fun j => (canvas q).base (F.R j)

private abbrev notes (F : Family (canvas q)) : Notes (lanes F) where
  a j := (F.a j).coeff unitPlate
  b j := (F.b j).coeff unitPlate
  c j := (F.c j).coeff unitPlate
  p j := (F.k j).coeff unitPlate

variable {F : Family (canvas q)} (h : UnitFamily F)

private abbrev crew : Crew (lanes F) where
  d z := {
    a := fun j => (F.a j).val z
    b := fun j => (F.b j).val z
    c := fun j => (F.c j).val z
    p := fun j => (F.p j).val z }
  diff z := ⟨h.aa z,h.ab z,h.pa z,h.pb z⟩

include h
private lemma square : IsDiff (notes F + .basic _) := by
  constructor <;> intro j <;> apply Formal.ext <;> intro n <;>
    simp only [Blocks.add_a,Blocks.add_b,Blocks.add_c,Blocks.basic,add_zero]
  · exact h.formal.aa j n
  · exact h.formal.ab j n
  · exact h.formal.pa j n
  · exact h.formal.pb j n

private abbrev input (F : Family (canvas q)) : ∀ t : Tag, ∀ j, Entry (B := gBoard q ℂ)
    (lanes F j) (lanes F (t.dst j))
  | .a => F.a
  | .b => F.b
  | .c => F.c
  | .p => F.k

private lemma concert : Concert (crew h) 0 := by
  have un (t) : UnitSeries (input F t) := by
    cases t
    · exact h.a
    · exact h.b
    · exact h.c
    · exact h.k
  have coeff (t j) : (notes F).get t j = (input F t j).coeff unitPlate := by cases t <;> rfl
  have mark : JointMark (notes F) := by
    intro t
    obtain ⟨m,hm⟩ := (un t).bound
    refine ⟨⟨fun r => (2+max r 0)^m,fun r => by positivity,
      fun a b h => by dsimp; gcongr,
      m,fun x hx => by simp [max_eq_left hx]⟩, fun r hr => ?_⟩
    simp only [coeff, Bound.Growth.eval, max_eq_left hr]
    exact hm _ hr
  refine ⟨_,mark,square h,fun t j => ⟨mark.marked t j,fun {z} hz => ?_⟩⟩
  have val : ((crew h).d z - .basic _).get t j = (input F t j).val z := by
    cases t <;> simp [input,Family.p,Entry.plusId]
    exact add_sub_cancel_right _ _
  rw [zero_add,val]
  have s := ((mark.marked t j).recurs.scale hz).summable.hasSum
  have e := s.tendsto_sum_nat
  rw [coeff] at *
  exact tendsto_nhds_unique e ((un t).expands j z hz) ▸ s

private abbrev fold (z : ℂ) : F.Fold :=
  gGrid q ((crew h).fold.ev z)

private lemma folded (z) (hz : ‖z‖ ≤ 1) : Folded F z (fold h z) := by
  have t := (concert h).steps (z := z) (by simpa)
  exact ⟨fun _ j => t.a.comm _ _ j.2, fun _ j => t.b.comm _ _ j.2,
    fun _ j => t.c.comm _ _ j.2, fun _ j => t.p.comm _ _ j.2⟩

private lemma u_eq (j z) :
    F.rows.u j z = Det.D (((crew h).d z).p j) :=
  logDet_eq q _

private lemma total_eq : F.rows.absSum = fun z => burden ((crew h).d z).p := by
  funext z
  unfold Rows.absSum
  simp only [u_eq h]
  rfl

private lemma Φ_eq : F.rows.Φ = fun z => imprint ((crew h).d z).p := by
  funext z
  unfold Rows.Φ
  simp only [u_eq h]
  rfl

open Potential MeasureTheory

omit h in
private lemma identity {f : ℂ → ℝ} {w : Potential.Mass}
    (hw : HasCurvature f w (ball 0 1)) {a : ℝ} (ha : Near 0 f a) :
    w.pos {0} = w.neg {0} ∧ ExpMean f 0 a := by
  obtain ⟨eq,he⟩ := hw.exp_mean (by simp) (near_iff.mp ha)
  refine ⟨?_,he⟩
  have hp := hw.finite.pos (K := {0}) isCompact_singleton (by simp)
  have hn := hw.finite.neg (K := {0}) isCompact_singleton (by simp)
  exact (ENNReal.toReal_eq_toReal_iff' hp.ne hn.ne).mp (sub_eq_zero.mp eq)

omit h in
public theorem center (q : B.Privacy) : Center (spray q) (torsion q ℂ) := by
  intro F h
  have c := concert h
  refine ⟨fun j z hz => ?_,fold h,folded h,?_⟩
  · obtain ⟨_,_,ht⟩ := c
    exact (priceable_iff q).mpr (Tuned.pivot ⟨_,ht⟩ (z := z) (by simpa) j)
  rw [total_eq h,Φ_eq h]
  rintro ⟨z,hz,hf⟩
  have k := c.key ⟨z,by simpa,hf⟩
  obtain ⟨w,hw⟩ := k.curvature
  refine ⟨?_,w.pos,w.neg,(Local.curvature_spec isOpen_ball).mpr hw,fun ac t => ?_⟩
  · obtain ⟨g,hg,eq⟩ := k.polar
    exact (Local.copolar_spec isOpen_ball _).mpr ⟨g,hg,fun _ hz => (eq _ hz).mp⟩
  have tv : (torsion q ℂ).τ (fold h 0) = Dyad.τ ((crew h).fold.ev 0) := torsion_τ q _
  rw [tv]
  obtain ⟨s,hs,ht⟩ := t
  have v := near_iff.mpr (k.value ((acyclic q _).mp ac) hs
    (fun a ha has => (tame_iff q _).mp (ht a ha has)))
  obtain ⟨eq,he⟩ := identity hw v
  refine ⟨?_,eq,v,he⟩
  obtain ⟨a,ha,hf,h₁,h₂,h₃,-⟩ := k.select ((acyclic q _).mp ac) hs (fun _ => True)
    (Eventually.of_forall (fun _ => trivial)).frequently
  refine ⟨fold h ∘ a, ht a ha h₁, (fill_iff q _).mpr hf, ?_,
    fun n i => ⟨(k.diagonal (h₂ n)).regular_iff.mpr (h₃ n) i,
      (priceable_iff q).mpr ((k.diagonal (h₂ n)).nuclear i)⟩⟩
  intro i
  have conv t := tendsto_iff_ocost.mp ((k.tuned.continuousAt t i).tendsto.comp ha)
  exact ⟨conv .a,conv .b,conv .c,conv .p⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult

module

public import OAI.CategoryTheory.Langlands.RibbonGr.GradeMetric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.CategoryTheory.Langlands.RibbonGr.GrRibbon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Fullness of the graded extension

Coherence, density, slope convolution; assembling all properties.
-/

namespace OAI.CategoryTheory.Langlands.RibbonGr

open NumberTheory.Langlands
open ArithmeticIntersections Arith

structure DGood {X : Type} [TopologicalSpace X] (d : X → EReal) : Prop where
  bounded : ∃ c : ℝ, ∀ x, d x ≤ c
  usc : UpperSemicontinuous d
  dense : Dense {x | d x ≠ ⊥}

namespace DGood
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {d : X → EReal} {d' : Y → EReal}

theorem transport (h : DGood d) (e : X ≃ₜ Y) (he : ∀ x, d' (e x) = d x) :
    DGood d' where
  bounded := by
    obtain ⟨c,hc⟩ := h.bounded
    refine ⟨c, e.surjective.forall.mpr fun x => ?_⟩
    rw [he]
    exact hc x
  usc := by
    have : d' = d ∘ e.symm := funext fun y => by simpa using he (e.symm y)
    rw [this]
    exact h.usc.comp e.symm.continuous
  dense := by
    refine (e.surjective.denseRange.dense_image e.continuous h.dense).mono ?_
    rintro _ ⟨x,hx,rfl⟩
    change d' (e x) ≠ ⊥
    rwa [he]

theorem ne_top (h : DGood d) (x : X) : d x ≠ ⊤ := by
  obtain ⟨c,hc⟩ := h.bounded
  exact ((hc x).trans_lt (EReal.coe_lt_top _)).ne

theorem plus (h : DGood d) (h' : DGood d') :
    DGood (fun p : X × Y => d p.1 + d' p.2) where
  bounded := by
    obtain ⟨c,hc⟩ := h.bounded
    obtain ⟨c',hc'⟩ := h'.bounded
    exact ⟨c+c', fun p => (add_le_add (hc _) (hc' _)).trans_eq (EReal.coe_add ..).symm⟩
  usc := (h.usc.comp continuous_fst).add' (h'.usc.comp continuous_snd)
    fun _ => EReal.continuousAt_add (.inl (h.ne_top _)) (.inr (h'.ne_top _))
  dense := (h.dense.prod h'.dense).mono fun _ hp g => (EReal.add_eq_bot_iff.mp g).elim hp.1 hp.2

theorem scaled (h : DGood d) (i : ℝ) : DGood (scale i ∘ d) where
  bounded := by
    obtain ⟨c,hc⟩ := h.bounded
    exact ⟨Real.exp (-i)*c, fun x =>
      ((scale i).monotone (hc x)).trans_eq (EReal.coe_mul ..).symm⟩
  usc := (scale i).continuous.comp_upperSemicontinuous h.usc (scale i).monotone
  dense := by
    refine h.dense.mono ?_
    exact fun _ hx g => hx ((scale i).injective (g.trans (map_bot _).symm))

end DGood

variable {R : Arith} [Full R]

theorem good_base (A : R.Bundle) : DGood A.d :=
  ⟨Coherent.bounded A, Coherent.usc A, by simpa only [Bundle.d_ne_bot] using A.dense⟩

theorem good (A : (extn R).Bundle) : DGood A.d := by
  induction A using splitB with
  | one i B =>
    exact ((good_base B).scaled i).transport (cutsGen i _).toHomeomorph (d_place i B)
  | @iso A B e ih =>
    exact ih.transport (isoGen (A.mapIso B e)).toHomeomorph (A.d_map_iso B e)
  | @plus A B _ ha hb h h' =>
    exact (h.plus h').transport (sumGen ha hb).toHomeomorph (fun _ => A.d_prod B ..)

local instance : Coherent (extn R) where
  bounded A := (good A).bounded
  usc A := (good A).usc

local instance : IsDense (extn R) where
  dense A := by simpa only [Bundle.d_ne_bot] using (good A).dense

theorem slope_place (i : ℝ) (A : R.Bundle) :
    (placeB i A).slope = (Real.exp (-i)).toNNReal • A.slope :=
  A.slope_scale (placeB i A) (cuts i _) (Real.exp_pos _) (rank_cut i) (d_place i A)

open MeasureTheory

section
variable {S : Arith} [Coherent S]

def Law (A B : S.Bundle) : Prop :=
  (A.tensor B).slope = A.slope ∗ B.slope

variable {A B C : S.Bundle}

theorem Law.symm (h : Law A B) : Law B A := by
  rw [Law, Bundle.slope_iso _ (A.tensor B) (tBraid ..), Measure.conv_comm]
  exact h

theorem Law.iso (h : Law A C) (e : IsoA A.obj B.obj) : Law B C := by
  rw [Law, Bundle.slope_iso _ (A.tensor C) (e.symm.tensor (.refl _)), ← A.slope_iso B e]
  exact h

theorem Law.plus (h : Law A C) (h' : Law B C) : Law (A.bip B) C := by
  unfold Law at *
  rw [Bundle.slope_iso _ ((A.tensor C).bip (B.tensor C)) ((tRight C.obj).bipIso ..),
    Bundle.slope_bip, Bundle.slope_bip, Measure.add_conv, h, h']
end

theorem smul_conv (x y : NNReal) (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (x • μ) ∗ (y • ν) = (x*y) • (μ ∗ ν) := by
  have h (x : NNReal) (μ ν : Measure ℝ) [IsFiniteMeasure ν] : (x • μ) ∗ ν = x • (μ ∗ ν) :=
    Measure.conv_smul_left μ ν x
  rw [h, Measure.conv_comm, h, Measure.conv_comm, mul_smul]

theorem law_place (i j : ℝ) (A B : R.Bundle) : Law (placeB i A) (placeB j B) := by
  rw [Law, Bundle.slope_iso ((placeB i A).tensor (placeB j B)) (placeB (i+j) (A.tensor B))
      (tensorPlace i j A B),
    slope_place, slope_place, slope_place, smul_conv, Compatible.convolution,
    neg_add, Real.exp_add, Real.toNNReal_mul (Real.exp_pos _).le]

theorem law_ind (A B : (extn R).Bundle)
    (h : ∀ i X, Law (placeB i X) B) : Law A B := by
  induction A using splitB with
  | one => exact h ..
  | iso e ih => exact ih.iso e
  | plus _ _ ih ih' => exact ih.plus ih'

public theorem full (R : Arith) [Full R] : Full (extn R) where
  convolution A B := law_ind A B fun _ _ => Law.symm (law_ind B _ (fun _ _ => law_place ..))

end OAI.CategoryTheory.Langlands.RibbonGr

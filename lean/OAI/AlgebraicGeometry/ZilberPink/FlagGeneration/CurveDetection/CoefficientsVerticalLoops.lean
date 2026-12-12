module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsProduct
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.VerticalRealization
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BettiLifting
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsInverseMap

/-!
# Every tuple of loop classes is realized on a vertical loop
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Transport Coefficients

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {Y : BoundaryPair E ι}

open Polynomial

variable {P : Plain E (Option (J ι))} {b c : ℚ}

variable {D : MobiusBoundary P} {H : SeparatedDivisors Y P b c}

open Filter _root_.Topology

private lemma frac_tendsto {X : Type} {l : Filter X}
    {z a : X → ℂ} {x : ℂ}
    (h : Tendsto z l distant)
    (ha : Tendsto a l (𝓝 x))
    (w : ℂ) :
    Tendsto (fun t => (a t + w * z t)/(1+z t)) l (𝓝 w) := by
  have r := inv_distant.comp h
  have g := ((ha.mul r).add_const w).div (r.add_const 1) (by norm_num)
  rw [mul_zero,zero_add,zero_add,div_one] at g
  refine g.congr' ?_
  filter_upwards [h.eventually distant_ne] with t ht
  change (_ * (z t)⁻¹ + _) / ((z t)⁻¹ + _) = _
  field_simp

private lemma aux_frac_tendsto {X : Type} {l : Filter X}
    {z a : X → ℂ} {x : ℂ}
    (h : Tendsto z l distant)
    (ha : Tendsto a l (𝓝 x)) :
    Tendsto (fun t => 2 + a t * z t / (1+z t)^2) l (𝓝 2) := by
  have g₀ : Tendsto (fun t => 1/(1+z t)) l (𝓝 0) := by
    simpa using frac_tendsto h (tendsto_const_nhds (x := (1:ℂ))) 0
  have g₁ : Tendsto (fun t => z t/(1+z t)) l (𝓝 1) := by
    simpa using frac_tendsto h (tendsto_const_nhds (x := (0:ℂ))) 1
  have g := ((ha.mul g₁).mul g₀).const_add 2
  rw [mul_zero,add_zero] at g
  refine g.congr ?_
  intro t; simp only [div_eq_mul_inv, ← inv_pow]; ring

namespace EvaluationMaps

variable (A : EvaluationMaps D H)

lemma main_far (p) :
    Tendsto A.main.pt (far D.out p)
      (𝓝 (Y.open.point _ H.R.W.good)) := by
  rw [Y.open.isOpenEmbedding_coord.isInducing.tendsto_nhds_iff,Y.open.coord_point]
  refine tendsto_pi_nhds.mpr fun i => ?_
  simp only [Function.comp_apply,A.main_pt,Pole.here]
  refine frac_tendsto (x := foot (P.coord p ∘ some) i) (far_z ..) ?_ _
  cases i
  · exact tendsto_const_nhds
  · exact ((Sol.continuous_apply _).tendsto _).comp (far_base ..)

lemma side_far (p i) :
    Tendsto (A.sideOut i).pt (far D.out p)
      (𝓝 ((LegendreFamily.line E).point _ (aux_two E))) := by
  rw [(LegendreFamily.line E).isOpenEmbedding_coord.isInducing.tendsto_nhds_iff,(LegendreFamily.line E).coord_point]
  refine tendsto_pi_nhds.mpr ?_
  rintro ⟨⟩
  simp only [Function.comp_apply,A.sideOut_pt,aux]
  exact aux_frac_tendsto (far_z ..) (((Sol.continuous_apply _).tendsto _).comp (far_base ..))

include H in
lemma ordinary : (fun _ => (b : ℂ)) ∈ (Clean.line E c).good :=
  (Clean.good_iff ..).mpr ⟨by exact_mod_cast H.b_ne, by exact_mod_cast H.ne⟩

lemma pureOut_pt (t) :
    (Clean.line E c).coord (A.pureOut.pt t) () = H.fresh (D.out.base.pt t) (t D.out.z) :=
  A.tuple_fresh t

lemma pure_far (p) :
    Tendsto A.pureOut.pt (far D.out p)
      (𝓝 ((Clean.line E c).point _ (ordinary (H := H)))) := by
  rw [(Clean.line E c).isOpenEmbedding_coord.isInducing.tendsto_nhds_iff,
    (Clean.line E c).coord_point]
  refine tendsto_pi_nhds.mpr ?_
  rintro ⟨⟩
  simp only [Function.comp_apply,A.pureOut_pt,SeparatedDivisors.fresh,mul_div_assoc]
  have g := ((((Sol.continuous_apply (P.X none)).tendsto _).comp (far_base D.out p)).mul
    (z_div_ev_distant (far_base _ _) (far_z _ _) H.F H.mon H.deg)).const_add (b : ℂ)
  rw [mul_zero,add_zero] at g
  exact g

lemma tuple_far :
    ∃ y, ∀ p, Tendsto A.tuple (far D.out p) (𝓝 y) :=
  ⟨_,fun p => ((A.main_far p).prodMk_nhds (A.pure_far p)).prodMk_nhds
    ((A.side_far p false).prodMk_nhds (A.side_far p true))⟩

lemma loop [CocycleExtension] (t) (p : Path (A.tuple t) (A.tuple t)) :
    ∃ q : Path t t, FixedBase D.out.base.pt q ∧
      (q.map A.tuple.continuous).Homotopic p := by
  have m : D.out.poly.Monic := by rw [D.poly]; exact monic_X.mul A.map.mon
  have cr : Crisp D.out D.out.poly.natDegree := by
    refine ⟨m,rfl,fun s z e => ?_⟩
    unfold Plain.Strip.eval
    rw [derivative_map]
    exact (sep_iff _).mp A.map.sep s z e
  obtain ⟨q,h⟩ := A.onto t p
  obtain ⟨y,hy⟩ := A.tuple_far
  obtain ⟨r,f,k⟩ := tide_vertical m A.tuple y hy (CocycleExtension.crisp cr).1 t q
  exact ⟨r,f,k.trans h⟩

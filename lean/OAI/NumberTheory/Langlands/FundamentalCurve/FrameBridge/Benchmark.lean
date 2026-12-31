module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Profile
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FrameAPI

/-!
# Rectangle criteria for frame prices

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius Topology

open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {q : TimeMode G} {d : Type} [Fintype d] {M : Model q d V} {j : d}
variable {ν : Measure (Pair q d V)}
variable {K : Set (d → V)}

section panel
variable {J : Type} {u : UFrame J} {e : J → ℝ} {θ : J → Measure (Pair q d V)}
variable {σ : Selection u (columnsLaw ∘ θ)}

theorem BoxLimit.panel
    (h : BoxLimit σ ν) (hK : IsCompact K) (hp : ∀ n, Panel M K (e n) (θ n))
    (near : ∀ᵐ y ∂columnsLaw ν, M.Near 0 y) :
    Panel M K 0 ν := by
  refine ⟨h.probability, ?_, near⟩
  let bad := {w : Pair q d V | w.1.2 ∉ K}
  have hb : bad ∈ boxes σ.law :=
    ⟨_,cells_univ, _, hK.measurableSet.compl, _, .univ,
      by ext; simp [bad]⟩
  have hzero (n : J) : (θ n).real bad = 0 := by
    have hzero : θ n bad = 0 := (hp n).ref
    simp [measureReal_def,hzero]
  have := h.probability
  have hbad := h.mass bad hb
  simp_rw [hzero] at hbad
  have : ν.real bad = 0 := tendsto_nhds_unique hbad tendsto_const_nhds
  change ν bad = 0
  rw [← ofReal_measureReal (measure_ne_top ν bad), this, ENNReal.ofReal_zero]
end panel

variable [Division] {S : Arith} {s : Scalar S}
variable {Q : S.B} {r : Label (Q ⊗ₒ Q) (Rotation V)} {F : Test Q d V}
variable {A : FramedList Q Unit (Columns q d V)}

def squarePrice (s : Scalar S) (r : Label (Q ⊗ₒ Q) (Rotation V)) (F : Test Q d V)
    (A : FramedList Q Unit (Columns q d V)) (x : Unit ⊕ d → ℤ)
    (E : Set (Pair q d V)) : ℝ :=
  (A.crossPrice s F r (fun i => (x i : ℂ)) (fun i => (x i : ℂ)) E).re

section bound

variable {J : Type} {u : UFrame J} {e : J → ℝ} {θ : J → Measure (Pair q d V)}
variable {σ : Selection u (columnsLaw ∘ θ)} {t : TimeGroup G}
variable {z : J → TimeGroup G}

/-- At the limit, mass and price converge on left-continuity rectangles. -/
def AtBoxes (σ : Selection u (columnsLaw ∘ θ)) (j : d) (z : J → TimeGroup G)
    (s : Scalar S) (r : Label (Q ⊗ₒ Q) (Rotation V)) (F : Test Q d V)
    (A : FramedList Q Unit (Columns q d V)) : Prop :=
  ∀ E ∈ boxes σ.law,
    Tendsto (fun n => (θ n).real E) u.f (𝓝 ((A.weave F r).law.real E)) ∧
    ∀ x : Unit ⊕ d → ℤ,
      Tendsto (fun n => quoteSquare (θ n) j E x (z n)) u.f (𝓝 (squarePrice s r F A x E))

theorem AtBoxes.predicts (h : AtBoxes σ j z s r F A)
    (hK : IsCompact K) (hp : ∀ n, Panel M K (e n) (θ n)) (g : M.Good)
    (hz : Tendsto z u.f (𝓝 t))
    (ha : A.Valid s r) (hr : brank (A.A 0) = 1) (hneut : Bundle.Neutral (A.full 0))
    (hh : PairRules s r A F) (hprob : IsProbabilityMeasure (A.weave F r).law)
    (hleft : columnsLaw (A.weave F r).law = A.m.law)
    (hna : ∀ᵐ y ∂A.m.law, M.Near 0 y) :
    BoxLimit σ (A.weave F r).law ∧ Predicts M s r F 0 1 (A.weave F r).law j t A := by
  have hb : BoxLimit σ (A.weave F r).law := ⟨hprob,fun E he => (h E he).1⟩
  refine ⟨hb,ha,hr,hneut,rfl,hna,?_⟩
  have ht := hb.panel hK hp (by rw [hleft]; exact hna)
  have := σ.probability
  intro x
  refine hh.extend (f := square j t x) (M := boxes σ.law) (ht.integrable g hK
    ((continuous_square j x).comp (continuous_const.prodMk continuous_id)))
    rects.pi rects.univ rects.generate.symm ?_
  intro E he
  exact tendsto_nhds_unique ((h E he).2 x) (hb.square_limit g hK hp ht j hz x he)

end bound

variable [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G]
variable {f : Profile G}

def averageQuote (f : Profile G) (ν : Measure (Pair q d V)) (j : d)
    (E : Set (Pair q d V)) (x : Unit ⊕ d → ℤ) : ℝ :=
  ∫ z, f z * quoteSquare ν j E x z ∂kappa G

def MixedAt (s : Scalar S) (r : Label (Q ⊗ₒ Q) (Rotation V)) (F : Test Q d V)
    (A : FramedList Q Unit (Columns q d V)) (ν : Measure (Pair q d V))
    (j : d) (f : Profile G) (E : Set (Pair q d V)) : Prop :=
  (A.weave F r).law.real E = ν.real E ∧
    ∀ x : d → ℤ,
      4 * (A.crossPrice s F r (leftRow 1) (rightRow (fun i => x i)) E).re =
        averageQuote f ν j E (blend x) - averageQuote f ν j E (blend (-x))

theorem goodSlot
    (h : ∀ E ∈ boxes (columnsLaw ν), MixedAt s r F A ν j f E)
    (g : M.Good) (hK : IsCompact K) (hp : Panel M K 0 ν)
    (ha : A.Valid s r) (total : (gram A.A 1 1).re = M.c j * f.moment)
    (hh : PairRules s r A F) (hprob : IsProbabilityMeasure (A.weave F r).law)
    (hleft : columnsLaw (A.weave F r).law = A.m.law) :
    GoodSlot s r F M.exactSet (mat q f) f.moment j A := by
  have := hp.probability
  have := columnsLaw_probability (ν := ν)
  have eq : (A.weave F r).law = ν := by
    refine ext_of_generate_finite (boxes (columnsLaw ν)) rects.generate rects.pi
      (fun E he => ?_) (by simp)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h E he).1
  subst ν
  refine ⟨ha, ?_, ?_, ?_⟩
  · rw [← hleft]; exact hp.near
  · rw [← hleft, integral_congr_ae (hp.near.mono fun y hy => hy.norm j), total]
    simp [mul_comm]
  · intro x
    refine hh.extend (M := boxes (columnsLaw (A.weave F r).law))
      (integrable_interaction hp g hK j x (mat q f)) rects.pi rects.univ
      rects.generate.symm ?_
    intro E he
    apply mul_left_cancel₀ (show (4:ℝ) ≠ 0 by norm_num)
    exact ((h E he).2 x).trans (integrate_quoteSquare_sub hp g hK (rects.meas he) j x f)

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

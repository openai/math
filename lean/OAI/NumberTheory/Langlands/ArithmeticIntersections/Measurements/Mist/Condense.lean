module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.FlagNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.FlagExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.RankedMoments

/-! # Arithmetic limits induce exact tests -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist

open Arith Filter _root_.MeasureTheory ProbabilityTheory _root_.Topology
open scoped Ac NNReal

variable {I : Type} {U : UFrame I}

section
variable {T : Type} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]

private theorem law_eq {μ : I → FiniteMeasure T} {ν : FiniteMeasure T}
    (ρ : Measure T) [IsProbabilityMeasure ρ]
    (lim : Tendsto μ U.f (𝓝 ν)) (pr : ∀ i, (μ i).toMeasure Set.univ = 1)
    {ε : I → ℝ} (zero : Tendsto ε U.f (𝓝 0))
    (app : ∀ᶠ i in U.f, levyProkhorovDist (μ i) ρ ≤ ε i) :
    ν.toMeasure = ρ := by
  let x (i) : LevyProkhorov (ProbabilityMeasure T) := ⟨⟨μ i, ⟨pr i⟩⟩⟩
  let y : LevyProkhorov (ProbabilityMeasure T) := ⟨⟨ρ, inferInstance⟩⟩
  have t : Tendsto x U.f (𝓝 y) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) app zero)
  have weak := ((ProbabilityMeasure.toFiniteMeasure_continuous.comp
    LevyProkhorov.continuous_toMeasure_probabilityMeasure).tendsto y).comp t
  exact congrArg FiniteMeasure.toMeasure (tendsto_nhds_unique lim weak)

end

variable {R : I → Arith} {S : Arith} [∀ i, Coherent (R i)] [Coherent S]
  {p : Passage U R S} {X : ∀ i, (R i).Bundle} {A : S.Bundle}

private theorem eq_of_close {l : Bridge p X A} {f g F G}
    (h : l.Play f F) (k : l.Play g G)
    (t : Tendsto (fun i => dist (f i) (g i)) U.f (𝓝 0)) : F = G := by
  suffices step : ∀ {f g F G}, l.Play f F → l.Play g G →
      Tendsto (fun i => dist (f i) (g i)) U.f (𝓝 0) → ∀ r, F.ge r ≤ G.ge r from
    Score2.ext (funext fun r => le_antisymm (step h k t r) (step k h
      (t.congr fun _ => dist_comm ..) r))
  intro f g F G h k t r
  rw [G.ge_eq_iInf_gt]
  refine le_iInf₂ fun q lt => ?_
  obtain ⟨a, ha, qa, ar⟩ := Dense.exists_between k lt
  obtain ⟨b, hb, ab, br⟩ := Dense.exists_between h ar

  refine (F.ge_antitone br.le).trans (le_trans ?_ (G.ge_le_gt qa))
  have e := le_of_tendsto_of_tendsto' ((Bridge.Cut.tendsto_gap hb ha).mul_const (b-a))
    (l.Cut_top.tendsto_rk.sqrt.mul t) (fun i => (f i).gap_ge_mul_le (g i) ab.le)
  rw [mul_zero] at e
  exact gap_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left e (sub_pos.mpr ab)) (gap_nonneg ..))

private theorem neutral {D : Arith} [Coherent D] {B : D.Bundle}
    (h : B.Neutral) : B.degree.Neutral :=
  ⟨h.nonpos, by rw [Bundle.degree_apply, Bundle.d_top, h.deg, EReal.coe_zero]⟩

open Classical in
/-- A limit flag, whenever one exists. -/
public def condense (l : Bridge p X A) (f : ∀ i, BFlag (X i)) : BFlag A :=
  if h : ∃ F, l.Play f F then h.choose else 0

variable {ε : I → ℝ} (zero : Tendsto ε U.f (𝓝 0))

include zero in
private theorem vapor (l : Bridge p X A) {f : ∀ i, BFlag (X i)} {a : ℝ≥0}
    (hn : ∀ i, (X i).Neutral) (mass : ∀ i, (X i).rank = 1)
    (v : ∀ᶠ i in U.f, Vapor (f i) a (ε i)) :
    Pure (condense l f) a ∧ l.Play f (condense l f) := by
  have n : ∀ᶠ i in U.f, (X i).Neutral := .of_forall hn
  have val : Tendsto (fun i => (X i).degree.lovasz (f i)) U.f (𝓝 0) :=
    tendsto_const_nhds.congr' (v.mono fun i hi =>
      (((neutral (hn i)).lovasz_eq_zero_iff _).mpr hi.lit).symm)
  have cost : liminf (fun i => (X i).degree.cost (f i)) U.f = 0 :=
    val.neg.liminf_eq.trans (neg_zero)
  have ex : ∃ F, l.Play f F := by
    refine l.exists_hasScore₂ (by rw [cost]; simp) n ⟨a + (1:ℝ), ?_⟩
    filter_upwards [v, zero.eventually (ge_mem_nhds zero_lt_one)] with i h e
    rw [Pi.one_apply, one_mul, ← Score.d2_zero_sq]
    exact h.bound.trans (add_le_add le_rfl e)
  have play : l.Play f (condense l f) := by
    rw [condense, dite_eq_left ex]
    exact ex.choose_spec
  have b := neutral (l.neutral n)
  refine ⟨⟨(b.lovasz_eq_zero_iff _).mp ((b.lovasz_nonpos _).antisymm
    (val.limsup_eq.ge.trans (Bridge.HasScore.limsup_lovasz play (.inr n)))), ?_⟩, play⟩
  refine law_eq _ (Bridge.HasScore.tendsto_law play) (fun i => ?_) zero
    (v.mono fun _ h => h.law)
  rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def, Score.toMeasure_fLaw, Score.law_real_univ]
  exact (Sb.rk_top _).trans (mass i)

variable {Y Z H : ∀ i, (R i).Bundle} {B C K : S.Bundle}

public theorem pick {T : I → Type*} {P : ∀ i, T i → Prop} (y : ∀ i, T i)
    (h : ∀ᶠ i in U.f, ∃ x, P i x) :
    ∃ x : ∀ i, T i, ∀ᶠ i in U.f, P i (x i) := by
  classical
  exact ⟨fun i => if e : ∃ x, P i x then e.choose else y i,
    h.mono fun i hi => by dsimp only; rw [dite_eq_left hi]; exact hi.choose_spec⟩

include zero in
private theorem overlay (lx : Bridge p X A) (ly : Bridge p Y B)
    {x X' y Y'} (hx : lx.Play x X') (hy : ly.Play y Y')
    (g : ∀ i, Mor (X i).gen (Y i).gen) (e : IsoA A.gen B.gen)
    (edge : lx.GenMor ly g e.hom)
    (app : ∀ᶠ i in U.f, ∃ d : IsoA (X i).gen (Y i).gen, d.hom = g i ∧
      dist ((R i).wireSys.slide d (x i)) (y i) ≤ 2 * ε i) :
    S.wireSys.slide e X' = Y' := by
  have approx : ∀ᶠ i in U.f, ∃ z : BFlag (Y i),
      dist z (y i) ≤ 2 * ε i ∧ ∀ t, (g i).push ((x i).ge t) = z.ge t := by
    filter_upwards [app] with i ⟨d,h,e⟩
    rw [← h]
    exact ⟨_,e,fun _ => rfl⟩
  obtain ⟨z,hz⟩ := pick y approx

  have play : ly.Play z (S.wireSys.slide e X') :=
    Dense.mono (fun t h => (edge.push h).congr (hz.mono fun i hi => hi.2 t)) hx
  refine eq_of_close play hy (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hz.mono fun _ h => h.1) ?_)
  simpa only [mul_zero] using zero.const_mul 2

public structure Token {D : Arith} (X : D.Bundle) : Prop where
  neutral : X.Neutral
  mass : X.rank = 1

public theorem Token.tensor {D : Arith} [NeutralTensor D] {X Y : D.Bundle}
    (x : Token X) (y : Token Y) : Token (X.tensor Y) where
  neutral := x.neutral.tensor y.neutral
  mass := (D.rank_tensor ..).trans ((congrArg₂ (· * ·) x.mass y.mass).trans (mul_one _))

include zero

open Bridge

public theorem bead [∀ i, NeutralTensor (R i)]
    (lx : Bridge p X A) (ly : Bridge p Y B) (lz : Bridge p Z C)
    (k : Bridge p H K)
    (ux : ∀ i, Token (X i)) (uy : ∀ i, Token (Y i)) (uz : ∀ i, Token (Z i))
    (uk : ∀ i, Token (H i)) {g} {e : IsoA (A.tensor B).gen C.gen}
    (edge : (lx.tensor ly).GenMor lz g e.hom)
    {x : ∀ i, BFlag ((H i).tensor (X i))} {y : ∀ i, BFlag ((H i).tensor (Y i))}
    {z : ∀ i, BFlag ((H i).tensor (Z i))} {a b c}
    (d : ∀ᶠ i in U.f, Drop (x i) (y i) (z i) a b c (g i) (ε i)) :
    Bead (condense (k.tensor lx) x) (condense (k.tensor ly) y) (condense (k.tensor lz) z)
      a b c e := by
  obtain ⟨px,hx⟩ := vapor zero (k.tensor lx) (f := x)
    (fun i => ((uk i).tensor (ux i)).neutral)
    (fun i => ((uk i).tensor (ux i)).mass) (d.mono fun _ h => h.px)
  obtain ⟨py,hy⟩ := vapor zero (k.tensor ly) (f := y)
    (fun i => ((uk i).tensor (uy i)).neutral)
    (fun i => ((uk i).tensor (uy i)).mass) (d.mono fun _ h => h.py)
  obtain ⟨pz,hz⟩ := vapor zero (k.tensor lz) (f := z)
    (fun i => ((uk i).tensor (uz i)).neutral)
    (fun i => ((uk i).tensor (uz i)).mass) (d.mono fun _ h => h.pz)
  have left := hx.map (Lines.cyl12 k lx ly)
  have right := hy.map (Lines.cyl13 k ly lx)
  refine ⟨px,py,pz,?_,?_⟩
  · refine law_eq _ (HasScore.tendsto_pairLaw left right) (fun i => ?_) zero
      (d.mono fun _ h => h.pair)
    rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def, Score.toMeasure_fPairLaw,
      Score.pairLaw_real_univ]
    exact (Sb.rk_top _).trans ((uk i).tensor ((ux i).tensor (uy i))).mass
  · refine overlay zero (k.tensor (lx.tensor ly)) (k.tensor lz)
      (left.add right) hz (fun i => _ ◁ₐ g i) ((IsoA.refl _).tensor e)
      (k.GenMor_aid.tMap edge) ?_
    filter_upwards [d] with i hi
    obtain ⟨e',he',hd⟩ := hi.add
    exact ⟨(IsoA.refl _).tensor e',congrArg _ he',hd⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist

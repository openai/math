module
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Ultra
public import OAI.NumberTheory.BSD.C05.Energy.EI

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints
open HeckeWeil.AR Filter Topology

namespace MatrixDegree

variable {P : Paint} {ι : Type*} {L : ι → Type*} [∀ i, RankLat (L i)]

structure Fit (U : Ultrafilter ι) (D : ∀ i, MatrixDegree P (L i)) (e : P.Euler) : Prop where
  ei : ∃ f : ι → P.Euler, Tendsto f U (𝓝 e) ∧ ∀ᶠ i in (U : Filter ι), (D i).EI (f i)
  bdd : ∃ X : P.Swatch, P.PD X ∧ ∃ C, ∀ᶠ i in (U : Filter ι), ((D i).view X).energy ≤ C


variable {K : Type*} [RankLat K]

/-- A weak form of EI.mix, for one fixed pair of probes,
with arbitrary shifts on the two requests, and dropping
the first request's energy. -/
def Mixed (E : MatrixDegree P K) (e : P.Euler) (i : P.I) (x y : P.axis i → ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] {V : J → K}, (∀ j, E.reg (V j)) →
  ∀ {a b c : J → ℝ}, 0 ≤ a → 0 ≤ b → (∀ j, c j ^ 2 ≤ a j * b j) →
  ∀ u v : ℝ,
    E.pay e (bid (P.probe i x) V a) (bid (P.probe i y) V b)
      - P.k i * E.tax (bid (P.mix i x y) V c)
      + u * (((E.view (P.probe i y)).fee V b).d ⊤)
      + v * (((E.view (P.probe i x)).fee V a).d ⊤)
      + u * v * len (⊤ : K) ≤
    (((E.view (P.probe i x + P.probe i y)).fee V (a+b)).shift (u+v)).energy

lemma IsLimit.finite {U : Ultrafilter ι} {R : RLim U 1 L K}
    {D : ∀ i, MatrixDegree P (L i)} {E : MatrixDegree P K} (h : IsLimit R D E) :
    E.Finite :=
  fun _ => h.finite_view

/-- Exact energy convergence at one test. -/
def Keeps (U : Ultrafilter ι) (D : ∀ i, MatrixDegree P (L i)) (E : MatrixDegree P K)
    (X : P.Swatch) : Prop :=
  Tendsto (fun i => ((D i).view X).energy) U (𝓝 (E.view X).energy)

end MatrixDegree

open MatrixDegree in
class LimitAPI : Prop where
  exists_limit {P : Paint} {ι : Type} {U : Ultrafilter ι}
      {L : ι → Type 1} {K : Type 1} [∀ i, RankLat (L i)] [RankLat K]
      {R : RLim U 1 L K} {D : ∀ i, MatrixDegree P (L i)} {e : P.Euler}
      [UFree U] : Fit U D e → ∃ E, IsLimit R D E
  ei {P : Paint} {ι : Type} {U : Ultrafilter ι}
      {L : ι → Type 1} {K : Type 1} [∀ i, RankLat (L i)] [RankLat K]
      {R : RLim U 1 L K} {D : ∀ i, MatrixDegree P (L i)} {e : P.Euler}
      {E : MatrixDegree P K}
      (h : IsLimit R D E) (fit : Fit U D e)
      (keeps : ∀ X, 0 ≤ X → Keeps U D E X) :
      E.EI e
  mixed {P : Paint} {ι : Type} {U : Ultrafilter ι}
      {L : ι → Type 1} {K : Type 1} [∀ i, RankLat (L i)] [RankLat K]
      {R : RLim U 1 L K} {D : ∀ i, MatrixDegree P (L i)} {e : P.Euler}
      {E : MatrixDegree P K}
      (h : IsLimit R D E) (fit : Fit U D e)
      (i : P.I) (x y : P.axis i → ℝ)
      (keeps : Keeps U D E (P.probe i x + P.probe i y)) :
      E.Mixed e i x y

namespace MatrixDegree

variable [LimitAPI] {P : Paint} {ι : Type} {U : Ultrafilter ι}
    {L : ι → Type 1} {K : Type 1} [∀ i, RankLat (L i)] [RankLat K]
    {R : RLim U 1 L K} {D : ∀ i, MatrixDegree P (L i)} {e : P.Euler}
    {E : MatrixDegree P K}

lemma Fit.isLimit [UFree U] (fit : Fit U D e) (R : RLim U 1 L K) :
    IsLimit R D (relax R D) :=
  isLimit_relax (LimitAPI.exists_limit fit)

lemma IsLimit.ei (h : IsLimit R D E) (fit : Fit U D e)
    (keeps : ∀ X, 0 ≤ X → Keeps U D E X) :
    E.EI e :=
  LimitAPI.ei h fit keeps

lemma IsLimit.mixed (h : IsLimit R D E) (fit : Fit U D e)
    (i : P.I) (x y : P.axis i → ℝ)
    (keeps : Keeps U D E (P.probe i x + P.probe i y)) :
    E.Mixed e i x y :=
  LimitAPI.mixed h fit i x y keeps

end MatrixDegree

end OAI.NumberTheory.BSD.Paints

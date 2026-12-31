module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Core
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Bearing
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireTransverse

/-!
# Viaduct projection API

Projection of scores along a wire embedding: pairing pulled back, then HN.
The `TierKit` theorem package includes:

* Basic pricing, range and metric facts. In particular it is CAT(0) nearest point projection
  along the embedding on L².
* Cylinder compatibility over an attained base.
* Over a common attained transverse base, the one-sided `Test` is equivalent to
  *two*-projection comparison and even implies one-projection comparison.
* Over that base, given high-weighted cuts buying nearly full surplus for reading
  an event through the mixed pairing, we may extract a nearly flat probe reading it.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open MeasureTheory

section
variable {W : Ac.{0}} [Tensor W] {B H L : WireSys W}
  [B.Complete] [H.Complete] [L.Complete] {X : W}

def proj (i : B.Emb H) (F : Score (H.pred X)) : Score (B.pred X) :=
  bearing (i.rankHom X) F

def Joint.Commutes {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (J : Joint H L Ω) (i : B.Emb H) (j : B.Emb L) (m : Measure Ω) : Prop :=
  ∀ ⦃X : W⦄ ⦃F : Score (H.pred X)⦄ ⦃G : Score (L.pred X)⦄, F.Bounded → G.Bounded →
    ∫ ω, J.pair ω F G ∂m ≤ (proj i F).pair (proj j G)
end

class TierKit : Prop where
  l1 {W : Ac.{0}} [Tensor W] {B H : WireSys W} [B.Complete] [H.Complete]
    {X : W} (i : B.Emb H) (F : Score (H.pred X)) : (proj i F).L1
  mean {W : Ac.{0}} [Tensor W] {B H : WireSys W} [B.Complete] [H.Complete]
    {X : W} (i : B.Emb H) {F : Score (H.pred X)}
    (hF : F.L1) : (proj i F).mean = F.mean
  opt {W : Ac.{0}} [Tensor W] {B H : WireSys W} [B.Complete] [H.Complete]
    {X : W} (i : B.Emb H) {F : Score (H.pred X)}
    (hF : F.L1) (t : ℝ) (x : B.pred X) :
    F.pair (.ind (i.app x)) - t * rk x ≤
      F.pair (.ind (i.app ((proj i F).ge t))) - t * rk ((proj i F).ge t)
  threshold {W : Ac.{0}} [Tensor W] {B H : WireSys W} [B.Complete] [H.Complete]
    {X : W} (i : B.Emb H) {F : Score (H.pred X)}
    (hF : F.L1) (t : ℝ) :
    F.pair (.ind (i.app ((proj i F).ge t))) =
      (proj i F).pair (.ind ((proj i F).ge t))
  thin_iff {W : Ac.{0}} [Tensor W] {B H : WireSys W} [B.Complete] [H.Complete]
    {X : W} (i : B.Emb H) {F : Score (H.pred X)}
    (hF : F.L1) {t : ℝ} : Thin i F t ↔ proj i F ≤ .constant t
  nonneg {W : Ac.{0}} [Tensor W] {B H : WireSys W} [B.Complete] [H.Complete]
    {X : W} (i : B.Emb H) {F : Score (H.pred X)}
    (hF : F.L1) (h0 : 0 ≤ F) : 0 ≤ proj i F
  inRange {W : Ac.{0}} [Tensor W] {B H : WireSys W} [B.Complete] [H.Complete]
    {X : W} (i : B.Emb H) {F : Score (H.pred X)}
    {a b : ℝ} (hF : F.InRange a b) : (proj i F).InRange a b
  bounded {W : Ac.{0}} [Tensor W] {B H : WireSys W} [B.Complete] [H.Complete]
    {X : W} (i : B.Emb H) {F : Score (H.pred X)}
    (hF : F.Bounded) : (proj i F).Bounded
  l2 {W : Ac.{0}} [Tensor W] {B H : WireSys W} [B.Complete] [H.Complete]
    {X : W} (i : B.Emb H) {F : Score (H.pred X)}
    (hF : F.L2) : (proj i F).L2
  major {W : Ac.{0}} [Tensor W] {B H : WireSys W} [B.Complete] [H.Complete]
    {X : W} (i : B.Emb H) {F : Score (H.pred X)}
    {Z : Score (B.pred X)} (hF : F.L2) (hZ : Z.L2) :
    F.pair ((i.rankHom X).mapScore Z) ≤ (proj i F).pair Z
  pair_self {W : Ac.{0}} [Tensor W] {B H : WireSys W} [B.Complete] [H.Complete]
    {X : W} (i : B.Emb H) {F : Score (H.pred X)}
    (hF : F.L2) :
    F.pair ((i.rankHom X).mapScore (proj i F)) = (proj i F).pair (proj i F)
  obtuse {W : Ac.{0}} [Tensor W] {B H : WireSys W} [B.Complete] [H.Complete]
    {X : W} (i : B.Emb H) {F : Score (H.pred X)}
    {Z : Score (B.pred X)} (hF : F.L2) (hZ : Z.L2) :
    F.d2 ((i.rankHom X).mapScore (proj i F)) ^ 2 + (proj i F).d2 Z ^ 2 ≤
      F.d2 ((i.rankHom X).mapScore Z) ^ 2
  d2 {W : Ac.{0}} [Tensor W] {B H : WireSys W} [B.Complete] [H.Complete]
    {X : W} (i : B.Emb H) {F : Score (H.pred X)}
    {F' : Score (H.pred X)} (hF : F.L2) (hF' : F'.L2) :
    (proj i F).d2 (proj i F') ≤ F.d2 F'
  tryIso {W : Ac.{0}} [Tensor W] {B H : WireSys W} [B.Complete] [H.Complete]
    {X : W} (i : B.Emb H) {F : Score (H.pred X)}
    (k r : B.Emb B) (h : k.comp r = .id _) (hF : F.L1) :
    proj (i.comp k) F = (r.rankHom X).mapScore (proj i F)
  cyl {W : Ac.{0}} [Tensor W] {B H : WireSys W} [B.Attained] [H.Complete]
    {X : W} (i : B.Emb H) {F : Score (H.pred X)}
    (Y : W) (hF : F.L2) :
    proj i ((H.rankCyl Y).mapScore F) = (B.rankCyl Y).mapScore (proj i F)
  thin_cyl {W : Ac.{0}} [Tensor W] {B H : WireSys W} [B.Attained] [H.Complete]
    {X : W} {i : B.Emb H} {F : Score (H.pred X)}
    (Y : W) {t : ℝ} (hF : F.Bounded) (h : Thin i F t) :
    Thin i ((H.rankCyl Y).mapScore F) t
  thin_lcyl {W : Ac.{0}} [Tensor W] {B H : WireSys W} [B.Attained] [H.Complete]
    {X : W} {i : B.Emb H} {F : Score (H.pred X)}
    (Y : W) {t : ℝ} (hF : F.Bounded) (h : Thin i F t) :
    Thin i ((H.rankLCyl Y).mapScore F) t
  single {W : Ac.{0}} [Tensor W] {B H L : WireSys W}
    [B.Attained] [B.HasTransverse] [H.Complete] [L.Complete]
    {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {J : Joint H L Ω} {i : B.Emb H} {j : B.Emb L}
    {m : Measure Ω} [IsProbabilityMeasure m]
    (hm : J.Test i m) (ha : J.Agree i j)
    {X : W} {F : Score (H.pred X)} {G : Score (L.pred X)}
    (hF : F.Bounded) (hG : G.Bounded) :
    ∫ ω, J.pair ω F G ∂m ≤ ((j.rankHom X).mapScore (proj i F)).pair G
  test_iff_commute {W : Ac.{0}} [Tensor W] {B H L : WireSys W}
    [B.Attained] [B.HasTransverse] [H.Complete] [L.Complete]
    {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {J : Joint H L Ω} {i : B.Emb H} {j : B.Emb L}
    (m : Measure Ω) [IsProbabilityMeasure m]
    (ha : J.Agree i j) : J.Test i m ↔ J.Commutes i j m
  test_swap {W : Ac.{0}} [Tensor W] {B H L : WireSys W}
    [B.Attained] [B.HasTransverse] [H.Complete] [L.Complete]
    {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {J : Joint H L Ω} {i : B.Emb H} {j : B.Emb L}
    {m : Measure Ω} [IsProbabilityMeasure m]
    (hm : J.Test i m) (ha : J.Agree i j) : J.swap.Test j m
  point {W : Ac.{0}} [Tensor W] {B H L : WireSys W}
    [B.Attained] [B.HasTransverse] [H.Complete] [L.Complete]
    {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {J : Joint H L Ω} {i : B.Emb H} {j : B.Emb L}
    {ω : Ω} (hm : J.Test i (Measure.dirac ω)) (ha : J.Agree i j)
    {X : W} {F : Score (H.pred X)} (hF : F.L2) :
    proj (J.right ω) (((J.left ω).rankHom X).mapScore F) = (j.rankHom X).mapScore (proj i F)
  flatten {W : Ac.{0}} [Tensor W] {B H L : WireSys W}
    [B.Attained] [B.HasTransverse] [H.Complete] [L.Complete]
    {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {J : Joint H L Ω} {i : B.Emb H} {j : B.Emb L}
    {m : Measure Ω} [IsProbabilityMeasure m]
    (hm : J.Test i m) (ha : J.Agree i j)
    {E : Set Ω} (hE : MeasurableSet E) (he : 0 < m.real E)
    (h : ∀ δ : ℝ, 0 < δ → ∃ (X : W) (x : H.pred X) (y : L.pred X) (k : ℝ),
      0 ≤ k ∧ k * rk x = 1 ∧
      let F := (Score.ind x).scale k
      m.real E - δ ≤ 2 * (∫ ω in E, J.pair ω F (.ind y) ∂m) -
        ((j.rankHom X).mapScore (proj i F)).pair (.ind y))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (X : W) (x : H.pred X) (y : L.pred X) (k : ℝ),
      0 ≤ k ∧ B.mass X = 1 ∧ 1 - ε ≤ k * rk x ∧ rk y ≤ m.real E + ε ∧
      Thin i ((Score.ind x).scale k) 1 ∧
      m.real E - ε ≤ ∫ ω in E, J.pair ω ((Score.ind x).scale k) (.ind y) ∂m

end OAI.ArithmeticGeometry.Langlands.Viaduct

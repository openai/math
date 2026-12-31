module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.AxisRead
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveValid
public import OAI.NumberTheory.Langlands.RankPP.RankComplete
public import OAI.NumberTheory.Langlands.TensorPP.Triple
public import OAI.NumberTheory.Langlands.Degree.Capacity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree

/-!
# Section laws on arbitrary cuts in the product system

API for `A.Γ`, tape first (see also `Tower.AxisRead` for `A.Γ_const`,
reindexing and inactive covariance). Use `[GammaAPI]` and
`A.gammaLaws y hw`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Filter
open scoped Ac

namespace Tower.Atlas

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    (A : T.Atlas) [A.Valid]
    {J : Type} [Finite J] (y : J) {w : ℝ} (hw : 0 ≤ w)

/-- Kernel-modified cut for one section test. -/
def hatch {X} (p : (T.prod J).pred X) (f : Profile T.K) :
    (T.prod J).pred (A.wire hw ⊗ₒ X) :=
  (T.prod J).ten.lcyl _ p ⊔ (T.prod J).ten.cyl X (A.kernel y hw f)

/-- Product section laws. -/
structure GammaLaws : Prop where
  rank (e : T.Active y) [e.Valid] [e.R.Coherent] {X} (p : (T.prod J).pred X) :
    rk (A.Γ y hw p) = A.tape.mult * (e.F.bundle X).degree.capacity (e.cut p) w
  of_const {X} {p : (T.prod J).pred X} (hp : (T.const y).mem p) :
    A.Γ y hw p = (T.prod J).ten.lcyl _ p
  inf {X} (p q : (T.prod J).pred X) :
    A.Γ y hw (p ⊓ q) = A.Γ y hw p ⊓ A.Γ y hw q
  sInf [(T.prod J).Complete] {X} (s : Set ((T.prod J).pred X)) :
    A.Γ y hw (sInf s) = ⨅ p ∈ s, A.Γ y hw p
  pre {X Y} (f : Mor X Y) (q : (T.prod J).pred Y) :
    A.Γ y hw ((T.prod J).pre f q) = (T.prod J).pre (_ ◁ₐ f) (A.Γ y hw q)
  rad {v : ℝ} (h : w ≤ v) (r : Nat.Primes) {X} (p : (T.prod J).pred X) :
    (T.prod J).pre (A.rad r hw (hw.trans h) ▷ₐ X) (A.Γ y (hw.trans h) p) = A.Γ y hw p
  leak {X} (p : (T.prod J).pred X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in Profile.thin T.K, gap (A.Γ y hw p) (A.hatch y hw p f) ≤ f.mass * ε
  le_of_leak {X} {p : (T.prod J).pred X} {q : (T.prod J).pred (A.wire hw ⊗ₒ X)}
      (hq : (T.const y).mem q)
      (h : ∀ ε > (0 : ℝ), ∃ᶠ f in Profile.thin T.K, gap q (A.hatch y hw p f) < f.mass * ε) :
    q ≤ A.Γ y hw p
  cyl (Y) {X} (p : (T.prod J).pred X) :
    A.Γ y hw ((T.prod J).ten.cyl Y p) = (T.prod J).ten.cyl12 Y (A.Γ y hw p)
  lcyl (X) {Y} (q : (T.prod J).pred Y) :
    A.Γ y hw ((T.prod J).ten.lcyl X q) = (T.prod J).ten.cyl13 X (A.Γ y hw q)

namespace GammaLaws

variable {A y hw} (H : A.GammaLaws y hw) {X Y : B.R.N}
include H

lemma mono {p q : (T.prod J).pred X} (h : p ≤ q) :
    A.Γ y hw p ≤ A.Γ y hw q := by
  rw [← inf_eq_left, ← H.inf, inf_eq_left.mpr h]

lemma iInf [(T.prod J).Complete] {ι : Sort*} (p : ι → (T.prod J).pred X) :
    A.Γ y hw (⨅ i, p i) = ⨅ i, A.Γ y hw (p i) := by
  rw [_root_.iInf, H.sInf, iInf_range]

lemma rect_left {p : (T.prod J).pred X} (hp : (T.const y).mem p)
    (q : (T.prod J).pred Y) :
    A.Γ y hw ((T.prod J).ten.rect p q) =
      (T.prod J).ten.lcyl _ ((T.prod J).ten.cyl Y p) ⊓ (T.prod J).ten.cyl13 X (A.Γ y hw q) := by
  rw [TensorPP.rect, H.inf, H.of_const ((T.const y).cyl _ hp), H.lcyl]

lemma rect_right (p : (T.prod J).pred X)
    {q : (T.prod J).pred Y} (hq : (T.const y).mem q) :
    A.Γ y hw ((T.prod J).ten.rect p q) =
      (T.prod J).ten.cyl12 Y (A.Γ y hw p) ⊓ (T.prod J).ten.lcyl _ ((T.prod J).ten.lcyl X q) := by
  rw [TensorPP.rect, H.inf, H.of_const ((T.const y).lcyl _ hq), H.cyl]

end GammaLaws
end Tower.Atlas

/-- Tape-first section laws for all cuts in products. -/
class GammaAPI : Prop extends ProductLawsAPI where
  gamma {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (A : T.Atlas) [A.Valid]
    {J : Type} [Finite J] (y : J) {w : ℝ} (hw : 0 ≤ w) :
    A.GammaLaws y hw

theorem Tower.Atlas.gammaLaws [GammaAPI]
    {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (A : T.Atlas) [A.Valid]
    {J : Type} [Finite J] (y : J) {w : ℝ} (hw : 0 ≤ w) :
    A.GammaLaws y hw :=
  GammaAPI.gamma A y hw

end OAI.NumberTheory.Langlands.FundamentalCurve

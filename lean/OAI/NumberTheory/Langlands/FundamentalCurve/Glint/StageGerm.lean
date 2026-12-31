module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagLength
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullSample
public import OAI.NumberTheory.Langlands.TimeGroup.Back
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
public import OAI.NumberTheory.Langlands.LevelMap
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Red
public import OAI.NumberTheory.Langlands.WireSys.Over

/-!
# Germ lengths, single-stage realizations

In fc:axes:diagonal-length (2), one realizes a horizontal category
and applies an arbitrary return germ there. This supplement allows a
realization even of just a single stage.

In particular take N the
kernel at that stage. Briefly:

* j: horizontal system S in a product; y the vertical axis.
* e: an active realization of S (axis i). We ask **only**
  for a wire embedding in the extended unary system, compatible
  with axis i at this stage.
* Tests can have arbitrary horizontal inputs there, as well as
  inputs from the y-axis (at this stage).
* As in DiagGerm, θ tends to the returned-germ angle (including
  its return time). Statement:
  The **diagonal** length of such a test at address z is the
  germ limit in the stated units. In the germ calculation,
  row inputs fixed (as in e), columns appropriately translated
  and put on axis i, thus mapped by m.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Glint

open Filter ArithmeticIntersections Arith TimeGroup
open scoped Topology

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)
variable {J : Type} [Finite J]

/-- Row = horizontal; column = on vertical axis and fixed by N. -/
abbrev RowsCols (N : Subgroup T.Z) (S : WireSys B.R.N) (X : B.R.N) :=
  S.pred X ⊕ {b : T.unary.pred X // ∀ z ∈ N, T.D.action.act z b = b}

variable {T}

/-- Inputs in the product. -/
def inputs (y : J) {S : WireSys B.R.N} (j : S.Emb (T.prod J))
    {N : Subgroup T.Z} {X} : RowsCols T N S X → (T.prod J).pred X :=
  Sum.elim (fun x => j x) (fun b => T.axis y b.val)

/-- Single-stage germ law. -/
def StageGerm : Prop :=
  ∀ {B B' : Base} [B.R.NeutralTensor] [B'.R.NeutralTensor] [B.Valid] [B'.Valid]
    (T : Tower B) [T.Valid] [SecondCountableTopology T.K] {J : Type} [Finite J]
    (m : Map B.R B'.R) (hm : m.Strong) (_ : B.Preserves B' m)
    (N : Subgroup T.Z) [N.Normal] (_ : ∀ z ∈ N, z.1 = 1)
    {y i : J} (_ : i ≠ y)
    {S : WireSys B.R.N}
    (j : S.Emb (T.prod J)) (_ : ∀ {X} (x : S.pred X), (T.const y).mem (j x))
    (e : S.EmbOver hm.neutral (T.map B' m).unary)
    (_ : ∀ {X} (b : T.unary.pred X), (∀ z ∈ N, T.D.action.act z b = b) →
      ∃ x : S.pred X, j x = T.axis i b ∧ (e x).val = m.g.sub b.val)
    (γ : ReturnGerm B'.P) (θ : PIndex B'.P → T.Z),
  Tendsto θ γ.filter (𝓝 (γ.theta (T.map B' m).sample)) →
  ∀ (z : T.Z) {s : ℝ} (_ : 0 ≤ s)
    {X : B.R.N} {I : Type} (t : PPTrial (RowsCols T N S) I X) (a : I → ℝ),
  (∀ k, a k ∈ Set.Icc 0 s) →
  Tendsto (fun h : PIndex B'.P =>
    let u := z * (θ h)⁻¹ * tauBack h.1
    let c := deltaPrime h.2.1 * scale z
    h.2.2.trialLen (B'.prime h.2.1).canSpec (c * s) (B.R.nIncl.seq m.bundleAF) t
      (Sum.elim (fun x => (e x).val) (fun b => m.g.sub (T.D.action.act u b.val).val))
      (fun k => c * a k) / c)
    γ.filter (𝓝 ((T.diagRead y i z s).val t (inputs y j) a))

end OAI.NumberTheory.Langlands.FundamentalCurve.Glint

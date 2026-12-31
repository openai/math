module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Near
public import OAI.NumberTheory.Langlands.FundamentalCurve.Level
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryAPI

import OAI.NumberTheory.Langlands.FundamentalCurve.Discovery
import OAI.NumberTheory.Langlands.FundamentalCurve.Calibration.Scale
import OAI.NumberTheory.Langlands.FundamentalCurve.CylClosure

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Context Calibration Filter _root_.Topology
open scoped ENNReal NNReal

section
variable {k : Type} [CommRing k] {G : Ground} [G.Places]
variable {D : Display k}

/-- The lower order in terms of local comparisons, and in terms of
lsc envelope of chart depths. -/
structure LowerOrder [G.OrbitRules] (M : Marks G.Pt D)
    (X : D.Test) (ν : G.Pt → X.base.unop → EReal) : Prop where
  ordinary (a f) :
    f ∈ (M.ord a).on X ↔ ∃ b, a.Envelope b ∧ ∀ x, b x ≤ ν x f
  uniform (a : Pattern G.Pt) (ca : Continuous a) (f) :
    f ∈ (M.ord a).on X ↔
      ∃ δ : ℝ, 0 < δ ∧ ∃ U, IsOpen U ∧ a.carrier ⊆ U ∧
        ∀ x ∈ U, ((a x + δ : ℝ) : EReal) ≤ ν x f
  intrinsic (I x) :
    M.lower I x = ⨆ (s : ℝ≥0) (_ : 0 < s),
      ⨆ (_ : Near (M.patch {x}) I (M.ord (Marks.orbitConst G (G.place x) s))), (s : ℝ≥0∞)
  envelope (I x) :
    (M.lower I x : EReal) =
      ⨆ (U) (_ : U ∈ 𝓝 x), ⨅ (y) (_ : y ∈ U), ⨅ (f) (_ : f ∈ I.on X), ν y f

variable {F : Frame k G.Z} {sep : Bool}

/-- Calibration criterion and reconstruction results in any
common scale; original units too. -/
structure CommonScale (M : Marks G.Pt (F.oneStage sep)) (N : Marks G.Z (F.twoStage sep))
    (β : Ultrafilter Nat.Primes) (c : Option Nat.Primes → ℝ) : Prop where
  criterion {φ} : Ballast φ →
    (Normalized M β φ c ↔ ∃ r : ℝ, 0 < r ∧ ∀ v, c v = r)
  measures (r) (e : ∀ v, c v = r) {a : Pattern G.Z} (ca : Continuous a)
    (off : 1 ∉ a.carrier) (x) :
    low M β c a x = G.D a 1 1 x
  graph (r : ℝ≥0) (e : ∀ v, c v = r) (a J) :
    N.ord a ≤ J ↔ ∀ b, (r • a).Envelope b → ∀ I, Passes M β c I b → I ≤ J

end

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
    (L : T.Level) [L.CompactLaws] [L.ground.OrbitRules]

local notation "C₁" => free L.ground.Z 1
local notation "C₂" => free L.ground.Z 2
local notation "ν" => fun x f => L.game.depth x (L.game.read (1 : Pose C₁) f)

def StackOrderResult : Prop := LowerOrder L.onStack (L.game.origin C₁) ν

variable (res sep : Bool)
local notation "M" => L.game.line res L.score sep
local notation "N" => L.game.plane res sep

/-- Explicit calibration conclusions. -/
structure CalibrationResult : Prop where
  unary : LowerOrder M (L.game.board res sep C₁) ν
  horizon {I β} : GoodBeta β → ∀ a : Pattern L.ground.Z, Continuous a →
    (Passes M β 1 I a ↔ ∀ f ∈ I.on (L.game.board res sep C₂),
      L.ground.Tests L.game.depth a (L.game.op₂ f))
  result {β c} : GoodBeta β → (∀ v, 0 < c v) → CommonScale M N β c

end Tower.Level

end OAI.NumberTheory.Langlands.FundamentalCurve

end
end

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Context Calibration Filter _root_.Topology
open scoped ENNReal NNReal

variable {k : Type} [CommRing k] {G : Ground} [G.Places]
variable [ContinuousConstSMul G.Z G.Pt] [G.OrbitRules]

private theorem lowerOrder_of [LocallyCompactSpace G.Pt] [T2Space G.Pt]
    {D : Display k} [IsSite D] {M : Marks G.Pt D}
    {X : D.Test} {p : DepthProbe G.Pt X.base.unop}
    {T} (h : M.Unary T) (hp : M.Read X p) (hc : M.Chart X) :
    LowerOrder M X p.ν where
  ordinary a f := by
    rw [hp.mem]
    refine ⟨fun e => ?_,fun ⟨b,r,x⟩ => p.pass_of_envelope r x⟩
    obtain ⟨b,r,t⟩ := e.envelope
    exact ⟨b,r,t.le hp.toLaw⟩
  uniform a ca f := by
    rw [hp.mem]
    constructor
    · intro e
      obtain ⟨b,r,t⟩ := e.envelope
      by_cases k : a.carrier.Nonempty
      · obtain ⟨x,hx,min⟩ := a.isCompact.exists_isMinOn k (r.cutoff.continuous.sub ca).continuousOn
        obtain ⟨δ,pos,d⟩ := exists_between (sub_pos.mpr (r.margin x hx))
        exact ⟨δ,pos,{y | δ < b y - a y},isOpen_lt continuous_const (r.cutoff.continuous.sub ca),
          fun _ hy => d.trans_le (min hy),fun _ hy =>
            (EReal.coe_le_coe (le_of_lt (lt_sub_iff_add_lt'.mp hy))).trans (t.le hp.toLaw _)⟩
      · exact ⟨1,zero_lt_one,∅,isOpen_empty,fun _ hy => k ⟨_,hy⟩,by simp⟩
    · rintro ⟨δ,pos,U,o,s,i⟩ x hx
      obtain ⟨t,l,u⟩ := exists_between (lt_add_of_pos_right (a x) pos)
      refine ⟨t,l,?_⟩
      filter_upwards [o.mem_nhds (s hx),
        (ca.add continuous_const).continuousAt.eventually (eventually_gt_nhds u)]
        with y hy ge using (EReal.coe_le_coe ge.le).trans (i y hy)
  intrinsic := h.lower_local
  envelope I x := by
    apply le_antisymm
    · by_contra! bad
      obtain ⟨r,l,u⟩ := EReal.exists_between_coe_real bad
      have w : {y | (r : EReal) < M.lower I y} ∈ 𝓝 x := by
        by_cases hr : 0 ≤ (r : EReal)
        · rw [← EReal.coe_toENNReal hr] at u ⊢
          simp only [EReal.coe_ennreal_lt_coe_ennreal_iff] at u ⊢
          exact M.lower_lsc I x _ u
        · exact mem_of_superset univ_mem (fun y _ => (not_le.mp hr).trans_le (EReal.coe_ennreal_nonneg _))

      exact l.not_ge (le_iSup_of_le _ (le_iSup_of_le w (le_iInf fun y =>
        le_iInf fun (hy : (r : EReal) < _) => hy.le.trans (Marks.lower_le_low hp I y))))
    · refine iSup_le fun U => iSup_le fun e => ?_
      by_contra! bad
      obtain ⟨r,l,u⟩ := EReal.exists_between_coe_real bad
      exact l.not_ge (Marks.le_lower_of_eventually hp hc
        (mem_of_superset e (fun y hy => u.le.trans (iInf₂_le y hy))))


private theorem commonScale_of
    {F : Frame k G.Z} {sep : Bool} {M : Marks G.Pt (F.oneStage sep)} {N : Marks G.Z (F.twoStage sep)}
    (h : Calibrates M N)
    {β} (g : GoodBeta β) {c : Option Nat.Primes → ℝ} (hc : ∀ v, 0 < c v) :
    CommonScale M N β c := by
  have := h.intersection
  have := h.calibration
  refine ⟨fun f => h.criterion g f hc, fun r e => h.low_constant g (e none ▸ hc none) e, ?_⟩
  intro r e a J
  have hr : 0 < (r : ℝ) := e none ▸ hc none
  have hr' : 0 < r := hr
  rw [h.toValid.ord_le_iff g]
  constructor
  · intro h b env I pass
    have u := env.smul (inv_pos.mpr hr')
    rw [inv_smul_smul₀ hr'.ne'] at u
    apply h _ u
    exact pass.scale (inv_pos.mpr hr) (.of_forall fun _ => by simp [e,hr.ne'])
      (by intro; simp)
  · intro h b env I pass
    apply h _ (env.smul hr')
    exact pass.scale hr (.of_forall fun _ => by simp [e]) (fun _ => le_rfl)


namespace Tower.Level

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
  [SecondCountableTopology T.K] [EnoughCurve] [HaveUnaryGates]

public theorem stackOrderResult (L : T.Level) [L.CompactLaws] :
    L.StackOrderResult := by
  have : L.StackFacts := inferInstance
  exact lowerOrder_of L.stackUnary L.operators.single_probed.read L.singleRules.single_chart

local notation "L" => full (T := T)

public theorem calibrationResult [(L).CompactLaws] (res sep) :
    (L).CalibrationResult res sep := by
  have : (L).CurveFacts := inferInstance
  have : (L).RecoveryFacts := inferInstance
  exact {
    unary := lowerOrder_of ((L).lineUnary res sep)
      ((L).curveRules.line_probed (L).operators res sep).read
      ((L).curveRules.line_chart res sep)
    horizon g _ ca := (L).curveRules.passes_iff (L).operators (L).hasHorizon g ca
    result g := commonScale_of ((L).calibrates res sep) g }

end Tower.Level
end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Calibrates

open Sites Context Marks TimeGroup
open scoped NNReal

variable {k : Type} [CommRing k] {G : Ground} [G.Places] [G.OrbitRules]
  [ContinuousConstSMul G.Z G.Pt] {F : Frame k G.Z} {sep : Bool}
  {M : Marks G.Pt (F.oneStage sep)} {N : Marks G.Z (F.twoStage sep)}

/-- Central shifts realize all positive scale factors. -/
public theorem ambiguity (h : Calibrates M N) {r : ℝ≥0} (hr : 0 < r) :
    ∃ z : G.Z, scale z = r ∧ (∀ x, z * x = x * z) ∧
      (∀ v s, (M.ord (orbitConst G v s)).restrict (F.turnOne sep z) =
        M.ord (orbitConst G v (r * s))) ∧
      ∀ b, (N.ord b).restrict (F.sub sep (shift _ z)) = N.ord (r • b) := by
  let z : G.Z := (Multiplicative.ofAdd (Real.log r),1)
  have c (x) : z * x = x * z := Prod.ext (mul_comm ..) (by simp [z])
  have e : scale z = r := Real.exp_log hr
  refine ⟨z,e,c,fun v s => (h.turn ..).trans (congrArg M.ord ?_),fun b => ?_⟩
  · apply Pattern.ext'
    · refine Set.ext fun x => ?_
      change G.place (z • x) = v ↔ _
      rw [G.stamp_smul]; rfl
    intro x
    simp [orbitConst,Pattern.const_apply,Set.indicator,G.mem_cell,G.stamp_smul,e]
  · rw [show shift _ z = pairShift z z by apply hom_ext; intro i; fin_cases i <;> rfl, h.shift]
    congr 1
    apply Pattern.ext'
    · ext; simp [c]
    · simp [e,c]

end OAI.NumberTheory.Langlands.FundamentalCurve.Calibrates

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Calibration
open scoped NNReal

variable {k : Type} [CommRing k] {G : Ground} [G.Places]
  {F : Frame k G.Z} {sep : Bool}
  {M : Marks G.Pt (F.oneStage sep)} {N : Marks G.Z (F.twoStage sep)}

public theorem CommonScale.graph_profile {β c} (h : CommonScale M N β c)
    (r : ℝ≥0) (e : ∀ v, c v = r) (a J) :
    N.ord a ≤ J ↔ ∀ b : Pattern G.Z, b.IsProfile → (r • a).Envelope b →
      ∀ I, Passes M β c I b → I ≤ J := by
  let := haveCylRules
  rw [h.graph r e]
  refine ⟨fun f _ _ => f _,fun f b g I p => ?_⟩
  obtain ⟨d,s,w,v⟩ := g.profile_between
  exact f d s w I (fun z _ l => p z _ (l.trans_le (v.le.2 z)))

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display.Eqn

/-- A supremum formula in the poset of ordinary ideals
(e.g. `CommonScale.graph`) gives testwise sums. -/
public theorem sum_on {k : Type} [CommRing k] {D : Display k}
    {I : D.Eqn} {ι : Sort*} (J : ι → D.Eqn) (h : ∀ X, I ≤ X ↔ ∀ i, J i ≤ X)
    (T) : I.on T = ⨆ i, (J i).on T := by
  let K : D.Eqn :=
    ⟨fun T => ⨆ i, (J i).on T, fun f => by simp only [Ideal.map_iSup,map]⟩
  have : I ≤ K := (h K).mpr (fun i _ => le_iSup (fun j => (J j).on _) i)
  exact le_antisymm (this T) (iSup_le (fun i => (h I).mp le_rfl i T))

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display.Eqn

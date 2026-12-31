module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.DormantAPI.RegionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Pass
public import OAI.NumberTheory.Langlands.RibbonAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PureState
public import OAI.NumberTheory.Langlands.TensorFactorAPI.FactorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.EvalReplay
import OAI.NumberTheory.Langlands.ULPlan.TensorFun
import OAI.NumberTheory.Langlands.PassRibbon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.SpanPass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flatten
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleFull
import OAI.NumberTheory.Langlands.Choices
import OAI.NumberTheory.Langlands.Base.Good

/-!
# The dormant catalog theorem

After selling a scale-free family of quizzes on initial field arithmetics, obtain access
to their solutions even over ranked category ultralimits downstream of the prescription
theorem.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open ArithmeticGeometry.Langlands

open Arith Filter
open scoped Ac _root_.Topology

variable [Serre.Available.{0}]

def streak : LAND.Region := fun C _ _ _ _ _ =>
  ∃ I : Ribbon C, ∀ e, len C (I.obj e) = Real.exp (-e)

lemma streak_closed : streak.Closed := by
  intro I U C _ _ _ _ _ h
  choose r hr using h
  let P := U.ranked C
  let k := (Ribbon.piRibbon r).liftSub P.full fun e =>
    ⟨Real.exp (-e), .of_forall fun i => (hr i e).le⟩
  refine ⟨k.push P.qT, fun e => tendsto_nhds_unique (U.ranked_transfers C _) ?_⟩
  exact tendsto_const_nhds.congr' (.of_forall fun i => (hr i e).symm)

lemma neutral_lift
    {I J : Type} {U : UFrame I} {V : UFrame J} (r : V.Reindex U)
    (C : I → Ac.{0}) [∀ i, Tensor (C i)] [∀ i, Abel (C i)]
    [∀ i, Measured (C i)] [∀ i, TensorMeasured (C i)]
    {R : J → Arith} [∀ j, Full (R j)] {T : Arith} [Full T]
    (p : Passage V R T)
    (F : ∀ j, TFun (C (r j)) (R j).N) (h : ∀ j, (F j).Scales 1) :
    ∃ G : TFun (U.ranked C).cat T.N, G.Scales 1 := by
  let P := U.ranked C
  let k j := (P.evalT (r j)).seq (F j)
  let W : TFun P.Seq (NSeq V R) := (V.seqSub _).liftT (TFun.pi k) fun X => by
    obtain ⟨b,hb⟩ := X.2
    exact ⟨b,(r.tendsto.eventually hb).mono fun j hj => ((h j).len_eq _).le.trans hj⟩
  let G := W.seq p.neutralT
  have K (j) : (k j).Exact := fun _ _ _ _ _ z => (h j).exact (P.eval_exact _ z)
  have E : G.Exact := by
    intro _ _ _ _ _ z
    have t := AF.pi_exact K z
    apply p.neutral_exact
    exact ⟨t.monic,t.exact,t.epic⟩
  have L (X : P.Seq) : len T.N (G X) = len P.cat (P.q X) := by
    apply tendsto_nhds_unique (p.tendsto_len_neutral (W X))
    apply ((U.ranked_transfers C (P.q X)).comp r.tendsto).congr'
    exact .of_forall fun j => ((h j).len_eq _).symm
  have N : G.toAF.Inverts P.negligible.Weak := by
    refine Serre.inverts E fun X hz => len_faithful T.N _ ?_
    change elen P.cat (P.q X) = 0 at hz
    rw [L,P.len_eq,hz,ENNReal.toReal_zero]
  exact ⟨P.descT G N,AF.scales_one_iff.mpr
    ⟨P.desc_exact _ N E, fun X => L (P.repr X)⟩⟩

variable [LMS.CompletionTheory.{0}]

def sleeps (c : Catalog) : LAND.Region := fun C _ _ _ _ _ =>
  ∃ (R : Arith) (_ : Full R), c.Open R ∧ ∃ F : TFun C R.N, F.Scales 1

variable [GoodModelAPI] [PlaceBridgeAPI] [LimitsAPI]

lemma sleeps_closed (c) : (sleeps c).Closed := by
  intro I U C _ _ _ _ _ h
  choose R full s F hF using h
  let r := U.prodFst UFrame.omega
  obtain ⟨T,L,m,l,hT,_⟩ := LimitsAPI.trim (U.prod UFrame.omega) (fun i => R (r i))
  exact ⟨T,hT,c.pass_open l.pass (fun i => s _),
    neutral_lift r C l.pass (fun i => F _) (fun i => hF _)⟩

variable [TensorFactorAPI.{0}]

omit [Serre.Available.{0}] in
lemma flatten {R : Arith} [Full R] [Trimmed R] {c : Catalog} (h : c.Open R) :
    sleeps c R.G := by
  let d : ℕ → {x : ℝ // 0 < x} := fun n => ⟨1 / (n + 1 : ℝ),by positivity⟩
  have hd : Tendsto (fun n => (d n).val) UFrame.omega.f (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left UFrame.omega_le_atTop
  obtain ⟨T,L,m,l,hT,_⟩ := LimitsAPI.trim UFrame.omega (fun n => R.scale (d n))
  exact ⟨T,hT,c.pass_open l.pass (fun i => h.scale _),Flatten.embeds hd l⟩

variable [LMS.RevalueAPI.{0}] [Ribbon.API] [LMS.DichotomyAPI.{0}]
  [EvalExtreme] [LMS.HaveSections.{0,0}]

public theorem dormant_of (a : AssemblyAPI) : DormantAPI := by
  intro c gain
  refine ⟨fun C _ _ _ _ _ => streak C ∧ sleeps c C, ?_, ?_, ?_⟩
  · intro I U C _ _ _ _ _ h
    exact ⟨streak_closed U C (fun i => (h i).1), sleeps_closed c U C (fun i => (h i).2)⟩
  · obtain ⟨D,g⟩ := a _ gain (fun p => c.pass_open p)
    obtain ⟨s⟩ := OC.Scale.exists_scale
    obtain ⟨κ,k⟩ := g s
    obtain ⟨Λ,le,large⟩ := Arith.exists_largeCard_ge κ
    obtain ⟨B,_,ec,sep,reg,p,h⟩ := k Λ le large
    have ord : B.Ordinary := ⟨s,p⟩
    have : B.Valid := (Base.good reg ec sep ord).valid
    obtain ⟨r,hr⟩ := ec.ribbon
    exact ⟨B,inferInstance,⟨r.push B.R.genT,hr.rank⟩,flatten h⟩
  · rintro C _ _ _ _ _ ⟨streak, R, full, ⟨v,h⟩, F, eF⟩
    let e : v.Eval := Classical.ofNonempty
    have (j : v.Eval) := j.pure
    exact ⟨streak,R,full,v,e,F,eF.exact,eF.len_eq,e.pure,h.replay e⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

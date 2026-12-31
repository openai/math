module

import OAI.CategoryTheory.Langlands.BoxAc.ModuleBox
public import OAI.NumberTheory.Langlands.LawModel
public import OAI.NumberTheory.Langlands.Law.Calc
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.TFun.Coeff
public import OAI.NumberTheory.Langlands.RankAPI
import OAI.NumberTheory.Langlands.AF.RankGenerates.RealizableGen
import OAI.NumberTheory.Langlands.BiAF.BiPre
import OAI.CategoryTheory.Langlands.TensorScaling
public import OAI.NumberTheory.Langlands.LawEnvelope
import OAI.NumberTheory.Langlands.ActionA.Functor
import OAI.NumberTheory.Langlands.ActionA.InternalBasic
import OAI.NumberTheory.Langlands.Law.Multiply
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.ATBasic

public section

open OAI.CategoryTheory.Langlands

/-! Calculus of externality. -/

namespace OAI.NumberTheory.Langlands

open Law ActionA

variable {A B C D : Ac.{0}}
  [Tensor A] [Abel A] [Measured A]
  [Tensor B] [Abel B] [Measured B]
  [Tensor D] [Abel D] [Measured D]
  {j : TFun A B} {k : TFun B D}

namespace TFun

theorem external_id (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] :
    (TFun.id A).External :=
  realizable_own (.id A)

namespace External

theorem iso (h : j.External) {j' : TFun A B} (e : AI j.toAF j'.toAF) : j'.External := by
  unfold External
  rw [← observe_iso (.refl _) e]
  exact h

theorem of_seq (h : (j.seq k).External) (hk : k.toAF.Scales 1) :
    j.External := by
  have d := Realizable.pull h k.toAF
  unfold External
  rw [← observe_post _ _ hk]
  exact d

variable [TensorMeasured A]

theorem scales [TensorMeasured B] [Calc] (h : j.External) : j.toAF.Scales 1 := by
  rw [AF.scales_one_iff_rk]
  intro X Y f
  have d := Realizable.one h (aid (tUnit B)) f
  rw [observe_single, rk_tensor_map, observe_rk, AF.map_aid, Length.rk_aid,
      show (AF.id B) (tUnit B) = tUnit B from rfl, len_tUnit, one_mul, one_mul] at d
  exact d

theorem port_admissible [PortCriterion] (h : j.External) {n : ℕ} (p : Fmt B (Fin n)) :
    AdmissiblePort A (len B p.src) (len B p.tgt) (port p j.toAF).2.2 := by
  have d := PortCriterion.admissible h p
  rw [observe_mass, observe_mass] at d
  exact d

end External
end TFun

variable [TensorMeasured A] [PortCriterion]

theorem Law.AdmissiblePort.pull {n : ℕ} {x y : ℝ} {r : Fmt B (Fin n) → ℝ}
    (h : AdmissiblePort B x y r) (hj : j.External) :
    AdmissiblePort A x y (fun q => r (q.map j.toAF)) := by
  let f (t : ℝ × ℝ × (Fmt B (Fin n) → ℝ)) :=
    (t.1, t.2.1, fun q => t.2.2 (Fmt.map q j.toAF))
  have hf : Continuous f :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_pi fun _ =>
      (continuous_apply _).comp continuous_snd.snd))
  unfold AdmissiblePort
  rw [← closure_closure]
  refine map_mem_closure (x := (x, y, r)) hf h ?_
  rintro _ ⟨p, rfl⟩
  exact hj.port_admissible p

variable [TensorMeasured B]

private theorem transfer {L : TLaw C B} {S : ActionA C B} (h : Compatible S L)
    (hr : RespectsSplit L.rk) (hj : j.External) :
    Compatible (S.restrict j) (L.pullCoeff j.toAF) := by
  rw [(isBalanced_iff ..).mp h.balanced]
  change Compatible _ (internal (S.restrict j) L.rk)
  refine PortCriterion.of_endo _ _ hr ?_
  intro X n f
  have d := PortCriterion.admissible h.realizable ⟨X, X, f⟩
  have e := funext fun q => h.balanced ⟨n, ⟨X, X, f⟩, q⟩
  rw [e] at d
  exact d.pull hj

theorem Law.Compatible.pullCoeff [Calc] {L : TLaw C B} {S : ActionA C B}
    (h : Compatible S L) (hj : j.External) :
    Compatible (S.restrict j) (L.pullCoeff j.toAF) :=
  transfer h h.realizable.respectsSplit hj

theorem ActionA.IsRealizable.restrict [Abel C] [Measured C] {S : ActionA C B}
    (h : S.IsRealizable) (hj : j.External) : (S.restrict j).IsRealizable := by
  have hr : RespectsSplit S.law.rk := by
    have e : @TLaw.rk B C _ S.law = @(len C).rk := by
      funext X Y f
      exact S.law_rk f
    rw [e]
    exact (len C).respectsSplit
  exact (transfer h.compatible hr hj).realizable

theorem TFun.External.seq (hj : j.External) (hk : k.External) :
    (j.seq k).External :=
  ((k.external_iff).mp hk).restrict hj

theorem Law.Realizable.pullCoeff [ModelAPI] {L : TLaw C B}
    (h : Realizable L) (hj : j.External) :
    Realizable (L.pullCoeff j.toAF) := by
  obtain ⟨E, _, _, _, _, _, k, F, hk, -, rfl⟩ := h.model
  exact (hj.seq hk).realizable F

end OAI.NumberTheory.Langlands

/-! Calculus of horizontal comparison. -/

namespace OAI.NumberTheory.Langlands

open Law ActionA

variable {A B C D : Ac.{0}}
  [Tensor A] [Abel A] [Measured A]
  [Tensor B] [Abel B] [Measured B]
  [Tensor D] [Abel D] [Measured D]
  {j : TFun A B} {k : TFun B D}

omit [Abel A] [Measured A] in
theorem Law.RespectsSplit.assign
    {r : ∀ {X Y : C}, Mor X Y → ℝ} (hr : RespectsSplit r) (S : ActionA C A) :
    @TLaw.rk A C _ (internal S r) = @r := by
  funext X Y f
  exact hr.rk_internal S f

namespace TFun

theorem hc_id (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] :
    (TFun.id A).HC := by
  intro C S L h
  rw [← (isBalanced_iff S L).mp h.balanced]
  exact ⟨h.realizable, h.balanced⟩

namespace HC

theorem internalize (hj : j.HC) {r : ∀ {X Y : C}, Mor X Y → ℝ}
    (hr : RespectsSplit r) {S : ActionA C B}
    (h : Compatible (S.restrict j) (internal (S.restrict j) r)) :
    Compatible S (internal S r) := by
  have d := hj h
  rwa [hr.assign] at d

theorem isRealizable (hj : j.HC) [Abel C] [Measured C] {S : ActionA C B}
    (h : (S.restrict j).IsRealizable) : S.IsRealizable :=
  (hj.internalize (len C).respectsSplit h.compatible).realizable

theorem external (hj : j.HC) (h : (j.seq k).External) : k.External :=
  hj.isRealizable (S := (regular D).restrict k) h

theorem seq [Calc] [TensorMeasured A] (hj : j.HC) (hk : k.HC) :
    (j.seq k).HC := by
  intro C S L h
  exact hk.internalize h.realizable.respectsSplit
    (hj (S := S.restrict k) ⟨h.realizable, h.balanced⟩)

end HC
end TFun
end OAI.NumberTheory.Langlands

/-!
Reduction of HC to testing measured coherent actions, given coherent
covers of weak actions.
-/

namespace OAI.NumberTheory.Langlands

open Law ActionA

variable {A B C D : Ac.{0}} [Tensor B]

theorem Law.RespectsSplit.internal_pull {r : ∀ {X Y : C}, Mor X Y → ℝ}
    (hr : RespectsSplit r) {S : ActionA C B} {T : ActionA D B} (f : T.ModFun S) :
    (internal S r).pull f = internal T (fun g => r (f.map g)) := by
  funext t
  rw [internal, Test.pair, Fmt.map_pair]
  exact hr.sq _ _ (Fmt.pair_biAI f.isoMove t.left t.right)

theorem Law.RespectsSplit.internal_retract {r : ∀ {X Y : C}, Mor X Y → ℝ}
    (hr : RespectsSplit r) {S : ActionA C B} (f : AF D C) (g : AF C D)
    (e : AI (g.seq f) (.id C)) :
    ((internal S r).pull f).pull g = internal S r :=
  funext fun t => hr.sq _ _ (Fmt.pair_iso S.toBiAF (.ofAI t.left e) (.refl t.right))

variable [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [Abel B] [Measured B] [TensorMeasured B]
  [Calc] [EnvelopeAPI] {j : TFun A B}

@[expose] def TFun.MeasuredHC (j : TFun A B) : Prop :=
  ∀ ⦃C : Ac.{0}⦄ [Abel C] [Measured C] ⦃S : ActionA C B⦄,
    S.IsMeasured → S.Coherent → (S.restrict j).IsRealizable → S.IsRealizable


omit [Calc] in
private theorem coherent_lift (hj : j.MeasuredHC) (h : j.ArrowCofinal)
    {S : ActionA C B} (hs : S.Coherent) {L : TLaw C A} (hL : Compatible (S.restrict j) L) :
    Realizable (internal S L.rk) := by
  obtain ⟨E, _, _, T, f, hf, hm, hc⟩ := hL.envelopeRestrict h
  have eq : T.law.pull f = internal S L.rk := by
    rw [f.pull_law]
    exact funext fun t => hf.rk _
  rw [← eq]
  apply Realizable.pull
  exact hj hm (hc hs) hf.realizable

open BoxAc in
theorem TFun.MeasuredHC.hc (hj : j.MeasuredHC) (h : j.ArrowCofinal) : j.HC := by
  intro C S L hL
  let T := action C B
  let f := eval S (.id C)
  let g := (box C B).right (tUnit B)
  let e : AI (g.seq f) (.id C) := ⟨S.unit,S.unit_nat⟩
  let m : T.Move S f := evalMove S (.id C)
  have r := hL.realizable.respectsSplit
  refine ⟨?_,r.balanced_internal S⟩
  have hp : (internal S L.rk).pull f = internal T (L.pull f).rk := by
    funext t
    rw [internal, Test.pair, TLaw.pull_rk, Fmt.map_pair]
    exact r.sq _ _ (Fmt.pair_biAI m t.left t.right)
  rw [← r.internal_retract f g e, hp]
  have hl : Compatible (T.restrict j) (L.pull f) :=
    hL.pull f ⟨fun X a => m.app X (j a), fun u v => m.natural u (j.map v)⟩
  exact (coherent_lift hj h (action_coherent ..) hl).pull g

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.TFun
open Law

theorem external_of_generates [RankGenerationAPI] [ModelAPI]
    {A B : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [Tensor B] [Abel B] [Measured B] [TensorMeasured B] {j : TFun A B}
    (hj : j.toAF.RankGenerates) (hs : j.toAF.Scales 1) :
    j.External := by
  have h : ((tensorBi B).pre (.id B) j.toAF).RightScaling := by
    intro a
    rw [BiAF.pre_right]
    exact ⟨_, tRight_scales _⟩
  apply (hj.realizable_iff h).mpr
  change Realizable (observe ((AF.id A).seq j.toAF) ((AF.id A).seq j.toAF))
  rw [observe_post _ _ hs]
  exact realizable_own _

end OAI.NumberTheory.Langlands.TFun

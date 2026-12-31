module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Play
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-! # Detecting units via ordinary and tangent readings -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
open Shadow

variable {G : Ground} {k : Type} [Field k] {A : Arena G}
  {g : Game G k} {s : Scores A g.R} [s.Play g.model]
  {c : Context G.Z} (h : g.OperatorRules s)

/-- Pose tangent. -/
def tangent (p : c.Pose) (x : A.Pt) : g.Chart c →ₐ[k] g.R where
  toFun a := s.tan x (g.read p a)
  map_one' := by rw [map_one,s.tan_one]
  map_mul' _ _ := by
    rw [map_mul]
    exact s.mul.tan ((h.strict _ p).strictAt _) ((h.strict _ p).strictAt _)
  map_zero' := by rw [map_zero,s.tan_zero]
  map_add' _ _ := by
    rw [map_add]
    exact s.tan_add ((h.strict _ p).strictAt _) ((h.strict _ p).strictAt _)
  commutes' a := by rw [AlgHom.commutes,s.tan_clear _ (s.clear_algebraMap a)]

/-- Ordinary or tangent evaluation. -/
def eye (p : c.Pose) : Option A.Pt → (g.Chart c →ₐ[k] g.R)
  | none => g.read p
  | some x => h.tangent p x

lemma eye_word {a I} (ha : a ∈ (g.stage c).word I) (p x) :
    h.eye p x a ∈ g.model.onWord I := by
  cases x with
  | none => exact Stage.Obs.supp ha p
  | some x => exact s.tan_word ((h.strict _ p).strictAt x) (Stage.Obs.supp ha p)

lemma eye_clear (a : g.Chart c) (p) (ha : s.Clear (g.read p a)) (x) :
    h.eye p x a = g.read p a := by
  cases x with
  | none => rfl
  | some x => exact s.tan_clear _ ha

lemma unit_eye {a : g.Chart c} (hunit : ∀ p x, IsUnit (h.eye p x a)) : IsUnit a := by
  apply h.unit
  intro p
  have hu : IsUnit (g.read p a) := hunit p none
  refine ⟨↑hu.unit⁻¹, hu.unit.mul_inv, hu.unit.inv_mul, ?_⟩
  refine ⟨(s.unit hu.unit).rat (h.strict a p).rat, fun x => ?_⟩
  exact ((s.strictAt_inv_iff (x := hu.unit) ((h.strict a p).strictAt x)).mpr (hunit p x)).ok

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules

module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.Integrality
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FiberRepresentation

/-!
# Paired monodromy representations at a fixed base point
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CocycleAction

open OAI.NumberTheory.Transcendence Set Filter _root_.Topology
open PeriodBounds MarkedSystems Matrix

variable {H : Hall} {n : Type}

local notation "qt" => algebraMap ℚ ℚ_[2]
local notation "qc" => algebraMap ℚ ℂ

abbrev BettiLoops (x : H.Mark) := FundamentalGroup H.Pt (H.loc x)
abbrev ArithmeticLoops (x : H.Mark) := H.Route (H.loc x) (H.loc x)

def compareLoops (x : H.Mark) : BettiLoops x →* ArithmeticLoops x where
  toFun := H.sail
  map_one' := H.sail_refl
  map_mul' g h := H.sail_trans h g

structure Pair (x : H.Mark) (n : Type) [DecidableEq n] [Fintype n] where
  b : BettiLoops x →* Matrix n n ℚ
  a : ArithmeticLoops x →* Matrix n n ℚ_[2]
  cont : Continuous a
  together (g) : (b g).map qt = a (compareLoops x g)

variable [DecidableEq n] [Fintype n]

def pair (x : H.Mark) (V : ArithmeticSystem 2 H n) : Pair x n where
  b := {
    toFun := fun g => (V.betti x x g).val
    map_one' := congrArg Units.val (V.betti_refl x)
    map_mul' := fun g h => congrArg Units.val (V.betti_trans x x x h g) }
  a := {
    toFun := fun r => (V.tr x x r).val
    map_one' := congrArg Units.val (V.tr_refl x)
    map_mul' := fun r s => congrArg Units.val (V.tr_trans x x x s r) }
  cont := Units.continuous_val.comp (V.continuous_tr x x)
  together g := congrArg Units.val (V.map_betti x x g)

variable {x : H.Mark}

lemma Pair.ext {P Q : Pair x n} (h : ∀ r, P.a r = Q.a r) : P = Q := by
  have ha : P.a = Q.a := MonoidHom.ext h
  have hb : P.b = Q.b := MonoidHom.ext fun g =>
    Matrix.map_injective (qt).injective ((P.together g).trans ((h _).trans (Q.together g).symm))
  cases P
  cases Q
  cases ha
  cases hb
  rfl

namespace Pair

open Site.FPath Path.Homotopic

def link (s t : H.Mark) : Path.Homotopic.Quotient (H.loc s) (H.loc t) :=
  (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath s t)).map H.loc

def close (x : H.Mark) {s t : H.Mark} (r : H.Route (H.loc s) (H.loc t)) : ArithmeticLoops x :=
  ((H.sail (link x s)).trans r).trans (H.sail (link x t)).symm

lemma a_close (V : ArithmeticSystem 2 H n) (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) :
    (pair x V).a (close x r) = (V.tr s t r).val := by
  change (V.tr x x _).val = _
  rw [close,V.tr_trans _ t,V.tr_trans _ s,V.tr_symm]
  simp [link,V.tr_sail]
def closeLoop (x : H.Mark) {s t : H.Mark}
    (g : Path.Homotopic.Quotient (H.loc s) (H.loc t)) : BettiLoops x :=
  ((link x s).trans g).trans (link x t).symm

lemma b_close (V : ArithmeticSystem 2 H n) (s t : H.Mark) (g : Path.Homotopic.Quotient (H.loc s) (H.loc t)) :
    (pair x V).b (closeLoop x g) = (V.betti s t g).val := by
  change (V.betti x x _).val = _
  rw [closeLoop,V.betti_trans _ t,V.betti_trans _ s,V.betti_symm]
  simp [link]

attribute [local instance] etaleAnFacts in
lemma sea_close {s t : H.Mark} (g : Path.Homotopic.Quotient (H.loc s) (H.loc t)) :
    compareLoops x (closeLoop x g) = close x (H.sail g) := by
  change H.sail _ = _
  rw [closeLoop,H.sail_trans,H.sail_trans,close]
  have e : H.sail (link x t).symm = _ := Arch.path_symm H.seat (link x t)
  rw [e]
  rfl

private lemma move {S : Site} {u v : S.pt} (p : S.FPath u v) :
    ∃ φ : S.FPath v v →* S.FPath u u, Continuous φ ∧ Function.Surjective φ ∧
      ∀ r, φ r = (p.trans r).trans p.symm := by
  let φ := MonoidHom.mk' (fun r : S.FPath v v => (p.trans r).trans p.symm) (by
    intro a b
    simp only [mul_def, trans_assoc]
    rw [← trans_assoc p.symm,symm_trans,refl_trans])
  refine ⟨φ,continuous_trans.comp
    ((continuous_trans.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const),
    fun r => ⟨(p.symm.trans r).trans p,?_⟩, fun r => rfl⟩
  change ((p.trans _).trans _) = _
  simp only [trans_assoc,trans_symm,trans_refl]
  rw [← trans_assoc,trans_symm,refl_trans]

lemma realize (P : Pair x n) : ∃ V, pair x V = P := by
  obtain ⟨φ,c,s,h⟩ := move (H.sail (link x H.zero))
  change ∀ r : ArithmeticLoops H.zero, φ r = close x r at h
  obtain ⟨V,a,_⟩ := (ArithmeticSystem.of_monodromy (H := H) (P.a.toHomUnits.comp φ)
    (fun g => P.b.toHomUnits (closeLoop x g))
    (Units.continuous_iff.mpr ⟨P.cont.comp c, P.cont.comp (continuous_inv.comp c)⟩)
    (fun g => Units.ext (by
      change P.a (φ _) = (P.b _).map qt
      rw [P.together,sea_close,h]))).exists
  refine ⟨V, Pair.ext (fun r => ?_)⟩
  obtain ⟨t,rfl⟩ := s r
  exact (congrArg (pair x V).a (h t)).trans ((a_close V _ _ t).trans
    (congrArg Units.val (DFunLike.congr_fun a t)))

def IntegralPair (P : Pair x n) : Prop :=
  (∀ g, IntegralMatrix ℤ (P.b g)) ∧ (∀ g, IntegralMatrix ℤ_[2] (P.a g))

lemma integralPair_of_integral (V : ArithmeticSystem 2 H n) :
    (pair x V).IntegralPair ↔ V.Integral ∧ V.BettiIntegral := by
  constructor
  · rintro ⟨b,a⟩
    obtain ⟨α,ha⟩ := IntegralMatrix.lift (S := ℤ_[2]) (fun _ _ h => Subtype.ext h) (pair x V).a a
    obtain ⟨β,hb⟩ := IntegralMatrix.lift (FaithfulSMul.algebraMap_injective ℤ ℚ) (pair x V).b b
    rw [V.integral_iff_onAnchor,V.bettiIntegral_iff_anchor]
    exact ⟨fun r => ⟨α (close x r), Units.ext ((ha _).trans (a_close V _ _ _))⟩,
      fun g => ⟨β (closeLoop x g), Units.ext ((hb _).trans (b_close V _ _ _))⟩⟩
  · rintro ⟨a,b⟩
    refine ⟨fun g => ?_, fun r => ?_⟩
    · obtain ⟨u,e⟩ := b.betti x x g
      exact ⟨u.val,congrArg Units.val e⟩
    · obtain ⟨u,e⟩ := a x x r
      exact ⟨u.val,congrArg Units.val e⟩

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCrossKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst.FourthEngineCross -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFIRAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLawAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

-- internal

/-!
# Hessian estimates and algebra

Bounds proved in Cross (also used for Hits and Feedback); here we
show symmetry and bilinearity, and set up the estimates on our three
domains.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open scoped Price Tactic.Generic

-- begin internal

open scoped Accelerate FastAdditive

namespace JetEst
open ER Fourth.I Filter Topology
open ER.Inp hiding p q r

section

variable [Epoch] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Inp ℝ → E}

/-! ## Local Hessian algebra

Symmetry and homogeneity are exact. For additivity, Hessian addition
holds in germs: to add state jets we need smoothness.
-/

section
variable [Cur]

lemma mix_swap [FiniteDimensional ℝ E] (hf : VReg φ)
    (hg : ∀ x, (jetStar x).Good) (s t : XState) :
    mix φ s t = mix φ t s := by
  funext x
  have h := (hf.cAt (hg x)).lower (show 2 ≤ (⊤ : ℕ∞) from le_top)
  exact h.isSymmSndFDerivAt (by simp) _ _

variable (φ)

lemma mix_scale (e : VariationExact) (c : ℝ) (s t : XState) :
    mix φ (c • s) t = c • mix φ s t := by
  have h : varJet (c • s).h (c • s).M = c • varJet s.h s.M := e.jet_smul ..
  funext x
  rw [mix, d2Star, h, Pi.smul_apply, map_smul]
  rfl

lemma mix_add (e : VariationExact) {D : Set (X 4)} (hp : readPatch ⊆ D)
    {s s' : XState} (hs : COn 2 s.h D) (hs' : COn 2 s'.h D) (t : XState)
    {x : X 4} (hx : x ∈ D) :
    mix φ (s+s') t =ᶠ[𝓝 x] mix φ s t + mix φ s' t := by
  have h : varJet (s+s').h (s+s').M =ᶠ[𝓝 x] varJet s.h s.M + varJet s'.h s'.M :=
    e.jet_add _ _ (fun y hy => hs y (hp hy)) (fun y hy => hs' y (hp hy)) (hs x hx) (hs' x hx)
  filter_upwards [h] with y hy
  rw [mix, d2Star, hy, Pi.add_apply, map_add]
  rfl

end

/-! ## Cross bounds

Combine replies exactly, using linearity of the channel on continuous
patch histories. Thus the full variation retains the algebraic properties.
-/

variable {D : ℋ (Set (X 4))} {δ r : ℝ} {s s' t : ℋ XState}

lemma on_domain (hs : (sv D).Cap r s) : Ev (COn 2 s.h D) := by
  obtain ⟨_, h⟩ := hs
  exact lowCOn (h.h 2)

variable [Lab] [Ladder]

lemma Scope.add (k : Scope D δ)
    (hs : (sv D).Cap r s) (hs' : (sv D).Cap r s') (ht : (sv D).Cap r t) :
    (view D).Null (crossF (s+s') t - (crossF s t + crossF s' t)) := by
  apply View.Null.zero.germ
  intro x hx
  have hp : Ev (readPatch ⊆ D) :=
    Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => (k.patch x hx).1
  evt [hx, hp, k.vb.exact, tapFIR.exact, on_domain hs, on_domain hs',
    k.continuousC hs ht, k.continuousC hs' ht] with hx hp e law hs hs' c c'
  have h : crossReply (s+s') t = crossReply s t + crossReply s' t :=
    (law.congr fun y hy => (mix_add localC e hp hs hs' t (hp hy)).eq_of_nhds).trans (law.add c c')
  rw [crossF_eq, crossF_eq, crossF_eq, h, map_add, add_add_add_comm (mix localF s t)]
  exact (mix_add localF e hp hs hs' t hx).mono fun y hy =>
    (sub_eq_zero.mpr (congrArg (· + _) hy)).symm

lemma Scope.rules {ε : ℝ} (k : Scope D δ) (he : 2*(outLoss + δ) ≤ ε) :
    CrossRules (sv D) ε where
  band := k.band he
  back := k.soft he
  support := back_support
  swap s t := by
    evt [Lab.good] with g
    rw [crossState, crossState, crossF_eq, crossF_eq, mix_swap vreg_localF g,
      crossReply, crossReply, mix_swap vreg_localC g]
  scale_left c s t := by
    evt [k.vb.exact, tapFIR.exact] with e law
    have h : crossReply (c • s) t = c • crossReply s t := by
      rw [crossReply, crossReply, mix_scale _ e, law.smul]
    rw [crossState, crossState, crossF_eq, crossF_eq, mix_scale _ e, h, map_smul, ← smul_add]
    rw [State.field_smul]
  add_left hs hs' ht := by
    simp only [crossState, ← State.field_add, ← State.field_sub]
    exact .field (k.add hs hs' ht)

end

end JetEst
open JetEst

-- end internal

public theorem cross_bounds (ε : ℝ) (hε : 0 < ε) : Usually (CrossBounds ε) := /-impl-/ by
  have p : 0 < ε / 4 := by positivity
  generic e =>
    have : Lab := demand% Lab.usually
    have : Ladder := demand% ladder
    have vb := demand% variationBounds _ p
    have hl := demand% outLoss_lt p
    have he : 2*(outLoss + ε/4) ≤ ε := by price only [hl]
    refine ⟨Scope.rules ⟨Lab.wedge20, Lab.nest, vb, p⟩ he, ?_, ?_⟩
    · rw [Fourth.I.wedS.zero]
      exact Scope.rules ⟨.refl, Lab.wedge20.trans Lab.nest, vb, p⟩ he
    · rw [Fourth.I.wedS.zero]
      exact Scope.rules ⟨Lab.wide.1, Lab.wide.2, vb, p⟩ he

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

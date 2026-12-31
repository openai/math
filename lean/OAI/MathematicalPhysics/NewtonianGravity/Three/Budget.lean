module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Workshop
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Poly
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Split
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Eval
import OAI.MathematicalPhysics.NewtonianGravity.Three.GPredFlow
import OAI.MathematicalPhysics.NewtonianGravity.Three.SettingNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Scalar
import OAI.MathematicalPhysics.NewtonianGravity.Three.Laws

/-!
# Prediction on a budget

Basic model fields and prediction of small-weight flows in the late-parameter calculus.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter NC Cal
open scoped FastCore

variable {κ : Type} {ι : κ → Type} {o : Outer κ} {C : ∀ j, Ctx (ι j)}

namespace Cal.Model

variable {D : Dim}

/-- Early, known scale exponent. -/
abbrev Early (o : Outer κ) (C : ∀ j, Ctx (ι j)) (M : ∀ j, Model D (C j).l) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in o.l, (M j).X =ᶠ[(C j).l] fun i => scaleL ((C j).n i) ^ A

@[nc_pred]
structure OnBudget (o : Outer κ) (C : ∀ k, Ctx (ι k)) (M : ∀ k, Model D (C k).l) : Prop where
  big : o.Big C
  scale : Early o C M
  tensor : GCheap o C (fun k => (M k).tensor.tensor)
  s : GCheap o C (fun k => (M k).s.val)
  inv : GCheap o C (fun k => (M k).s⁻¹.val)
  scInv : GCheap o C (fun k => (M k).valid.scInv)

variable {M : ∀ j, Model D (C j).l}

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : κ → Set E}

theorem Early.transfer (h : Early o C M) {f : ∀ j, LGerm (C j).l (S j) F} {p : ℝ}
    (hf : ∀ᶠ j in o.l, GEst ((M j).w p) (f j)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in o.l, GEst (fun i => scaleL ((C j).n i) ^ (A * p)) (f j) := by
  obtain ⟨A, hA, ha⟩ := h
  refine ⟨A, hA, ?_⟩
  filter_upwards [ha, hf] with j hj gj
  have he : (M j).w p =ᶠ[(C j).l] fun i => scaleL ((C j).n i) ^ (A * p) :=
    hj.mono fun _ e => (congrArg (· ^ p) e).trans (Real.rpow_mul (scaleL.pos _).le _ _).symm
  exact gj.mono he.isBigO

theorem Early.moderate (h : Early o C M) {f : ∀ j, LGerm (C j).l (S j) F} {p : ℝ}
    (hf : ∀ᶠ j in o.l, GEst ((M j).w p) (f j)) :
    GCModerate o C f := by
  obtain ⟨_, _, he⟩ := h.transfer hf
  exact ⟨_, he⟩

end

theorem OnBudget.of_accurate {k : κ → Knobs}
    (h : ∀ᶠ j in o.l, (M j).Accurate (C j) (k j))
    (fixed : Knobs) (early : ∀ j, (k j).A = fixed.A)
    (late : Tendsto (fun j => (k j).hi 27000) o.l atTop) :
    OnBudget o C M := by
  have hs : Early o C M := by
    refine ⟨fixed.A, fixed.lo_pos _, h.mono fun j hj => ?_⟩
    rw [hj.X, ← early j]
    exact EventuallyEq.rfl
  refine ⟨h.mono fun _ hj => hj.tends, hs, ?_, ?_, ?_, ?_⟩
  · exact cheap_of_rank late
      (hs.moderate (Eventually.of_forall fun j => (M j).est_tensor))
      (h.mono fun _ hj => hj.tensor)
  · exact cheap_of_rank late
      (hs.moderate (Eventually.of_forall fun j => (M j).est_s))
      (h.mono fun _ hj => hj.s)
  · exact cheap_of_rank late
      (hs.moderate (Eventually.of_forall fun j => (M j).est_s_inv))
      (h.mono fun _ hj => hj.inv)
  · refine cheap_of_rank late (hs.moderate (p := 0) (Eventually.of_forall fun j => ?_))
      (h.mono fun _ hj => hj.scInv)
    rw [Scale.w_zero]
    exact (M j).valid.gest_scInv

theorem OnBudget.reindex {δ : κ → Type} {B : ∀ j, Ctx (δ j)} {p : ∀ j, δ j → ι j}
    (hb : OnBudget o C M) (e : o.Ext C B p) (h : ∀ j, Tendsto (p j) (B j).l (C j).l) :
    OnBudget o B (fun j => (M j).reindex (h j)) := by
  have big := hb.big.lift e
  refine ⟨big, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨A, hA, he⟩ := hb.scale
    refine ⟨A, hA, (he.and e.size).mono fun j hj => ?_⟩
    exact (hj.1.comp_tendsto (h j)).trans
      (hj.2.mono fun _ hi => congrArg (fun n => scaleL n ^ A) hi)
  · exact hb.tensor.reidx' big e (Eventually.of_forall fun j _ =>
      congrArg Tensor.tensor ((M j).reidx_tensor (h j)).symm)
  · exact hb.s.reidx' big e (Eventually.of_forall fun j _ => ((M j).reidx_s (h j)).symm)
  · exact hb.inv.reidx' big e (Eventually.of_forall fun j _ => ((M j).reidx_s_inv (h j)).symm)
  · exact hb.scInv.reidx' big e (Eventually.of_forall fun j _ => ((M j).reidx_scInv (h j)).symm)

/-- Negative weight Hamiltonian with cheap coefficients has cheap flow. -/
theorem OnBudget.exp (h : OnBudget o C M) {H : ∀ j, NHam D (C j).l}
    (hc : PolyCheap o C H) {p : ℝ} (hp : p < 0)
    (hw : ∀ j, (M j).Weight p (H j)) :
    GCheap o C (fun j => ((M j).exp (H j)).val.toG) := by
  obtain ⟨_, hA, hs⟩ := h.scale.transfer (.of_forall fun j => (hw j).field.gest)
  have hf := GCheap.fieldPh h.tensor h.s h.inv hc h.big
  exact hf.flowExp (mul_neg_of_pos_of_neg hA hp) hs h.big

end Cal.Model

theorem Outer.cheap_eta (big : o.Big C) (k : κ → Knobs) :
    o.Cheap C (fun j => (k j).eta ∘ (C j).n) := by
  refine .of_runsR (.of_bounded big (.of_forall fun _ =>
    ⟨1, .of_forall fun _ => (Real.norm_of_nonneg (grain_pos _ _).le).trans_le
      (grain_le_one ..)⟩))
    (.of_forall fun j => ?_)
  apply RunsQ.runsR
  unfold Function.comp Knobs.eta grain
  nc

end OAI.MathematicalPhysics.NewtonianGravity.Three

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondCfg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondEPrimitive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Extraction

-- internal

/-!
# First periodic vacuum metrics (V B4 + Swing refinements)

The primitive theorem, as model input to Second.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

-- begin internal

open Filter Epoch

/-! Only M, count, alpha, J survive in the conclusion. Project them into
the outer parameter hierarchy. -/

private def roundJ (j : ℕ) := (2 * (j+1) / 5) * 2 + 1

private def ready (M₀ c a j : ℕ) :=
  letI : Trial := ⟨0, c, a, roundJ j, 0, 0⟩
  ∃ model : CoreModel, model.PrimitiveCore (M₀+1) count (roundJ j) alpha

private theorem trial_short :
    ∀ᶠ M₀ in atTop, ∀ᶠ c in atTop, ∀ᶠ a in atTop, ∀ᶠ j in atTop, ready M₀ c a j := by
  refine (eventually_ge_atTop 9999).mono fun M₀ hm => ?_
  let : Cut := ⟨M₀+1, 10^6 * (M₀+1), Nat.succ_le_succ hm, le_rfl⟩
  have cofinal : Tendsto (fun j => (roundJ j : ℝ)) atTop atTop := by
    have h : Tendsto roundJ atTop atTop :=
      tendsto_atTop.2 fun b => (eventually_ge_atTop (5*b)).mono fun _ _ => by
        unfold roundJ; omega
    exact tendsto_natCast_atTop_atTop.comp h
  have h' := disk_trial
  simp only [UsuallyT, Trial.tails, eventually_bind, eventually_map] at h'
  obtain ⟨d, hd⟩ := h'.exists
  filter_upwards [hd] with c hc
  filter_upwards [hc] with a ha
  filter_upwards [cofinal.eventually ha] with j hj
  obtain ⟨b, hb⟩ := hj.exists
  obtain ⟨p, ⟨D⟩⟩ := hb.exists
  let : Trial := ⟨d, c, a, roundJ j, b, p⟩
  have hJ : J = (roundJ j : ℝ) :=
    max_eq_right (Nat.one_le_cast.mpr (Nat.succ_pos _))
  have he : root = roundJ j := by rw [root, hJ, Nat.floor_natCast]
  have hroot : (root : ℝ) = J := by rw [he, hJ]
  have prim := D.finish hroot
  rw [he] at prim
  exact prim

private def pick [Epoch] (i : ℕ) := (raw i).1.1

private theorem early_pick {i j : ℕ} (h : i < j) : Early j (pick i) :=
  fun _ _ r => congrArg (·.1.1) (r i h)

-- Add another eventual quantifier

private def later {α : Type} (P : α → Prop) (f : ℕ → α) := ∀ᶠ n in atTop, P (f n)

-- The specialization so far is early and usually works

private def Hit {α : Type} (i : ℕ) (P : α → Prop) (x : [Epoch] → α) :=
  Early i x ∧ BySchedule (P x)

private theorem Hit.step {α : Type} {i : ℕ} {P : α → Prop} {f : [Epoch] → ℕ → α}
    (h : Hit i (later P) f) (j : ℕ) (lt : i < j) :
    Hit j P (f (pick i)) := by
  classical
  refine ⟨(h.1.mono lt.le).ap (early_pick lt), ?_⟩
  let bound (g : ℕ → α) := Classical.epsilon fun k => ∀ n ≥ k, P (g n)
  refine (h.2.and (h.1.map bound).lt_num_by_schedule).mono ?_
  intro e pair
  have enough : ∀ n ≥ bound f, P (f n) :=
    Classical.epsilon_spec (eventually_atTop.mp pair.1)
  exact enough _ (Nat.le_of_lt_succ pair.2)

-- end internal

/-- Primitive periodic model with enhanced escape, witness and linearized
solvability. -/
public theorem primitive : BySchedule (∃ m : CoreModel, m.Primitive Ep.cfg) := /-impl-/ by
  have h : Hit Ep.preM_stage (later (later (later (later id)))) ready :=
    ⟨Early.const _ ready, Eventually.of_forall fun _ => trial_short⟩
  have h := h.step 1500000 (by decide)
  have h := h.step Ep.alpha_stage (by decide)
  have h := h.step Ep.J_stage (by decide)
  -- pick + 1 is the corresponding num in Ep.cfg
  exact (h.step _ (Nat.lt_succ_self _)).2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

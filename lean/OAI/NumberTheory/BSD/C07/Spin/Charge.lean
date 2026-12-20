module

public import OAI.NumberTheory.BSD.C09.Wave.Phase
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Changing angular calibration integrals

Mosaics give a function `Gate → ℍ`, the mixed entry. We call such
a function a charge. A motion changes it. `Charges f L R` expresses
the desired calibration property for this change: whenever the
left charge `L` arises by integrating `g`, the new one arises by
integrating the left rotation of `g` by `f`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Spin

open MeasureTheory Filter
open scoped Quaternion Topology

/-- Gates are indexed by measurable subsets of unit quaternions. -/
abbrev Gate := {A : Set UQuat // MeasurableSet A}

def Gate.full : Gate := ⟨Set.univ, MeasurableSet.univ⟩

def Gate.cap (A B : Gate) : Gate := ⟨A.val ∩ B.val, A.property.inter B.property⟩
def Gate.minus (A B : Gate) : Gate := ⟨A.val \ B.val, A.property.diff B.property⟩

/-- Change in charge compatible with rotation. -/
def Charges (f : UQuat → UQuat) (L R : Gate → ℍ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {θ : Ω → UQuat} {g : Ω → ℍ},
  Measurable θ → Integrable g μ →
  (∀ A, L A = ∫ x in θ ⁻¹' A.val, g x ∂μ) →
  ∀ A, R A = ∫ x in θ ⁻¹' A.val, (f (θ x) : ℍ) * g x ∂μ

variable {L M R : Gate → ℍ} {f f' : UQuat → UQuat}

private theorem integrable_mul {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {θ : Ω → UQuat}
    {g : Ω → ℍ} (hg : Integrable g μ) (hf : Measurable f) (hθ : Measurable θ) :
    Integrable (fun x => (f (θ x) : ℍ) * g x) μ :=
  hg.mono (((UQuat.continuous_val.measurable.comp
    (hf.comp hθ)).aestronglyMeasurable).mul hg.aestronglyMeasurable)
    (.of_forall fun _ => by simp)

theorem Charges.trans (h : Charges f L M) (hf : Measurable f) (h' : Charges f' M R) :
    Charges (f' * f) L R := by
  intro Ω _ μ θ g hθ hg hl A
  rw [h' hθ (integrable_mul hg hf hθ) (h hθ hg hl)]
  simp [mul_assoc]

theorem Charges.one (h : ∀ A, R A = L A) : Charges 1 L R := by
  intro Ω _ μ θ g _ _ hl A
  rw [h, hl]
  simp

theorem Charges.limit {fn : ℕ → UQuat → UQuat} {Rn : ℕ → Gate → ℍ}
    (hn : ∀ n, Charges (fn n) L (Rn n)) (hmeas : ∀ n, Measurable (fn n))
    (hf : ∀ q, Tendsto (fun n => fn n q) atTop (𝓝 (f q)))
    (hr : ∀ A, Tendsto (fun n => Rn n A) (hyperfilter ℕ) (𝓝 (R A))) :
    Charges f L R := by
  intro Ω _ μ θ g hθ hg hl A
  refine tendsto_nhds_unique (hr A) (Tendsto.mono_left ?_ Nat.hyperfilter_le_atTop)
  simp_rw [fun n => hn n hθ hg hl]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
    (fun n => (integrable_mul hg.restrict (hmeas n) hθ).aestronglyMeasurable)
    hg.norm.restrict (fun _ => .of_forall fun _ => by simp)
    (.of_forall fun x => ?_)
  exact (UQuat.continuous_val.continuousAt.tendsto.comp (hf _)).mul_const _

def sector (B : Gate) (q : UQuat) : UQuat → UQuat :=
  B.val.mulIndicator (fun _ => q)

theorem sector_measurable (B : Gate) (q : UQuat) : Measurable (sector B q) :=
  Measurable.piecewise B.property measurable_const measurable_const

theorem Charges.sector (B : Gate) (q : UQuat)
    (split : ∀ A, R A = R (A.cap B) + R (A.minus B))
    (hin : ∀ A : Gate, A.val ⊆ B.val → R A = (q : ℍ) * L A)
    (hout : ∀ A : Gate, Disjoint A.val B.val → R A = L A) :
    Charges (sector B q) L R := by
  intro Ω _ μ θ g hθ hg hl A
  have hd : Disjoint (A.minus B).val B.val := Set.disjoint_sdiff_left
  rw [split A, hin _ Set.inter_subset_right, hout _ hd, hl, hl]
  have hi := integrable_mul hg (sector_measurable B q) hθ
  have hd' : Disjoint (A.cap B).val (A.minus B).val :=
    hd.symm.mono_left Set.inter_subset_right
  have he : (A.cap B).val ∪ (A.minus B).val = A.val := Set.inter_union_sdiff _ _
  rw [← he, Set.preimage_union, setIntegral_union (hd'.preimage θ)
    (hθ (A.minus B).property) hi.integrableOn hi.integrableOn]
  congr 1
  · refine Eq.trans ((ContinuousLinearMap.mul ℝ ℍ q).integral_comp_comm hg.restrict).symm ?_
    refine setIntegral_congr_fun (hθ (A.cap B).property) fun x hx => ?_
    rw [Spin.sector, Set.mulIndicator_of_mem hx.2]; rfl
  · refine setIntegral_congr_fun (hθ (A.minus B).property) fun x hx => ?_
    rw [Spin.sector, Set.mulIndicator_of_notMem hx.2, UQuat.coe_one, one_mul]

/-- Realizability on one coordinate and one gate suffices if one can
compose and take limits. -/
theorem sector_induction (P : (ℕ → UQuat → UQuat) → Prop)
    (hsector : ∀ (j : ℕ) B q, P (fun i => if i = j then sector B q else 1))
    (hmul : ∀ F G, P F → P G → (∀ i, Measurable (F i)) → P (G * F))
    (hlim : ∀ Fn : ℕ → ℕ → UQuat → UQuat,
      (∀ n, P (Fn n)) → (∀ n i, Measurable (Fn n i)) →
      (∀ i q, Tendsto (fun n => Fn n i q) atTop (𝓝 q)) →
      P (fun _ => id)) :
    P (fun _ => id) := by
  classical
  have hsm : StronglyMeasurable (id : UQuat → UQuat) := measurable_id.stronglyMeasurable
  let step (n : ℕ) (s : Finset (ℕ × UQuat)) (i : ℕ) (q : UQuat) :=
    if (i, hsm.approx n q) ∈ s then hsm.approx n q else 1
  have hp (n s) : P (step n s) ∧ ∀ i, Measurable (step n s i) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : step n ∅ = 1 := by ext i q : 2; simp [step]
      rw [he]
      refine ⟨?_, fun _ => measurable_const⟩
      convert hsector 0 .full 1 using 1
      funext i
      split
      · ext q : 1; simp [sector, Gate.full]
      · rfl
    | @insert p s hp ih =>
      obtain ⟨j, r⟩ := p
      let B : Gate := ⟨_, (hsm.approx n).measurableSet_preimage {r}⟩
      have he : step n (insert (j,r) s) =
          (fun i => if i = j then sector B r else 1) * step n s := by
        funext i q
        by_cases hij : i = j
        · subst i
          by_cases hr : hsm.approx n q = r
          · simp [step, sector, B, Set.mulIndicator, hr, hp]
          · simp [step, sector, B, Set.mulIndicator, hr]
        · simp [step, hij]
      rw [he]
      refine ⟨hmul _ _ ih.1 (hsector j B r) ih.2, fun i => ?_⟩
      rw [Pi.mul_apply]
      refine Measurable.mul ?_ (ih.2 i)
      split
      · exact sector_measurable B r
      · exact measurable_const
  refine hlim (fun n => step n (Finset.range n ×ˢ (hsm.approx n).range))
    (fun n => (hp n _).1) (fun n => (hp n _).2) (fun i q => ?_)
  refine (hsm.tendsto_approx q).congr' ?_
  filter_upwards [eventually_gt_atTop i] with n hn
  dsimp only [step]
  rw [ite_eq_left (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hn, (hsm.approx n).mem_range_self q⟩)]

end OAI.NumberTheory.BSD.Spin

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VTraj

/-!
# The vertical sampling law

`VTraj.Pace` uses just lag, contact-radius, fog. Stable under
all reindexing. Applies over each root of the trajectory.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VTraj

open Cyc Filter

variable {p : ℕ} [Fact p.Prime] {J I I' : Type} [Finite J]

/-- Pace towards tying with packet `x`. -/
def Pace (U : UFrame I) (x : J) (k : I → J → ℤ) (t : I → ℝ) (z : I → Pt p) : Prop :=
  ∀ P : (J → ℤ) → ℝ → Pt p → Prop,
    (∀ᶠ k in (jet J).u.f, ∀ᶠ t in atTop, ∀ᶠ z in (mist p (k x) t).f, P k t z) →
    ∀ᶠ i in U.f, P (k i) (t i) (z i)

namespace Pace

variable {U : UFrame I} {x : J} {k : I → J → ℤ} {t : I → ℝ} {z : I → Pt p}

lemma reindex (h : Pace U x k t z) {V : UFrame I'} {f : I' → I} (hf : Tendsto f V.f U.f) :
    Pace V x (k ∘ f) (t ∘ f) (z ∘ f) :=
  fun P hP => hf.eventually (h P hP)

lemma of_branch {V : UFrame I'} (b : V.Branch U)
    (h : ∀ᶠ i in V.f, Pace (b.over i) x k t z) : Pace U x k t z :=
  fun P hp => b.eventually_iff.mpr (h.mono fun _ hi => hi P hp)

lemma tendsto_lag (h : Pace U x k t z) : Tendsto k U.f (jet J).u.f :=
  fun S hS => h (fun k _ _ => k ∈ S) <|
    (show ∀ᶠ k in _, k ∈ S from hS).mono (fun _ hk =>
      .of_forall (fun _ => .of_forall (fun _ => hk)))

lemma escapes (h : Pace U x k t z) : Lags.Escapes U k :=
  (jet J).escapes.reindex ⟨k,h.tendsto_lag⟩

lemma tendsto_Q (h : Pace U x k t z) : Tendsto t U.f atTop :=
  fun S hS => h (fun _ t _ => t ∈ S) <| .of_forall fun _ =>
    (show ∀ᶠ t in _, t ∈ S from hS).mono (fun _ ht => .of_forall (fun _ => ht))

lemma contact (h : Pace U x k t z) :
    ∀ᶠ i in U.f, v (base p (k i x)) < t i ∧ Contact (t i) (z i).val (base p (k i x)) := by
  refine h (fun k t z => v (base p (k x)) < t ∧ Contact t z.val (base p (k x))) <|
    .of_forall fun k => ?_
  filter_upwards [eventually_gt_atTop (v (base p (k x)))] with t ht
  exact (mist_contact ht).mono fun _ hz => ⟨ht,hz⟩

lemma v_lag (h : Pace U x k t z) :
    ∀ᶠ i in U.f, v (z i).val = v (base p (k i x)) := by
  filter_upwards [h.contact] with i hi
  exact (hi.2.symm.match (good_base ..) (z i).2.disk hi.1).2.symm

lemma sound (h : Pace U x k t z) (y : J) : Nub.Sound U y k z where
  escape := .of_escapes h.escapes y
  picks P hp :=
    h (fun k _ z => P k z) (.of_forall fun k => .of_forall fun _ =>
      mist_residual _ _ _ (hp k))
  deep := ((tendsto_v_base p).comp (h.escapes.high x)).congr'
    (h.v_lag.mono (fun _ he => he.symm))

end Pace

section
variable (p)

/-- Reading all atoms over one root, in order. -/
lemma eventually_iff (x : J) (U : UFrame I) (ν : I → Multiplier) (i : I) (P : Ix p J I → Prop) :
    (∀ᶠ s in ((after p x U ν).over i).f, P s) ↔

      (∀ᶠ k in (jet J).u.f, ∀ᶠ n in UFrame.omega.f,
        ∀ᶠ z in (mist p (k x) (qRadius (ν i) n)).f, P ⟨⟨⟨i,k⟩,n⟩,z⟩) :=
  .rfl

lemma pace (x : J) (U : UFrame I) (ν : I → Multiplier) (i : I) :
    Pace ((after p x U ν).over i) x lag (Q ν) z := by
  have ht : Tendsto (qRadius (ν i)) UFrame.omega.f atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [tendsto_atTop.mp Draw.tends (b * (ν i).val)] with n hn
      using (le_div_iff₀ (ν i).2).mpr hn
  intro P h
  rw [eventually_iff]
  exact h.mono fun _ hk => ht.eventually hk

lemma tendsto_W (x : J) (U : UFrame I) (ν c : I → Multiplier) (i : I) :
    Tendsto (W c) ((after p x U ν).over i).f atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  rw [eventually_iff]
  refine .of_forall fun _ => ?_
  filter_upwards [tendsto_atTop.mp Draw.tends (b / (c i).val)] with n hn
  exact .of_forall fun _ => (div_le_iff₀' (c i).2).mp hn

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VTraj


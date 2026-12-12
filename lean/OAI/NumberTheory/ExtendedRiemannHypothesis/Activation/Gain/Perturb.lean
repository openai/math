module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Window
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Bend

/-!
# Perturbing a sensor to allow localized shifts of its profile

We add the same small bend to **both** branches of a sensor. The resulting profile has
independent parameters, each affecting it in a short horizontal interval.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open Filter Set
open scoped Topology

/-- Family of sensors dominating `t` where positive; includes knobs (intercept perturbations)
each affecting a small horizontal region.

The `loss` condition controls the loss of profile in passing from one perturbation to
another by a loss in one knob whose center is close on the log scale. -/
structure Perturb (t : Tent) (d u peak ρ ε : ℝ) where
  I : Type
  [fin : Fintype I]
  [ne : Nonempty I]
  center : I → ℝ
  center_mem (i) : center i ∈ Icc d u
  tent : (I → ℝ) → Tent
  region : Set (I → ℝ)
  region_mem : region ∈ 𝓝 0
  anchor {θ} (h : θ ∈ region) (s) (hs : 0 < t.W s) : t.W s ≤ (tent θ).W s
  cut {θ} (h : θ ∈ region) : (tent θ).ValidCut d
  bound {θ} (h : θ ∈ region) (s) : (tent θ).W s ≤ peak
  loss {θ φ} (h : θ ∈ region) (h' : φ ∈ region) (s) :
    ∃ i, (tent θ).W s - (tent φ).W s ≤ θ i - φ i ∧
      (0 < (tent θ).W s → s ∈ Icc d u ∧ |Real.log s - Real.log (center i)| ≤ ρ ∧
        (tent θ).W s ≤ t.W s + ε)

attribute [instance] Perturb.fin Perturb.ne

variable {t : Tent} {d u peak ρ ε : ℝ}

lemma Perturb.shift (P : Perturb t d u peak ρ ε)
    {θ φ} (h : θ ∈ P.region) (h' : φ ∈ P.region)
    {r : ℝ} (hr : 0 ≤ r) (hshift : ∀ i, φ i = θ i - r) (s) :
    ((P.tent θ).lower r).W s = (P.tent φ).W s := by
  obtain ⟨i, hi, _⟩ := P.loss h h' s
  obtain ⟨j, hj, _⟩ := P.loss h' h s
  rw [Tent.W_lower, max_eq_left hr]
  linarith [hshift i, hshift j]

lemma Perturb.mono (P : Perturb t d u peak ρ ε)
    {θ φ} (h : θ ∈ P.region) (h' : φ ∈ P.region) (hle : θ ≤ φ) (s) :
    (P.tent θ).W s ≤ (P.tent φ).W s := by
  obtain ⟨i, hi, _⟩ := P.loss h h' s
  exact sub_nonpos.mp (hi.trans (sub_nonpos.mpr (hle i)))

/-- Build a sensor realizing both branches plus the bend. -/
private lemma realize {η : ℝ} {b : Bend} {θ}
    (h : b.Valid d u ρ η θ)
    (hhead : ∀ i, (t.head i).b + η ≤ 0)
    (htail : ∀ j, (t.branch j).a + η ≤ 0) :
    ∃ t' : Tent, ∀ s,
      t'.f s = t.f s + b.value θ s ∧
      t'.g s = t.g s + b.value θ s ∧
      t'.W s = t.W s + b.value θ s := by
  classical
  let lift (l : Line) (i : b.I) : Line :=
    ⟨l.a + b.slope i, l.b + (b.intercept i + θ i)⟩
  have heval (l : Line) (i) (s) : lift l i s = l s + b.piece θ i s := by
    simp only [lift, Line.apply, Bend.piece]
    ring
  have neg (j) (i) : (lift (t.branch j) i).a < 0 :=
    (add_lt_add_right (h.slope_mem i).2 _).trans_le (htail j)
  have lt (l : Line) (i) (hl : l.b < t.row.b) : (lift l i).b < (lift t.row b.main).b := by
    apply add_lt_add_of_lt_of_le hl
    rcases eq_or_ne i b.main with rfl | hi
    · exact le_rfl
    · exact (h.top i hi).le
  let t' : Tent := {
    I := t.I × b.I
    J := {j : Option t.J × b.I // j ≠ (none, b.main)}
    head := fun ⟨i, k⟩ => lift (t.head i) k
    row := lift t.row b.main
    side := fun ⟨⟨j, k⟩, _⟩ => lift (t.branch j) k
    head_pos := fun ⟨i, k⟩ => add_pos (t.head_pos i) (h.slope_mem k).1
    row_neg := neg none _
    side_neg := fun ⟨⟨_, _⟩, _⟩ => neg _ _
    head_neg := fun ⟨i, k⟩ =>
      (add_lt_add_right (h.intercept_mem k).2 _).trans_le (hhead i)
    head_lt := fun ⟨i, k⟩ => lt _ k (t.head_lt i)
    side_lt := by
      rintro ⟨⟨j, k⟩, hne⟩
      cases j with
      | none =>
        exact add_lt_add_right (h.top _ (fun he => hne (Prod.ext rfl he))) _
      | some j => exact lt _ k (t.side_lt j)
  }
  refine ⟨t', fun s => ?_⟩
  obtain ⟨k, hk⟩ := b.exists_active θ s
  have upper (l : Line) (j) (v) (hl : l s ≤ v) : lift l j s ≤ v + b.value θ s :=
    (heval _ _ _).trans_le (add_le_add hl (b.piece_le_value _ _ _))
  have hf : t'.f s = _ := le_antisymm
    (t'.f_le.mpr fun ⟨i, _⟩ => upper _ _ _ (t.head_le s i)) (by
      rw [hk, ← le_sub_iff_add_le]
      refine t.f_le.mpr fun i => ?_
      rw [le_sub_iff_add_le, ← heval]
      exact t'.head_le s (i, k))
  have hg : t'.g s = _ := le_antisymm
    (t'.g_le.mpr ⟨upper _ _ _ (t.row_le s), fun ⟨⟨j, k⟩, _⟩ =>
      upper (t.branch j) k _ (Finset.le_sup' (fun j => t.branch j s) (Finset.mem_univ j))⟩)
    (by
      rw [hk, ← le_sub_iff_add_le]
      apply Finset.sup'_le
      intro j _
      rw [le_sub_iff_add_le, ← heval]
      by_cases e : (j, k) = (none, b.main)
      · cases e; exact t'.row_le _
      exact t'.side_le s ⟨(j, k), e⟩)
  exact ⟨hf, hg, by simp [Tent.W, hf, hg, min_add_add_right]⟩

/-- Supply all knob perturbations simultaneously. -/
theorem perturb (hp : 0 < peak) (hρ : 0 < ρ) (hε : 0 < ε)
    (h : t.Window d u peak) :
    Nonempty (Perturb t d u peak ρ ε) := by
  obtain ⟨s₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.lt.le)
    t.continuous_W.continuousOn
  -- Choose a small η preserving bounds through the window
  have eh : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ i, (t.head i).b + η ≤ 0 := by
    rw [eventually_all]
    intro i
    simp only [← le_neg_add_iff_add_le]
    exact ge_mem_nhds (by simpa using t.head_neg i)
  have et : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ j, (t.branch j).a + η ≤ 0 := by
    rw [eventually_all]
    intro j
    have : (t.branch j).a < 0 := by
      cases j with
      | none => exact t.row_neg
      | some j => exact t.side_neg j
    simp only [← le_neg_add_iff_add_le]
    exact ge_mem_nhds (by simpa)
  have small (r : ℝ) (hr : 0 < r) :
      ∀ᶠ η in 𝓝 (0 : ℝ), η * (u + 1) ≤ r := by
    have hc : ContinuousAt (fun η => η * (u + 1)) 0 := by fun_prop
    exact hc.eventually (ge_mem_nhds (by simpa))
  have all := eh.and (et.and <| (small _ hε).and <|
    (small _ (neg_pos.mpr h.f_neg)).and <| (small _ (neg_pos.mpr h.g_neg)).and <|
    small _ (sub_pos.mpr (h.bound s₀)))
  have pos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  obtain ⟨η, (hη : 0 < η), hh, ht, hsmall, hf, hg, hb⟩ :=
    (pos.and
      (all.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  -- Construct the perturbations, valid uniformly in the chosen region.
  obtain ⟨b, he⟩ := Bend.exists_valid h.pos h.lt.le hρ hη
  let region := {θ | b.Valid d u ρ η θ}
  have : Nonempty Tent := ⟨t⟩
  choose! tent eq using fun (θ) (hv : b.Valid d u ρ η θ) => realize hv hh ht
  have small' {θ} (hv : θ ∈ region) {s} (hs : s ∈ Icc d u) :
      b.value θ s < η * (u + 1) :=
    (Bend.Valid.value_mem hv (h.pos.le.trans hs.1)).2.trans_le
      (mul_le_mul_of_nonneg_left (by gcongr; exact hs.2) hη.le)
  have cut {θ} (hv : θ ∈ region) : (tent θ).ValidCut d := by
    refine ⟨h.pos, ?_⟩
    rw [(eq θ hv d).1, (eq θ hv d).2.1]
    refine ⟨?_, by gcongr; exact h.f_lt.le⟩
    linarith only [small' hv (left_mem_Icc.mpr h.lt.le), hf]
  have loc {θ} (hv : θ ∈ region) {s} (hs : 0 < (tent θ).W s) : s ∈ Icc d u := by
    constructor
    · by_contra! hlt
      exact hs.not_ge ((cut hv).nonpos hlt.le)
    · have hgu : (tent θ).g u ≤ 0 := by
        rw [(eq θ hv u).2.1]
        linarith only [hg, small' hv (right_mem_Icc.mpr h.lt.le)]
      by_contra! hlt
      exact hs.not_ge ((min_le_right _ _).trans (((tent θ).g_anti hlt.le).trans hgu))
  refine ⟨{
    I := b.I
    center := b.center
    center_mem := (mem_of_mem_nhds he).center_mem
    tent := tent
    region := region
    region_mem := he
    anchor := ?_
    cut := cut
    bound := ?_
    loss := ?_
  }⟩
  · intro θ hv s hs
    have hs' : 0 ≤ s := by
      by_contra! hlt
      exact hs.not_ge ((min_le_left _ _).trans ((t.f_mono hlt.le).trans t.f_neg.le))
    rw [(eq θ hv s).2.2]
    exact le_add_of_nonneg_right (Bend.Valid.value_mem hv hs').1.le
  · intro θ hv s
    rcases le_or_gt ((tent θ).W s) 0 with hs | hs
    · exact hs.trans hp.le
    rw [(eq θ hv s).2.2]
    have : t.W s ≤ t.W s₀ := hmax (loc hv hs)
    linarith only [this, hb, small' hv (loc hv hs)]
  · intro θ φ hv hv' s
    obtain ⟨i, hi⟩ := b.exists_active θ s
    refine ⟨i, ?_, fun hs => ⟨loc hv hs, Bend.Valid.close hv i (loc hv hs) ?_, ?_⟩⟩
    · rw [(eq θ hv s).2.2, (eq φ hv' s).2.2, add_sub_add_left_eq_sub]
      exact Bend.value_loss hi
    · rw [← hi]; exact fun j => b.piece_le_value θ j s
    · rw [(eq θ hv s).2.2]
      exact add_le_add_right ((small' hv (loc hv hs)).le.trans hsmall) _

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

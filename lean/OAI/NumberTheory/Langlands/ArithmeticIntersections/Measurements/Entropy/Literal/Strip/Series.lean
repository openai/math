module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.StripAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Strip.Basics
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Kinematics

/-! Combining supporting planes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter Topology Thin Desk Strip
open scoped Classical

set_option autoImplicit false

variable {lens : Unit} [Observer lens]

/-! Flat stripping along series (through-prefix, then tail), and total-order existence. -/

section
namespace Strip

local notation "F" => (Scale.lex : Filter Scale)
variable {X Y Z : Type}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z]

def left (e : X ≃ₗ[ℝ] Y × Z) : Y →ₗ[ℝ] X :=
  e.symm.toLinearMap.comp (LinearMap.inl ..)
def right (e : X ≃ₗ[ℝ] Y × Z) : Z →ₗ[ℝ] X :=
  e.symm.toLinearMap.comp (LinearMap.inr ..)

lemma Flat.series
    (e : X ≃ₗ[ℝ] Y × Z)
    {w : Scale → X} (e₁ : Scale → Y) (e₂ : Scale → Z)
    (n : ℕ) (hw : ∀ s t, e (w (stitch n s t)) = (e₁ s, e₂ t))
    {C : X → ℝ} (hc : Cold C)
    {m₁ : Y →ₗ[ℝ] ℝ} {m₂ : Z →ₗ[ℝ] ℝ}
    (h₁ : Flat (C ∘ left e) m₁ ((F).map e₁))
    (h₂ : Flat (shave C (left e) m₁ ∘ right e) m₂ ((F).map e₂)) :
    Flat C ((m₁.coprod m₂).comp e.toLinearMap) ((F).map w) := by
  let p := e.symm.toLinearMap
  let G := ((F).map e₂).bind fun z ↦ ((F).map e₁).map fun y ↦ (y, z)
  have h : (F).map w ≤ G.map p := by

    intro S hS
    rw [mem_map] at hS
    obtain ⟨T, hT, sub⟩ := mem_bind.mp hS
    change ∀ᶠ s in F, w s ∈ S
    rw [eventually_stitch n]
    change ∀ᶠ s in F, e₂ s ∈ T at hT
    filter_upwards [hT] with t ht
    have hs : ∀ᶠ s in F, p (e₁ s, e₂ t) ∈ S := sub _ ht
    filter_upwards [hs] with s hs
    rw [← hw] at hs
    simpa [p] using hs
  refine Flat.mono (Flat.push p e.symm.surjective ?_) h
  have ml : ((m₁.coprod m₂).comp e.toLinearMap).comp p = m₁.coprod m₂ := by
    refine LinearMap.ext fun x ↦ ?_
    simp [p]
  have pl : p = (left e).coprod (right e) := by
    refine LinearMap.ext fun x ↦ ?_
    change e.symm x = e.symm (x.1, 0) + e.symm (0, x.2)
    rw [← map_add]
    simp
  rw [ml, pl]
  exact Flat.prod hc h₁ _ h₂

def project {A : Type} (ρ : A → ℕ) : Scale → A → ℝ :=
  fun s ↦ s ∘ ρ

private def slice {A : Type} [DecidableEq A] (i : A) :
    (A → ℝ) ≃ₗ[ℝ] ℝ × ({j // j ≠ i} → ℝ) where
  __ := Equiv.piSplitAt i (fun _ ↦ ℝ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Cold.exists_total {A : Type} [Fintype A]
    (ref : A → ℕ) (inj : Function.Injective ref)
    {C : (A → ℝ) → ℝ} (hc : Cold C) :
    ∃ m : (A → ℝ) →ₗ[ℝ] ℝ, ∀ ρ : A → ℕ,
      (∀ i j, ref i < ref j → ρ i < ρ j) →
      Flat C m ((F).map (project ρ)) := by
  classical
  induction size : Fintype.card A using Nat.strong_induction_on generalizing A with
  | h n ih =>
    rcases isEmpty_or_nonempty A with h|h
    · exact ⟨0, fun _ _ ↦ Flat.empty hc _⟩
    obtain ⟨i, -, lo⟩ := Finset.exists_min_image Finset.univ ref Finset.univ_nonempty
    let e := slice i
    let J := {j // j ≠ i}
    obtain ⟨m, hm⟩ := (hc.comp (left e)).flat_real
    have lt : Fintype.card J < n := by
      rw [← size]
      exact Fintype.card_subtype_lt (x:=i) (by simp)
    have late : ∀ j : J, ref i < ref j.1 := by
      intro j
      exact lt_of_le_of_ne (lo j.1 (Finset.mem_univ _)) (fun h ↦ j.prop (inj h.symm))
    obtain ⟨l, hl⟩ := ih _ lt (fun j : J ↦ ref j.1) (inj.comp Subtype.val_injective)
      ((hc.trim hm.funded).comp (right e)) rfl
    refine ⟨(m.coprod l).comp e.toLinearMap, fun ρ hρ ↦ ?_⟩
    apply Flat.series e (fun s ↦ s (ρ i)) (project (fun j : J ↦ ρ j.1)) (ρ i + 1) _
      hc (hm.mono (Scale.tendsto_coord _))

    · exact hl _ fun j k ↦ hρ _ _
    · intro s t
      refine Prod.ext ?_ (funext fun j ↦ ?_)
      · exact ite_eq_left (Nat.lt_succ_self _)
      · exact ite_eq_right (not_lt.mpr (hρ _ _ (late j)))

end Strip
end

/-! Compatible supporting planes on frames. -/

namespace Strip

abbrev Vars (A : Frame) := A.C → ℝ

def flow {C : Type} (ρ : C → ℕ) := through.map (project ρ)

/-- Same supporting plane for all realizations. -/
def Span (A : Frame) (C : Vars A → ℝ) (m : Dial A.C) : Prop :=
  ∀ {ρ}, A.Realizes ρ → Flat C m (flow ρ)

variable {A B : Frame}

theorem span_total (t : A.Total) {C : Vars A → ℝ} (h : Cold C) :
    ∃ m, Span A C m := by
  cases nonempty_fintype A.C
  have lt i j := A.realizes_pick i j
  have inj : Function.Injective A.pick := by
    intro i j e
    by_contra k
    rcases t i j k with a|a
    · exact (lt _ _ a).ne e
    · exact (lt _ _ a).ne e.symm
  obtain ⟨m, hm⟩ := h.exists_total A.pick inj
  refine ⟨m, fun {ρ} r ↦ hm ρ (fun i j l ↦ ?_)⟩
  rcases t i j (ne_of_apply_ne _ l.ne) with a|a
  · exact r _ _ a
  · exact (lt_asymm (lt _ _ a) l).elim

/-- The cut immediately after all ranks of ρ. -/
def seam {C : Type} (ρ : C → ℕ) := ⨆ i, ρ i + 1

lemma seam_le {C : Type} (ρ : C → ℕ) {n} (h : ∀ i, ρ i < n) :
    seam ρ ≤ n := ciSup_le' h

lemma lt_seam {C : Type} [Finite C] (ρ : C → ℕ) (i) :
    ρ i < seam ρ :=
  le_ciSup (Set.finite_range (fun i ↦ ρ i + 1)).bddAbove i

variable (A B)

def split : Vars (A.before B) ≃ₗ[ℝ] Vars A × Vars B :=
  LinearEquiv.sumArrowLequivProdArrow ..

lemma split_realizes {ρ} (r : (A.before B).Realizes ρ) (s t) :
    split A B (project ρ (stitch (seam (ρ ∘ Sum.inl)) s t)) =
      (project (ρ ∘ Sum.inl) s, project (ρ ∘ Sum.inr) t) := by
  apply Prod.ext
  · exact funext fun i ↦ ite_eq_left (lt_seam (ρ ∘ Sum.inl) i)
  · exact funext fun j ↦ ite_eq_right (not_lt.mpr
      (seam_le _ (fun i ↦ r (.inl i) (.inr j) trivial)))

lemma stitch_before {ρ} (r : (A.before B).Realizes ρ) (s t) :
    project ρ (stitch (seam (ρ ∘ Sum.inl)) s t) =
      left (split A B) (project (ρ ∘ Sum.inl) s) +
        right (split A B) (project (ρ ∘ Sum.inr) t) := by
  apply (split A B).injective
  rw [split_realizes A B r]
  simp [left, right]

lemma span_before (t : B.Total) {C : Vars (A.before B) → ℝ} (h : Cold C)
    {m} (a : Span A (C ∘ left (split A B)) m) :
    ∃ l, Span (A.before B) C l ∧ ∀ x, l (left (split A B) x) = m x := by
  obtain ⟨l, b⟩ := span_total t
    ((h.trim (a A.realizes_pick).funded).comp (right (split A B)))
  refine ⟨(m.coprod l).comp (split A B).toLinearMap, ?_, ?_⟩
  · intro ρ r
    exact Flat.series _ _ _ _ (split_realizes A B r) h
      (a (fun i j ↦ r (.inl i) (.inl j))) (b (fun i j ↦ r (.inr i) (.inr j)))
  · simp [left]

variable {I : Type} [Finite I] (a : I → Frame)

def cable (m : ∀ i, Dial (a i).C) : Dial (Frame.parallel a).C :=
  ∑ᶠ i, Dial.wire (@Sigma.mk _ (fun i ↦ (a i).C) i) (m i)

lemma cable_apply (m : ∀ i, Dial (a i).C) (x) :
    cable a m x = ∑ᶠ i, m i (x ∘ @Sigma.mk _ (fun i ↦ (a i).C) i) := by
  cases nonempty_fintype I
  simp only [cable, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Dial.wire_apply]

lemma span_parallel {C : ∀ i, Vars (a i) → ℝ} {m : ∀ i, Dial (a i).C}
    (h : ∀ i, Span (a i) (C i) (m i)) :
    Span (Frame.parallel a)
      (fun x ↦ ∑ᶠ i, C i (x ∘ @Sigma.mk _ (fun i ↦ (a i).C) i)) (cable a m) := by
  cases nonempty_fintype I
  intro ρ r
  have real i : (a i).Realizes (ρ ∘ @Sigma.mk _ (fun i ↦ (a i).C) i) :=
    fun _ _ hi ↦ r _ _ (.earlier i hi)
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [cable_apply, finsum_eq_sum_of_fintype]
    exact Finset.sum_le_sum (fun i _ ↦ (h i (real i)).lower _)
  · simp only [cable_apply, finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib]
    apply tendsto_finsetSum _ (fun i _ ↦ ?_)
    exact tendsto_map'_iff.mpr (tendsto_map'_iff.mp
      ((h i (real i)).run (x ∘ @Sigma.mk _ (fun i ↦ (a i).C) i)))

end Strip

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

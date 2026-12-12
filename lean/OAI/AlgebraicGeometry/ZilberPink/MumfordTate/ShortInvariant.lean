module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Detector
import all OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.SpanningFamily

/-! # Fixed columns -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

variable {I : Type} {A : Type} [CommRing A] [Algebra ℚ A]

lemma cast_integral (v : I → ℤ) :
    algebraMap ℚ A ∘ Int.cast ∘ v = Int.cast ∘ v :=
  funext fun _ => map_intCast ..

omit [Algebra ℚ A] in
lemma cast_zsmul (v : I → ℤ) (m : ℤ) :
    (Int.cast ∘ (m • v)) = m • (Int.cast ∘ v : I → A) := by
  ext; simp

variable {n : Type} [DecidableEq n] [Fintype n] {G : Subgroup (GL n ℂ)}
variable {e : TensorExpr} {v : e.idx n → ℤ}

lemma Cuts.keeps (c : Cuts G e v) : FixesTensor G e v :=
  fun g => (c.mem_iff g).mp

lemma FixesTensor.scheme (h : FixesTensor G e v) {g : GL n A} (hg : g ∈ modelPoints ℚ G A) :
    (e.eval g).val *ᵥ (Int.cast ∘ v) = Int.cast ∘ v := by
  rw [← cast_integral]
  exact GeometricPeriods.tensor_test _ (by rwa [cast_integral]) ⟨_,hg⟩

lemma Cuts.zsmul (c : Cuts G e v) {m : ℤ} (hm : m ≠ 0) : Cuts G e (m • v) where
  mem_iff g := by
    rw [c.mem_iff, cast_zsmul, mulVec_smul, smul_right_inj hm]
  scheme g := by
    rw [c.scheme, cast_zsmul, mulVec_smul, ← Int.cast_smul_eq_zsmul ℚ,
        ← Int.cast_smul_eq_zsmul ℚ, smul_right_inj (Int.cast_ne_zero.mpr hm)]

lemma keeps_zero : FixesTensor G e 0 := by
  intro _ _
  simp [Function.comp_def]
  exact mulVec_zero _

lemma spans_rat (S : Submodule ℚ (e.idx n → ℚ))
    (h : ∀ v, FixesTensor G e v → Int.cast ∘ v ∈ S)
    (x) (fix : ∀ g ∈ G, (e.eval g).val *ᵥ (algebraMap ℚ ℂ ∘ x) = algebraMap ℚ ℂ ∘ x) :
    x ∈ S := by
  -- cf. OAI.NumberTheory.Transcendence.MumfordTate.B.exists_denom
  obtain ⟨m,hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose v hv using hm
  have e : Int.cast ∘ v = m.val • x := funext hv
  have k : FixesTensor G _ v := by
    intro g hg
    have e₂ : Int.cast ∘ v = m.val • (algebraMap ℚ ℂ ∘ x) := by
      rw [← cast_integral, e]
      exact funext fun _ => map_zsmul ..
    rw [e₂, mulVec_smul, fix _ hg]
  have y := h _ k
  rw [e, ← Int.cast_smul_eq_zsmul ℚ] at y
  exact (S.smul_mem_iff (Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero m))).mp y

lemma harvest {J : Type} [Fintype I] [Fintype J] (le : Fintype.card I ≤ Fintype.card J)
    {s : Set (I → ℚ)} (ne : s.Nonempty) :
    ∃ f : J → (I → ℚ), (∀ j, f j ∈ s) ∧
      Submodule.span ℚ s ≤ Submodule.span ℚ (Set.range f) := by
  classical
  obtain ⟨t,sub,card,e,-⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℚ s
  obtain ⟨i⟩ : Nonempty (t ↪ J) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe, card]
    apply le_trans (Submodule.finrank_le _)
    simpa using le)
  let f : J → s := Function.extend i (fun x => ⟨x, sub x.property⟩) (fun _ => ⟨_, ne.choose_spec⟩)
  refine ⟨_,fun j => (f j).property, ?_⟩
  rw [← e]
  apply Submodule.span_mono
  intro x hx
  refine ⟨i ⟨x,hx⟩, ?_⟩
  simp [f, i.injective.extend_apply]

lemma exists_short (G : Subgroup (GL n ℂ)) (e : TensorExpr) :
    ∃ H : ℝ, 0 ≤ H ∧ Short G e H := by
  let s : Set (e.idx n → ℚ) := {y | ∃ v, FixesTensor G e v ∧ Int.cast ∘ v = y}
  obtain ⟨f,hf,h⟩ := harvest le_rfl (show s.Nonempty from ⟨_,_,keeps_zero,rfl⟩)
  choose v k eq using hf
  refine ⟨‖v‖, norm_nonneg _,fun w kw =>
    Submodule.span_mono ?_ (h (Submodule.subset_span ⟨_,kw,rfl⟩))⟩
  rintro _ ⟨j,rfl⟩
  exact ⟨_,k j,norm_le_pi_norm _ _,eq j⟩

lemma HasDetector.exists_detector {i : FI} {X : AffineSystem i} (h : HasDetector X e) (s : X.H.Mark) :
    ∃ v, TensorDetector (X.V.fiber s).mt e v :=
  let ⟨_,pos,k⟩ := exists_short (X.V.fiber s).mt e
  let ⟨_,c,_⟩ := h s _ pos k
  ⟨_,c⟩

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate

module

public import OAI.NumberTheory.Langlands.Digit.MovesGenerators
public import OAI.NumberTheory.Langlands.Digit.GenOn
import OAI.NumberTheory.Langlands.Study.StudyWittModule

/-! # Generated families are presentable -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Digit

open Set BLine Real

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {D E : Type} [AddCommGroup D] [AddCommGroup E]
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {h k : ℝ}

variable {U : Tilt p (Cp p) → DShell p D}

theorem GenOn.exists_generators (hU : GenOn S V U) :
    ∃ (ι : Type) (_ : Finite ι) (a : ℝ → K → ι → DA p D),
      StepOn a (slit p) ∧
      (∀ u ∈ slit p, ∀ i, S.MRegOn V (fun z => a u z i)) ∧
      ∀ z, pt z ∈ V → ∀ u ∈ slit p,
        U z u = Submodule.span A (range (fun i => inc p _ (a u z i))) := by
  classical
  let F := (fun u z => U z u) '' slit p
  have : Finite F := hU.step.finite_image
  have (f : F) : ∃ (ι : Type) (_ : Finite ι) (a : ι → K → DA p D),
      (∀ i, S.MRegOn V (a i)) ∧
      ∀ z, pt z ∈ V → f.val z = Submodule.span A (range (fun i => inc p _ (a i z))) := by
    obtain ⟨u,hu,e⟩ := f.property
    obtain ⟨ι,hι,a,ha,h⟩ := hU.gen u hu
    refine ⟨ι,hι,a,ha,fun z hz => ?_⟩
    rw [← e]
    change U z u = _
    rw [h z hz, Submodule.map_span, ← range_comp]
    rfl
  choose ι hι a ha he using this
  let g (f) (z) (i : Σ t, ι t) := if i.1.val = f then a i.1 i.2 z else 0
  refine ⟨_, inferInstance, _, hU.step.map g, ?_, ?_⟩
  · intro u _ i
    unfold g
    split
    · exact ha _ _
    · exact Study.mRegOn_const 0
  · intro z hz u hu
    let f : F := ⟨_,u,hu,rfl⟩
    refine (he f z hz).trans (le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_))
    · rintro _ ⟨i,rfl⟩
      exact ⟨⟨f,i⟩, by dsimp only [g]; rw [ite_eq_left rfl]⟩
    · rintro _ ⟨⟨t,i⟩,rfl⟩
      by_cases h : t = f
      · subst t
        dsimp only [g]; rw [ite_eq_left rfl]
        exact Submodule.subset_span ⟨i,rfl⟩
      · dsimp only [g]; rw [ite_eq_right (fun h' => h (Subtype.ext h')), map_zero]
        exact zero_mem _

theorem GenOn.showsOn [ShellAPI] [Finite D] [PPower p D] (hU : GenOn S V U)
    (hb : ∀ z, pt z ∈ V → BetweenOn h k (U z) (-logP p) 0)
    (hh : h ≤ 0) (hk : 0 ≤ k) :
    ShowsOn S V U h k := by
  obtain ⟨ι,hι,a,hs,hr,he⟩ := hU.exists_generators
  refine (ShowsOn.columns a hs hr hk ?_).weaken hh le_rfl
  intro z hz u hu
  rw [← he z hz u hu, sup_eq_right.mpr (hb z hz hu).1]

end OAI.NumberTheory.Langlands.Digit

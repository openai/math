module

public import OAI.NumberTheory.Langlands.Arena.Probe
public import OAI.NumberTheory.Langlands.Hyper.Stage

/-!
# Coefficient dga for a graded Banach algebra with degree-two labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Hyper

namespace CGrade

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (g : CGrade V)

lemma from_zero : g.grade.From 0 :=
  fun _ hi _ hx => Homog.zero (g := g) hx (by rw [mem_degrees]; omega)

/-- Dual grading (precompose by scales themselves). -/
def dual : Grade ℂ (V →L[ℂ] ℂ) where
  scale t :=
    { toFun := fun φ => φ.comp (g.scale t)
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  spanning P hom add φ := by
    have e : ∑ i ∈ g.degrees, φ.comp (g.proj i) = φ := by
      ext x; simp [← map_sum,g.decomp]
    rw [← e]
    refine Finset.sum_induction _ P add (hom 0 _ Weight.zero) fun i _ => hom i _ fun t => ?_
    ext x
    change φ (g.proj i (g.scale t x)) = (t:ℂ)^i • φ (g.proj i x)
    induction x using g.induction with
    | homog j x _ _ hx =>
      rw [hx,map_smul,map_smul,hx.proj]
      split
      · subst j; rfl
      · simp
    | add _ _ hx hy => simp [hx,hy,mul_add]

lemma dual_single {i φ} (h : g.dual.Homog i φ) : g.grade.Single i φ.toLinearMap :=
  fun t x => DFunLike.congr_fun (h t) x

lemma dual_apply_proj {i φ} (h : g.dual.Homog i φ) (x) : φ (g.proj i x) = φ x := by
  induction x using g.induction with
  | homog j x _ _ hx =>
    rw [hx.proj]; split
    · rfl
    · next hij => rw [map_zero]; exact ((g.dual_single h).kill hx (Ne.symm hij)).symm
  | add _ _ hx hy => simp [hx,hy]

lemma dual_out {i φ} (h : g.dual.Homog i φ) (hi : i ∉ g.degrees) : φ = 0 := by
  ext x
  rw [← g.dual_apply_proj h,g.proj_out hi]
  simp

end CGrade

open CategoryTheory

/-- Degree-two labeling. -/
structure Palette (A : Arena) (L : Type) [AddCommGroup L] [Module ℂ L] where
  σ : A.gr.piece 2 →ₗ[ℂ] L

namespace Arena

variable (A : Arena)

abbrev Tests := A →L[ℂ] ℂ
abbrev testGr := A.gr.dual.raise 1
abbrev labelGr := A.gradQ.grade.raise 1

lemma testGr_scale (t φ) :
    A.testGr.scale t φ = (t:ℂ) ^ (1:ℤ) • φ.comp (A.gr.scale t) := rfl

lemma test_homog {i φ} : A.testGr.Homog i φ ↔ A.gr.dual.Homog (i-1) φ :=
  Grade.homog_raise ..

lemma label_homog {i q} : A.labelGr.Homog i q ↔ A.gradQ.Homog (i-1) q :=
  Grade.homog_raise ..

lemma label_from : A.labelGr.From 1 :=
  fun _ hi _ hx => A.gradQ.from_zero (by omega) (A.label_homog.mp hx)

lemma test_from : A.testGr.From 1 :=
  fun _ hi _ hx => A.gr.dual_out (A.test_homog.mp hx) (by rw [CGrade.mem_degrees]; omega)

lemma test_limited {V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : A.Tests →ₗ[ℂ] V) : A.testGr.Limited v := by
  refine ⟨Finset.Icc 1 (A.gr.height+1), fun i hi φ h => ?_⟩
  rw [Finset.mem_Icc] at hi
  rw [A.gr.dual_out (A.test_homog.mp h) (by rw [CGrade.mem_degrees]; omega), map_zero]

/-- Extension differential. -/
def relation : Attach A.signed.dga A.labelGr where
  d := -A.mu.toLinearMap
  degree := Grade.degree_of_homog fun i q h t => by
    have hm := A.homog_mu (A.label_homog.mp h)
    rw [show 2+(i-1) = i+1 by omega] at hm
    change A.gr.scale t (-A.mu q) = _
    rw [map_neg,hm,← smul_neg]; rfl
  closed _ := rfl

lemma relation_d (q) : A.relation.d q = -A.mu q := rfl

end Arena

namespace Palette

open Hyper CategoryTheory

variable {A : Arena} {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
  {L : Type} [AddCommGroup L] [Module ℂ L]
  (P : Palette A L) (T : Trial ℂ C L)

abbrev family : Family ℂ A.Q A.Tests L where
  gr := A.labelGr
  args := A.testGr
  b := A.probe.toLinearMap₁₂.flip.compr₂ P.σ
  balance t q φ := by
    change P.σ (A.probe φ ((t:ℂ)^(1:ℤ) • A.gradQ.scale t q)) =
      P.σ (A.probe (A.testGr.scale t φ) q)
    rw [map_smul,A.probe_scale,A.testGr_scale,map_smul A.probe]; rfl

abbrev slot : P.family.Slot 1 where
  t := { toFun := (· 1), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  single t φ := by
    change (A.testGr.scale t φ) 1 = _
    rw [A.testGr_scale, smul_apply, ContinuousLinearMap.comp_apply,A.scale_one]; rfl

lemma b_simple (x φ) : P.family.b (A.simpleQ x) φ = P.slot.t φ • P.σ x := by
  change P.σ (A.probe φ _) = _
  rw [A.probe_simpleQ,map_smul]; rfl

abbrev generators := P.family.gens T

lemma generators_from (X) : ((P.generators T).gr X).From 1 := by
  intro i hi x hx
  obtain ⟨hq,hv⟩ := (P.family.packet_homog T).mp hx
  apply P.family.packets_ext
  · rw [A.label_from hi hq,map_zero]
  intro φ
  induction φ using A.testGr.induction with
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]
  | homog j φ h =>
    by_cases e : j = i
    · subst j; rw [A.test_from hi h,map_zero,map_zero]
    · rw [hv.kill h e,map_zero]; rfl

/-- Hypotheses for the RingH computation with model map `p`. -/
structure Input (J : GrothendieckTopology C) (W : Submodule ℂ L)
    {R : Arena} (p : A.Hom R) : Prop where
  good : T.Good J
  detected : T.Detected J W
  solve : Nonempty (T.Solve W)
  augmented : Nonempty R.Augmentation
  presents : Nonempty (Arena.Presentation p)
  sep : PTensor.Separates ℂ R
  weight_zero (x) : P.σ x ∈ W ↔ p x.val = 0

/-- Coefficient dga (presheaves before sheafification). -/
def stage := (P.slot.stage T A.relation).toCanvas

def gen (X) : P.family.packets T X →ₗ[ℂ] (P.stage T).V.obj X :=
  (P.slot.stage T A.relation).gen X

variable {T}

lemma base_eq : (P.stage T).base J = (P.stage T).sections.cls J := by
  exact P.slot.stage_base _

lemma mark_apply (g : T.Good J) (l) :
    (P.stage T).mark g l = RingH.ofH (H.post (P.stage T).entry (g.boundary l).val) := by
  exact P.slot.stage_mark _ _ _

lemma homog_mark (g : T.Good J) (l) :
    ((P.stage T).ambient J).Homog 2 ((P.stage T).mark g l) := by
  exact P.slot.stage_homog_mark _ _ _

lemma mark_sigma (g : T.Good J) (x) :
    (P.stage T).mark g (P.σ x) = (P.stage T).base J x.val := by
  have hm := P.slot.stage_mark_eq A.relation g (P.b_simple x)
    (A.label_homog.mpr (A.simpleQ_homog x))
  rw [A.relation_d,A.mu_simpleQ,map_neg,neg_neg] at hm
  exact hm

end Palette
end OAI.NumberTheory.Langlands

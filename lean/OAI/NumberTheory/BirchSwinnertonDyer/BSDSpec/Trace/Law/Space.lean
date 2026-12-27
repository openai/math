module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law.LawTests
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr.Fourier
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Topology of the tuple space; Stone–Weierstrass
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law

open MeasureTheory TopologicalSpace
open scoped ComplexConjugate

variable {I D : Type} [Group D]

@[simp] lemma cl_out (C : Classes D) : cl C.out = C := by
  cases C with | mk c =>
  exact congrArg Classes.mk (Quotient.out_eq c)

instance : DiscreteTopology (Classes D) := ⟨rfl⟩
instance : BorelSpace (Classes D) := ⟨rfl⟩

instance [Finite D] : Finite (Classes D) :=
  Finite.of_surjective cl (fun C => ⟨C.out, cl_out C⟩)

lemma cl_eq_cl {g h : D} : cl g = cl h ↔ IsConj g h := by
  simp only [cl, Classes.mk.injEq, ConjClasses.mk_eq_mk_iff_isConj]

@[simp] lemma cl_one_inj {g : D} : cl g = cl 1 ↔ g = 1 := by simp [cl_eq_cl]

@[simp] lemma cl_conj (x g : D) : cl (x * g * x⁻¹) = cl g :=
  (cl_eq_cl.mpr (isConj_iff.mpr ⟨x, rfl⟩)).symm

lemma char_of_cl (τ : Rho D) {g h : D} (hgh : cl g = cl h) : τ.char g = τ.char h := by
  obtain ⟨x,rfl⟩ := isConj_iff.mp (cl_eq_cl.mp hgh)
  exact (τ.ρ.char_conj g x).symm

@[simp] lemma char_out (τ : Rho D) (g : D) : τ.char (cl g).out = τ.char g :=
  char_of_cl τ (cl_out _)

open BSD.Common in
lemma char_span [Finite D] (b : Classes D → ℂ) :
    b ∈ Submodule.span ℂ {f | ∃ τ : Rho D, f = τ.char ∘ Classes.out} := by
  have : b = ∑ r : Irr D, (r.coeff (b ∘ cl)) • (r.char ∘ Classes.out) := by
    funext C
    symm
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rw [Irr.central_inversion (by simp)]
    simp
  rw [this]
  refine Submodule.sum_mem _ fun r _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨Rho.of r.rep, congrArg (· ∘ Classes.out) r.character_rep.symm⟩

lemma cl_eq_of_char [Finite D] {g h : D} (he : ∀ τ : Rho D, τ.char g = τ.char h) :
    cl g = cl h := by
  classical
  suffices ∀ b : Classes D → ℂ, b (cl g) = b (cl h) by
    by_contra hne
    simpa [hne] using this (fun C => if C = cl h then 1 else 0)
  intro b
  induction char_span b using Submodule.span_induction with
  | mem _ hf =>
    obtain ⟨τ,rfl⟩ := hf
    simp [he]
  | zero => rfl
  | add => simp_all
  | smul => simp_all

instance (d : ℕ) : CompactSpace (Spectra d) := by
  let f : (Fin d → Metric.sphere (0 : ℂ) 1) → Spectra d := fun a =>
    let s := Finset.univ.val.map (fun i => (a i).val)
    ⟨s.esymm, s, by simp [s], by
      intro z hz
      obtain ⟨i,-,rfl⟩ := Multiset.mem_map.mp hz
      simp, fun _ => rfl⟩
  refine Function.Surjective.compactSpace (f := f) ?_ ?_
  · refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    simp only [Finset.esymm_map_val]
    fun_prop
  · rintro ⟨a,s,hd,hz,ha⟩
    induction s using Quotient.inductionOn with | _ l =>
    change l.length = d at hd
    subst d
    refine ⟨fun i => ⟨l.get i, by simpa using hz _ (l.get_mem i)⟩, Subtype.ext ?_⟩
    change (Finset.univ.val.map l.get).esymm = a
    change (↑((List.finRange l.length).map l.get) : Multiset ℂ).esymm = a
    rw [← List.ofFn_eq_map, List.ofFn_get]
    exact (funext ha).symm

variable {d : I → ℕ}

lemma Letter.continuous (a : Letter I) :
    Continuous (a.eval : Space d D → ℂ) := by
  unfold eval
  have hc : Continuous fun y : Space d D => (y.1 a.i).val a.k :=
    (continuous_apply _).comp (((continuous_apply _).comp continuous_fst).subtype_val)
  by_cases h : a.conjugate
  · simpa [h] using hc.star
  · simpa [h]

@[simp] lemma eval_nil (y : Space d D) : eval [] y = 1 := rfl

@[simp] lemma eval_cons (a : Letter I) (l : List (Letter I)) (y : Space d D) :
    eval (a :: l) y = a.eval y * eval l y := rfl

@[simp] lemma eval_append (l m : List (Letter I)) (y : Space d D) :
    eval (l ++ m) y = eval l y * eval m y := by simp [eval]

private lemma eval_conj (l : List (Letter I)) :
    ∃ m, ∀ y : Space d D, conj (eval l y) = eval m y := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons a l ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨{ a with conjugate := !a.conjugate } :: m, fun y => ?_⟩
    cases h : a.conjugate <;> simp [hm, Letter.eval, h]

lemma continuous_eval (l : List (Letter I)) :
    Continuous (eval l : Space d D → ℂ) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact a.continuous.mul ih

def termC (d : I → ℕ) (l : List (Letter I)) (τ : Rho D) : C(Space d D, ℂ) where
  toFun := term l τ
  continuous_toFun := (continuous_eval _).mul
    ((continuous_of_discreteTopology (f := τ.char ∘ Classes.out)).comp continuous_snd)

lemma tests_eq_span [Finite D] :
    tests d D = Submodule.span ℂ {f | ∃ l τ, f = term l τ} := by
  apply le_antisymm
  · rw [tests, Submodule.span_le]
    rintro - ⟨l,b,rfl⟩
    let A := Submodule.span ℂ {f : Space d D → ℂ | ∃ l τ, f = term l τ}
    let L : (Classes D → ℂ) →ₗ[ℂ] Space d D → ℂ :=
      { toFun b y := eval l y * b y.2
        map_add' := by intros; funext; simp [mul_add]
        map_smul' := by intros; funext; simp [mul_left_comm] }
    change b ∈ A.comap L
    refine (Submodule.span_le.mpr ?_) (char_span b)
    rintro - ⟨τ,rfl⟩
    change term l τ ∈ A
    exact Submodule.subset_span ⟨l, τ, rfl⟩
  · apply Submodule.span_mono
    rintro - ⟨l,τ,rfl⟩
    exact ⟨l, τ.char ∘ Classes.out, rfl⟩

lemma mul_tests {f g : Space d D → ℂ} (hf : f ∈ tests d D) (hg : g ∈ tests d D) :
    f * g ∈ tests d D := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem _ _ hf hg =>
    obtain ⟨l,b,rfl⟩ := hf
    obtain ⟨m,c,rfl⟩ := hg
    apply Submodule.subset_span
    exact ⟨l ++ m, b * c, by ext y; simp; ring⟩
  | zero_left | zero_right => simp
  | add_left => rw [add_mul]; exact add_mem ‹_› ‹_›
  | add_right => rw [mul_add]; exact add_mem ‹_› ‹_›
  | smul_left => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ‹_›
  | smul_right => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ‹_›

lemma star_tests {f : Space d D → ℂ} (hf : f ∈ tests d D) :
    star f ∈ tests d D := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,b,rfl⟩ := h
    obtain ⟨m,hm⟩ := eval_conj (d := d) (D := D) l
    exact Submodule.subset_span ⟨m, star b, by ext; simp [hm]⟩
  | zero => simp
  | add => rw [star_add]; exact add_mem ‹_› ‹_›
  | smul => rw [star_smul]; exact Submodule.smul_mem _ _ ‹_›

private def testAlg (d : I → ℕ) (D : Type) [Group D] :
    StarSubalgebra ℂ C(Space d D, ℂ) where
  carrier := {f | ⇑f ∈ tests d D}
  add_mem' := Submodule.add_mem (tests d D)
  mul_mem' := mul_tests
  star_mem' := star_tests
  algebraMap_mem' r := by
    change (fun _ => r) ∈ tests d D
    exact Submodule.subset_span ⟨[], fun _ => r, by simp⟩

private lemma dense_alg [Finite D] : Dense (testAlg d D : Set C(Space d D, ℂ)) := by
  classical
  have sep : (testAlg d D).SeparatesPoints := by
    intro x y hne
    by_contra! h
    have key (f : Space d D → ℂ) (hc : Continuous f)
        (hf : f ∈ tests d D) : f x = f y :=
      h _ ⟨⟨f,hc⟩,hf,rfl⟩
    apply hne
    apply Prod.ext
    · funext i
      apply Subtype.ext
      funext k
      let a : Letter I := ⟨i,k,false⟩
      exact key _ a.continuous
        (Submodule.subset_span ⟨[a], fun _ => 1, by simp⟩)
    · let b (c : Classes D) : ℂ := if c = y.2 then 1 else 0
      simpa [b] using key _ ((continuous_of_discreteTopology (f := b)).comp continuous_snd)
        (Submodule.subset_span ⟨[], b, by ext; simp⟩)
  intro f
  change f ∈ (testAlg d D).topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ sep]
  trivial

lemma dense_terms [Finite D] :
    Dense ((Submodule.span ℂ {f : C(Space d D, ℂ) | ∃ l τ, f = termC d l τ}) :
      Set C(Space d D, ℂ)) := by
  set A : Submodule ℂ C(Space d D, ℂ) := Submodule.span _ _
  let L := (ContinuousMap.coeFnLinearMap ℂ : C(Space d D,ℂ) →ₗ[ℂ] _)
  have h : tests d D ≤ A.map L := by
    rw [tests_eq_span, Submodule.span_le]
    rintro - ⟨l,τ,rfl⟩
    exact ⟨termC d l τ, Submodule.subset_span ⟨_, _, rfl⟩, rfl⟩
  apply dense_alg.mono
  intro f hf
  obtain ⟨g,hg,he⟩ := h (show ⇑f ∈ _ from hf)
  rwa [← show g = f from DFunLike.coe_injective he]

variable {K : Type} [Field K] [NumberField K]
  {F : Frame K} {w : I → ℕ}
  {x : F.V → Space d D} {μ : Measure (Space d D)}

lemma budgeted_mono : Monotone (budgeted F w x μ) := by
  intro z z' h
  apply Submodule.span_mono
  rintro - ⟨l,τ,E,hE,hz,rfl⟩
  exact ⟨l,τ,E,hE,hz.trans h,rfl⟩

lemma charge_nonneg (l : List (Letter I)) (τ : Rho D) (E' : IntermediateField ℚ ℂ) :
    0 ≤ charge K w μ l τ E' := by
  unfold charge
  positivity

lemma covers [Finite D] (h : ∀ l τ, ∃ E', Admissible F w x l τ E')
    (f : Space d D → ℂ) (hf : f ∈ tests d D) :
    ∃ Z ≥ 0, f ∈ budgeted F w x μ Z := by
  rw [tests_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem _ hf =>
    obtain ⟨l,τ,rfl⟩ := hf
    obtain ⟨E',hE⟩ := h l τ
    exact ⟨_, charge_nonneg _ _ _, Submodule.subset_span ⟨l,τ,E',hE,le_rfl,rfl⟩⟩
  | zero => exact ⟨_,le_rfl,zero_mem _⟩
  | add _ _ _ _ i j =>
    obtain ⟨a,ha,fa⟩ := i
    obtain ⟨b,-,gb⟩ := j
    exact ⟨_, le_max_of_le_left ha, add_mem (budgeted_mono (le_max_left a b) fa)
      (budgeted_mono (le_max_right _ _) gb)⟩
  | smul _ _ _ i =>
    exact i.imp fun _ ⟨h,g⟩ => ⟨h, Submodule.smul_mem _ _ g⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law

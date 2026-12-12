module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingGlobalCurrent
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingResidueTest

/-!
# Current test with decay at the ends
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairing
open Topology Filter Complex
open scoped ContDiff ComplexConjugate

open Matrix FiberVariation Set
variable {n Y : Type} [DecidableEq n] [Fintype n] {C : FiberVariation n Y}

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

lemma tendsto_h (B : Pairing n) {f g : Y → n → ℂ} {l : Filter Y}
    (hf : Tendsto f l (𝓝 0)) (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun x => B.h (f x) (g x)) l (𝓝 0) := by
  have hc : Continuous (fun a : (n → ℂ) × _ => B.h a.1 a.2) :=
    (B.model.form.continuous.comp continuous_fst).clm_apply continuous_snd
  simpa [Function.comp_def] using (hc.tendsto (0, 0)).comp (hf.prodMk_nhds hg)

variable {s : ℂ →L[ℝ] ℝ}

lemma Cold.quiet {c j γ β} (hk : Cold C c j γ β) (p : ℤ) {φ W : ℂ → ℂ}
    (hs : ∀ x, ContDiffAt ℝ ∞ φ (C.z x))
    (hp : ∀ x, s (φ (C.z x)) =
      s (C.B.h (low C.B p (C.F x) (γ x)) (low C.B p (C.F x) (γ x))))
    (hw : ∀ x, W (C.z x) = ∂ₚ φ (C.z x) + C.B.h (star (β x)) (γ x)) :
    EmbeddingLaw.Quiet s W c j := by
  obtain ⟨l, hl, hg, hb, hm⟩ := hk
  refine ⟨φ, hl (mem_map.mpr (Eventually.of_forall hs)), ?_, ?_⟩
  · refine Tendsto.mono_left (tendsto_map'_iff.mpr ?_) hl
    have h := (s.continuous.tendsto 0).comp (tendsto_h C.B (hm p) (hm p))
    rw [map_zero] at h
    exact h.congr fun x => (hp x).symm

  · refine Tendsto.mono_left (tendsto_map'_iff.mpr ?_) hl
    have ht := hb.star
    rw [star_zero] at ht
    refine (tendsto_h C.B ht hg).congr fun x => ?_
    simp [hw, star_smul, mul_comm]

namespace FormPair
variable [TopologicalSpace Y] {D : FormPair C} {p : ℤ}

def ReferenceChoice (D : FormPair C) (s : ℂ →L[ℝ] ℝ) (p : ℤ) : Prop :=
  (∀ z : ℂ, star z = z → s z = 0) ∨ D.A.High p ∧ D.R.High (C.w+1-p)

namespace Sound

variable (h : C.Good) (d : D.Sound)
include h d

lemma finite (hk : D.Dry) (c) (hc : c ∉ range C.z) :
    EmbeddingLaw.Quiet s (D.W p) c (𝓝[≠] c) :=
  (hk.near c hc).quiet p (d.φ_smooth h p) (fun x => congrArg _ (d.φ_val h p x))
    (fun x => by rw [FormPair.W, d.ψ_val h]; rfl)

lemma tail_potential (hs : D.ReferenceChoice s p) (x) :
    s (D.φ p (C.z x) + D.corrFn (C.z x)) =
    s (C.B.h (low C.B p (C.F x) (D.res x)) (low C.B p (C.F x) (D.res x))) := by
  rcases hs with ha | ⟨ha, hb⟩
  · rw [d.φ_val h, d.corr_val h, map_add, ha _ star_h, ha _ corr_real, ha _ star_h, add_zero]
  · rw [d.corr_filter h ha hb]

variable {r : ℂ} (hk : D.Dry) (hr : D.R.Pair D.A r)
include hk hr

lemma tail (hs : D.ReferenceChoice s p) :
    EmbeddingLaw.Quiet s (fun z => D.W p z + r/z) 0 (cocompact ℂ) := by
  obtain ⟨g, hg⟩ := hr
  have ho := (local_z h).isOpenMap.isOpen_range
  have hr : range C.z ∈ cocompact ℂ := by simpa using h.finite.isCompact.compl_mem_cocompact
  have hd {z} (hz : z ∈ range C.z) : DifferentiableAt ℂ g z := by
    obtain ⟨x,rfl⟩ := hz
    exact (hg x).differentiableAt
  have q : EmbeddingLaw.Quiet s (∂ₚ g) 0 (cocompact ℂ) := by
    apply EmbeddingLaw.Quiet.holo
    · filter_upwards [hr] with z hz
      exact ((analyticAt_iff_eventually_differentiableAt.mpr
        (eventually_of_mem (ho.mem_nhds hz) fun _ => hd)).contDiffAt).restrict_scalars ℝ
    · exact eventually_of_mem hr fun _ => hd
  let W z := D.W p z + r/z - ∂ₚ g z
  have q' : EmbeddingLaw.Quiet s W 0 (cocompact ℂ) := by
    refine hk.far.quiet p (fun x => (d.φ_smooth h p x).add (d.corr_smooth h x))
      (d.tail_potential h hs) (fun x => ?_)
    unfold W
    rw [FormPair.W, d.ψ_shift h, dp_deriv (hg x), dd_add _
      ((d.φ_smooth h p x).differentiableAt (by simp)) ((d.corr_smooth h x).differentiableAt (by simp))]
    ring
  simpa [W] using q'.add q

lemma score (hs : D.ReferenceChoice s p) (hp : ∀ x, 0 ≤ s (∂ₘ (D.W p) (C.z x))) (hr' : 0 ≤ s r) :
    s r = 0 ∧ ∀ z ∈ range C.z, s (∂ₘ (D.W p) z) = 0 :=
  EmbeddingLaw.score h.finite (by rintro _ ⟨x,rfl⟩; exact d.W_smooth h p x)
    (d.finite h hk) (d.tail h hk hr hs) (by rintro _ ⟨x,rfl⟩; exact hp x) hr'

lemma residue_real : r.im = 0 := by
  have e (s : ℂ →L[ℝ] ℝ) (hs : ∀ z : ℂ, z.im = 0 → s z = 0) (hr' : 0 ≤ s r) : s r = 0 :=
    (d.score h hk hr (p := 0) (s := s) (.inl (fun z hz => hs z (conj_eq_iff_im.mp hz)))
      (fun x => (hs _ (d.real h 0 x)).ge) hr').1
  rcases le_total 0 r.im with hn|hn
  · exact e imCLM (fun z hz => hz) hn
  · exact neg_eq_zero.mp (e (-imCLM) (fun z hz => neg_eq_zero.mpr hz) (neg_nonneg.mpr hn))

lemma primitive (ha : D.A.High p) (hb : D.R.High (C.w+1-p))
    (hn : (-1:ℝ)^p * r.re ≤ 0) : D.A.Prim (D.H p) := by
  let s := -(((-1:ℝ)^p) • reCLM)
  have hp x : 0 ≤ s (∂ₘ (D.W p) (C.z x)) := by
    obtain ⟨y, hy, -⟩ := branch h x
    exact (d.sign h ha hb hy).1
  have e := (d.score h hk hr (.inr ⟨ha, hb⟩) hp (show 0 ≤ s r from neg_nonneg.mpr hn)).2
  exact ⟨d.high_agrees h p, fun {y z} hy => (d.sign h ha hb hy).2
    (e z ⟨y z, hy.2.self_of_nhds⟩)⟩

end Sound
end FormPair

def blank (C : FiberVariation n Y) : C.Wave := ⟨0, 0, 0⟩

def soft (A : C.Wave) (γ : Y → n → ℂ) : FormPair C := ⟨A, blank C, γ⟩

lemma blank_high (p : ℤ) : (blank C).High p := fun _ => ⟨zero_mem _, zero_mem _⟩

lemma blank_pair (A : C.Wave) : (blank C).Pair A 0 := by
  refine ⟨fun _ => 0, fun y => ?_⟩
  simp [blank, Wave.differential, hasDerivAt_const]

lemma blank_logs : (blank C).Logs := by
  intro c _
  refine ⟨0, ?_⟩
  simp [blank]

variable [TopologicalSpace Y]

lemma blank_tuned : (blank C).Tuned where
  agrees := by intro x y _; simp [blank]
  agrees_f := by intro x y _; simp [blank]
  hol _ := differentiableAt_const _
  derivative _ := hasDerivAt_const _ _
  moderate := ⟨0, 0, by simp [blank]⟩
  remainder := ⟨0, by simp [blank]⟩

lemma sound_soft {A : C.Wave} (ha : A.Tuned) {γ} (hg : A.Prim γ) : (soft A γ).Sound where
  left := ha
  right := blank_tuned
  agrees := hg.agrees
  d hy := by
    have d := (hg.derivative hy).hasFDerivAt.restrictScalars ℝ
    exact ⟨d.differentiableAt, by simp [soft, blank, d.fderiv]⟩

variable (h : C.Good) (k : Bounds C)
include h k

lemma strict {A : C.Wave} {γ} {p : ℤ}
    (ha : A.Tuned) (hf : A.High p) (hg : A.Prim γ) (hb : C.Bounded γ) (x) :
    γ x ∈ C.F x p := by
  let D := soft A γ
  have d : D.Sound := sound_soft ha hg
  have m : A.Prim (D.H p) :=
    d.primitive h (k.short d hb rfl) (blank_pair A) hf (blank_high _) (by simp)
  have eq : γ x = D.H p x := by
    apply sub_eq_zero.mp
    refine k.rigid (agree_sub hg.agrees m.agrees) (fun y z hy => ?_) x
    have := (hg.derivative hy).sub (m.derivative hy)
    rw [sub_self] at this
    exact this
  rw [eq]
  exact high_mem (h.anti x).1

lemma signature {A R : C.Wave} {r} (hc : C.Clean)
    (ha : A.Tuned) (la : A.Logs) (hb : R.Tuned) (lb : R.Logs)
    (hg : A.Conjugate R) (hr : R.Pair A r) :
    r.im = 0 ∧ (∀ p : ℤ, A.High p → R.High (C.w+1-p) → ¬ A.Exact →
      0 < (-1:ℝ)^p * r.re) := by
  obtain ⟨γ, ag, dg⟩ := hg
  let D : FormPair C := ⟨A, R, γ⟩
  have d : D.Sound := ⟨ha, hb, ag, fun hy => dg _ _ hy⟩
  have hk := k.clean d hc la lb
  exact ⟨d.residue_real h hk hr, fun p a b ne =>
    lt_of_not_ge (fun hn => ne ⟨_, d.primitive h hk hr a b hn⟩)⟩

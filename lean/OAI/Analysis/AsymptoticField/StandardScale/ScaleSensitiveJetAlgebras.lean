module

public import OAI.Analysis.AsymptoticField.StandardScale.Basic
public import OAI.Analysis.AsymptoticField.JetScale
public import OAI.Analysis.AsymptoticField.Derivative
public import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Two scale-sensitive jet algebras

`VJet v P f x A` is analogous to `JetBound`, with the bound taken modulo constant
(`v = .arch`) or polylogarithmic (`v = .poly`) factors. We adapt the API accordingly;
operations combining different costs, such as addition, usually expect inputs weakened
to the same cost.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace StandardScale
open Set Filter

variable [Scale]
variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [ModelNorm X (fun _ => X₀)]
variable {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Y (fun _ => Y₀)] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [ModelNorm Y (fun _ => Y₀)]
variable {Z Z₀ : Type} [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
  [Model Z (fun _ => Z₀)] [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  [ModelNorm Z (fun _ => Z₀)]

open scoped Topology FastNormed FastCol FastAv

-- Uniform model hypotheses

variable {ι : Type} [Fintype ι] {E E₀ : ι → Type}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝓡 (E i)]
  [∀ i, Model (E i) (fun _ => E₀ i)]
  [∀ i, NormedAddCommGroup (E₀ i)] [∀ i, NormedSpace ℝ (E₀ i)]
  [∀ i, ModelNorm (E i) (fun _ => E₀ i)]

variable {v : VScale} {A B : 𝓡}

namespace VScale

theorem add_ball (v : VScale) :
    ∀ x ∈ v.ball A, ∀ y ∈ v.ball A, (x : X) + y ∈ v.ball A :=
  fun _ hx _ hy => le.cadd hx hy

theorem neg_ball (v : VScale) : ∀ x ∈ v.ball A, -(x : X) ∈ v.ball A := by
  intro x hx
  rw [mem_ball, cmag_neg]; exact hx

theorem sub_ball (v : VScale) :
    ∀ x ∈ v.ball A, ∀ y ∈ v.ball A, (x : X) - y ∈ v.ball A := by
  intro x hx y hy
  rw [sub_eq_add_neg]
  exact v.add_ball _ hx _ (v.neg_ball _ hy)

theorem into_ball (v : VScale) (A : 𝓡) (x : X) (hx : cmag x ≤ 1) : A • x ∈ v.ball A := by
  have h := (v.refl A).smul (v.of_le (cmag_nonneg _) hx)
  rw [mul_one] at h
  exact h

end VScale

variable {P P' : Set X} {x : X} {Q : Set Y} {f g : X → Y}

/-! ## Basic API -/

section

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀]

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem VJet.eval (hf : VJet v P f x A) : v.le (cmag (f x)) A :=
  hf.bound [] (by simp)

theorem VJet.scalar {f : X → 𝓡} (hf : VJet v P f x A) : v.le (f x) A :=
  VScale.scalar.mp hf.eval

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem VJet.mono (hf : VJet v P f x A) (h : v.le A B) : VJet v P f x B :=
  ⟨hf.reg, fun _ hs => (hf.bound _ hs).trans h⟩

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem VJet.mono_set (hf : VJet v P f x A) (h : P' ⊆ P) : VJet v P' f x A :=
  ⟨hf.reg, fun _ hs => hf.bound _ fun _ hv => h (hs _ hv)⟩

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem VJet.promote (hf : VJet .arch P f x A) (v : VScale) : VJet v P f x A :=
  ⟨hf.reg, fun _ hs => v.of_arch (hf.bound _ hs)⟩

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem VJet.poly (hf : VJet .arch P f x A) : VJet .poly P f x A := hf.promote _

theorem VJet.cjet (hf : VJet v P f x A) : JetBound P f x ‖A‖ :=
  ⟨hf.reg, fun _ hs => (norm_cmag _).ge.trans (hf.bound _ hs).norm⟩

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem VJet.congr (hf : VJet v P f x A) (h : g =ᶠ[𝓝 x] f) : VJet v P g x A :=
  ⟨hf.reg.congr h, fun _ hs => by rw [cds_congr_nhds h]; exact hf.bound _ hs⟩

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem VJet.map (hf : VJet v P f x A) : PositiveOrderJetBound P f x (v.ball A) :=
  ⟨hf.reg, fun _ hs _ => hf.bound _ hs⟩

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem CJetMap.vjet (hf : PositiveOrderJetBound P f x (v.ball A)) (h : v.le (cmag (f x)) A) :
    VJet v P f x A := by
  refine ⟨hf.reg, fun ds hs => ?_⟩
  by_cases e : ds = []
  · subst ds; exact h
  · exact hf.maps ds hs e

theorem VJet.const {y : Y} (h : v.le (cmag y) A) : VJet v P (fun _ => y) x A :=
  CJetMap.vjet (PositiveOrderJetBound.const (Q := v.ball A) y (v.czero A)) h

theorem VJet.zero : VJet v P (fun _ => (0 : Y)) x A := .const (v.czero _)

theorem VJet.one : VJet v P (fun _ => (1 : 𝓡)) x 1 :=
  .const (VScale.scalar.mpr (v.refl _))

end

theorem VJet.id (hx : v.le (cmag x) A) (h : P ⊆ v.ball A) :
    VJet v P (fun y => y) x A :=
  CJetMap.vjet (PositiveOrderJetBound.id (P' := v.ball A) (v.czero _) h) hx

section

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀]

theorem VJet.comp {g : Y → Z} (hg : VJet v Q g (f x) A) (hf : PositiveOrderJetBound P f x Q) :
    VJet v P (fun y => g (f y)) x A :=
  CJetMap.vjet (hg.map.comp hf v.add_ball) hg.eval

theorem VJet.comp_ball {g : Y → Z} (hg : VJet v (v.ball B) g (f x) A)
    (hf : VJet v P f x B) :
    VJet v P (fun y => g (f y)) x A :=
  hg.comp hf.map

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem VJet.cds (hf : VJet v P f x A) (ds : List X) (hs : ∀ d ∈ ds, d ∈ P) :
    VJet v P (cds univ ds f) x A := by
  refine ⟨hf.reg.cds ds, fun vs hv => ?_⟩
  rw [← cds_append]
  exact hf.bound _ (List.forall_mem_append.mpr ⟨hv, hs⟩)

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem VJet.cd (hf : VJet v P f x A) {d : X} (hd : d ∈ P) :
    VJet v P (dirDerivWithin univ d f) x A :=
  hf.cds [d] (by simpa)

end

/-! ## Linear operations -/

section

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀]

theorem VJet.add (hf : VJet v P f x A) (hg : VJet v P g x A) :
    VJet v P (fun x => f x + g x) x A :=
  CJetMap.vjet (hf.map.add hg.map v.add_ball) (hf.eval.cadd hg.eval)

theorem VJet.neg (hf : VJet v P f x A) :
    VJet v P (fun x => -f x) x A :=
  CJetMap.vjet (hf.map.neg v.neg_ball) (v.neg_ball _ hf.eval)

theorem VJet.sub (hf : VJet v P f x A) (hg : VJet v P g x A) :
    VJet v P (fun x => f x - g x) x A := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem VJet.prod {g : X → Z} (hf : VJet v P f x A) (hg : VJet v P g x A) :
    VJet v P (fun x => (f x, g x)) x A :=
  CJetMap.vjet ((hf.map.prod hg.map).mono fun _ hp => VScale.pair.mpr hp)
    (VScale.pair.mpr ⟨hf.eval, hg.eval⟩)

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] [NormedSpace ℝ Z₀] [ModelNorm Z fun _ => Z₀] in
theorem VJet.clm_regular (hf : VJet v P f x A) (L : Y →L[𝓡] Z) (r : Regular L)
    (h : MapsTo L (v.ball A) (v.ball B)) :
    VJet v P (fun y => L (f y)) x B :=
  CJetMap.vjet (hf.map.clm_regular L r h) (h hf.eval)

theorem VJet.fst {f : X → Y × Z} (hf : VJet v P f x A) :
    VJet v P (fun x => (f x).1) x A :=
  hf.clm_regular (.fst ..) RegularOn.id.fst fun _ hp => (VScale.pair.mp hp).1

theorem VJet.snd {f : X → Y × Z} (hf : VJet v P f x A) :
    VJet v P (fun x => (f x).2) x A :=
  hf.clm_regular (.snd ..) RegularOn.id.snd fun _ hp => (VScale.pair.mp hp).2

theorem VJet.sum {κ : Type} {s : Finset κ} {F : κ → X → Y}
    (h : ∀ i ∈ s, VJet v P (F i) x A) :
    VJet v P (fun y => ∑ i ∈ s, F i y) x A := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction F (VJet v P · x A) (fun _ _ => VJet.add) .zero h

theorem VJet.clm [FiniteDimensional ℝ Y₀] (hf : VJet v P f x A) (L : Y →L[𝓡] Z)
    (h : MapsTo L (v.ball A) (v.ball B)) :
    VJet v P (fun y => L (f y)) x B := by
  have := av_finite Y
  exact hf.clm_regular L (RegularOn.id.clm L) h

theorem VJet.pi {f : X → ∀ i, E i} (h : ∀ i, VJet v P (fun y => f y i) x A) :
    VJet v P (fun y i => f y i) x A :=
  CJetMap.vjet (PositiveOrderJetBound.pi (fun i => (h i).map) |>.mono (fun _ hz => VScale.pi.mpr hz))
    (VScale.pi.mpr fun i => (h i).eval)

theorem VJet.apply {f : X → ∀ i, E i} (hf : VJet v P f x A) (i : ι) :
    VJet v P (fun y => f y i) x A :=
  hf.clm_regular (.proj i) (RegularOn.eval i) fun _ hp => VScale.pi.mp hp i

end

omit [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [ModelNorm Z fun _ => Z₀] in
theorem vJet_fst {S : Set (Y × Z)} {p : Y × Z}
    (hx : p.1 ∈ v.ball A) (h : MapsTo Prod.fst S (v.ball A)) :
    VJet v S Prod.fst p A :=
  CJetMap.vjet (positiveOrderJetBound_fst (Q := v.ball A) (v.czero A) h) hx

omit [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [ModelNorm Z fun _ => Z₀] in
theorem vJet_snd {S : Set (Z × Y)} {p : Z × Y}
    (hx : p.2 ∈ v.ball A) (h : MapsTo Prod.snd S (v.ball A)) :
    VJet v S Prod.snd p A :=
  CJetMap.vjet (positiveOrderJetBound_snd (Q := v.ball A) (v.czero A) h) hx

/-! ## Nonlinear operations -/

-- The scalar multiplication induction, keeping the finer magnitude costs.

section

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀]

private theorem smul_bound {r : X → 𝓡} (hr : VJet v P r x A) (hf : VJet v P f x B)
    (ds : List X) (hs : ∀ d ∈ ds, d ∈ P) :
    v.le (cmag (cds univ ds (fun y => r y • f y) x)) (A * B) := by
  induction ds using List.reverseRecOn generalizing r f with
  | nil => exact hr.scalar.smul hf.eval
  | append_singleton ds d ih =>
    have he : dirDerivWithin univ d (fun y => r y • f y) =ᶠ[𝓝 x]
        fun y => dirDerivWithin univ d r y • f y + r y • dirDerivWithin univ d f y :=
      (hr.reg.eventually.and hf.reg.eventually).mono fun _ h => h.1.cdr.dirDerivWithin_smul h.2.cdr d
    simp only [List.forall_mem_append, List.forall_mem_singleton] at hs
    obtain ⟨hs', hd⟩ := hs
    rw [cds_append, cds_singleton, cds_congr_nhds he,
      ((hr.reg.cd d).smul hf.reg).cdr.cds_add (hr.reg.smul (hf.reg.cd d)).cdr]
    exact (ih (hr.cd hd) hf hs').cadd (ih hr (hf.cd hd) hs')

theorem VJet.smul {r : X → 𝓡} (hr : VJet v P r x A) (hf : VJet v P f x B) :
    VJet v P (fun y => r y • f y) x (A * B) :=
  ⟨hr.reg.smul hf.reg, smul_bound hr hf⟩

theorem VJet.mul {f g : X → 𝓡} (hf : VJet v P f x A) (hg : VJet v P g x B) :
    VJet v P (fun y => f y * g y) x (A * B) :=
  hf.smul hg

theorem VJet.pow {f : X → 𝓡} (hf : VJet v P f x A) (n : ℕ) :
    VJet v P (fun y => f y ^ n) x (A ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .one
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

section
/-! ## Implicit equations -/

variable {W W₀ : Type} [NormedAddCommGroup W] [NormedSpace 𝓡 W]
  [Model W (fun _ => W₀)] [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  [ModelNorm W (fun _ => W₀)]

/-- Lift an implicit jet bound from an inverse linear estimate.

`p` collects already-controlled parameters. Suppose both `g` on input steps
and `g (p, f)` on base steps are controlled by `A` in positive orders.
Assume the linearization of `g` with respect to the unknown has a converse
estimate at the point in question. This controls all positive order derivatives
of `f`. -/
theorem implicit_vjet_map {R : Set W} {p : X → W} {g : W × Y → Z}
    (hf : RegularAt f x) (hp : PositiveOrderJetBound P p x R)
    (hg : PositiveOrderJetBound (R ×ˢ Q) g (p x, f x) (v.ball A))
    (he : PositiveOrderJetBound P (fun y => g (p y, f y)) x (v.ball A))
    (hinv : ∀ d, dirDerivWithin univ (0, d) g (p x, f x) ∈ v.ball A → d ∈ Q) (h0 : 0 ∈ Q) :
    PositiveOrderJetBound P f x Q :=
  .implicit_vertical hf hp hg he (v.czero _) v.sub_ball h0 hinv

theorem implicit_vjet {R : Set W} {p : X → W} {g : W × Y → Z}
    (hf : RegularAt f x) (hp : PositiveOrderJetBound P p x R)
    (hg : VJet v (R ×ˢ v.ball B) g (p x, f x) A)
    (he : VJet v P (fun y => g (p y, f y)) x A)
    (hinv : ∀ d, dirDerivWithin univ (0, d) g (p x, f x) ∈ v.ball A → d ∈ v.ball B)
    (h0 : f x ∈ v.ball B) :
    VJet v P f x B :=
  CJetMap.vjet (implicit_vjet_map hf hp hg.map he.map hinv (v.czero _)) h0

end

/-- Recover jet bounds on the inner function when composition is controlled.
Compare `implicit_vjet_map` for the parametric version. -/
theorem vjet_map_of_comp {g : Y → Z}
    (hf : RegularAt f x) (hg : PositiveOrderJetBound Q g (f x) (v.ball A))
    (he : PositiveOrderJetBound P (fun y => g (f y)) x (v.ball A))
    (hinv : ∀ d, fderiv 𝓡 g (f x) d ∈ v.ball A → d ∈ Q) :
    PositiveOrderJetBound P f x Q := by
  refine .of_comp hf hg.reg he (v.czero _) v.sub_ball
    (fun ws hw h2 => hg.maps _ hw (by rintro rfl; cases h2)) fun d hd => ?_
  rw [dirDerivWithin_univ] at hd
  exact hinv _ hd

private theorem dirDerivWithin_mul_pair (p : 𝓡 × 𝓡) (d : 𝓡) :
    dirDerivWithin univ (0, d) (fun y => y.1 * y.2) p = p.1 * d := by
  have h := RegularAt.id (p := p)
  rw [h.fst.cdr.dirDerivWithin_mul h.snd.cdr, h.cdr.dirDerivWithin_fst,
    h.cdr.dirDerivWithin_snd, dirDerivWithin_id_univ]
  rw [zero_mul, zero_add]

theorem VJet.inv {f : X → 𝓡} (hf : VJet v P f x A)
    (hne : f x ≠ 0) (h : v.le A (f x)) :
    VJet v P (fun y => (f y)⁻¹) x A⁻¹ := by
  have ha := hf.scalar.ne hne
  have hi := h.inv ha
  have hb : (f x)⁻¹ ∈ v.ball A⁻¹ := VScale.scalar.mpr hi
  refine implicit_vjet (A := 1) (g := fun p => p.1 * p.2)
    (hf.reg.inv hne) hf.map ?_ ?_ ?_ hb
  · rw [← mul_inv_cancel₀ ha]
    refine VJet.mul ?_ ?_
    · exact vJet_fst hf.eval fun _ hp => hp.1
    · exact vJet_snd hb fun _ hp => hp.2
  · exact VJet.one.congr ((hf.reg.diff.continuousAt.eventually_ne hne).mono
      fun _ hy => mul_inv_cancel₀ hy)
  · intro d hd
    rw [dirDerivWithin_mul_pair] at hd
    have hh := hi.mul (VScale.scalar.mp hd)
    rw [inv_mul_cancel_left₀ hne, mul_one] at hh
    exact VScale.scalar.mpr hh

theorem VJet.div {f g : X → 𝓡} (hf : VJet v P f x A) (hg : VJet v P g x B)
    (hne : g x ≠ 0) (h : v.le B (g x)) :
    VJet v P (fun y => f y / g y) x (A / B) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hne h)

end

/-! ## Offset version -/

section

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀]

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem VJetOffset.offset (hf : VJetOffset v P f x A) :
    VJet v P (fun y => f y - f x) x A := hf

theorem VJetOffset.map (hf : VJetOffset v P f x A) :
    PositiveOrderJetBound P f x (v.ball A) :=
  (hf.offset.map.add_const (f x)).congr
    (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)

theorem CJetMap.vOffset (hf : PositiveOrderJetBound P f x (v.ball A)) :
    VJetOffset v P f x A :=
  CJetMap.vjet (hf.sub_const (f x)) (by rw [sub_self]; exact v.czero _)

theorem VJet.offset (hf : VJet v P f x A) : VJetOffset v P f x A :=
  CJetMap.vOffset hf.map

end

namespace VJetOffset

section

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀]

theorem reg (hf : VJetOffset v P f x A) : RegularAt f x := hf.map.reg

theorem vjet (hf : VJetOffset v P f x A) (hx : v.le (cmag (f x)) A) :
    VJet v P f x A := CJetMap.vjet hf.map hx

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem mono (hf : VJetOffset v P f x A) (h : v.le A B) :
    VJetOffset v P f x B := hf.offset.mono h

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem mono_set (hf : VJetOffset v P f x A) (h : P' ⊆ P) :
    VJetOffset v P' f x A := hf.offset.mono_set h

theorem congr (hf : VJetOffset v P f x A) (h : g =ᶠ[𝓝 x] f) :
    VJetOffset v P g x A := CJetMap.vOffset (hf.map.congr h)

theorem const (c : Y) : VJetOffset v P (fun _ => c) x A :=
  CJetMap.vOffset (PositiveOrderJetBound.const (Q := v.ball A) c (v.czero _))

end

theorem id (h : P ⊆ v.ball A) : VJetOffset v P (fun y => y) x A :=
  CJetMap.vOffset (PositiveOrderJetBound.id (P' := v.ball A) (v.czero _) h)

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀]

theorem add (hf : VJetOffset v P f x A) (hg : VJetOffset v P g x A) :
    VJetOffset v P (fun y => f y + g y) x A :=
  CJetMap.vOffset (hf.map.add (R := v.ball A) hg.map v.add_ball)

theorem neg (hf : VJetOffset v P f x A) : VJetOffset v P (fun y => -f y) x A :=
  CJetMap.vOffset (hf.map.neg v.neg_ball)

theorem sub (hf : VJetOffset v P f x A) (hg : VJetOffset v P g x A) :
    VJetOffset v P (fun y => f y - g y) x A := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem prod {g : X → Z} (hf : VJetOffset v P f x A) (hg : VJetOffset v P g x A) :
    VJetOffset v P (fun y => (f y, g y)) x A :=
  hf.offset.prod hg.offset

theorem fst {f : X → Y × Z} (hf : VJetOffset v P f x A) :
    VJetOffset v P (fun y => (f y).1) x A := hf.offset.fst

theorem snd {f : X → Y × Z} (hf : VJetOffset v P f x A) :
    VJetOffset v P (fun y => (f y).2) x A := hf.offset.snd

theorem const_smul (hf : VJetOffset v P f x A) (c : 𝓡) :
    VJetOffset v P (fun y => c • f y) x (c * A) :=
  CJetMap.vOffset (hf.map.const_smul (R := v.ball (c * A)) c fun _ ha => (v.refl c).smul ha)

theorem comp {g : Y → Z} {Q : Set Y} (hg : VJetOffset v Q g (f x) A)
    (hf : PositiveOrderJetBound P f x Q) : VJetOffset v P (fun y => g (f y)) x A :=
  hg.offset.comp hf

theorem cd (hf : VJetOffset v P f x A) {d : X} (hd : d ∈ P) :
    VJet v P (dirDerivWithin univ d f) x A := by
  refine ⟨hf.reg.cd d, fun ds hs => ?_⟩
  have h := hf.map.maps (ds ++ [d])
    (List.forall_mem_append.mpr ⟨hs, by simpa⟩) (by simp)
  rw [cds_append] at h
  exact h

theorem of_dirDerivWithin (hf : RegularAt f x)
    (h : ∀ d ∈ P, VJet v P (AsymptoticField.dirDerivWithin univ d f) x A) :
    VJetOffset v P f x A := by
  refine CJetMap.vOffset ⟨hf, fun ds hs hn => ?_⟩
  induction ds using List.reverseRecOn with
  | nil => cases hn rfl
  | append_singleton ds d _ =>
    rw [cds_append]
    exact (h d (hs _ (by simp))).bound ds fun _ ha => hs _ (List.mem_append_left _ ha)

end VJetOffset

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
theorem VJet.of_dirDerivWithin (hf : RegularAt f x) (h : v.le (cmag (f x)) A)
    (hd : ∀ d ∈ P, VJet v P (AsymptoticField.dirDerivWithin univ d f) x A) : VJet v P f x A :=
  (VJetOffset.of_dirDerivWithin hf hd).vjet h

/-!
## Changing the steps

If a step belongs to the bounded linear span of the allowed steps for a jet,
the jet estimate works for it as well. If each step is shrunken, the positive
order estimate also improves.
-/

/-- Linear combinations at a cost bound `B`. -/
inductive VSpan (v : VScale) (P : Set X) (B : 𝓡) : X → Prop
  | zero : VSpan v P B 0
  | smul {c : 𝓡} {p : X} : v.le c B → p ∈ P → VSpan v P B (c • p)
  | add {d e : X} : VSpan v P B d → VSpan v P B e → VSpan v P B (d + e)

namespace VSpan

variable {d : X}

theorem mono (hd : VSpan v P A d) (h : v.le A B) : VSpan v P B d := by
  induction hd with
  | zero => exact .zero
  | smul hc hp => exact .smul (hc.trans h) hp
  | add _ _ hd he => exact hd.add he

theorem gen (hd : d ∈ P) : VSpan v P 1 d :=
  one_smul 𝓡 d ▸ smul (v.refl 1) hd

theorem of_unit (h : v.le (cmag d) B) (hp : ∀ p, cmag p ≤ 1 → p ∈ P) : VSpan v P B d := by
  obtain ⟨y, hy, e⟩ := cmag_scale_unit d
  exact e ▸ smul h (hp y hy)

theorem of_scaled {R : 𝓡} (h : v.le (cmag d) (A * R))
    (hp : ∀ p, cmag p ≤ 1 → R • p ∈ P) : VSpan v P A d := by
  by_cases hr : R = 0
  · rw [hr, mul_zero, VScale.zero_right, cmag_eq_zero] at h
    rw [h]; exact .zero
  obtain ⟨y, hy, e⟩ := cmag_scale_unit d
  have h' := h.mul (v.refl R⁻¹)
  rw [mul_assoc, mul_inv_cancel₀ hr, mul_one] at h'
  have t := smul h' (hp _ hy)
  rw [← mul_smul, mul_assoc, inv_mul_cancel₀ hr, mul_one, e] at t
  exact t

end VSpan

variable {d : X}

section

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀]

theorem VJetOffset.dirDerivWithin_span (hf : VJetOffset v P f x A) (hd : VSpan v P B d) :
    VJet v P (AsymptoticField.dirDerivWithin univ d f) x (B * A) := by
  induction hd with
  | zero =>
    exact VJet.zero.congr (Eventually.of_forall fun _ => dirDerivWithin_zero_dir ..)
  | smul hc hp =>
    exact ((VJet.const (VScale.scalar.mpr hc)).smul (hf.cd hp)).congr
      (Eventually.of_forall fun _ => dirDerivWithin_smul_dir ..)
  | add _ _ h k =>
    exact (h.add k).congr (Eventually.of_forall fun _ => dirDerivWithin_add_dir ..)

theorem VJet.extend_span (hf : VJet v P f x A) (h : ∀ d ∈ P', VSpan v P 1 d) :
    VJet v P' f x A := by
  refine ⟨hf.reg, fun ds hs => ?_⟩
  induction ds using List.reverseRecOn generalizing f with
  | nil => exact hf.eval
  | append_singleton ds d ih =>
    simp only [List.forall_mem_append, List.forall_mem_singleton] at hs
    have t := hf.offset.dirDerivWithin_span (h d hs.2)
    rw [one_mul] at t
    rw [cds_append]
    exact ih t hs.1

theorem VJetOffset.extend_span (hf : VJetOffset v P f x A)
    (h : ∀ d ∈ P', VSpan v P 1 d) :
    VJetOffset v P' f x A :=
  hf.offset.extend_span h

theorem VJetOffset.shrink_span (hf : VJetOffset v P f x A)
    (h : ∀ d ∈ P', VSpan v P B d) (hb : v.le B 1) :
    VJetOffset v P' f x (B * A) :=
  .of_dirDerivWithin hf.reg fun d hd =>
    (hf.dirDerivWithin_span (h d hd)).extend_span fun _ hu => (h _ hu).mono hb

end

theorem VJet.ball (hf : VJet v P f x A) (h : ∀ p, cmag p ≤ 1 → p ∈ P) :
    VJet v (v.ball 1) f x A :=
  hf.extend_span fun _ hd => .of_unit hd h

theorem VJet.ball_promote (hf : VJet .arch (VScale.arch.ball B) f x A) (v : VScale) :
    VJet v (v.ball B) f x A := by
  apply (hf.promote v).extend_span
  intro d hd
  exact .of_scaled (by rw [one_mul]; exact hd) (VScale.arch.into_ball B)

theorem VJetOffset.ball_promote (hf : VJetOffset .arch (VScale.arch.ball B) f x A)
    (v : VScale) : VJetOffset v (v.ball B) f x A :=
  hf.offset.ball_promote v

theorem VJetOffset.shrink_ball {R : 𝓡} (hf : VJetOffset v (v.ball R) f x A)
    (hb : v.le B 1) :
    VJetOffset v (v.ball (B * R)) f x (B * A) := by
  exact hf.shrink_span (fun d hd => .of_scaled hd (v.into_ball R)) hb

end StandardScale

end

end OAI.Analysis.AsymptoticField

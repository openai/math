module

public import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Further flow properties

Change of clocks and coordinates, parameter dependence, continuation estimates,
and complex differentiability at fixed real time.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.VF

open Set Filter Function
open scoped Topology

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (X : VF E)
  {s t : ℝ} {x : E}

/-! ## First integrals and reparametrization -/

/-- Functions annihilating the vector field are integrals of motion. -/
theorem eq_of_first_integral {f : E → F} (hd : ∀ x ∈ X.dom, DifferentiableAt ℝ f x)
    (h : ∀ x ∈ X.dom, fderiv ℝ f x (X.vec x) = 0) (t : ℝ) (x : E) :
    f (X.flow t x) = f x := by
  by_cases ht : t ∈ X.times x
  · have hd' (s) (hs : s ∈ X.times x) :
        HasDerivWithinAt (fun s => f (X.flow s x)) 0 (X.times x) s := by
      rw [← h _ (X.flow_mem hs)]
      exact ((hd _ (X.flow_mem hs)).hasFDerivAt.comp_hasDerivAt s
        (X.hasDerivAt_flow hs)).hasDerivWithinAt
    have hc := (X.ordConnected_times x).convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hd' (C := 0) (by simp) (X.zero_mem_times.mpr (X.mem_dom ht)) ht
    simpa [sub_eq_zero] using hc
  · rw [X.flow_of_notMem ht]

omit [CompleteSpace E] in
theorem flow_equilibrium (hx : x ∈ X.dom) (h : X.vec x = 0) (t : ℝ) :
    t ∈ X.times x ∧ X.flow t x = x := by
  have : X.SolvesOn (fun _ => x) (uIcc 0 t) := ⟨fun _ _ => hx, fun s _ =>
    h.symm ▸ (hasDerivAt_const s x).hasDerivWithinAt⟩
  exact this.flow_end rfl

/-- Derivative used in the variation of constants method. -/
theorem deriv_comp_flow {I : Set ℝ} {f : ℝ → E} {f' : E} {τ : ℝ → ℝ} {τ' : ℝ}
    (hf : HasDerivWithinAt f f' I s) (hd : HasDerivWithinAt τ τ' I s)
    (hm : τ s ∈ X.times (f s)) :
    HasDerivWithinAt (fun u => X.flow (τ u) (f u))
      (fderiv ℝ (X.flow (τ s)) (f s) (f' + τ' • X.vec (f s))) I s := by
  have h := (X.differentiableAt_flow hm).hasFDerivAt.comp_hasDerivWithinAt
    s (hd.prodMk hf)
  rw [map_add, map_smul, X.fderiv_flow_vec hm, add_comm]
  rw [X.fderiv_uncurry_flow hm] at h
  exact h

/-- Identify arcs of the flow in any differentiable clock. No positivity is needed. -/
theorem of_reparam {I : Set ℝ} {f : ℝ → E} {τ τ' : ℝ → ℝ}
    (hI : I.OrdConnected) (hm : MapsTo f I X.dom)
    (hd : ∀ s ∈ I, HasDerivWithinAt τ (τ' s) I s)
    (hf : ∀ s ∈ I, HasDerivWithinAt f (τ' s • X.vec (f s)) I s)
    (hs : s ∈ I) (ht : t ∈ I) :
    τ t - τ s ∈ X.times (f s) ∧ X.flow (τ t - τ s) (f s) = f t := by
  refine hI.isPreconnected.induction₂' (fun a b =>
    τ b - τ a ∈ X.times (f a) ∧ X.flow (τ b - τ a) (f a) = f b) ?_ ?_ hs ht
  · intro a ha
    have he : ∀ᶠ b in 𝓝[I] a, τ a - τ b ∈ X.times (f b) := by
      let g (b : ℝ) := (τ a - τ b, f b)
      have hc : ContinuousWithinAt g I a :=
        (continuousWithinAt_const.sub (hd a ha).continuousWithinAt).prodMk
          (hf a ha).continuousWithinAt
      exact hc.preimage_mem_nhdsWithin (X.domain_mem_nhds (by simpa using hm ha))
    obtain ⟨ε, hε, hi⟩ := Metric.mem_nhdsWithin_iff.mp he
    let g (b : ℝ) := X.flow (τ a - τ b) (f b)
    let S := Metric.ball a ε ∩ I

    have hg (b) (hb : b ∈ S) : HasDerivWithinAt g 0 S b := by
      have h := X.deriv_comp_flow (hf b hb.2) ((hd b hb.2).const_sub (τ a)) (hi hb)
      rw [neg_smul, add_neg_cancel, map_zero] at h
      exact h.mono inter_subset_right
    filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds a hε)] with b hb
    rw [inter_comm] at hb
    have hS : Convex ℝ S := (convex_ball _ _).inter hI.convex
    have e : g b = f a := by
      have hv := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hg (C := 0) (by simp)
        ⟨Metric.mem_ball_self hε, ha⟩ hb
      simpa [g, sub_eq_zero] using hv
    refine ⟨?_, hi hb, e⟩
    rw [← e, ← neg_sub (τ a)]
    exact X.neg_pair (hi hb)
  · rintro a b c _ _ _ ⟨hab, e⟩ ⟨hbc, e'⟩
    rw [← e] at hbc e'
    rw [← sub_add_sub_cancel (τ c) (τ b) (τ a)]
    exact ⟨(X.flow_add_pair hab hbc).1, (X.flow_add_pair hab hbc).2.trans e'⟩

variable [CompleteSpace F]

/-- Intertwine flows along a single arc with constant time rescaling. -/
theorem flow_map_arc (Y : VF F) (c : ℝ) (ht : t ∈ X.times x) (f : E → F)
    (h : ∀ r ∈ uIcc 0 t, let y := X.flow r x
      f y ∈ Y.dom ∧ DifferentiableAt ℝ f y ∧
      fderiv ℝ f y (X.vec y) = c • Y.vec (f y)) :
    (c * t) ∈ Y.times (f x) ∧ Y.flow (c * t) (f x) = f (X.flow t x) := by
  have hd (r : ℝ) : HasDerivAt (fun r => c * r) c r := by
    simpa using (hasDerivAt_id' r).const_mul c
  have hf (r) (hr : r ∈ uIcc 0 t) : HasDerivWithinAt (fun r => f (X.flow r x))
      (c • Y.vec (f (X.flow r x))) (uIcc 0 t) r := by
    rw [← (h r hr).2.2]
    exact ((h r hr).2.1.hasFDerivAt.comp_hasDerivAt r
      (X.hasDerivAt_flow (X.uIcc_subset_times ht hr))).hasDerivWithinAt
  simpa using Y.of_reparam ordConnected_uIcc
    (fun r hr => (h r hr).1) (fun r _ => (hd r).hasDerivWithinAt)
    hf left_mem_uIcc right_mem_uIcc

theorem flow_map_diff (Y : VF F) (c : ℝ) {f : E → F} (hm : MapsTo f X.dom Y.dom)
    (hd : ∀ y ∈ X.dom, DifferentiableAt ℝ f y)
    (h : ∀ y ∈ X.dom, fderiv ℝ f y (X.vec y) = c • Y.vec (f y))
    (ht : t ∈ X.times x) :
    (c * t) ∈ Y.times (f x) ∧ Y.flow (c * t) (f x) = f (X.flow t x) :=
  X.flow_map_arc Y c ht f fun _ hr =>
    let hy := X.flow_mem (X.uIcc_subset_times ht hr)
    ⟨hm hy, hd _ hy, h _ hy⟩

theorem flow_congr_arc (Y : VF E) (ht : t ∈ X.times x)
    (h : ∀ r ∈ uIcc 0 t, X.flow r x ∈ Y.dom ∧ X.vec (X.flow r x) = Y.vec (X.flow r x)) :
    t ∈ Y.times x ∧ Y.flow t x = X.flow t x := by
  simpa using X.flow_map_arc Y 1 ht id fun r hr =>
    ⟨(h r hr).1, differentiableAt_id, by simpa using (h r hr).2⟩

theorem flow_map (Y : VF F) (k : ℝ) (L : E →L[ℝ] F)
    (hm : MapsTo L X.dom Y.dom)
    (h : ∀ y ∈ X.dom, L (X.vec y) = k • Y.vec (L y))
    (ht : t ∈ X.times x) :
    (k * t) ∈ Y.times (L x) ∧ Y.flow (k * t) (L x) = L (X.flow t x) :=
  X.flow_map_diff Y k hm (fun _ _ => L.differentiableAt) (by simpa) ht

end OAI.MathematicalPhysics.NewtonianGravity.VF

/-! ## Scaling -/

namespace OAI.MathematicalPhysics.NewtonianGravity

open Filter Set
open scoped ENNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X : VF E} {Y : VF F} {k : ℝ} {x : E} {y : F}

/-- Scalar multiplication commutes with signed times. -/
theorem Side.time_mul (s : Side) (k t : ℝ) : s.time (k * t) = k * s.time t := by
  cases s
  · rfl
  · exact (mul_neg k t).symm

theorem map_mul_endFilter (hk : 0 < k) (T : ℝ≥0∞) :
    map (k * ·) (endFilter T) = endFilter (ENNReal.ofReal k * T) := by
  let e := OrderIso.mulLeft₀ k hk
  by_cases h : T = ⊤
  · rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hk).ne', endFilter_top]
    exact e.map_atTop
  rw [endFilter_of_ne_top h,
    endFilter_of_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hk.le]
  change map e _ = 𝓝[Iio (e T.toReal)] (e T.toReal)
  rw [← e.image_Iio]
  exact e.toHomeomorph.isEmbedding.map_nhdsWithin_eq _ _

theorem map_div_endFilter (hk : 0 < k) (T : ℝ≥0∞) :
    map (· / k) (endFilter (ENNReal.ofReal k * T)) = endFilter T := by
  have he : (· / k) ∘ (k * ·) = id := funext fun t => mul_div_cancel_left₀ _ hk.ne'
  rw [← map_mul_endFilter hk, map_map, he, map_id]

namespace VF

/-- Scale the lifetime when all valid times correspond under scaling. -/
theorem life_scale (X : VF E) (Y : VF F) (s : Side) (hk : 0 < k)
    (ht : ∀ t, t ∈ Y.times y ↔ k * t ∈ X.times x) :
    X.life s x = ENNReal.ofReal k * Y.life s y := by
  have hsurj : Function.Surjective (k * ·) := (OrderIso.mulLeft₀ k hk).surjective
  rw [X.life_eq, Y.life_eq, ENNReal.mul_iSup, ← hsurj.iSup_comp]
  refine iSup_congr fun t => ?_
  rw [s.time_mul, ← ht, ENNReal.ofReal_mul hk.le, ENNReal.mul_iSup]

/-- Linear intertwining of vector fields with constant time scaling.
`Scale X Y k L` uses the convention that time t for Y corresponds to time k t for X;
for a correspondence in both directions see `Scale.conjugate`. Cf. the convention
of `VF.flow_map` (`k` there scales time in the other direction). -/
structure Scale (X : VF E) (Y : VF F) (k : ℝ) (L : E →L[ℝ] F) : Prop where
  dom : MapsTo L X.dom Y.dom
  vec : ∀ x ∈ X.dom, Y.vec (L x) = k • L (X.vec x)

namespace Scale

variable [CompleteSpace E] {L : E →L[ℝ] F}
variable [CompleteSpace F] {k' : ℝ} {L' : F →L[ℝ] E}

private theorem apply_inv (h : X.Scale Y k L) (hk : k' * k = 1) {t : ℝ}
    (ht : t ∈ X.times x) :
    k' * t ∈ Y.times (L x) ∧ Y.flow (k' * t) (L x) = L (X.flow t x) :=
  X.flow_map Y k' L h.dom (fun z hz => by rw [h.vec z hz, smul_smul, hk, one_smul]) ht

/-- Correspondence in both directions for initial points mapped back to
themselves under a reverse scaling map. This includes the totalized flow. -/
theorem conjugate (h : X.Scale Y k L) (h' : Y.Scale X k' L') (hk : k * k' = 1)
    (hx : L' (L x) = x) (t : ℝ) :
    (t ∈ Y.times (L x) ↔ k * t ∈ X.times x) ∧
      Y.flow t (L x) = L (X.flow (k * t) x) := by
  by_cases ht : k * t ∈ X.times x
  · have hk' : k' * k = 1 := (mul_comm ..).trans hk
    have hh := h.apply_inv hk' ht
    rw [← mul_assoc, hk', one_mul] at hh
    exact ⟨iff_of_true hh.1 ht, hh.2⟩
  have ht' : t ∉ Y.times (L x) := fun ht' => ht (by
    rw [← hx]
    exact (h'.apply_inv hk ht').1)
  rw [Y.flow_of_notMem ht', X.flow_of_notMem ht]
  exact ⟨iff_of_false ht' ht, rfl⟩

theorem conjugate_one (h : X.Scale Y 1 L) (h' : Y.Scale X 1 L')
    (hx : L' (L x) = x) :
    Y.times (L x) = X.times x ∧ ∀ t, Y.flow t (L x) = L (X.flow t x) := by
  have hs := h.conjugate h' (one_mul _) hx
  simp only [one_mul] at hs
  exact ⟨Set.ext fun t => (hs t).1, fun t => (hs t).2⟩

end Scale
end VF

end OAI.MathematicalPhysics.NewtonianGravity

namespace OAI.MathematicalPhysics.NewtonianGravity.VF

open Set Filter
open scoped Topology ContDiff

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {n : ℕ∞ω} {p : P} {t : ℝ} {x : E}

/-! ## Parameters -/

/-- Turn a rhs into a VF on the interior C¹ locus within a prescribed set. -/
@[expose]
def ofVec (s : Set E) (f : E → E) : VF E where
  dom := interior s ∩ {x | ContDiffAt ℝ 1 f x}
  vec := f
  isOpen := isOpen_interior.inter (isOpen_iff_mem_nhds.mpr fun _ h =>
    ContDiffAt.eventually h (by decide))
  contDiff := fun _ h => ContDiffAt.contDiffWithinAt h.2

theorem ofVec_mem {s : Set E} {f : E → E} (hs : s ∈ 𝓝 x) (hf : ContDiffAt ℝ 1 f x) :
    x ∈ (ofVec s f).dom :=
  ⟨mem_interior_iff_mem_nhds.mpr hs, hf⟩

variable (X : P → VF E)

/-- Freeze an external parameter in an extended ODE. -/
@[expose]
def withParam : VF (P × E) :=
  ofVec {z | z.2 ∈ (X z.1).dom} fun z => (0, (X z.1).vec z.2)

variable [CompleteSpace P] [CompleteSpace E]

theorem withParam_flow_fst (t : ℝ) (p : P) (x : E) :
    ((withParam X).flow t (p, x)).1 = p :=
  (withParam X).eq_of_first_integral (f := Prod.fst) (fun _ _ => differentiableAt_fst)
    (by intros; rw [fderiv_fst]; rfl) t (p, x)

theorem withParam_flow (ht : t ∈ (withParam X).times (p, x)) :
    t ∈ (X p).times x ∧ (withParam X).flow t (p, x) = (p, (X p).flow t x) := by
  obtain ⟨hm, he⟩ := (withParam X).flow_map_arc (X p) 1 ht Prod.snd fun r hr => by
    have h := (withParam X).flow_mem ((withParam X).uIcc_subset_times ht hr)
    dsimp only
    refine ⟨?_, differentiableAt_snd, ?_⟩
    · have h' := interior_subset h.1
      simpa only [mem_ofPred, withParam_flow_fst] using h'
    · rw [fderiv_snd, one_smul]
      change (X _).vec _ = _
      rw [withParam_flow_fst]
  rw [one_mul] at hm he
  exact ⟨hm, Prod.ext (withParam_flow_fst X t p x) he.symm⟩

theorem withParam_mem_times (ht : t ∈ (X p).times x)
    (h : ∀ r ∈ uIcc 0 t, (p, (X p).flow r x) ∈ (withParam X).dom) :
    t ∈ (withParam X).times (p, x) := by
  have h := (X p).flow_map_arc (withParam X) 1 ht (fun y => (p, y)) fun r hr =>
    ⟨h r hr, (hasFDerivAt_prodMk_right p _).differentiableAt, by
      rw [one_smul, (hasFDerivAt_prodMk_right p _).fderiv]
      rfl⟩
  simpa using h.1

/-- Smooth dependence on parameters. The joint-domain and joint-smoothness assumptions
are local along the solution segment. -/
theorem contDiffAt_flow_param (hn : n ≠ 0) (ht : t ∈ (X p).times x)
    (hm : ∀ r ∈ uIcc 0 t, ∀ᶠ z in 𝓝 (p, (X p).flow r x), z.2 ∈ (X z.1).dom)
    (hf : ∀ r ∈ uIcc 0 t, ContDiffAt ℝ n (fun z : P × E => (X z.1).vec z.2)
      (p, (X p).flow r x)) :
    (∀ᶠ z in 𝓝 (p, t, x), z.2.1 ∈ (X z.1).times z.2.2) ∧
    ContDiffAt ℝ n (fun z : P × ℝ × E => (X z.1).flow z.2.1 z.2.2) (p, t, x) := by
  have hvec (r) (hr : r ∈ uIcc 0 t) :
      ContDiffAt ℝ n (withParam X).vec (p, (X p).flow r x) :=
    contDiffAt_const.prodMk (hf r hr)
  have h := withParam_mem_times X ht fun r hr =>
    ofVec_mem (hm r hr) ((hvec r hr).of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn))
  have hc := (withParam X).contDiffAt_flow_of_arc (n := n) h fun r hr => by
    rw [(withParam_flow X ((withParam X).uIcc_subset_times h hr)).2]
    exact hvec r hr
  let g (z : P × ℝ × E) := (z.2.1, z.1, z.2.2)
  have hg : ContDiffAt ℝ n g (p, t, x) := by unfold g; fun_prop

  have he : ∀ᶠ z in 𝓝 (p, t, x), z.2.1 ∈ (withParam X).times (z.1, z.2.2) :=
    hg.continuousAt.preimage_mem_nhds ((withParam X).domain_mem_nhds h)
  have hc' := hc.comp (g := Function.uncurry (withParam X).flow) (f := g) (p, t, x) hg
  exact ⟨he.mono fun _ hz => (withParam_flow X hz).1,
    hc'.snd.congr_of_eventuallyEq (he.mono fun _ hz =>
      congrArg Prod.snd (withParam_flow X hz).2.symm)⟩

variable {s : Set P}

theorem contDiffOn_flow_param (hn : n ≠ 0)
    (hd : IsOpen {z : P × E | z.1 ∈ s ∧ z.2 ∈ (X z.1).dom})
    (hf : ContDiffOn ℝ n (fun z : P × E => (X z.1).vec z.2)
      {z | z.1 ∈ s ∧ z.2 ∈ (X z.1).dom}) :
    IsOpen {z : P × ℝ × E | z.1 ∈ s ∧ z.2.1 ∈ (X z.1).times z.2.2} ∧
    ContDiffOn ℝ n (fun z : P × ℝ × E => (X z.1).flow z.2.1 z.2.2)
      {z | z.1 ∈ s ∧ z.2.1 ∈ (X z.1).times z.2.2} := by
  have aux {p : P} {t} {x} (hp : p ∈ s) (ht : t ∈ (X p).times x) :=
    let hm := fun r (hr : r ∈ uIcc 0 t) =>
      hd.mem_nhds (x := (p, _)) ⟨hp, (X p).flow_mem ((X p).uIcc_subset_times ht hr)⟩
    contDiffAt_flow_param X hn ht
      (fun r hr => mem_of_superset (hm r hr) fun _ h => h.2)
      (fun r hr => hf.contDiffAt (hm r hr))
  refine ⟨isOpen_iff_mem_nhds.mpr ?_, fun _ h => (aux h.1 h.2).2.contDiffWithinAt⟩
  rintro ⟨p, t, x⟩ ⟨hp, ht⟩
  have hc : ContinuousAt (fun z : P × ℝ × E => (z.1, z.2.2)) (p, t, x) := by fun_prop
  filter_upwards [(aux hp ht).1, hc.preimage_mem_nhds
    (hd.mem_nhds ⟨hp, (X p).mem_dom ht⟩)] with z hz hz'
  exact ⟨hz'.1, hz⟩

theorem analyticOnNhd_flow_param
    (hd : IsOpen {z : P × E | z.1 ∈ s ∧ z.2 ∈ (X z.1).dom})
    (hf : AnalyticOnNhd ℝ (fun z : P × E => (X z.1).vec z.2)
      {z | z.1 ∈ s ∧ z.2 ∈ (X z.1).dom}) :
    IsOpen {z : P × ℝ × E | z.1 ∈ s ∧ z.2.1 ∈ (X z.1).times z.2.2} ∧
    AnalyticOnNhd ℝ (fun z : P × ℝ × E => (X z.1).flow z.2.1 z.2.2)
      {z | z.1 ∈ s ∧ z.2.1 ∈ (X z.1).times z.2.2} := by
  obtain ⟨ho, hc⟩ := contDiffOn_flow_param X (n := ⊤) (by decide) hd (hf.contDiffOn hd.uniqueDiffOn)
  exact ⟨ho, fun _ h => (hc.contDiffAt (ho.mem_nhds h)).analyticAt⟩

end OAI.MathematicalPhysics.NewtonianGravity.VF

namespace OAI.MathematicalPhysics.NewtonianGravity.VF
open Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : VF E) {t : ℝ} {x : E}

/-! ## Variational equation and complex differentiability -/

private theorem linear_unique {a b : ℝ} {f g : ℝ → E} {A : ℝ → (E →L[ℝ] E)}
    (hc : ContinuousOn A (Icc a b))
    (hf : ∀ r ∈ Icc a b, HasDerivAt f (A r (f r)) r)
    (hg : ∀ r ∈ Icc a b, HasDerivAt g (A r (g r)) r)
    (he : f a = g a ∨ f b = g b) : EqOn f g (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hl (r) (hr : r ∈ Icc a b) : LipschitzOnWith C.toNNReal (A r) univ :=
    ((A r).lipschitzWith.weaken (by simpa using Real.toNNReal_le_toNNReal (hC r hr))).lipschitzOnWith
  have cf : ContinuousOn f (Icc a b) := fun r h => (hf r h).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc a b) := fun r h => (hg r h).continuousAt.continuousWithinAt

  rcases he with he | he
  · exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ) (v := fun r => A r)
      (fun r h => hl r (Ico_subset_Icc_self h))
      cf (fun r h => (hf r (Ico_subset_Icc_self h)).hasDerivWithinAt) (fun _ _ => trivial)
      cg (fun r h => (hg r (Ico_subset_Icc_self h)).hasDerivWithinAt) (fun _ _ => trivial) he
  · exact ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ) (v := fun r => A r)
      (fun r h => hl r (Ioc_subset_Icc_self h))
      cf (fun r h => (hf r (Ioc_subset_Icc_self h)).hasDerivWithinAt) (fun _ _ => trivial)
      cg (fun r h => (hg r (Ioc_subset_Icc_self h)).hasDerivWithinAt) (fun _ _ => trivial) he

variable [CompleteSpace E]

theorem variational_unique {f : ℝ → E} {v : E} (ht : t ∈ X.times x)
    (hf : ∀ r ∈ uIcc 0 t, HasDerivAt f (fderiv ℝ X.vec (X.flow r x) (f r)) r)
    (h0 : f 0 = v) : fderiv ℝ (X.flow t) x v = f t := by
  have hc : ContinuousOn (fun r => fderiv ℝ X.vec (X.flow r x)) (uIcc 0 t) := by
    intro r hr
    have hm := X.uIcc_subset_times ht hr
    exact (((X.contDiffAt_vec (X.flow_mem hm)).continuousAt_fderiv one_ne_zero).comp
      (f := fun r => X.flow r x) (x := r) (X.hasDerivAt_flow hm).continuousAt).continuousWithinAt
  let g r := fderiv ℝ (X.flow r) x v
  have he : g 0 = f 0 := by simp [g, h0]
  exact linear_unique (f := g) hc
    (fun r hr => X.hasDerivAt_fderiv_flow_apply (X.uIcc_subset_times ht hr) _) hf
    (by rcases le_total 0 t with h | h <;> simp [h, he]) right_mem_uIcc

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

theorem differentiableAt_flow_complex (ht : t ∈ X.times x)
    (h : ∀ r ∈ uIcc 0 t, DifferentiableAt ℂ X.vec (X.flow r x)) :
    DifferentiableAt ℂ (X.flow t) x := by
  let L := fderiv ℝ (X.flow t) x
  have hl (c : ℂ) (v : E) : L (c • v) = c • L v := by
    refine X.variational_unique (f := fun r => c • fderiv ℝ (X.flow r) x v) ht
      (fun r hr => ?_) (by simp)
    have hd := (X.hasDerivAt_fderiv_flow_apply (X.uIcc_subset_times ht hr) v).const_smul c
    rw [(h r hr).fderiv_restrictScalars ℝ] at hd ⊢
    simpa using! hd
  refine (differentiableAt_iff_restrictScalars ℝ (X.differentiableAt_flow_const ht)).mpr ?_
  exact ⟨{ toFun := L
           map_add' := map_add L
           map_smul' := hl
           cont := L.continuous }, rfl⟩

theorem differentiableOn_flow_complex (h : DifferentiableOn ℂ X.vec X.dom) (t : ℝ) :
    DifferentiableOn ℂ (X.flow t) (X.source t) :=
  fun _ ht => (X.differentiableAt_flow_complex ht fun _ hr =>
    h.differentiableAt (X.isOpen.mem_nhds
      (X.flow_mem (X.uIcc_subset_times ht hr)))).differentiableWithinAt

end OAI.MathematicalPhysics.NewtonianGravity.VF

namespace OAI.MathematicalPhysics.NewtonianGravity
open Set Filter Metric
open scoped Topology

/-! ## Continuation -/

private theorem inductionIcc {α : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
    {s : Set α} {a b : α} (hc : IsClosed (s ∩ Icc a b)) (ha : a ∈ s)
    (h : ∀ r ∈ Icc a b, r ≠ b → Icc a r ⊆ s → s ∈ 𝓝 r) :
    Icc a b ⊆ s :=
  hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ha fun r hr hs =>
    mem_nhdsWithin_of_mem_nhds (h r (Ico_subset_Icc_self hr) hr.2.ne hs)

/-- Continuous induction on an unordered interval. -/
theorem induction_uIcc {s : Set ℝ} {a b : ℝ} (hc : IsClosed (s ∩ uIcc a b)) (ha : a ∈ s)
    (h : ∀ r ∈ uIcc a b, r ≠ b → uIcc a r ⊆ s → s ∈ 𝓝 r) :
    uIcc a b ⊆ s := by
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at *
    exact inductionIcc hc ha fun r hr => by rw [← uIcc_of_le hr.1]; exact h r hr
  · rw [uIcc_of_ge hab] at *
    -- reverse the order
    have dual_Icc (x y : ℝ) : Icc (OrderDual.toDual x) (OrderDual.toDual y) = (Icc y x : Set ℝ) :=
      Set.ext fun _ => and_comm
    rw [← dual_Icc] at *
    exact inductionIcc (α := ℝᵒᵈ) hc ha fun r hr hn hs =>
      h (OrderDual.ofDual r) hr hn (by
        rw [uIcc_of_ge (show OrderDual.ofDual r ≤ a from hr.1), ← dual_Icc]
        exact hs)

theorem totallyBounded_image_of_uniformContinuousOn {α β : Type*}
    [UniformSpace α] [UniformSpace β] {f : α → β} {s : Set α}
    (hs : TotallyBounded s) (hf : UniformContinuousOn f s) :
    TotallyBounded (f '' s) := by
  have h : TotallyBounded (univ : Set s) :=
    (totallyBounded_preimage (isUniformInducing_val s) hs).subset fun x _ => x.prop
  rw [← range_domRestrict, ← image_univ]
  exact h.image (uniformContinuousOn_iff_restrict.mp hf)

namespace VF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (X : VF E) {s t : ℝ} {x : E}

/-- If all valid flow is confined with bounded speed, flow through time t is valid,
even in infinite dimensions. -/
theorem continue_of_bound {K : Set (ℝ × E)} {B : ℝ} (hx : x ∈ X.dom)
    (hc : IsClosed K) (hd : ∀ p ∈ K, p.2 ∈ X.dom)
    (h : ∀ r ∈ uIcc 0 t, r ∈ X.times x →
      (r, X.flow r x) ∈ K ∧ ‖X.vec (X.flow r x)‖ ≤ B) :
    t ∈ X.times x := by
  let g (r : ℝ) := (r, X.flow r x)
  let S := uIcc 0 t ∩ X.times x
  have hS : Convex ℝ S := (convex_Icc _ _).inter (X.ordConnected_times x).convex
  have hg : UniformContinuousOn g S := by
    exact (LipschitzWith.id.lipschitzOnWith.prodMk (hS.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun r hr => (X.hasDerivAt_flow hr.2).hasDerivWithinAt)
      (C := B.toNNReal) (fun r hr => by
        simpa using Real.toNNReal_le_toNNReal (h r hr.1 hr.2).2))).uniformContinuousOn
  have hK : IsCompact (closure (g '' S)) :=
    (totallyBounded_image_of_uniformContinuousOn
      (isCompact_uIcc.totallyBounded.subset inter_subset_left) hg).closure.isCompact_of_isClosed
        isClosed_closure
  have hsub : closure (g '' S) ⊆ K :=
    closure_minimal (image_subset_iff.mpr fun r hr => (h r hr.1 hr.2).1) hc
  exact X.mem_times_of_compact hx (hK.image continuous_snd)
    (image_subset_iff.mpr fun p hp => hd p (hsub hp))
    fun r hr hr' => ⟨g r, subset_closure ⟨r, ⟨Ioo_subset_Icc_self hr, hr'⟩, rfl⟩, rfl⟩

omit [CompleteSpace E] in
/-- Bootstrap on the valid time interval (often followed by continuation).
If at any intermediate valid time the trajectory prefix lies in K, prove this
persists around that time; then the whole valid trajectory lies there. -/
theorem trapped {K : Set (ℝ × E)} (hx : (0, x) ∈ K) (hc : IsClosed K)
    (h : ∀ r ∈ uIcc 0 t, r ≠ t → r ∈ X.times x →
      (∀ u ∈ uIcc 0 r, (u, X.flow u x) ∈ K) →
      ∀ᶠ u in 𝓝 r, (u, X.flow u x) ∈ K)
    (hs : s ∈ uIcc 0 t) (hm : s ∈ X.times x) :
    (s, X.flow s x) ∈ K := by
  let g (r : ℝ) := (r, X.flow r x)
  have hg : ContinuousOn g (uIcc 0 s) :=
    continuousOn_id.prodMk (X.solvesOn_flow_segment hm).continuousOn
  have ha : 0 ∈ g ⁻¹' K := by simpa [g]
  refine induction_uIcc (b := s)
    (inter_comm _ _ ▸ hg.preimage_isClosed_of_isClosed isClosed_Icc hc)
    ha (fun r hr hn hp => ?_) right_mem_uIcc
  have hne : r ≠ t := by
    rintro rfl
    apply hn
    rcases le_total 0 s with hs' | hs'
    · rw [uIcc_of_le hs'] at hr
      rw [uIcc_of_le hr.1] at hs
      exact hr.2.antisymm hs.2
    · rw [uIcc_of_ge hs'] at hr
      rw [uIcc_of_ge hr.2] at hs
      exact hs.1.antisymm hr.1
  exact h r (uIcc_subset_uIcc_left hs hr) hne (X.uIcc_subset_times hm hr)
    (fun _ hu => hp hu)

theorem dist_flow_le {B : ℝ} (ht : t ∈ X.times x)
    (h : ∀ r ∈ uIcc 0 t, ‖X.vec (X.flow r x)‖ ≤ B) :
    dist (X.flow t x) x ≤ B * |t| := by
  have hi := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (X.hasDerivAt_flow (X.uIcc_subset_times ht hr)).hasDerivWithinAt)
    h left_mem_uIcc right_mem_uIcc
  simpa [dist_eq_norm] using hi

private theorem abs_lt_aux {r : ℝ} (hr : r ∈ uIcc 0 t) (hne : r ≠ t) : |r| < |t| := by
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at hr
    rw [abs_of_nonneg hr.1, abs_of_nonneg ht]
    exact hr.2.lt_of_ne hne
  · rw [uIcc_of_ge ht] at hr
    rw [abs_of_nonpos hr.2, abs_of_nonpos ht]
    exact neg_lt_neg (hr.1.lt_of_ne (Ne.symm hne))

/-- Continue through any time when the ball of the maximum possible displacement
lies in the domain with the stated speed bound. -/
theorem flow_of_closedBall {B R : ℝ} (hd : closedBall x R ⊆ X.dom)
    (hv : ∀ y ∈ closedBall x R, ‖X.vec y‖ ≤ B)
    (hB : 0 ≤ B) (hr : B * |t| ≤ R) :
    t ∈ X.times x ∧ dist (X.flow t x) x ≤ B * |t| := by
  have hx : x ∈ closedBall x R :=
    mem_closedBall_self ((mul_nonneg hB (abs_nonneg _)).trans hr)
  rcases hB.eq_or_lt with rfl | hb
  · obtain ⟨h, e⟩ := X.flow_equilibrium (hd hx) (by simpa using hv _ hx) t
    exact ⟨h, by simp [e]⟩
  have hc : IsClosed {p : ℝ × E | p.2 ∈ closedBall x R} :=
    isClosed_closedBall.preimage continuous_snd
  have hi {s} (hs : s ∈ uIcc 0 t) (hm : s ∈ X.times x) : X.flow s x ∈ closedBall x R := by
    refine X.trapped ?_ hc ?_ hs hm
    · exact hx
    · intro r hr' hne hrt hp
      have hy : X.flow r x ∈ ball x R :=
        lt_of_le_of_lt (X.dist_flow_le hrt fun u hu => hv _ (hp u hu))
          ((mul_lt_mul_of_pos_left (abs_lt_aux hr' hne) hb).trans_le hr)
      exact ((X.hasDerivAt_flow hrt).continuousAt.eventually
        (isOpen_ball.mem_nhds hy)).mono fun _ hy => ball_subset_closedBall hy

  have ht : t ∈ X.times x := X.continue_of_bound (hd hx) hc (fun _ hp => hd hp)
    fun _ hs hm => ⟨hi hs hm, hv _ (hi hs hm)⟩
  exact ⟨ht, X.dist_flow_le ht fun _ hs => hv _ (hi hs (X.uIcc_subset_times ht hs))⟩

end VF
end OAI.MathematicalPhysics.NewtonianGravity

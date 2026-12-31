module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.WeakDefs
public import OAI.Analysis.AsymptoticField.Integral
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Envelope tests: basic algebra

We use the envelope and band notions of `WeakDefs`, allowing values
in Col vector spaces. Among the basic rules:

* `Band.weak`: band errors are weak errors.
* `Band.bil`, `Band.bil_weak`, `Weak.bil`: product rules, for contracting bilinear maps.
* `Weak.of_bound`, `Band.tiny`: use sup bounds instead of pairing with tests.
* `Weak.test_mod`: pair with a modulated envelope having a cost other than 1.

Most importantly, a band-bounded profile, e.g. a matrix profile,
can multiply weak errors: the costs just multiply, no other loss.
For band atoms this uses the modulated-test definition and product-to-sum;
for tiny errors this uses the supplementary sup bound in `Weak`.
-/

open OAI.Analysis
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.RotatingShear

open AsymptoticField Set Real

variable [Scale]

/-! ## The window and its margins -/

namespace Window

variable (W : Window)

theorem left_mem : W.a ∈ W.span := left_mem_uIcc
theorem right_mem : W.b ∈ W.span := right_mem_uIcc

theorem discount : exp (-W.δ) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr W.δ_pos.le)

theorem norm_Ω : ‖W.Ω‖ = exp W.ω := norm_cpowN _

theorem Ω_pos : 0 < W.Ω := cpowN_pos _

theorem core_sub : W.core ⊆ W.span := fun _ h => h.1

theorem norm_gap {s t : 𝓡} (hs : s ∈ W.span) (ht : t ∈ W.span) : ‖t - s‖ ≤ 1 :=
  (col_span (uIcc_subset_uIcc hs ht)).trans_eq W.length

theorem norm_mem {t : 𝓡} (ht : t ∈ W.span) : ‖t‖ ≤ 1 := by
  rw [← sub_add_cancel t W.a]
  trop [W.norm_a, W.norm_gap W.left_mem ht]

theorem norm_dir {v : 𝓡} (hv : v ∈ W.dirs) : ‖v‖ ≤ 1 := by
  change ‖v‖ ≤ exp _ at hv
  trop [hv, lin% W.ω_pos]

/-- Separation from window endpoint. -/
def margin : ℝ := exp (-9/10 * W.ω)
theorem margin_pos : 0 < W.margin := exp_pos _
theorem margin_lt_one : W.margin < 1 := by unfold margin; trop [lin% W.ω_pos]

def Far (x : 𝓡) : Prop := 0 < x ∧ W.margin ≤ ‖x‖

theorem far {x : 𝓡} (h : 0 ≤ x) (hn : W.margin ≤ ‖x‖) : W.Far x :=
  ⟨lt_of_le_of_ne h (norm_pos_iff.mp (W.margin_pos.trans_le hn)).symm, hn⟩

theorem core_iff {t : 𝓡} : t ∈ W.core ↔ W.Far (t - W.a) ∧ W.Far (W.b - t) := by
  simp only [core, span, uIcc_of_le W.lt.le, mem_ofPred_eq, mem_Icc]
  exact ⟨fun h => ⟨W.far (sub_nonneg.mpr h.1.1) h.2.1, W.far (sub_nonneg.mpr h.1.2) h.2.2⟩,
    fun h => ⟨⟨(sub_pos.mp h.1.1).le, (sub_pos.mp h.2.1).le⟩, h.1.2, h.2.2⟩⟩

theorem core_Ioo : W.core ⊆ Ioo W.a W.b := fun _ ht =>
  let ⟨l, r⟩ := W.core_iff.mp ht
  ⟨sub_pos.mp l.1, sub_pos.mp r.1⟩

theorem core_left : W.a ∉ W.core := fun h => lt_irrefl _ (W.core_Ioo h).1
theorem core_right : W.b ∉ W.core := fun h => lt_irrefl _ (W.core_Ioo h).2

section
variable {W}

theorem Far.mono {x y : 𝓡} (h : W.Far x) (hle : x ≤ y) : W.Far y :=
  ⟨h.1.trans_le hle, h.2.trans (norm_mono h.1.le hle)⟩

theorem Far.near {x y : 𝓡} (h : W.Far x) (hy : ‖x - y‖ < W.margin) : W.Far y := by
  have d := hy.trans_le h.2
  have l := col_lt h.1.le d
  rw [norm_sub_rev] at d
  exact ⟨by simpa using l, by rw [um_eq_of_near d]; exact h.2⟩

theorem not_core_near {t u : 𝓡} (ht : t ∉ W.core) (hu : dist u t < W.margin) : u ∉ W.core := by
  rw [core_iff] at ht ⊢
  rintro ⟨l, r⟩
  exact ht ⟨l.near (by simpa [dist_eq_norm] using hu),
    r.near (by rw [dist_comm] at hu; simpa [dist_eq_norm] using hu)⟩

theorem core_gap {t u : 𝓡} (hu : u ∈ W.core) (ht : t ∉ W.core) : W.margin ≤ ‖u - t‖ := by
  rw [← dist_eq_norm]
  exact le_of_not_gt fun hd => not_core_near ht hd hu

end

/-! ## Carriers and envelopes -/

theorem carrier_regular (k : ℤ) (r : 𝓡) : Regular (W.carrier k r) :=
  (((RegularOn.const _).mul RegularOn.id).add (RegularOn.const _)).wave.cre

theorem carrier_norm (k : ℤ) (r t : 𝓡) : ‖W.carrier k r t‖ ≤ 1 :=
  norm_ccos_le_one _

@[simp] theorem carrier_zero (r t : 𝓡) : W.carrier 0 r t = ccos r := by
  simp [carrier]

@[simp] theorem modulate_zero (φ : 𝓡 → 𝓡) : W.modulate 0 0 φ = φ := by
  ext; simp [modulate]

theorem modulate_mul (j k : ℤ) (r s : 𝓡) (φ ψ : 𝓡 → 𝓡) (t : 𝓡) :
    W.modulate j r φ t * W.modulate k s ψ t =
      W.modulate (j + k) (r + s) (fun x => φ x * ψ x / 2) t +
      W.modulate (j - k) (r - s) (fun x => φ x * ψ x / 2) t := by
  unfold modulate carrier
  set x := j / 2 * W.Ω * t + r
  set y := k / 2 * W.Ω * t + s
  rw [show ↑(j + k) / 2 * W.Ω * t + (r + s) = x + y by dsimp [x, y]; push_cast; ring,
      show ↑(j - k) / 2 * W.Ω * t + (r - s) = x - y by dsimp [x, y]; push_cast; ring,
      ccos_add x y, ccos_sub x y]
  ring

end Window

variable {W : Window} {m n : ℝ} {φ ψ : 𝓡 → 𝓡}

namespace Slow

theorem norm (h : Slow W φ m) (t : 𝓡) (ht : t ∈ W.span) : ‖φ t‖ ≤ m :=
  (h.jet t ht).norm

theorem nonneg (h : Slow W φ m) : 0 ≤ m := (h.jet _ W.left_mem).nonneg

theorem mono (h : Slow W φ m) (hm : m ≤ n) : Slow W φ n :=
  ⟨h.reg, fun t ht => (h.jet t ht).mono hm⟩

theorem const (z : 𝓡) : Slow W (fun _ => z) ‖z‖ :=
  ⟨.const _, fun _ _ => JetBound.const z⟩

theorem one : Slow W (fun _ => 1) 1 := by simpa using (const (W := W) 1)

theorem id : Slow W (fun x => x) 1 :=
  ⟨.id, fun _ ht => JetBound.id (W.norm_mem ht) (fun _ => W.norm_dir)⟩

theorem add (h : Slow W φ m) (g : Slow W ψ n) :
    Slow W (fun x => φ x + ψ x) (max m n) :=
  ⟨h.reg.add g.reg, fun t ht => (h.jet t ht).add (g.jet t ht)⟩

theorem sub (h : Slow W φ m) (g : Slow W ψ n) :
    Slow W (fun x => φ x - ψ x) (max m n) :=
  ⟨h.reg.sub g.reg, fun t ht => (h.jet t ht).sub (g.jet t ht)⟩

theorem mul (h : Slow W φ m) (g : Slow W ψ n) :
    Slow W (fun x => φ x * ψ x) (m * n) :=
  ⟨h.reg.mul g.reg, fun t ht => (h.jet t ht).mul (g.jet t ht)⟩

theorem affine (a b : 𝓡) : Slow W (fun t => a * t + b) (max ‖a‖ ‖b‖) :=
  (((const a).mul id).add (const b)).mono (by simp)

theorem half (h : Slow W φ m) : Slow W (fun x => φ x / 2) m := by
  simp only [div_eq_mul_inv]
  exact (h.mul (const _)).mono (by rw [norm_inv, norm_ofNat_col, inv_one, mul_one])

theorem mod_regular (h : Slow W φ m) (k : ℤ) (r : 𝓡) : Regular (W.modulate k r φ) :=
  h.reg.mul (W.carrier_regular k r)

theorem mod_norm (h : Slow W φ m) (k : ℤ) (r t : 𝓡) (ht : t ∈ W.span) :
    ‖W.modulate k r φ t‖ ≤ m := by
  rw [Window.modulate, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (W.carrier_norm ..)).trans (h.norm t ht)

theorem mod_ni (h : Slow W φ m) (k : ℤ) (r : 𝓡) :
    NearlyInternalOn (W.modulate k r φ) W.span :=
  (h.mod_regular k r).ni.onSet

theorem mod_low (h : Slow W φ m) (r : 𝓡) : Slow W (W.modulate 0 r φ) m := by
  unfold Window.modulate
  simp only [Window.carrier_zero]
  exact (h.mul (.const _)).mono (by trop [h.nonneg, norm_ccos_le_one r])

end Slow

namespace Bump

theorem test (h : Bump W φ 1) : Test W φ :=
  ⟨_, 0, 0, h, (W.modulate_zero φ).symm⟩

theorem modulate (h : Bump W φ 1) (k : ℤ) (r : 𝓡) : Test W (W.modulate k r φ) :=
  ⟨_, k, r, h, rfl⟩

theorem mono (h : Bump W φ m) (hm : m ≤ n) : Bump W φ n :=
  ⟨h.toSlow.mono hm, h.supp⟩

theorem mul (h : Bump W φ m) (g : Slow W ψ n) :
    Bump W (fun x => φ x * ψ x) (m * n) :=
  ⟨h.toSlow.mul g, fun t ht => by rw [h.supp t ht, zero_mul]⟩

theorem half (h : Bump W φ m) : Bump W (fun x => φ x / 2) m :=
  ⟨h.toSlow.half, fun t ht => by rw [h.supp t ht, zero_div]⟩

theorem mod_supp (h : Bump W φ m) (k : ℤ) (r t : 𝓡) (ht : t ∉ W.core) :
    W.modulate k r φ t = 0 := by rw [Window.modulate, h.supp t ht, zero_mul]

end Bump

namespace Test

theorem reg (h : Test W ψ) : Regular ψ := by
  obtain ⟨φ, k, r, hφ, rfl⟩ := h
  exact hφ.mod_regular k r

theorem ni (h : Test W ψ) : NearlyInternalOn ψ W.span :=
  h.reg.ni.onSet

theorem supp (h : Test W ψ) (t : 𝓡) (ht : t ∉ W.core) : ψ t = 0 := by
  obtain ⟨φ, k, r, hφ, rfl⟩ := h
  exact hφ.mod_supp _ _ t ht

theorem norm (h : Test W ψ) (t : 𝓡) : ‖ψ t‖ ≤ 1 := by
  by_cases ht : t ∈ W.core
  · obtain ⟨φ, k, r, hφ, rfl⟩ := h
    exact hφ.mod_norm k r t ht.1
  simp [h.supp t ht]

end Test

/-! ## Weak and band estimates -/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {f g : 𝓡 → X}

theorem Weak.mono (h : Weak W f m) (hm : m ≤ n) : Weak W f n :=
  ⟨h.ni, fun t ht => (h.bound t ht).trans hm, fun _ hψ => (h.test hψ).trans hm⟩

theorem Weak.nonneg (h : Weak W f m) : 0 ≤ m :=
  le_trans (by positivity) (h.bound _ W.left_mem)

variable [ModelVectorSpace X X₀]

namespace Window

theorem int_le (W : Window) {s t : 𝓡} (hs : s ∈ W.span) (ht : t ∈ W.span)
    (hf : NearlyInternalOn f W.span) (h : ∀ u ∈ W.span, ‖f u‖ ≤ m) : ‖intervalIntegral s t f‖ ≤ m :=
  let sub := uIcc_subset_uIcc hs ht
  norm_intervalIntegral_le_short (hf.mono sub) (W.norm_gap hs ht) (fun _ hu => h _ (sub hu))

omit [ModelVectorSpace X X₀] in
theorem pair_congr (hp : EqOn ψ φ W.span) (h : EqOn f g W.span) :
    W.pair ψ f = W.pair φ g :=
  intervalIntegral_congr fun _ ht => by rw [hp ht, h ht]

theorem pair_add (hp : NearlyInternalOn ψ W.span)
    (hf : NearlyInternalOn f W.span) (hg : NearlyInternalOn g W.span) :
    W.pair ψ (fun t => f t + g t) = W.pair ψ f + W.pair ψ g := by
  simp only [pair, smul_add]
  exact intervalIntegral_add (hp.smul hf) (hp.smul hg)

theorem add_pair (hp : NearlyInternalOn ψ W.span)
    (hq : NearlyInternalOn φ W.span) (hf : NearlyInternalOn f W.span) :
    W.pair (fun t => ψ t + φ t) f = W.pair ψ f + W.pair φ f := by
  simp only [pair, add_smul]
  exact intervalIntegral_add (hp.smul hf) (hq.smul hf)

theorem pair_sub (hp : NearlyInternalOn φ W.span)
    (hf : NearlyInternalOn f W.span) (hg : NearlyInternalOn g W.span) :
    W.pair φ (fun t => f t - g t) = W.pair φ f - W.pair φ g := by
  simp only [pair, smul_sub]
  exact intervalIntegral_sub (hp.smul hf) (hp.smul hg)

theorem sub_pair (hp : NearlyInternalOn ψ W.span)
    (hq : NearlyInternalOn φ W.span) (hf : NearlyInternalOn f W.span) :
    W.pair (fun t => ψ t - φ t) f = W.pair ψ f - W.pair φ f := by
  simp only [pair, sub_smul]
  exact intervalIntegral_sub (hp.smul hf) (hq.smul hf)

theorem smul_pair (hp : NearlyInternalOn ψ W.span) (hf : NearlyInternalOn f W.span) (z : 𝓡) :
    W.pair (fun t => z * ψ t) f = z • W.pair ψ f := by
  simp only [pair, mul_smul]
  exact intervalIntegral_smul (hp.smul hf) z

end Window

namespace Weak

omit [ModelVectorSpace X X₀] in
theorem congr (hf : Weak W f m) (h : EqOn g f W.span) : Weak W g m where
  ni := hf.ni.congr h
  bound t ht := h ht ▸ hf.bound t ht
  test _ hp := by
    rw [Window.pair_congr (fun _ _ => rfl) h]
    exact hf.test hp

theorem of_bound (hf : NearlyInternalOn f W.span) (h : ∀ t ∈ W.span, ‖f t‖ ≤ m) : Weak W f m where
  ni := hf
  bound t ht := (mul_le_of_le_one_left (norm_nonneg _) W.discount).trans (h t ht)
  test _ hp := W.int_le W.left_mem W.right_mem (hp.ni.smul hf)
    fun t ht => by trop [hp.norm t, h t ht]

theorem const (x : X) : Weak W (fun _ => x) ‖x‖ :=
  of_bound (.const x) (fun _ _ => le_rfl)

theorem zero : Weak W (fun _ => (0 : X)) 0 := by simpa using (const (W := W) (0 : X))

theorem add (hf : Weak W f m) (hg : Weak W g n) :
    Weak W (fun t => f t + g t) (max m n) := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  refine ⟨hf.ni.add hg.ni, fun t ht => ?_, fun _ hp => ?_⟩
  · trop [hf.bound t ht, hg.bound t ht]
  rw [Window.pair_add hp.ni hf.ni hg.ni]
  exact um_add' (hf.test hp) (hg.test hp)

theorem sum {ι : Type*} {s : Finset ι} {F : ι → 𝓡 → X} (hm : 0 ≤ m)
    (h : ∀ i ∈ s, Weak W (F i) m) : Weak W (fun t => ∑ i ∈ s, F i t) m := by
  simpa only [← Finset.sum_apply] using
    Finset.sum_induction F (fun f => Weak W f m)
      (fun _ _ a b => (a.add b).mono (max_le le_rfl le_rfl)) (zero.mono hm) h

/-- One harmonic preserves the test bound: product-to-sum gives two allowable tests. -/
theorem modulate (hf : Weak W f m) (h : Slow W ψ 1) (l : ℤ) (s : 𝓡) :
    Weak W (fun t => W.modulate l s ψ t • f t) m := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  refine ⟨(h.mod_ni l s).smul hf.ni, fun t ht => ?_, ?_⟩
  · trop [h.mod_norm l s t ht, hf.bound t ht]
  rintro _ ⟨φ, k, r, hφ, rfl⟩
  let θ := fun t => φ t * ψ t / 2
  have hθ : Bump W θ 1 := ((hφ.mul h).mono (by norm_num)).half
  simp_rw [Window.pair, ← mul_smul, Window.modulate_mul]
  change ‖W.pair (fun t => W.modulate (k + l) (r + s) θ t + W.modulate (k - l) (r - s) θ t) f‖ ≤ m
  rw [Window.add_pair (hθ.modulate ..).ni (hθ.modulate ..).ni hf.ni]
  exact um_add (hf.test (hθ.modulate ..)) (hf.test (hθ.modulate ..))

end Weak

/-- Rescale an envelope to unit cost on the span, preserving support. -/
theorem Slow.normalize (h : Slow W φ m) :
    ∃ z : 𝓡, ‖z‖ = m ∧ ∃ θ, Slow W θ 1 ∧ EqOn φ (fun t => z * θ t) W.span ∧
      ∀ t, φ t = 0 → θ t = 0 := by
  rcases h.nonneg.eq_or_lt with e | hpos
  · subst m
    refine ⟨0, norm_zero, φ, h.mono (by norm_num), fun t ht => ?_, fun _ e' => e'⟩
    simp only [zero_mul]
    exact norm_le_zero_iff.mp (h.norm _ ht)
  let z := cpowN (log m)
  have hz : ‖z‖ = m := by simp [z, exp_log hpos]
  have hn : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ hpos)
  refine ⟨z, hz, fun t => z⁻¹ * φ t, ?_, fun t _ => (mul_inv_cancel_left₀ hn _).symm,
    fun _ ht => by simp [ht]⟩
  exact ((const z⁻¹).mul h).mono (by rw [norm_inv, hz, inv_mul_cancel₀ hpos.ne'])

theorem Bump.factor (h : Bump W φ m) :
    ∃ z : 𝓡, ‖z‖ = m ∧ ∃ θ, Bump W θ 1 ∧ φ = fun t => z * θ t := by
  obtain ⟨z, hz, θ, hθ, eqn, supp⟩ := h.normalize
  refine ⟨z, hz, θ, ⟨hθ, fun t ht => supp t (h.supp t ht)⟩, funext fun t => ?_⟩
  by_cases ht : t ∈ W.core
  · exact eqn ht.1
  rw [h.supp t ht, supp t (h.supp t ht), mul_zero]

theorem Weak.test_mod (hf : Weak W f m) (h : Bump W φ n) (k : ℤ) (r : 𝓡) :
    ‖W.pair (W.modulate k r φ) f‖ ≤ n * m := by
  obtain ⟨z, hz, θ, hθ, rfl⟩ := h.factor
  have hp := hθ.modulate k r
  rw [show W.modulate k r (fun t => z * θ t) = fun t => z * W.modulate k r θ t from
    funext fun _ => mul_assoc ..]
  rw [Window.smul_pair hp.ni hf.ni z, norm_smul, hz]
  exact mul_le_mul_of_nonneg_left (hf.test hp) h.nonneg

namespace Band

theorem ni (h : Band W f m) : NearlyInternalOn f W.span := by
  induction h with
  | atom hp k r x => exact (hp.mod_ni k r).smul (.const x)
  | tiny hf => exact hf
  | mono _ _ ih => exact ih
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂

theorem norm (h : Band W f m) (t : 𝓡) (ht : t ∈ W.span) : ‖f t‖ ≤ m := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  induction h with
  | atom hp k r x => trop [hp.mod_norm k r t ht]
  | tiny _ h =>
    apply le_of_mul_le_mul_left _ (exp_pos (-W.δ))
    exact (mul_le_of_le_one_left (norm_nonneg _) W.discount).trans (h t ht)
  | mono _ hm ih => exact ih.trans hm
  | add _ _ ih₁ ih₂ => exact um_add' ih₁ ih₂

theorem weak (h : Band W f m) : Weak W f m :=
  Weak.of_bound h.ni h.norm

theorem nonneg (h : Band W f m) : 0 ≤ m := h.weak.nonneg

omit [ModelVectorSpace X X₀] in
theorem rejoin (h : Band W (fun t => f t - g t) m) (hg : Band W g n) (hm : m ≤ n) :
    Band W f n := by
  simpa only [sub_add_cancel, max_eq_right hm] using h.add hg

/-- Uniform approximation to discounted cost suffices. -/
theorem of_close (hf : Band W f m) (hg : NearlyInternalOn g W.span)
    (h : ∀ t ∈ W.span, ‖g t - f t‖ ≤ exp (-W.δ) * m) : Band W g m := by
  simpa using (tiny (hg.sub hf.ni) h).add hf

theorem congr (h : Band W f m) (eqn : EqOn g f W.span) : Band W g m :=
  h.of_close (h.ni.congr eqn) fun t ht => by
    simp [eqn ht, mul_nonneg (exp_nonneg _) h.nonneg]

section

omit [ModelVectorSpace X X₀]

theorem const (x : X) : Band W (fun _ => x) ‖x‖ := by
  simpa using atom (W := W) Slow.one 0 0 x

theorem zero : Band W (fun _ => (0 : X)) 0 := by simpa using (const (W := W) (0 : X))

theorem sum {ι : Type*} {s : Finset ι} {F : ι → 𝓡 → X} (hm : 0 ≤ m)
    (h : ∀ i ∈ s, Band W (F i) m) : Band W (fun t => ∑ i ∈ s, F i t) m := by
  simpa only [← Finset.sum_apply] using
    Finset.sum_induction F (fun f => Band W f m)
      (fun _ _ a b => (a.add b).mono (max_le le_rfl le_rfl)) (zero.mono hm) h

end

theorem modulate (hf : Band W f m) (h : Slow W ψ 1) (l : ℤ) (s : 𝓡) :
    Band W (fun t => W.modulate l s ψ t • f t) m := by
  induction hf with
  | @atom φ hφ k r x =>
    have hp := ((h.mul hφ).mono (one_mul _).le).half
    simp_rw [← mul_smul, Window.modulate_mul, add_smul]
    exact ((atom hp _ _ x).add (atom hp _ _ x)).mono (max_le le_rfl le_rfl)
  | tiny hn hb =>
    exact tiny ((h.mod_ni l s).smul hn) fun t ht => by trop [h.mod_norm l s t ht, hb t ht]
  | mono _ hm ih => exact ih.mono hm
  | add _ _ ih₁ ih₂ =>
    simp_rw [smul_add]
    exact ih₁.add ih₂

end Band

theorem Slow.band_mod (h : Slow W φ m) (k : ℤ) (r : 𝓡) : Band W (W.modulate k r φ) m := by
  obtain ⟨z, hz, θ, hθ, eqn, -⟩ := h.normalize
  refine ((Band.atom hθ k r z).mono hz.le).congr ?_
  intro t ht
  simp only [Window.modulate, eqn ht, smul_eq_mul]
  ring

theorem Slow.band (h : Slow W φ m) : Band W φ m := by
  simpa using h.band_mod 0 0

/-! ## Linear and bilinear rules -/

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [ModelVectorSpace Y Y₀]

/-- Helper to act by a linear map. We use near-internality (for moving
through integrals), and explicit bounds; no need for finite dimensionality.
Unbundled since we mostly use specific maps like matrix elements. -/
structure Lin (L : X → Y) (c : ℝ) : Prop where
  ni : NearlyInternal L
  add : ∀ x y, L (x + y) = L x + L y
  smul : ∀ (z : 𝓡) x, L (z • x) = z • L x
  bound : ∀ x, ‖L x‖ ≤ c * ‖x‖
  nonneg : 0 ≤ c

variable {L : X → Y} {c : ℝ}

omit [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] in
theorem Band.lin (hf : Band W f m) (h : Lin L c) :
    Band W (fun t => L (f t)) (c * m) := by
  induction hf with
  | atom hφ k r x =>
    simp_rw [h.smul]
    exact (Band.atom hφ k r (L x)).mono (h.bound x)
  | tiny hn hb =>
    refine tiny (h.ni.after hn) (fun t ht => ?_)
    rw [mul_left_comm]
    exact (h.bound _).trans (mul_le_mul_of_nonneg_left (hb t ht) h.nonneg)
  | mono _ hm ih => exact ih.mono (mul_le_mul_of_nonneg_left hm h.nonneg)
  | add _ _ ih₁ ih₂ =>
    simp_rw [h.add]
    rw [mul_max_of_nonneg _ _ h.nonneg]
    exact ih₁.add ih₂

theorem Lin.intervalIntegral_map {a b : 𝓡} (h : Lin L c) (hf : NearlyInternalOn f (uIcc a b)) :
    intervalIntegral a b (fun t => L (f t)) = L (intervalIntegral a b f) := by
  let T : X →L[𝓡] Y := ⟨⟨⟨L, h.add⟩, h.smul⟩, continuousOn_univ.mp h.ni.continuousOn⟩
  exact AsymptoticField.intervalIntegral_map hf (L := T) h.ni

theorem Lin.pair_map (h : Lin L c) (hp : NearlyInternalOn ψ W.span) (hf : NearlyInternalOn f W.span) :
    W.pair ψ (fun t => L (f t)) = L (W.pair ψ f) := by
  simp only [Window.pair, ← h.smul]
  exact h.intervalIntegral_map (hp.smul hf)

theorem Weak.lin (hf : Weak W f m) (h : Lin L c) :
    Weak W (fun t => L (f t)) (c * m) where
  ni := h.ni.after hf.ni
  bound t ht := by trop [h.bound (f t), hf.bound t ht, h.nonneg]
  test _ hp := by
    rw [h.pair_map hp.ni hf.ni]
    exact (h.bound _).trans (mul_le_mul_of_nonneg_left (hf.test hp) h.nonneg)

theorem Lin.of_clm [FiniteDimensional 𝓡 X] (T : X →L[𝓡] Y) : Lin T ‖T‖ :=
  ⟨.clm .id T, map_add T, map_smul T, T.le_opNorm, T.opNorm_nonneg⟩

section

variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
variable [ModelVectorSpace Z Z₀]

/-- Helper for bilinear rules. -/
structure Bil (B : X → Y → Z) : Prop where
  ni : NearlyInternal (Function.uncurry B)
  add_left : ∀ x x' y, B (x + x') y = B x y + B x' y
  add_right : ∀ x y y', B x (y + y') = B x y + B x y'
  smul_left : ∀ (z : 𝓡) x y, B (z • x) y = z • B x y
  smul_right : ∀ (z : 𝓡) x y, B x (z • y) = z • B x y
  bound : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖

variable {B : X → Y → Z} {g : 𝓡 → Y}

section
omit [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀]

theorem Bil.flip (h : Bil B) : Bil (fun y x => B x y) where
  ni := h.ni.after (.prod (.snd .id) (.fst .id))
  add_left y y' x := h.add_right x y y'
  add_right y x x' := h.add_left x x' y
  smul_left z y x := h.smul_right z x y
  smul_right z y x := h.smul_left z x y
  bound y x := (h.bound x y).trans_eq (mul_comm ..)

theorem Bil.right (h : Bil B) (x : X) : Lin (B x) ‖x‖ :=
  ⟨h.ni.after (.prod (.const _) .id), h.add_right x, fun z => h.smul_right z x,
    h.bound x, norm_nonneg x⟩

end

-- These next two inductions are parallel. For a band atom we can
-- factor through a fixed linear action followed by modulation. The
-- tiny-factor estimates are the only material difference.
omit [ModelVectorSpace X X₀] in
theorem Band.bil (hf : Band W f m) (hg : Band W g n) (h : Bil B) :
    Band W (fun t => B (f t) (g t)) (m * n) := by
  induction hf with
  | atom hφ k r x =>
    simp_rw [h.smul_left]
    exact (hg.lin (h.right x)).modulate hφ k r
  | @tiny f m hn hb =>
    exact .tiny (h.ni.after (hn.prod hg.ni)) fun t ht => by
      rw [← mul_assoc]
      exact (h.bound ..).trans (mul_le_mul_of_nonneg (hb t ht) (hg.norm t ht)
        (norm_nonneg _) hg.nonneg)
  | mono _ hm ih => exact ih.mono (mul_le_mul_of_nonneg_right hm hg.nonneg)
  | add _ _ ih₁ ih₂ =>
    simp_rw [h.add_left]
    rw [max_mul_of_nonneg _ _ hg.nonneg]
    exact ih₁.add ih₂

theorem Band.bil_weak (hf : Band W f m) (hg : Weak W g n) (h : Bil B) :
    Weak W (fun t => B (f t) (g t)) (m * n) := by
  induction hf with
  | atom hφ k r x =>
    simp_rw [h.smul_left]
    exact (hg.lin (h.right x)).modulate hφ k r
  | @tiny f m hn hb =>
    refine .of_bound (h.ni.after (hn.prod hg.ni)) (fun t ht => ?_)
    -- Even a sup bound works: the uniform tiny factor absorbs
    -- the pointwise loss in the weak bound.
    trop [h.bound (f t) (g t), hb t ht, hg.bound t ht, (tiny hn hb).nonneg]
  | mono _ hm ih => exact ih.mono (mul_le_mul_of_nonneg_right hm hg.nonneg)
  | add _ _ ih₁ ih₂ =>
    simp_rw [h.add_left]
    rw [max_mul_of_nonneg _ _ hg.nonneg]
    exact ih₁.add ih₂

theorem Weak.bil (hf : Weak W f m) (hg : Band W g n) (h : Bil B) :
    Weak W (fun t => B (f t) (g t)) (m * n) := by
  rw [mul_comm]
  exact hg.bil_weak hf h.flip

end

/-! ### Scalar multiplication -/

theorem Bil.smul : Bil (fun (z : 𝓡) (x : X) => z • x) where
  ni := .smul (.fst .id) (.snd .id)
  add_left := add_smul
  add_right := smul_add
  smul_left := mul_smul
  smul_right z r := smul_comm r z
  bound _ _ := (norm_smul ..).le

theorem Band.smul (hp : Band W φ m) (hf : Band W f n) :
    Band W (fun t => φ t • f t) (m * n) :=
  hp.bil hf .smul

theorem Weak.smul (hp : Weak W φ m) (hf : Band W f n) :
    Weak W (fun t => φ t • f t) (m * n) :=
  hp.bil hf .smul

theorem Band.mul (hp : Band W φ m) (hq : Band W ψ n) :
    Band W (fun t => φ t * ψ t) (m * n) :=
  hp.smul hq

theorem Weak.mul (hp : Weak W φ m) (hq : Band W ψ n) :
    Weak W (fun t => φ t * ψ t) (m * n) :=
  hp.smul hq

theorem Lin.smul_left (z : 𝓡) : Lin (fun x : X => z • x) ‖z‖ :=
  Bil.smul.right z

theorem Window.pair_const (h : NearlyInternalOn φ W.span) (x : X) :
    W.pair φ (fun _ => x) = intervalIntegral W.a W.b φ • x :=
  intervalIntegral_smul_const h x

theorem Window.pair_smul (hp : NearlyInternalOn ψ W.span) (hf : NearlyInternalOn f W.span) (z : 𝓡) :
    W.pair ψ (fun t => z • f t) = z • W.pair ψ f :=
  (Lin.smul_left z).pair_map hp hf

theorem Weak.smul_const (hf : Weak W f m) (z : 𝓡) :
    Weak W (fun t => z • f t) (‖z‖ * m) :=
  hf.lin (.smul_left z)

theorem Weak.neg (hf : Weak W f m) : Weak W (fun t => -(f t)) m := by
  simpa using hf.smul_const (-1)

theorem Weak.sub (hf : Weak W f m) (hg : Weak W g n) :
    Weak W (fun t => f t - g t) (max m n) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Band.smul_const (hf : Band W f m) (z : 𝓡) :
    Band W (fun t => z • f t) (‖z‖ * m) :=
  hf.lin (.smul_left z)

theorem Band.neg (hf : Band W f m) : Band W (fun t => -(f t)) m := by
  simpa using hf.smul_const (-1)

theorem Band.sub (hf : Band W f m) (hg : Band W g n) :
    Band W (fun t => f t - g t) (max m n) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Band.one : Band W (fun _ => (1 : 𝓡)) 1 :=
  Slow.one.band

end

/-! ## Vectors and matrices -/

section Space

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
variable [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {f : 𝓡 → X} {g : 𝓡 → Y} {p : 𝓡 → X × Y}

theorem Band.lin_one (hf : Band W f m) {L : X → Y} (h : Lin L 1) :
    Band W (fun t => L (f t)) m := (hf.lin h).mono (one_mul _).le

theorem Weak.lin_one [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]
    (hf : Weak W f m) {L : X → Y} (h : Lin L 1) :
    Weak W (fun t => L (f t)) m := (hf.lin h).mono (one_mul _).le

theorem Lin.fst : Lin (fun p : X × Y => p.1) 1 :=
  ⟨.fst .id, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => by rw [one_mul]; exact le_max_left .., zero_le_one⟩

theorem Lin.snd : Lin (fun p : X × Y => p.2) 1 :=
  ⟨.snd .id, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => by rw [one_mul]; exact le_max_right .., zero_le_one⟩

theorem Lin.inl : Lin (fun x : X => (x, (0 : Y))) 1 :=
  ⟨.prod .id (.const _), fun _ _ => by simp, fun _ _ => by simp,
    fun _ => by simp [Prod.norm_def], zero_le_one⟩

theorem Lin.inr : Lin (fun y : Y => ((0 : X), y)) 1 :=
  ⟨.prod (.const _) .id, fun _ _ => by simp, fun _ _ => by simp,
    fun _ => by simp [Prod.norm_def], zero_le_one⟩

theorem Band.prod (hf : Band W f m) (hg : Band W g n) :
    Band W (fun t => (f t, g t)) (max m n) := by
  simpa using (hf.lin_one (Lin.inl (Y := Y))).add (hg.lin_one .inr)

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]

theorem Weak.fst (hp : Weak W p m) : Weak W (fun t => (p t).1) m :=
  hp.lin_one .fst

theorem Weak.snd (hp : Weak W p m) : Weak W (fun t => (p t).2) m :=
  hp.lin_one .snd

end Space

section Pi

variable {ι : Type} [Fintype ι] {X : ι → Type} {X₀ : ι → ℕ → Type} [∀ i, Model (X i) (X₀ i)]
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝓡 (X i)]

theorem Lin.apply (i : ι) : Lin (fun f : ∀ j, X j => f i) 1 :=
  ⟨.apply .id i, fun _ _ => rfl, fun _ _ => rfl,
    fun x => by rw [one_mul]; exact norm_le_pi_norm x i, zero_le_one⟩

theorem Lin.single [DecidableEq ι] (i : ι) : Lin (Pi.single i : X i → ∀ j, X j) 1 where
  ni := by
    refine .pi fun j => ?_
    by_cases h : j = i
    · subst j
      simp only [Pi.single_eq_same]
      exact .id
    simp only [Pi.single_eq_of_ne h]
    exact .const _
  add := Pi.single_add i
  smul := Pi.single_smul i
  bound _ := by rw [one_mul, Pi.norm_single]
  nonneg := zero_le_one

variable {f : 𝓡 → ∀ j, X j}

theorem Band.apply (hf : Band W f m) (i : ι) : Band W (fun t => f t i) m :=
  hf.lin_one (.apply i)

theorem Band.pi (hm : 0 ≤ m) (h : ∀ i, Band W (fun t => f t i) m) :
    Band W f m := by
  classical
  have h' (i : ι) := (h i).lin_one (Lin.single (X := X) i)
  simpa only [Finset.univ_sum_single] using
    Band.sum (s := Finset.univ) hm (fun i _ => h' i)

variable [∀ i, ModelVectorSpace (X i) (X₀ i)]

theorem Window.pair_apply (hp : NearlyInternalOn ψ W.span) (hf : NearlyInternalOn f W.span) (i : ι) :
    W.pair ψ f i = W.pair ψ (fun t => f t i) :=
  ((Lin.apply i).pair_map hp hf).symm

end Pi

open scoped Matrix Matrix.Norms.Elementwise FastCol FastMatrix

variable {A : 𝓡 → AsymptoticMatrix3}

theorem Lin.entry (i j : Fin 3) : Lin (fun M : AsymptoticMatrix3 => M i j) 1 where
  ni := NearlyInternalOn.id.entry i j
  add _ _ := rfl
  smul _ _ := rfl
  bound M := by rw [one_mul]; exact M.norm_entry_le_entrywise_sup_norm
  nonneg := zero_le_one

theorem Lin.transpose : Lin (fun M : AsymptoticMatrix3 => Mᵀ) 1 where
  ni := NearlyInternalOn.id.transpose
  add _ _ := rfl
  smul _ _ := rfl
  bound _ := by rw [one_mul, Matrix.norm_transpose]
  nonneg := zero_le_one

theorem Lin.trace : Lin (fun M : AsymptoticMatrix3 => M.trace) 1 where
  ni := NearlyInternalOn.id.trace
  add := Matrix.trace_add
  smul := Matrix.trace_smul
  bound M := by rw [one_mul]; exact norm_trace_ultra M
  nonneg := zero_le_one

theorem Band.entry (h : Band W A m) (i j : Fin 3) : Band W (fun t => A t i j) m :=
  h.lin_one (.entry i j)

theorem Band.of_entry (hm : 0 ≤ m) (h : ∀ i j, Band W (fun t => A t i j) m) :
    Band W A m := by
  change Band W (fun t i j => A t i j) m
  exact .pi hm fun i => .pi hm (h i)

theorem Band.transpose (h : Band W A m) : Band W (fun t => (A t)ᵀ) m :=
  h.lin_one .transpose

theorem Weak.entry (h : Weak W A m) (i j : Fin 3) : Weak W (fun t => A t i j) m :=
  h.lin_one (.entry i j)

theorem Weak.transpose (h : Weak W A m) : Weak W (fun t => (A t)ᵀ) m :=
  h.lin_one .transpose

theorem Weak.trace (h : Weak W A m) :
    Weak W (fun t => (A t).trace) m :=
  h.lin_one .trace

theorem Window.pair_entry (hp : NearlyInternalOn ψ W.span) (hA : NearlyInternalOn A W.span)
    (i j : Fin 3) :
    W.pair ψ A i j = W.pair ψ (fun t => A t i j) :=
  ((Lin.entry i j).pair_map hp hA).symm

theorem Bil.matMul : Bil (fun (M : AsymptoticMatrix3) (N : AsymptoticMatrix3) => M * N) where
  ni := NearlyInternalOn.id.fst.matMul NearlyInternalOn.id.snd
  add_left := Matrix.add_mul
  add_right := Matrix.mul_add
  smul_left := Matrix.smul_mul
  smul_right z x y := Matrix.mul_smul x z y
  bound := norm_matMul_le

theorem Bil.mulVec : Bil (fun (M : AsymptoticMatrix3) v => M *ᵥ v) where
  ni := NearlyInternalOn.id.fst.mulVec NearlyInternalOn.id.snd
  add_left := Matrix.add_mulVec
  add_right := Matrix.mulVec_add
  smul_left := Matrix.smul_mulVec
  smul_right _ _ _ := Matrix.mulVec_smul ..
  bound := norm_mulVec_le

variable {B : 𝓡 → AsymptoticMatrix3}
variable {v : 𝓡 → AsymptoticVector3}

theorem Band.matMul (h : Band W A m) (k : Band W B n) :
    Band W (fun t => A t * B t) (m * n) :=
  h.bil k .matMul

theorem Band.mulVec (h : Band W A m) (k : Band W v n) :
    Band W (fun t => A t *ᵥ v t) (m * n) :=
  h.bil k .mulVec

theorem Band.matMul_weak (h : Band W A m) (k : Weak W B n) :
    Weak W (fun t => A t * B t) (m * n) :=
  h.bil_weak k .matMul

theorem Band.mulVec_weak (h : Band W A m) (k : Weak W v n) :
    Weak W (fun t => A t *ᵥ v t) (m * n) :=
  h.bil_weak k .mulVec

theorem Weak.matMul (h : Weak W A m) (k : Band W B n) :
    Weak W (fun t => A t * B t) (m * n) :=
  h.bil k .matMul

theorem Weak.mulVec (h : Weak W A m) (k : Band W v n) :
    Weak W (fun t => A t *ᵥ v t) (m * n) :=
  h.bil k .mulVec

end StableCascade.RotatingShear

end

end OAI.MathematicalPhysics.NavierStokes

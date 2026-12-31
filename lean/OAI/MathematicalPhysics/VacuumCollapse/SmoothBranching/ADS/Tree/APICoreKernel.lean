module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveTreeAPICoreProject
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Pair operators and kernels

Here are the basic tools for working with the quartic interaction and its
distributional kernel. We work with ordinary Schwartz kernels of
Schwartz-preserving operators, so no Schwartz kernel theorem is needed.

* Form, kernel as tempered distribution, Hermitian property,
  checking identities on tensors, uniqueness of representation.
* The pair-operator symmetries, encoded as `IsPairOp`. Equivalently
  (assuming Hermitian) the represented form has the `IsQuartic` properties.
* Elementary scaling and shear identities on the pair space.
* `WardSym`: key symmetries of the kernel, insensitive to leg flips.
  In particular the kernel is self-dual for the full Fourier transform.
* The differential consequences. The analysis is inspired by
  the oscillator (metaplectic) symmetry of Chapter Q. In particular we
  give Ward-identity tools for comparing the full momentum-conserving
  singularity:
  - `WardSym.box`: d'Alembertian in spinor space annihilates the kernel
    (family indexed by a row direction in ℝ²).
  - `WardSym.real`: the real simultaneous GL₂ Ward identity follows
    by commuting with multiplication by tangential momentum.
  - `WardSym.moment_box` and `WardSym.moment_imag`: the imaginary
    traceless generators on the leading radial moment are controlled in
    terms of higher moments, by commuting with multiplication by radial
    momentum.
  - `IsPairOp.comm_dilate`: exact dilation commutation.
* Finally `KernelAPI`, a contract for constructing the pair operator.

Uses `[SchAPI]`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Matrix Function Filter MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate Real
open scoped FastInstances FastInstances.Elementwise CartVolume

sb_fix_matrix

open scoped RealArith
open scoped FastComplex

attribute [local irreducible] spn

/-! ## Representations -/

variable {K L : PairOp} {B : Quartic} {f g : PairFn}

theorem represents_quartic (K : PairOp) : Represents K (quartic K) :=
  fun _ _ _ _ _ _ _ _ ↦ rfl

theorem hermitian_iff :
    Hermitian K ↔ ∀ ⦃f g⦄, Rapid f → Rapid g → ip2 (K f) g = ip2 f (K g) := by
  simp only [Hermitian, form, ip2_conj]
  exact ⟨fun h _ _ hf hg ↦ (h hg hf).symm, fun h _ _ hf hg ↦ (h hg hf).symm⟩

theorem Hermitian.ip (h : Hermitian K) (hf : Rapid f) (hg : Rapid g) :
    ip2 (K f) g = ip2 f (K g) :=
  hermitian_iff.mp h hf hg

section

variable [SchAPI]

theorem form_ext_tensor {F G : PairFn → PairFn → ℂ}
    (hF : ∀ ⦃g⦄, Rapid g → RapObs (fun f ↦ F f g))
    (hF' : ∀ ⦃f⦄, Rapid f → RapObs (F f))
    (hG : ∀ ⦃g⦄, Rapid g → RapObs (fun f ↦ G f g))
    (hG' : ∀ ⦃f⦄, Rapid f → RapObs (G f))
    (h : ∀ ⦃a b c d⦄, Rapid a → Rapid b → Rapid c → Rapid d →
      F (tensor a b) (tensor c d) = G (tensor a b) (tensor c d))
    (hf : Rapid f) (hg : Rapid g) : F f g = G f g :=
  (hF hg).ext_tensor (hG hg) (fun _ _ ha hb ↦
    (hF' (rapid_tensor ha hb)).ext_tensor (hG' (rapid_tensor ha hb))
      (fun _ _ ↦ h ha hb) hg) hf

namespace CRapOp

theorem form_left (hK : CRapOp K) (hg : Rapid g) :
    CRapObs (fun f ↦ form K f g) :=
  (cRapObs_ip2 hg).comp hK

theorem form_right (hK : CRapOp K) (hf : Rapid f) :
    RapObs (form K f) :=
  rapObs_ip2' (hK.rapid hf)

theorem ext_form (hK : CRapOp K) (hL : CRapOp L) (hf : Rapid f)
    (h : ∀ ⦃g⦄, Rapid g → form K f g = form L f g) : K f = L f :=
  ip2_ext (hK.rapid hf) (hL.rapid hf) h

theorem ext_quartic (hK : CRapOp K) (hL : CRapOp L)
    (h : ∀ ⦃a b c d⦄, Rapid a → Rapid b → Rapid c → Rapid d →
      quartic K a b c d = quartic L a b c d) (hf : Rapid f) : K f = L f :=
  hK.ext_form hL hf (fun _ hg ↦ form_ext_tensor
    (fun _ h ↦ (hK.form_left h).toRapObs) (fun _ h ↦ hK.form_right h)
    (fun _ h ↦ (hL.form_left h).toRapObs) (fun _ h ↦ hL.form_right h)
    h hf hg)

theorem form_bound (hK : CRapOp K) :
    ∃ n A, 0 < A ∧ ∀ ⦃f g⦄, Rapid f → Rapid g →
      ‖form K f g‖ ≤ A * spn n f * spn n g := by
  let n := Module.finrank ℝ Pr + 1
  obtain ⟨C, hC, hn⟩ := norm2_est (E := Pr)
  obtain ⟨m, D, hD, hd⟩ := hK.bound n
  refine ⟨max m n, C*C*D, by positivity, fun f g hf hg ↦
    (hg.ip2_le (hK.rapid hf)).trans ?_⟩
  let n' := max m n
  have hf' : norm2 (K f) ≤ C * (D * spn n' f) :=
    (hn (hK.rapid hf)).trans (mul_le_mul_of_nonneg_left ((hd hf).trans
      (mul_le_mul_of_nonneg_left (hf.spn_mono (le_max_left ..)) hD.le)) hC.le)
  have hg' : norm2 g ≤ C * spn n' g :=
    (hn hg).trans (mul_le_mul_of_nonneg_left (hg.spn_mono (le_max_right ..)) hC.le)
  exact (mul_le_mul hg' hf' (norm2_nonneg _) (by positivity)).trans
    (le_of_eq (by change _ = C * C * D * spn n' f * spn n' g; rarith))

theorem quartic_bound (hK : CRapOp K) :
    ∃ n A, 0 < A ∧ ∀ ⦃a b c d⦄, Rapid a → Rapid b → Rapid c → Rapid d →
      ‖quartic K a b c d‖ ≤ A * spn n a * spn n b * spn n c * spn n d := by
  obtain ⟨n, C, hC, hb⟩ := hK.form_bound
  refine ⟨n, C*2^n*2^n, by positivity, fun _ _ _ _ ha ha' hc hd ↦
    (hb (rapid_tensor ha ha') (rapid_tensor hc hd)).trans ?_⟩
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (spn_tensor ha ha' n) hC.le)
    (spn_tensor hc hd n) (spn_nonneg ..) (by positivity)).trans (by rarith)

end CRapOp

theorem Represents.unique (hk : Represents K B) (hl : Represents L B)
    (hK : CRapOp K) (hL : CRapOp L) (hf : Rapid f) :
    K f = L f :=
  hK.ext_quartic hL (fun _ _ _ _ ha hb hc hd ↦
    (hk ha hb hc hd).symm.trans (hl ha hb hc hd)) hf

omit [SchAPI] in
theorem form_smul (K : PairOp) (c : ℂ) (f g) :
    form (c • K) f g = c * form K f g :=
  ip2_smul_right ..

omit [SchAPI] in
theorem quartic_smul (K : PairOp) (z : ℂ) (a b c d) :
    quartic (z • K) a b c d = z * quartic K a b c d :=
  form_smul ..

theorem form_add (hK : CRapOp K) (hL : CRapOp L)
    (hf : Rapid f) (hg : Rapid g) :
    form (K+L) f g = form K f g + form L f g :=
  hg.ip2_add_right (hK.rapid hf) (hL.rapid hf)

theorem form_sub (hK : CRapOp K) (hL : CRapOp L)
    (hf : Rapid f) (hg : Rapid g) :
    form (K-L) f g = form K f g - form L f g :=
  hg.rapObs_ip2.sub (hK.rapid hf) (hL.rapid hf)

theorem quartic_add (hK : CRapOp K) (hL : CRapOp L) {a b c d}
    (ha : Rapid a) (hb : Rapid b) (hc : Rapid c) (hd : Rapid d) :
    quartic (K+L) a b c d = quartic K a b c d + quartic L a b c d :=
  form_add hK hL (rapid_tensor ha hb) (rapid_tensor hc hd)

theorem quartic_sub (hK : CRapOp K) (hL : CRapOp L) {a b c d}
    (ha : Rapid a) (hb : Rapid b) (hc : Rapid c) (hd : Rapid d) :
    quartic (K-L) a b c d = quartic K a b c d - quartic L a b c d :=
  form_sub hK hL (rapid_tensor ha hb) (rapid_tensor hc hd)

/-! ## Kernels -/

theorem rapid_tile (hf : Rapid f) (hg : Rapid g) : Rapid (tile f g) :=
  hf.tensor_mul hg.conj

namespace CRapOp

variable {φ : Quad → ℂ}

theorem kernel_map (hK : CRapOp K) :
    CRapOp (fun (φ : Quad → ℂ) D ↦ K (fun C ↦ φ (C,D)) D) := by
  have h : Lin (fun D : Pr ↦ (D,D)) := Lin.id.prod Lin.id
  exact (h.tame (fun _ _ e ↦ congrArg Prod.fst e)).toCRapOp.comp
    (hK.inner.comp tame_swap.toCRapOp)

theorem integrable_kernel (hK : CRapOp K) (hφ : Rapid φ) :
    Integrable (fun D ↦ K (fun C ↦ φ (C,D)) D) :=
  (hK.kernel_map.rapid hφ).integrable

theorem kernel_obs (hK : CRapOp K) : CRapObs (kernel K) :=
  cRapObs_integral.comp hK.kernel_map

omit [SchAPI] in
theorem kernel_tile (hK : CRapOp K) (hf : Rapid f) (g) :
    kernel K (tile f g) = form K f g := by
  refine integral_congr_ae (.of_forall fun D ↦ ?_)
  have h : (fun C ↦ tile f g (C,D)) = conj (g D) • f := funext fun _ ↦ mul_comm ..
  dsimp only
  rw [h, hK.csmul _ hf]
  rfl

theorem ext_kernel (hK : CRapOp K) (hL : CRapOp L)
    (h : ∀ ⦃φ⦄, Rapid φ → kernel K φ = kernel L φ) (hf : Rapid f) :
    K f = L f := by
  refine hK.ext_form hL hf fun _ hg ↦ ?_
  rw [← hK.kernel_tile hf, ← hL.kernel_tile hf]
  exact h (rapid_tile hf hg)

end CRapOp

theorem kernel_congr (h : ∀ ⦃f⦄, Rapid f → K f = L f) {φ : Quad → ℂ}
    (hφ : Rapid φ) :
    kernel K φ = kernel L φ :=
  integral_congr_ae (.of_forall fun D ↦ congrFun (h (hφ.slice' D)) D)

omit [SchAPI] in
theorem kernel_smul (K : PairOp) (c : ℂ) (φ) :
    kernel (c • K) φ = c * kernel K φ :=
  integral_const_mul _ _

theorem kernel_add (hK : CRapOp K) (hL : CRapOp L) {φ} (hφ : Rapid φ) :
    kernel (K+L) φ = kernel K φ + kernel L φ :=
  integral_add (hK.integrable_kernel hφ) (hL.integrable_kernel hφ)

theorem kernel_sub (hK : CRapOp K) (hL : CRapOp L) {φ} (hφ : Rapid φ) :
    kernel (K-L) φ = kernel K φ - kernel L φ :=
  integral_sub (hK.integrable_kernel hφ) (hL.integrable_kernel hφ)

theorem ext_tile {S T : (Quad → ℂ) → ℂ} (hS : RapObs S) (hT : RapObs T)
    (h : ∀ ⦃f g⦄, Rapid f → Rapid g → S (tile f g) = T (tile f g))
    {φ} (hφ : Rapid φ) : S φ = T φ :=
  hS.ext_tensor hT (fun f g hf hg ↦ by
    have H := h hf hg.conj
    unfold tile at H
    simpa only [starRingEnd_self_apply] using H) hφ

/-! ## Operator symmetries -/

namespace IsPairOp

omit [SchAPI] in
theorem form_project_in (h : IsPairOp K) (hf : Rapid f) (g) :
    form K (project f) g = form K f g := by
  rw [form, h.project_in hf]
  rfl

theorem form_project_out (h : IsPairOp K) (hf : Rapid f) (hg : Rapid g) :
    form K f (project g) = form K f g := by
  rw [form, ip2_project hg (h.rapid hf), h.project_out hf]
  rfl

omit [SchAPI] in
theorem charged (h : IsPairOp K) (hf : Rapid f) : Charged weights (K f) :=
  ((project_eq_iff (h.rapid hf).continuous).mp (h.project_out hf)).1

omit [SchAPI] in
theorem symmetric (h : IsPairOp K) (hf : Rapid f) : exchange (K f) = K f :=
  ((project_eq_iff (h.rapid hf).continuous).mp (h.project_out hf)).2

omit [SchAPI] in
theorem equal (h : IsPairOp K) (hf : Rapid f) (hg : Rapid g)
    (he : project f = project g) : K f = K g := by
  rw [← h.project_in hf, he, h.project_in hg]

theorem apply_projectCh (h : IsPairOp K) (hf : Rapid f) :
    K (projectCh f) = K f :=
  h.equal (rapid_projectCh hf) hf (project_projectCh hf.continuous)

theorem apply_exchange (h : IsPairOp K) (hf : Rapid f) :
    K (exchange f) = K f :=
  h.equal (rapid_exchange hf) hf (project_exchange f)

theorem apply_twist (h : IsPairOp K) (hf : Rapid f) (t) :
    K (twist weights t f) = K f :=
  h.equal (rapid_twist weights hf t) hf (project_twist hf.continuous t)

theorem isft (h : IsPairOp K) (hf : Rapid f) :
    K (iSFT f) = iSFT (K f) := by
  have hi := h.sft hf.isft
  rw [hf.SFT_iSFT] at hi
  rw [hi, (h.rapid hf.isft).iSFT_SFT]

omit [SchAPI] in
theorem form_chirp (h : IsPairOp K) (hf : Rapid f) (g x) :
    form K (pairChirp x f) (pairChirp x g) = form K f g := by
  rw [form, h.chirp x hf, ip2_pairChirp]
  rfl

theorem form_sft (h : IsPairOp K) (hf : Rapid f) (hg : Rapid g) :
    form K (SFT f) (SFT g) = form K f g := by
  rw [form, h.sft hf]
  exact hg.ip2_SFT (h.rapid hf)

theorem op_add (hK : IsPairOp K) (hL : IsPairOp L) : IsPairOp (K+L) where
  toCRapOp := hK.toCRapOp.op_add hL.toCRapOp
  project_in _ hf := by rw [Pi.add_apply, hK.project_in hf, hL.project_in hf]; rfl
  project_out _ hf := by rw [Pi.add_apply, tame_project.add (hK.rapid hf) (hL.rapid hf),
    hK.project_out hf, hL.project_out hf]
  chirp x _ hf := by rw [Pi.add_apply, Pi.add_apply, hK.chirp x hf, hL.chirp x hf,
    (cRapOp_pairChirp x).add (hK.rapid hf) (hL.rapid hf)]
  sft _ hf := by rw [Pi.add_apply, Pi.add_apply, hK.sft hf, hL.sft hf,
    rapOp_SFT.add (hK.rapid hf) (hL.rapid hf)]

theorem op_smul (hK : IsPairOp K) (c : ℂ) : IsPairOp (c • K) where
  toCRapOp := hK.toCRapOp.op_smul c
  project_in _ hf := by rw [Pi.smul_apply, hK.project_in hf]; rfl
  project_out _ hf := by rw [Pi.smul_apply, tame_project.csmul c (hK.rapid hf), hK.project_out hf]
  chirp x _ hf := by rw [Pi.smul_apply, Pi.smul_apply, hK.chirp x hf,
    (cRapOp_pairChirp x).csmul c (hK.rapid hf)]
  sft _ hf := by rw [Pi.smul_apply, Pi.smul_apply, hK.sft hf, SFT_smul]

theorem op_neg (h : IsPairOp K) : IsPairOp (-K) := by
  simpa only [neg_one_smul] using h.op_smul (-1)

theorem op_sub (hK : IsPairOp K) (hL : IsPairOp L) : IsPairOp (K-L) := by
  rw [sub_eq_add_neg]
  exact hK.op_add hL.op_neg

theorem isQuartic (h : IsPairOp K) (hh : Hermitian K) :
    IsQuartic (quartic K) where
  add _ _ _ _ _ ha ha' hb hc hd := by
    unfold quartic
    rw [tensor_add_left]
    exact (h.form_left (rapid_tensor hc hd)).add (rapid_tensor ha hb) (rapid_tensor ha' hb)
  smul z _ _ _ _ ha hb hc hd := by
    unfold quartic
    rw [tensor_smul_left]
    exact (h.form_left (rapid_tensor hc hd)).csmul z (rapid_tensor ha hb)
  bound := h.quartic_bound
  proj _ _ _ _ ha hb _ _ := by
    unfold quartic form
    rw [h.equal (rapid_tensor (Grav.rapid_proj ha) hb) (rapid_tensor ha hb)
      (project_tensor_proj_left ..)]
  swap _ _ _ _ ha hb _ _ := by
    unfold quartic form
    rw [h.equal (rapid_tensor ha hb) (rapid_tensor hb ha) (project_tensor_swap ..)]
  herm _ _ _ _ ha hb hc hd := hh (rapid_tensor ha hb) (rapid_tensor hc hd)
  chirp x _ _ _ _ ha hb _ _ := by
    unfold quartic
    rw [← pairChirp_tensor, ← pairChirp_tensor, h.form_chirp (rapid_tensor ha hb)]
  sft _ _ _ _ ha hb hc hd := by
    unfold quartic
    rw [← SFT_tensor ha hb, ← SFT_tensor hc hd]
    exact h.form_sft (rapid_tensor ha hb) (rapid_tensor hc hd)

end IsPairOp

/-! ## Checking symmetries on tensors -/

namespace CRapOp

theorem hermitian_of_quartic (h : CRapOp K) (r : Represents K B) (q : IsQuartic B) :
    Hermitian K :=
  hermitian_iff.mpr fun _ _ hf hg ↦ form_ext_tensor
    (fun _ h' ↦ (rapObs_ip2' h').comp h.toRapOp)
    (fun _ h' ↦ (h.rapid h').rapObs_ip2)
    (fun _ h' ↦ rapObs_ip2' (h.rapid h'))
    (fun _ h' ↦ (h.form_left h').toRapObs)
    (fun _ _ _ _ ha hb hc hd ↦ by
      rw [← ip2_conj]
      change conj (quartic K _ _ _ _) = quartic K _ _ _ _
      rw [← r ha hb hc hd, ← r hc hd ha hb, ← q.herm hc hd ha hb]) hf hg

theorem exchange_of_quartic (h : CRapOp K) (r : Represents K B) (q : IsQuartic B)
    (hf : Rapid f) : K (exchange f) = K f := by
  refine (h.comp tame_exchange.toCRapOp).ext_quartic h (fun _ _ _ _ ha hb hc hd ↦ ?_) hf
  dsimp only [quartic, form]
  rw [exchange_tensor]
  change quartic K _ _ _ _ = quartic K _ _ _ _
  rw [← r hb ha hc hd, ← r ha hb hc hd]
  exact q.swap hb ha hc hd

theorem projectCh_of_quartic (h : CRapOp K) (r : Represents K B) (q : IsQuartic B)
    (hf : Rapid f) : K (projectCh f) = K f := by
  refine (h.comp tame_projectCh.toCRapOp).ext_quartic h (fun _ _ _ _ ha hb hc hd ↦ ?_) hf
  dsimp only [quartic, form]
  rw [projectCh_tensor]
  change quartic K _ _ _ _ = quartic K _ _ _ _
  have hp := Grav.rapid_proj hb
  rw [← r (Grav.rapid_proj ha) hp hc hd, ← r ha hb hc hd,
    q.proj ha hp hc hd, q.swap ha hp hc hd, q.proj hb ha hc hd, q.swap hb ha hc hd]

theorem project_of_quartic (h : CRapOp K) (r : Represents K B) (q : IsQuartic B)
    (hf : Rapid f) : K (project f) = K f := by
  rw [project_alt hf, h.projectCh_of_quartic r q (rapid_symmetrize hf), symmetrize,
    h.csmul _ (hf.add (rapid_exchange hf)), h.add hf (rapid_exchange hf),
    h.exchange_of_quartic r q hf, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem comm_of_quartic (h : CRapOp K) (r : Represents K B)
    {T : PairOp} (hT : CRapOp T)
    (hu : ∀ ⦃f g⦄, Rapid f → Rapid g → ip2 (T f) (T g) = ip2 f g)
    (hs : ∀ ⦃f⦄, Rapid f → ∃ g, Rapid g ∧ T g = f)
    {U : GravOsc → GravOsc} (hU : ∀ ⦃a⦄, Rapid a → Rapid (U a))
    (ht : ∀ ⦃a b⦄, Rapid a → Rapid b → T (tensor a b) = tensor (U a) (U b))
    (hB : ∀ ⦃a b c d⦄, Rapid a → Rapid b → Rapid c → Rapid d →
      B (U a) (U b) (U c) (U d) = B a b c d)
    (hf : Rapid f) : K (T f) = T (K f) := by
  refine ip2_ext (h.rapid (hT.rapid hf)) (hT.rapid (h.rapid hf)) (fun _ hg ↦ ?_)
  obtain ⟨g,hg',rfl⟩ := hs hg
  rw [hu hg' (h.rapid hf)]
  change form K (T f) (T g) = form K f g
  refine form_ext_tensor (F := fun f g ↦ form K (T f) (T g))
    (fun _ h' ↦ ((h.form_left (hT.rapid h')).comp hT).toRapObs)
    (fun _ h' ↦ (h.form_right (hT.rapid h')).comp hT.toRapOp)
    (fun _ h' ↦ (h.form_left h').toRapObs)
    (fun _ h' ↦ h.form_right h')
    (fun _ _ _ _ ha hb hc hd ↦ ?_) hf hg'
  rw [ht ha hb, ht hc hd]
  change quartic K _ _ _ _ = quartic K _ _ _ _
  rw [← r (hU ha) (hU hb) (hU hc) (hU hd), ← r ha hb hc hd]
  exact hB ha hb hc hd

theorem isPairOp (h : CRapOp K) (r : Represents K B) (q : IsQuartic B) :
    IsPairOp K where
  toCRapOp := h
  project_in _ := h.project_of_quartic r q
  project_out _ hf := by
    refine ip2_ext' (rapid_project (h.rapid hf)) (h.rapid hf) (fun _ hg ↦ ?_)
    have hh := h.hermitian_of_quartic r q
    rw [ip2_project (h.rapid hf) hg, hh.ip hf (rapid_project hg), h.project_of_quartic r q hg,
      hh.ip hf hg]
  chirp x _ := h.comm_of_quartic r (cRapOp_pairChirp x)
    (fun _ _ _ _ ↦ ip2_pairChirp ..)
    (fun _ hf ↦ ⟨_, rapid_pairChirp (-x) hf, pairChirp_pairChirp_neg ..⟩)
    (fun _ ha ↦ rapid_chirp x ha) (fun _ _ _ _ ↦ pairChirp_tensor ..) (q.chirp x)
  sft _ := h.comm_of_quartic r tame_SFT.toCRapOp
    (fun _ _ hf hg ↦ hf.ip2_SFT hg)
    (fun _ hf ↦ ⟨_, hf.isft, hf.SFT_iSFT⟩)
    (fun _ ha ↦ ha.sft) (fun _ _ ha hb ↦ SFT_tensor ha hb) q.sft

theorem isQuartic_iff (h : CRapOp K) :
    IsQuartic (quartic K) ↔ IsPairOp K ∧ Hermitian K :=
  ⟨fun q ↦ ⟨h.isPairOp (represents_quartic K) q,
    h.hermitian_of_quartic (represents_quartic K) q⟩,
  fun h ↦ h.1.isQuartic h.2⟩

end CRapOp

/-! ## Kernel Ward symmetries -/

/-- Key kernel symmetries. The first slots have positive and second negative
sign in `balance`; legs may be flipped independently beforehand.

Besides momentum conservation (expressed as invariance under the phases
generated by `balance`), the kernel is self-dual for Fourier transform in
all variables. This last formulation uses evenness of projected states. -/
structure WardSym (T : (Quad → ℂ) → ℂ) : Prop extends CRapObs T where
  shift (x : V 3) ⦃φ⦄ : Rapid φ → T (PhaseMul.shift balance x φ) = T φ
  selfDual ⦃φ⦄ : Rapid φ → T (SFT φ) = T φ

theorem WardSym.pre_ortho {T} (h : WardSym T) {M : Quad → Quad}
    (hM : Ortho M) (hb : ∀ X, balance (M X) = balance X) :
    WardSym (fun φ ↦ T (fun X ↦ φ (M X))) where
  toCRapObs := h.toCRapObs.comp hM.tame.toCRapOp
  shift x _ hφ := by
    simp only [PhaseMul.shift, hb]
    exact h.shift x (hM.rapid hφ)
  selfDual _ hφ := by rw [← hM.SFT_comp, h.selfDual (hM.rapid hφ)]

theorem SFT_tile (hf : Rapid f) (hg : Rapid g) :
    SFT (tile f g) = tile (SFT f) (iSFT g) := by
  unfold tile
  rw [hf.SFT_tensor hg.conj, SFT_conj]

omit [SchAPI] in
theorem shift_tile (x : V 3) (f g) :
    PhaseMul.shift balance x (tile f g) = tile (pairChirp x f) (pairChirp x g) := by
  funext X
  simp only [PhaseMul.shift, balance, tile, pairChirp, pairing_pi, sub_dotProduct,
    map_mul, conj_cis]
  rw [sub_eq_add_neg, cis_add, mul_mul_mul_comm]

theorem IsPairOp.wardSym (h : IsPairOp K) : WardSym (kernel K) where
  toCRapObs := h.kernel_obs
  shift x _ hφ := by
    refine ext_tile (h.kernel_obs.comp
      (PhaseMul.cRapOp_shift qua_balance.temp x)).toRapObs
      h.kernel_obs.toRapObs (fun _ _ hf _ ↦ ?_) hφ
    rw [shift_tile, h.kernel_tile (rapid_pairChirp x hf), h.kernel_tile hf]
    exact h.form_chirp hf _ x
  selfDual _ hφ := by
    refine ext_tile (h.kernel_obs.comp tame_SFT.toCRapOp).toRapObs
      h.kernel_obs.toRapObs (fun _ _ hf hg ↦ ?_) hφ
    rw [SFT_tile hf hg, h.kernel_tile hf.sft, h.kernel_tile hf, form, h.sft hf,
      ← hg.isft.ip2_SFT (h.rapid hf).sft, hg.SFT_iSFT, (h.rapid hf).SFT_SFT,
      funext (h.charged hf).even]
    rfl

theorem WardSym.flips {T} (h : WardSym T) (s : Branch) :
    WardSym (fun φ ↦ T (fun X ↦ φ (quadFlips s X))) :=
  h.pre_ortho (ortho_quadFlips s) (balance_quadFlips s)

def quadPhases (u v : ℝ × ℝ) (X : Quad) : Quad :=
  (phases u X.1, phases v X.2)

omit [SchAPI] in
theorem ortho_quadPhases (u v : ℝ × ℝ) : Ortho (quadPhases u v) :=
  (ortho_phases u).prod (ortho_phases v)

theorem IsPairOp.kernel_phases (h : IsPairOp K) {φ} (hφ : Rapid φ) (u v) :
    character weights u * conj (character weights v) *
      kernel K (fun X ↦ φ (quadPhases u v X)) = kernel K φ := by
  let c := character weights u * conj (character weights v)
  have he := ortho_quadPhases u v
  rw [← smul_eq_mul, ← h.kernel_obs.csmul c (he.rapid hφ)]
  refine ext_tile (h.kernel_obs.comp
    (he.tame.toCRapOp.op_smul c)).toRapObs
    h.kernel_obs.toRapObs (fun f g hf _ ↦ ?_) hφ
  have e : c • (fun X ↦ tile f g (quadPhases u v X)) =
      tile (twist weights u f) (twist weights v g) := by
    funext X
    simp only [Pi.smul_apply, smul_eq_mul, c, tile, twist, quadPhases, map_mul]
    exact mul_mul_mul_comm ..
  rw [e, h.kernel_tile (rapid_twist weights hf u), h.kernel_tile hf,
    form, h.apply_twist hf, form]
  calc
    _ = ip2 (twist weights v g) (twist weights v (K f)) := by rw [h.charged hf v]
    _ = _ := ip2_twist ..

end

/-! ## Dilation -/

theorem finrank_pr : Module.finrank ℝ Pr = 8 := by
  simp only [Pr, V, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]

theorem integral_comp_smul_pr (f : PairFn) (r : ℝ) :
    ∫ C, f (r • C) = (r^8)⁻¹ • ∫ C, f C := by
  rw [Measure.integral_comp_smul, finrank_pr,
    abs_of_nonneg (inv_nonneg.mpr ((by decide : Even 8).pow_nonneg r))]

section

variable (r s : ℝ) (f g : PairFn)

theorem dilate_apply (C) :
    dilate r f C = (r : ℂ)^4 * f (r • C) := by
  rw [dilate, Complex.real_smul, Complex.ofReal_pow]

theorem dilate_one : dilate 1 f = f := by
  funext C; simp [dilate]

theorem dilate_zero : dilate 0 f = 0 := by
  funext C; simp [dilate]

theorem dilate_mul :
    dilate (r*s) f = dilate r (dilate s f) := by
  funext C
  simp only [dilate, mul_pow, smul_smul]
  rw [mul_comm r s]

theorem dilate_comm : dilate r (dilate s f) = dilate s (dilate r f) := by
  rw [← dilate_mul, ← dilate_mul, mul_comm]

theorem dilate_inv_dilate (h : r ≠ 0) :
    dilate r⁻¹ (dilate r f) = f := by
  rw [← dilate_mul, inv_mul_cancel₀ h, dilate_one]

theorem dilate_dilate_inv (h : r ≠ 0) :
    dilate r (dilate r⁻¹ f) = f := by
  rw [dilate_comm, dilate_inv_dilate _ _ h]

theorem dilate_smul (c : ℂ) :
    dilate r (c • f) = c • dilate r f :=
  funext fun C ↦ smul_comm (r^4) c (f (r • C))

theorem dilate_exchange :
    dilate r (exchange f) = exchange (dilate r f) := rfl

theorem twist_dilate (k t) :
    twist k t (dilate r f) = dilate r (twist k t f) := by
  funext C
  simp only [twist, dilate_apply, (lin_phases t).map_smul]
  exact mul_left_comm ..

theorem projectAs_dilate (k) :
    projectAs k (dilate r f) = dilate r (projectAs k f) := by
  funext C
  rw [projectAs]
  simp only [twist_dilate]
  simp only [dilate_apply, integral_const_mul]
  rfl

theorem projectCh_dilate :
    projectCh (dilate r f) = dilate r (projectCh f) :=
  projectAs_dilate ..

theorem symmetrize_dilate :
    symmetrize (dilate r f) = dilate r (symmetrize f) := by
  simp only [symmetrize, dilate_smul, ← dilate_exchange]
  funext C
  simp only [Pi.smul_apply, Pi.add_apply, dilate_apply, mul_add]

theorem project_dilate :
    project (dilate r f) = dilate r (project f) := by
  unfold project
  rw [projectCh_dilate, symmetrize_dilate]

theorem dilate_pairChirp (x) :
    dilate r (pairChirp x f) = pairChirp (r^2 • x) (dilate r f) := by
  funext C
  simp only [dilate_apply, pairChirp, qua_total.smul, smul_dotProduct, dotProduct_smul]
  exact mul_left_comm ..

theorem pairChirp_dilate (x) :
    pairChirp x (dilate r f) = dilate r (pairChirp (r⁻¹^2 • x) f) := by
  rcases eq_or_ne r 0 with rfl|h
  · funext C; simp [pairChirp, dilate]
  rw [dilate_pairChirp, inv_pow, smul_inv_smul₀ (pow_ne_zero _ h)]

end

theorem ip2_dilate {r : ℝ} (hr : r ≠ 0) (f g) :
    ip2 (dilate r f) (dilate r g) = ip2 f g := by
  calc
    _ = (r^8) • ∫ C, conj (f (r • C)) * g (r • C) := by
      rw [← integral_smul]
      refine integral_congr_ae (.of_forall fun _ ↦ ?_)
      simp only [dilate_apply, map_mul, map_pow, Complex.conj_ofReal,
        Complex.real_smul, Complex.ofReal_pow]
      rw [mul_mul_mul_comm, ← pow_add]
    _ = _ := by
      rw [integral_comp_smul_pr (fun C ↦ conj (f C) * g C),
        smul_inv_smul₀ (pow_ne_zero _ hr)]
      rfl

theorem norm2_dilate {r : ℝ} (hr : r ≠ 0) (f) :
    norm2 (dilate r f) = norm2 f := by
  have h := ip2_dilate hr f f
  rw [ip2_self, ip2_self, Complex.ofReal_inj,
    sq_eq_sq₀ (norm2_nonneg _) (norm2_nonneg _)] at h
  exact h

theorem SFT_dilate (r : ℝ) (f : PairFn) :
    SFT (dilate r f) = dilate r⁻¹ (SFT f) := by
  rcases eq_or_ne r 0 with rfl|hr
  · funext ξ; simp [dilate_zero, SFT]
  funext ξ
  let g : PairFn := fun C ↦ Complex.exp (-Complex.I * pairing (r⁻¹ • ξ) C) * f C
  have he (C) : Complex.exp (-Complex.I * pairing ξ C) * dilate r f C =
      (r:ℂ)^4 * g (r • C) := by
    rw [dilate_apply, mul_left_comm]
    unfold g
    rw [pairing_smul, smul_pairing, mul_inv_cancel_left₀ hr]
  rw [SFT]
  simp_rw [he]
  rw [integral_const_mul, integral_comp_smul_pr g, dilate_apply]
  change _ = _ * ((sftConst Pr : ℂ) * ∫ C, g C)
  have hc : (r:ℂ)^4 * ((r:ℂ)^8)⁻¹ = (r:ℂ)⁻¹^4 := by
    have : (r:ℂ) ≠ 0 := by exact_mod_cast hr
    field_simp
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    ← mul_assoc ((r:ℂ)^4), hc, mul_left_comm, Complex.ofReal_inv]

theorem iSFT_dilate (r : ℝ) (f : PairFn) :
    iSFT (dilate r f) = dilate r⁻¹ (iSFT f) := by
  funext ξ
  rw [iSFT, SFT_dilate, dilate, dilate, smul_neg, iSFT]

section

variable [SchAPI]

theorem tame_dilate (r : ℝ) : TameOp 0 (dilate r) := by
  rcases eq_or_ne r 0 with rfl|hr
  · rw [funext dilate_zero]; exact tame_zero
  refine (((Lin.const_smul r).tame (smul_right_injective _ hr)).op_smul
    ((r:ℂ)^4)).congr ?_
  exact fun f _ ↦ funext fun C ↦ (dilate_apply r f C).symm

theorem rapid_dilate (r) (hf : Rapid f) : Rapid (dilate r f) :=
  (tame_dilate r).rapid hf

theorem spn_dilate_both (r : ℝ) (hf : Rapid f) (n : ℕ) :
    spn n (dilate r f) ≤ |r|^4 * (max 1 |r|⁻¹ ^ n * max 1 |r| ^ n * spn n f) := by
  rcases eq_or_ne r 0 with rfl|hr
  · simp [dilate_zero]
  let L : Pr →L[ℝ] Pr := (Lin.const_smul r).clm
  have hn (C) : ‖L C‖ = |r| * ‖C‖ :=
    norm_smul r C
  have hL : ‖L‖ ≤ |r| :=
    ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun C ↦ (hn C).le
  have hi (C) : ‖C‖ ≤ |r|⁻¹ * ‖L C‖ := by
    rw [hn, inv_mul_cancel_left₀ (abs_ne_zero.mpr hr)]
  have hg : Rapid (fun C ↦ f (L C)) :=
    hf.comp_inj (smul_right_injective _ hr)
  change spn n ((r^4) • (fun C ↦ f (L C))) ≤ _
  rw [hg.spn_smul, Real.norm_eq_abs, abs_pow]
  refine mul_le_mul_of_nonneg_left ((hf.spn_pre L hi n).trans ?_) (by positivity)
  gcongr

theorem spn_dilate {r : ℝ} (hr : 1 ≤ r) (hf : Rapid f) (n : ℕ) :
    spn n (dilate r f) ≤ r^(n+4) * spn n f := by
  refine (spn_dilate_both r hf n).trans ?_
  rw [abs_of_pos (by positivity), max_eq_left (inv_le_one_of_one_le₀ hr),
    max_eq_right hr, one_pow, one_mul, ← mul_assoc, ← pow_add, add_comm]

theorem rapAt_dilate {r : ℝ} (hr : r ≠ 0) (hf : Rapid f) :
    RapAt (fun t ↦ dilate t f) r := by
  have hs := rapAt_pre (RapAt.const hf r) Lin.const_smul
    (fun _ ↦ contDiff_id.smul contDiff_const) (smul_right_injective _ hr)
  exact (rapAt_mul hs (Complex.ofRealCLM.contDiff.pow 4)).congr
    (.of_forall fun t ↦ funext fun C ↦ (dilate_apply t f C).symm)

/-! ## Momentum shear -/

section

variable (m n : Mat 2 2)

theorem cRapOp_shear : CRapOp (shear m) :=
  tame_iSFT.toCRapOp.comp
    ((cRapOp_pairChirp _).comp tame_SFT.toCRapOp)

theorem rapid_shear (hf : Rapid f) : Rapid (shear m f) :=
  (cRapOp_shear m).rapid hf

theorem rapAt_shear (hf : Rapid f) :
    RapAt (fun m ↦ shear m f) m :=
  rapOp_iSFT.rapAt
    ((rapAt_pairChirp _ hf.sft).param_comp (h := fun x ↦ -unsymM x)
      (.of_forall fun _ ↦ lin_unsymM.contDiff.neg.contDiffAt))

theorem SFT_shear (hf : Rapid f) :
    SFT (shear m f) = pairChirp (-unsymM m) (SFT f) :=
  (rapid_pairChirp _ hf.sft).SFT_iSFT

theorem shear_add (hf : Rapid f) :
    shear (m+n) f = shear m (shear n f) := by
  rw [shear, shear, SFT_shear n hf, lin_unsymM.map_add, neg_add, pairChirp_add]

theorem shear_zero (hf : Rapid f) : shear 0 f = f := by
  rw [shear, lin_unsymM.map_zero, neg_zero, pairChirp_zero, hf.iSFT_SFT]

theorem shear_neg_shear (hf : Rapid f) : shear (-m) (shear m f) = f := by
  rw [← shear_add _ _ hf, neg_add_cancel, shear_zero hf]

theorem shear_shear_neg (hf : Rapid f) : shear m (shear (-m) f) = f := by
  rw [← shear_add _ _ hf, add_neg_cancel, shear_zero hf]

theorem ip2_shear (hf : Rapid f) (hg : Rapid g) :
    ip2 (shear m f) (shear m g) = ip2 f g := by
  rw [← (rapid_shear m hf).ip2_SFT (rapid_shear m hg),
    SFT_shear m hf, SFT_shear m hg, ip2_pairChirp, hf.ip2_SFT hg]

theorem norm2_shear (hf : Rapid f) : norm2 (shear m f) = norm2 f := by
  rw [← (rapid_shear m hf).norm2_SFT, SFT_shear m hf,
    norm2_pairChirp, hf.norm2_SFT]

theorem shear_comm {T : PairOp} (hT : ∀ ⦃f⦄, Rapid f → Rapid (T f))
    (hs : ∀ ⦃f⦄, Rapid f → T (SFT f) = SFT (T f))
    (hp : ∀ x ⦃f⦄, Rapid f → T (pairChirp x f) = pairChirp x (T f))
    (hf : Rapid f) :
    T (shear m f) = shear m (T f) := by
  rw [← (hT (rapid_shear m hf)).iSFT_SFT,
    ← hs (rapid_shear m hf), SFT_shear m hf, hp _ hf.sft, hs hf]
  rfl

theorem IsPairOp.comm_shear (h : IsPairOp K) (hf : Rapid f) :
    K (shear m f) = shear m (K f) :=
  shear_comm m h.rapid h.sft h.chirp hf

theorem IsPairOp.form_shear (h : IsPairOp K) (hf : Rapid f) (hg : Rapid g) :
    form K (shear m f) (shear m g) = form K f g := by
  rw [form, h.comm_shear m hf]
  exact ip2_shear m hg (h.rapid hf)

theorem shear_projectAs (k) (hf : Rapid f) :
    shear m (projectAs k f) = projectAs k (shear m f) :=
  (shear_comm m (fun _ ↦ rapid_projectAs k) (fun _ ↦ projectAs_SFT k)
    (fun _ _ _ ↦ projectAs_pairChirp ..) hf).symm

theorem shear_projectCh (hf : Rapid f) :
    shear m (projectCh f) = projectCh (shear m f) :=
  shear_projectAs m weights hf

theorem shear_project (hf : Rapid f) :
    shear m (project f) = project (shear m f) :=
  (isPairOp_project.comm_shear m hf).symm

omit [SchAPI] in
theorem shear_dilate (r : ℝ) (f : PairFn) :
    shear m (dilate r f) = dilate r (shear (r^2 • m) f) := by
  rw [shear, SFT_dilate, pairChirp_dilate, inv_inv, iSFT_dilate, inv_inv,
    shear, lin_unsymM.map_smul, smul_neg]

omit [SchAPI] in
theorem dilate_shear (r : ℝ) (f : PairFn) :
    dilate r (shear m f) = shear (r⁻¹^2 • m) (dilate r f) := by
  rw [shear_dilate]
  rcases eq_or_ne r 0 with rfl|hr
  · simp only [dilate_zero]
  rw [inv_pow, smul_inv_smul₀ (pow_ne_zero _ hr)]

end

end

/-! ## The column calculus -/

/-- Indexing the eight real columns of a quadruple. -/
abbrev Col := Fin 4 × Bool

def signLeg : Fin 4 → ℝ := arr4 1 1 (-1) (-1)

def column (j : Col) (X : Quad) : V 2 :=
  if j.2 then imCol (leg j.1 X) else reCol (leg j.1 X)

/-- Build a quadruple from real columns. -/
def ofColumns (f : Col → V 2) : Quad :=
  let a i := ofCols (f (i, false)) (f (i, true))
  ((a 0, a 1), (a 2, a 3))

def insertCol (j : Col) (v : V 2) : Quad :=
  ofColumns fun i ↦ if i = j then v else 0

/-- Action of real `2×2` matrix on all columns simultaneously. -/
def quadAct (m : Mat 2 2) (X : Quad) : Quad :=
  ((act m X.1.1, act m X.1.2), (act m X.2.1, act m X.2.2))

theorem signLeg_sq (i : Fin 4) : signLeg i ^ 2 = 1 := by
  fin_cases i <;> norm_num [signLeg, arr4]

section

variable (j k : Col) (X Y : Quad) (i : Fin 4) (v : V 2)

theorem lin_column : Lin (column j) := by
  rcases j with ⟨i, _|_⟩
  · exact lin_reCol.comp (lin_leg i)
  · exact lin_imCol.comp (lin_leg i)

@[simp] theorem column_false : column (i,false) X = reCol (leg i X) := rfl
@[simp] theorem column_true : column (i,true) X = imCol (leg i X) := rfl

theorem leg_ofColumns (f) :
    leg i (ofColumns f) = ofCols (f (i,false)) (f (i,true)) := by
  fin_cases i <;> rfl

@[simp] theorem column_ofColumns (f) :
    column j (ofColumns f) = f j := by
  rcases j with ⟨i, _|_⟩ <;> simp [leg_ofColumns]

@[simp] theorem ofColumns_column :
    ofColumns (column · X) = X := by simp [ofColumns]

theorem quad_ext {X Y : Quad} (h : ∀ j, column j X = column j Y) :
    X = Y :=
  (ofColumns_column X).symm.trans
    ((congrArg ofColumns (funext h)).trans (ofColumns_column Y))

theorem column_insertCol :
    column j (insertCol k v) = if j = k then v else 0 :=
  column_ofColumns ..

theorem column_sum {ι : Type*} (s : Finset ι) (f : ι → Quad) :
    column j (∑ i ∈ s, f i) = ∑ i ∈ s, column j (f i) :=
  map_sum (lin_column j).linear ..

theorem column_sum_insert (f : Col → ℝ) (w : Col → V 2) :
    column j (∑ k, f k • insertCol k (w k)) = f j • w j := by
  simp only [column_sum, (lin_column j).map_smul, column_insertCol,
    smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem sum_col {E : Type*} [AddCommMonoid E] (f : Col → E) :
    ∑ j, f j = ∑ i, (f (i,false) + f (i,true)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  exact Finset.sum_congr rfl fun _ _ ↦ add_comm ..

theorem sum_leg {E : Type*} [AddCommMonoid E] (f : Fin 4 → E) :
    ∑ i, f i = (f 0 + f 1) + (f 2 + f 3) := by
  rw [Fin.sum_univ_four, add_assoc]

theorem pairing_column :
    pairing X Y = ∑ j, column j X ⬝ᵥ column j Y := by
  rw [sum_col]
  simp only [column_false, column_true, ← dot_cols, sum_leg, leg_0, leg_1, leg_2, leg_3]
  rfl

theorem pairing_insert :
    pairing X (insertCol j v) = column j X ⬝ᵥ v := by
  simp [pairing_column, column_insertCol, apply_ite]

theorem signed_sum_col (f : Col → ℝ) :
    ∑ j, signLeg j.1 * f j =
      let g i := f (i,false) + f (i,true)
      g 0 + g 1 - (g 2 + g 3) := by
  rw [sum_col]
  simp only [← mul_add]
  rw [sum_leg]
  simp [signLeg, sub_eq_add_neg]
  exact add_comm ..

theorem bil_quadAct : Bil quadAct :=
  let h {p : Quad → V 4} (hp : Lin p) := bil_act.pre Lin.id hp
  ((h (Lin.fst.comp Lin.fst)).prod (h (Lin.snd.comp Lin.fst))).prod
    ((h (Lin.fst.comp Lin.snd)).prod (h (Lin.snd.comp Lin.snd)))

theorem leg_quadAct (m) :
    leg i (quadAct m X) = act m (leg i X) := by fin_cases i <;> rfl

theorem column_quadAct (m) :
    column j (quadAct m X) = m *ᵥ column j X := by
  rcases j with ⟨i, _|_⟩ <;> simp [leg_quadAct]

theorem one_quadAct : quadAct 1 X = X := by simp [quadAct]

end

def fluxQuad (p : V 3) (X : Quad) : ℝ := balance X ⬝ᵥ p

theorem qua_fluxQuad (p) : Qua (fluxQuad p) := qua_balance.post (bil_dot.left p)

section

variable (p : V 3) (X Y : Quad) (j : Col) (v : V 2)

theorem d_fluxQuad :
    fderiv ℝ (fluxQuad p) X Y =
      ∑ j, signLeg j.1 * (symM p *ᵥ column j X ⬝ᵥ column j Y) := by
  unfold fluxQuad
  rw [qua_balance.d_post (bil_dot.left p), signed_sum_col]
  simp only [d_balance, d_total, sub_dotProduct, add_dotProduct, d_tang_dot,
    dot_cols, reCol_act, imCol_act]
  rfl

theorem vec_mul_vec (u v w : V 2) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [vecMulVec_mulVec]
  exact funext fun i ↦ mul_comm (u i) _

theorem d_fluxQuad_insert :
    fderiv ℝ (fluxQuad p) X (insertCol j v) =
      signLeg j.1 * (symM p *ᵥ column j X ⬝ᵥ v) := by
  simp [d_fluxQuad, column_insertCol, apply_ite]

/-- The summed Fourier symbol in the direction `v`. -/
theorem symbol_flux :
    ∑ j, signLeg j.1 * pairing X (insertCol j v) ^ 2 =
      2 * fluxQuad (polar v v) X := by
  rw [two_mul, ← (qua_fluxQuad (polar v v)).d_self, d_fluxQuad, symM_polar_self]
  simp only [vec_mul_vec, smul_dotProduct, smul_eq_mul, pairing_insert, sq]
  simp_rw [dotProduct_comm v]

theorem d_radial_quadAct (m) :
    fderiv ℝ radial X (quadAct m X) = m.trace * radial X := by
  simp only [d_radial, quadAct, d_depth, d_rad_act, ← mul_add, ← mul_sub]
  rfl

end

def quadI : Quad → Quad :=
  quadPhases (π/2,π/2) (π/2,π/2)

theorem ortho_quadI : Ortho quadI := ortho_quadPhases ..

/-- Rotation with `x · skew y = wedge x y`. -/
def skew (v : V 2) : V 2 := arr2 (v 1) (-v 0)

theorem dot_skew (x y : V 2) :
    x ⬝ᵥ skew y = wedge x y := by
  simp [dotProduct, skew, Fin.sum_univ_two, wedge, sub_eq_add_neg]

theorem lin_skew : Lin skew where
  map_add x y := by
    funext i; fin_cases i
    · rfl
    · exact neg_add (x 0) (y 0)
  map_smul t x := by
    funext i; fin_cases i
    · rfl
    · exact (mul_neg t (x 0)).symm

section

variable (X Y : Quad) (i : Fin 4) (j : Col) (v : V 2)

theorem leg_quadI :
    leg i (quadI X) = Spin.phase (π/2) (leg i X) := by
  fin_cases i <;> rfl

@[simp] theorem balance_quadI : balance (quadI X) = balance X := by
  simp [balance, quadI, quadPhases]

theorem column_quadI_false :
    column (i,false) (quadI X) = -column (i,true) X := by
  simp [leg_quadI, reCol_phase]

theorem column_quadI_true :
    column (i,true) (quadI X) = column (i,false) X := by
  simp [leg_quadI, imCol_phase]

theorem d_radial_columns :
    fderiv ℝ radial X Y =
      ∑ j, signLeg j.1 * (column j (quadI X) ⬝ᵥ skew (column j Y)) := by
  rw [signed_sum_col]
  simp only [column_quadI_false, column_quadI_true, neg_dotProduct]
  simp only [dot_skew, ← wedge_comm, d_radial, d_depth, d_rad]
  rfl

theorem d_radial_insert :
    fderiv ℝ radial X (insertCol j v) =
      signLeg j.1 * (column j (quadI X) ⬝ᵥ skew v) := by
  simp [d_radial_columns, column_insertCol, apply_ite, lin_skew.map_zero]

theorem d_radial_insert_self :
    fderiv ℝ radial (insertCol j v) (insertCol j v) = 0 := by
  rcases j with ⟨i, _|_⟩
  · rw [d_radial_insert, column_quadI_false, column_insertCol]
    simp
  · rw [d_radial_insert, column_quadI_true, column_insertCol]
    simp

end

/-! ## The Ward boxes -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sum of the four signed two-column Laplacians in direction `v`. -/
def boxOp (v : V 2) (f : Quad → E) (X : Quad) : E :=
  ∑ j, signLeg j.1 •
    fderiv ℝ (fun Y ↦ fderiv ℝ f Y (insertCol j v)) X (insertCol j v)

def boxGrad (v : V 2) (r : Quad → ℝ) (X : Quad) : Quad :=
  ∑ j, (signLeg j.1 * fderiv ℝ r X (insertCol j v)) • insertCol j v

/-- Derivative product rule evaluated on a vector. -/
theorem d_smul {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {r : A → ℝ} {f : A → E} {x}
    (hr : DifferentiableAt ℝ r x) (hf : DifferentiableAt ℝ f x) (v) :
    fderiv ℝ (fun x ↦ r x • f x) x v =
      r x • fderiv ℝ f x v + fderiv ℝ r x v • f x := by
  rw [fderiv_fun_smul hr hf]; rfl

theorem smooth_dir {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : A → E} (hf : ContDiff ℝ ∞ f)
    {v : A → A} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun X ↦ fderiv ℝ f X (v X)) :=
  (hf.fderiv_right (by simp)).clm_apply hv

variable (v : V 2) (X : Quad)
    {f : Quad → E} {r : Quad → ℝ}

theorem boxOp_smul (hr : ContDiff ℝ ∞ r) (hf : ContDiff ℝ ∞ f) :
    boxOp v (fun Y ↦ r Y • f Y) X =
      r X • boxOp v f X + boxOp v r X • f X +
      (2 : ℝ) • fderiv ℝ f X (boxGrad v r X) := by
  have hr' := hr.differentiable (by simp)
  have hf' := hf.differentiable (by simp)
  simp only [boxOp, boxGrad, map_sum, map_smul, Finset.sum_smul, Finset.smul_sum,
    ← Finset.sum_add_distrib, d_smul (hr' _) (hf' _)]
  apply Finset.sum_congr rfl
  intro j _
  have hr'' : DifferentiableAt ℝ (fun X ↦ fderiv ℝ r X (insertCol j v)) X :=
    (smooth_dir hr contDiff_const).differentiable (by simp) X
  have hf'' : DifferentiableAt ℝ (fun X ↦ fderiv ℝ f X (insertCol j v)) X :=
    (smooth_dir hf contDiff_const).differentiable (by simp) X
  have hl : DifferentiableAt ℝ (fun X ↦ r X • fderiv ℝ f X (insertCol j v)) X :=
    (hr' X).smul hf''
  have hd : DifferentiableAt ℝ (fun X ↦ fderiv ℝ r X (insertCol j v) • f X) X :=
    hr''.smul (hf' X)
  rw [fderiv_fun_add hl hd,
    _root_.add_apply, d_smul (hr' X) hf'', d_smul hr'' (hf' X)]
  rw [smul_comm (r X) (signLeg j.1), two_smul ℝ]
  simp only [smul_add, smul_eq_mul, mul_smul]
  abel

theorem smooth_boxOp (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (boxOp v f) := by
  unfold boxOp
  exact ContDiff.sum fun _ _ ↦ contDiff_const.smul
    (smooth_dir (smooth_dir hf contDiff_const) contDiff_const)

theorem smooth_boxGrad (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (boxGrad v r) := by
  unfold boxGrad
  exact ContDiff.sum fun _ _ ↦
    (contDiff_const.mul (smooth_dir hr contDiff_const)).smul contDiff_const

theorem tsupport_boxOp (f : Quad → E) :
    tsupport (boxOp v f) ⊆ tsupport f := by
  refine closure_minimal (fun X hX ↦ ?_) (isClosed_tsupport _)
  contrapose hX
  rw [notMem_support]
  unfold boxOp
  apply Finset.sum_eq_zero
  intro j _
  have h : X ∉ tsupport (fun X ↦ fderiv ℝ f X (insertCol j v)) :=
    fun hp ↦ hX (tsupport_fderiv_apply_subset ℝ (insertCol j v) hp)
  rw [fderiv_of_notMem_tsupport ℝ h, _root_.zero_apply, smul_zero]

theorem d_self_boxGrad (r) :
    fderiv ℝ r X (boxGrad v r X) =
      ∑ j, signLeg j.1 * (fderiv ℝ r X (insertCol j v))^2 := by
  simp only [boxGrad, map_sum, map_smul, smul_eq_mul, sq, mul_assoc]

theorem d_boxGrad_swap (r q) :
    fderiv ℝ r X (boxGrad v q X) = fderiv ℝ q X (boxGrad v r X) := by
  simp only [boxGrad, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_right_comm ..

end

section

variable (v : V 2) (p : V 3) (X : Quad)

/-- Rank-one real generator. -/
def realGen (v : V 2) (p : V 3) : Mat 2 2 :=
  vecMulVec v (symM p *ᵥ v)

/-- Rank-one traceless matrix (for the imaginary generators). -/
def imagGen (v : V 2) : Mat 2 2 :=
  vecMulVec v (skew v)

theorem trace_imagGen : (imagGen v).trace = 0 := by
  rw [imagGen, trace_vecMulVec, dot_skew, wedge_self]

theorem boxGrad_flux :
    boxGrad v (fluxQuad p) X = quadAct (realGen v p) X := by
  apply quad_ext
  intro j
  rw [boxGrad, column_sum_insert, d_fluxQuad_insert, ← mul_assoc,
    ← sq, signLeg_sq, one_mul, column_quadAct, realGen, vec_mul_vec,
    dotProduct_comm _ v, dotProduct_mulVec, ← mulVec_transpose, symM_transpose]

theorem boxGrad_radial :
    boxGrad v radial X = quadAct (imagGen v) (quadI X) := by
  apply quad_ext
  intro j
  rw [boxGrad, column_sum_insert, d_radial_insert, ← mul_assoc,
    ← sq, signLeg_sq, one_mul, column_quadAct, imagGen, vec_mul_vec,
    dotProduct_comm]

theorem d_radial_boxGrad :
    fderiv ℝ radial X (boxGrad v radial X) =
      2 * fluxQuad (polar (skew v) (skew v)) X := by
  have h := symbol_flux (quadI X) (skew v)
  simp only [pairing_insert, fluxQuad, balance_quadI] at h
  simp only [d_self_boxGrad, d_radial_insert, mul_pow, signLeg_sq, one_mul]
  exact h

theorem Qua.d2 {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ A]
    {f : A → B} (h : Qua f) (x y z : A) :
    fderiv ℝ (fun x ↦ fderiv ℝ f x y) x z = fderiv ℝ f z y :=
  let L := (h.d_bil.left y).clm
  show fderiv ℝ L x z = L z from by rw [L.fderiv]

theorem boxOp_flux :
    boxOp v (fluxQuad p) X = 8 * (realGen v p).trace := by
  simp only [boxOp, (qua_fluxQuad p).d2]
  simp only [d_fluxQuad_insert,
    column_insertCol, ↓reduceIte, smul_eq_mul]
  simp_rw [← mul_assoc, ← sq, signLeg_sq, one_mul]
  rw [realGen, trace_vecMulVec, dotProduct_comm v]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num only [Col, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

theorem boxOp_radial :
    boxOp v radial X = 0 := by
  simp [boxOp, qua_radial.d2, d_radial_insert_self]

end

/-! ## Ward differential equations -/

theorem rapid_boxOp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : V 2) {f : Quad → E} (hf : Rapid f) :
    Rapid (boxOp v f) :=
  rapid_sum' fun _ _ ↦ ((hf.fderiv_apply _).fderiv_apply _).smul _

variable [SchAPI] {T : (Quad → ℂ) → ℂ} {φ : Quad → ℂ}

theorem rapid_weight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → ℝ} {g : E → ℂ} (hq : q.HasTemperateGrowth) (hg : Rapid g) :
    Rapid (fun x ↦ q x • g x) := by
  simp only [Complex.real_smul]
  exact (cRapOp_temp (Complex.ofRealCLM.hasTemperateGrowth.comp hq)).rapid hg

theorem rapid_flux (p) (hφ : Rapid φ) :
    Rapid (fun X ↦ fluxQuad p X • φ X) :=
  rapid_weight (qua_fluxQuad p).temp hφ

theorem WardSym.mul_balance (h : WardSym T) (p) (hφ : Rapid φ) :
    T (fun X ↦ (balance X ⬝ᵥ p) • φ X) = 0 := by
  have d := PhaseMul.fderiv_shift_obs qua_balance.temp hφ h.toRapObs 0 p
  rw [funext (fun x ↦ h.shift x hφ), fderiv_fun_const, Pi.zero_apply, _root_.zero_apply,
    PhaseMul.shift_zero,
    h.csmul _ ((PhaseMul.cRapOp_mul qua_balance.temp p).rapid hφ)] at d
  simp only [Complex.real_smul]
  exact (smul_eq_zero.mp d.symm).resolve_left Complex.I_ne_zero

theorem SFT_boxOp (v) (hφ : Rapid φ) :
    SFT (boxOp v φ) =
      (-2 : ℝ) • (fun X ↦ fluxQuad (polar v v) X • SFT φ X) := by
  let g (w : Quad) : Quad → ℂ := fun X ↦ fderiv ℝ (fun Y ↦ fderiv ℝ φ Y w) X w
  have hg (w) : Rapid (g w) := (hφ.fderiv_apply w).fderiv_apply w
  have hb : boxOp v φ = ∑ j, signLeg j.1 • g (insertCol j v) :=
    funext fun X ↦ by rw [Finset.sum_apply]; rfl
  rw [hb, rapOp_SFT.sum (fun _ _ ↦ (hg _).smul _)]
  funext X
  have hw (w) : SFT (g w) X = -(pairing X w ^ 2 • SFT φ X) := by
    unfold g
    rw [(hφ.fderiv_apply w).SFT_fderiv]
    dsimp only
    rw [hφ.SFT_fderiv]
    dsimp only
    rw [pairing_comm w X, Complex.real_smul, Complex.ofReal_pow,
      ← mul_assoc, mul_mul_mul_comm Complex.I, Complex.I_mul_I,
      neg_one_mul, ← pow_two, neg_mul]
  rw [Finset.sum_apply]
  simp only [rapOp_SFT.smul _ (hg _), Pi.smul_apply, hw, smul_neg, smul_smul,
    Finset.sum_neg_distrib, ← Finset.sum_smul, symbol_flux, neg_mul, neg_smul]

theorem WardSym.box (h : WardSym T) (v) (hφ : Rapid φ) :
    T (boxOp v φ) = 0 := by
  rw [← h.selfDual (rapid_boxOp v hφ), SFT_boxOp v hφ,
    h.smul _ (rapid_flux _ hφ.sft)]
  unfold fluxQuad
  rw [h.mul_balance _ hφ.sft, smul_zero]

omit [SchAPI] in
/-- Two rank-one generators suffice for any real simultaneous action. -/
theorem realGen_sum (m : Mat 2 2) :
    ∃ v w p q, m = realGen v p + realGen w q := by
  refine ⟨arr2 1 0, arr2 0 1,
    arr3 0 (m 0 0) (m 0 1), arr3 0 (-m 1 1) (m 1 0), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realGen, vecMulVec, mulVec, dotProduct, Fin.sum_univ_two, symM]

theorem rapid_field {G : Quad → Quad} (hG : Lin G) (hφ : Rapid φ) :
    Rapid (fun X ↦ fderiv ℝ φ X (G X)) :=
  hG.tame_field.rapid hφ

theorem rapid_real (m) (hφ : Rapid φ) :
    Rapid (fun X ↦ fderiv ℝ φ X (quadAct m X)) :=
  rapid_field (bil_quadAct.right _) hφ

private theorem real_gen (h : WardSym T) (v p) (hφ : Rapid φ) :
    T (fun X ↦ fderiv ℝ φ X (quadAct (realGen v p) X)) =
      (-4 * (realGen v p).trace) • T φ := by
  -- Commute the box with multiplication by momentum.
  let m := realGen v p
  have hop :
      boxOp v (fun X ↦ fluxQuad p X • φ X) =
        (fun X ↦ fluxQuad p X • boxOp v φ X) + (8*m.trace) • φ +
        (2:ℝ) • (fun X ↦ fderiv ℝ φ X (quadAct m X)) := by
    funext X
    rw [boxOp_smul _ _ (qua_fluxQuad p).contDiff hφ.smooth, boxOp_flux, boxGrad_flux]
    rfl
  have hg := rapid_flux p (rapid_boxOp v hφ)
  have hj := rapid_real m hφ
  have hz := h.box v (rapid_flux p hφ)
  have hm : T (fun X ↦ fluxQuad p X • boxOp v φ X) = 0 :=
    h.mul_balance p (rapid_boxOp v hφ)
  rw [hop, h.add (hg.add (hφ.smul _)) (hj.smul _), h.add hg (hφ.smul _),
    h.smul _ hφ, h.smul _ hj, hm, zero_add] at hz
  apply smul_right_injective ℂ (show (2 : ℝ) ≠ 0 by norm_num)
  dsimp only
  rw [smul_smul, show (2:ℝ) * (-4 * m.trace) = -(8*m.trace) by rarith, neg_smul]
  exact eq_neg_of_add_eq_zero_right hz

/-- Infinitesimal real simultaneous GL₂ action, including dilation. -/
theorem WardSym.real (h : WardSym T) (m) (hφ : Rapid φ) :
    T (fun X ↦ fderiv ℝ φ X (quadAct m X)) = (-4 * m.trace) • T φ := by
  obtain ⟨v,w,p,q,rfl⟩ := realGen_sum m
  have e (a b) :
      (fun X ↦ fderiv ℝ φ X (quadAct (a+b) X)) =
        (fun X ↦ fderiv ℝ φ X (quadAct a X)) + (fun X ↦ fderiv ℝ φ X (quadAct b X)) := by
    funext X; rw [bil_quadAct.add_left, map_add]; rfl
  rw [e, h.add (rapid_real _ hφ) (rapid_real _ hφ),
    real_gen h _ _ hφ, real_gen h _ _ hφ, trace_add, mul_add, add_smul]

theorem WardSym.euler (h : WardSym T) (hφ : Rapid φ) :
    T (fun X ↦ fderiv ℝ φ X X) = (-8:ℝ) • T φ := by
  have d := h.real 1 hφ
  simp only [one_quadAct] at d
  rw [d]
  norm_num

/-! ## Radial moments

The version of the commutator calculation with radial momenta (rather than
tangential) yields the additional vector fields needed on the full
momentum-conservation locus.
-/

def moment (T : (Quad → ℂ) → ℂ) (k : ℕ) (φ : Quad → ℂ) : ℂ :=
  T (fun X ↦ radial X ^ k • φ X)

namespace WardSym

variable (h : WardSym T) (k : ℕ)

omit [SchAPI] in
theorem moment_zero (T : (Quad → ℂ) → ℂ) :
    moment T 0 = T :=
  funext fun _ ↦ by simp [moment]

omit [SchAPI] in
theorem moment_succ (T : (Quad → ℂ) → ℂ) (k : ℕ) (φ : Quad → ℂ) :
    moment T (k+1) φ = moment T k (fun X ↦ radial X • φ X) := by
  simp only [moment, pow_succ, smul_smul]

theorem rapid_rad (hφ : Rapid φ) :
    Rapid (fun X ↦ radial X • φ X) :=
  rapid_weight qua_radial.temp hφ

include h

theorem moment_obs : CRapObs (moment T k) := by
  unfold moment
  simp only [Complex.real_smul]
  exact h.toCRapObs.comp (cRapOp_temp (Complex.ofRealCLM.hasTemperateGrowth.comp
    (qua_radial.temp.pow k)))

theorem moment_flux (p) (hφ : Rapid φ) :
    moment T k (fun X ↦ fluxQuad p X • φ X) = 0 := by
  simp only [moment, smul_comm _ (fluxQuad p _)]
  exact h.mul_balance p (rapid_weight (qua_radial.temp.pow k) hφ)

theorem deriv_rad {V : Quad → Quad} (hv : Lin V) (t p)
    (he : ∀ X, fderiv ℝ radial X (V X) = t * radial X + fluxQuad p X)
    (hφ : Rapid φ) :
    moment T k (fun X ↦ fderiv ℝ (fun Y ↦ radial Y • φ Y) X (V X)) =
      moment T (k+1) (fun X ↦ fderiv ℝ φ X (V X)) + t • moment T (k+1) φ := by
  have e :
      (fun X ↦ fderiv ℝ (fun Y ↦ radial Y • φ Y) X (V X)) =
        (fun X ↦ radial X • fderiv ℝ φ X (V X)) +
          (t • (fun X ↦ radial X • φ X) + (fun X ↦ fluxQuad p X • φ X)) := by
    funext X
    rw [d_smul (qua_radial.differentiable X)
      (hφ.smooth.differentiable (by simp) X), he, add_smul, mul_smul]
    rfl
  rw [e]
  have hr := rapid_rad hφ
  have a := rapid_rad (rapid_field hv hφ)
  have b := hr.smul t
  have c := rapid_flux p hφ
  have u := h.moment_obs k
  rw [u.add a (b.add c), u.add b c, h.moment_flux k p hφ, add_zero, u.smul t hr,
    moment_succ, moment_succ]

theorem moment_real (m) (hφ : Rapid φ) :
    moment T k (fun X ↦ fderiv ℝ φ X (quadAct m X)) =
      (-(4+(k:ℝ)) * m.trace) • moment T k φ := by
  induction k generalizing φ with
  | zero => rw [moment_zero, h.real m hφ, Nat.cast_zero, add_zero]
  | succ k ih =>
    have hd (X) : fderiv ℝ radial X (quadAct m X) =
        m.trace * radial X + fluxQuad 0 X := by
      rw [d_radial_quadAct, fluxQuad, dotProduct_zero, add_zero]
    have hc : -(4 + ((k+1:ℕ):ℝ)) * m.trace =
        -(4+(k:ℝ)) * m.trace - m.trace := by
      rw [Nat.cast_add, Nat.cast_one]
      rarith
    rw [hc, sub_smul, eq_sub_iff_add_eq, ← h.deriv_rad k (bil_quadAct.right m)
      m.trace 0 hd hφ, moment_succ, ih (rapid_rad hφ)]

omit h [SchAPI] in
private theorem vg (v) : Lin (boxGrad v radial) := by
  rw [funext (boxGrad_radial v)]
  exact (bil_quadAct.right _).comp ortho_quadI.toLin

private theorem box_rad (v) (hφ : Rapid φ) :
    moment T k (boxOp v (fun X ↦ radial X • φ X)) =
      moment T (k+1) (boxOp v φ) +
        (2:ℝ) • moment T k (fun X ↦ fderiv ℝ φ X (boxGrad v radial X)) := by
  have e :
      boxOp v (fun X ↦ radial X • φ X) =
        (fun X ↦ radial X • boxOp v φ X) +
          (2:ℝ) • (fun X ↦ fderiv ℝ φ X (boxGrad v radial X)) := by
    funext X
    rw [boxOp_smul v X qua_radial.contDiff hφ.smooth, boxOp_radial, zero_smul, add_zero]
    rfl
  have a := rapid_rad (rapid_boxOp v hφ)
  have b := rapid_field (vg v) hφ
  rw [e, (h.moment_obs k).add a (b.smul _), (h.moment_obs k).smul _ b, moment_succ]

/-- Commuting the radial moment through the box produces the simultaneous
imaginary traceless generators on tests. -/
theorem moment_box (v) (hφ : Rapid φ) :
    moment T (k+1) (boxOp v φ) =
      (-2*((k:ℝ)+1)) • moment T k
        (fun X ↦ fderiv ℝ φ X (boxGrad v radial X)) := by
  induction k generalizing φ with
  | zero =>
    rw [Nat.cast_zero, zero_add (1:ℝ), mul_one, neg_smul, eq_neg_iff_add_eq_zero,
      ← h.box_rad 0 v hφ, moment_zero]
    exact h.box v (rapid_rad hφ)
  | succ k ih =>
    have hc : -2*(((k+1:ℕ):ℝ)+1) = -2*((k:ℝ)+1)-2 := by
      rw [Nat.cast_add, Nat.cast_one]
      rarith
    let p := polar (skew v) (skew v)
    have hd (X) : fderiv ℝ radial X (boxGrad v radial X) =
        0 * radial X + fluxQuad ((2:ℝ) • p) X := by
      rw [zero_mul, zero_add, d_radial_boxGrad]
      unfold fluxQuad
      rw [dotProduct_smul, smul_eq_mul]
    rw [hc, sub_smul, eq_sub_iff_add_eq, ← h.box_rad (k+1) v hφ,
      ih (rapid_rad hφ), h.deriv_rad k (vg v) 0 _ hd hφ, zero_smul, add_zero]

end WardSym

omit [SchAPI] in
theorem imagGen_span {P : Mat 2 2 → Prop}
    (add : ∀ m n, P m → P n → P (m+n))
    (smul : ∀ (a : ℝ) m, P m → P (a • m))
    (gen : ∀ v, P (imagGen v))
    {m} (h : (m : Mat 2 2).trace = 0) : P m := by
  have e : m =
      m 0 0 • imagGen (arr2 1 1) +
      (-(m 0 1 + m 0 0)) • imagGen (arr2 1 0) +
      (m 1 0 - m 0 0) • imagGen (arr2 0 1) := by
    simp [trace] at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [imagGen, skew, vecMulVec]
    rarith [h]
  rw [e]
  exact add _ _ (add _ _ (smul _ _ (gen _)) (smul _ _ (gen _))) (smul _ _ (gen _))

theorem rapid_imag (m) (hφ : Rapid φ) :
    Rapid (fun X ↦ fderiv ℝ φ X (quadAct m (quadI X))) :=
  rapid_field ((bil_quadAct.right _).comp ortho_quadI.toLin) hφ

theorem WardSym.moment_imag (h : WardSym T) (k) (hφ : Rapid φ)
    (hz : ∀ v, moment T (k+1) (boxOp v φ) = 0)
    {m} (hm : (m : Mat 2 2).trace = 0) :
    moment T k (fun X ↦ fderiv ℝ φ X (quadAct m (quadI X))) = 0 := by
  refine imagGen_span
    (P := fun a ↦ moment T k (fun X ↦ fderiv ℝ φ X (quadAct a (quadI X))) = 0)
    ?_ ?_ ?_ hm
  · intro a b ha hb
    have e :
        (fun X ↦ fderiv ℝ φ X (quadAct (a+b) (quadI X))) =
          (fun X ↦ fderiv ℝ φ X (quadAct a (quadI X))) +
            (fun X ↦ fderiv ℝ φ X (quadAct b (quadI X))) := by
      funext X; rw [bil_quadAct.add_left, map_add]; rfl
    rw [e, (h.moment_obs k).add (rapid_imag _ hφ) (rapid_imag _ hφ), ha, hb, add_zero]
  · intro z a ha
    have e :
        (fun X ↦ fderiv ℝ φ X (quadAct (z • a) (quadI X))) =
          z • (fun X ↦ fderiv ℝ φ X (quadAct a (quadI X))) := by
      funext X; rw [bil_quadAct.smul_left, map_smul]; rfl
    rw [e, (h.moment_obs k).smul z (rapid_imag _ hφ), ha, smul_zero]
  · intro v
    have eq := hz v
    rw [h.moment_box k v hφ] at eq
    simp only [boxGrad_radial] at eq
    exact (smul_eq_zero.mp eq).resolve_left
      (mul_ne_zero (by norm_num) (by positivity))

/-! ## Integrating the dilation identity -/

/-- Parameter derivative through an observable. -/
theorem hasDerivAt_obs
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {L : (E → F) → G} (hL : RapObs L)
    {f : ℝ → E → F} {f' : E → F} {t} (hf : RapAt f t)
    (hd : ∀ x, HasDerivAt (fun s ↦ f s x) (f' x) t) :
    HasDerivAt (fun s ↦ L (f s)) (L f') t := by
  have h := ((hL.smooth_param hf).differentiableAt (by simp)).hasFDerivAt.hasDerivAt
  have he : (fun x ↦ fderiv ℝ (fun s ↦ f s x) t 1) = f' :=
    funext fun x ↦ (hd x).deriv
  rw [hL.fderiv_param hf, he] at h
  exact h

private theorem scale_exp (h : WardSym T) (hφ : Rapid φ) (t : ℝ) :
    (Real.exp t ^ 8) • T (fun X ↦ φ (Real.exp t • X)) = T φ := by
  let f t X := φ (Real.exp t • X)
  let g t := T (f t)
  have hd (t : ℝ) : HasDerivAt g ((-8:ℝ) • g t) t := by
    have hf : RapAt f t :=
      rapAt_pre (RapAt.const hφ t) (fun u ↦ Lin.const_smul (Real.exp u))
        (fun _ ↦ Real.contDiff_exp.smul contDiff_const)
        (smul_right_injective _ (Real.exp_ne_zero _))
    change HasDerivAt (fun u ↦ T (f u)) ((-8:ℝ) • T (f t)) t
    rw [← h.euler hf.rapid]
    refine hasDerivAt_obs h.toRapObs hf fun X ↦ ?_
    let L := (Lin.const_smul (E := Quad) (Real.exp t)).clm
    have h1 := (hφ.smooth.differentiable (by simp) (L X)).hasFDerivAt
    have h2 : fderiv ℝ (f t) X = (fderiv ℝ φ (L X)).comp L :=
      (h1.comp X L.hasFDerivAt).fderiv
    rw [h2]
    exact (hφ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((Real.hasDerivAt_exp t).smul_const X)
  have he (t : ℝ) : HasDerivAt (fun t ↦ Real.exp t ^ 8 • g t) 0 t := by
    have hm : HasDerivAt (fun t ↦ Real.exp t ^ 8) (8 * Real.exp t ^ 8) t := by
      convert! (Real.hasDerivAt_exp t).pow 8 using 1
      norm_num
      rarith
    have hmg := hm.smul (hd t)
    rw [smul_smul, show Real.exp t ^ 8 * -8 = -(8 * Real.exp t ^ 8) by rarith,
      neg_smul, neg_add_cancel] at hmg
    exact hmg
  have hh := is_const_of_deriv_eq_zero (fun t ↦ (he t).differentiableAt)
    (fun t ↦ (he t).deriv) t 0
  exact hh.trans (by simp [g, f])

theorem WardSym.even (h : WardSym T) (hφ : Rapid φ) :
    T (fun X ↦ φ (-X)) = T φ := by
  rw [← hφ.SFT_SFT, h.selfDual hφ.sft, h.selfDual hφ]

theorem WardSym.scale (h : WardSym T) (hφ : Rapid φ) {r : ℝ} (hr : r ≠ 0) :
    (r ^ 8) • T (fun X ↦ φ (r • X)) = T φ := by
  have hp (r : ℝ) (hp : 0 < r) :
      (r ^ 8) • T (fun X ↦ φ (r • X)) = T φ := by
    rw [← Real.exp_log hp]
    exact scale_exp h hφ _
  rcases lt_or_gt_of_ne hr with hn | hn
  · have hm := hp (-r) (neg_pos.mpr hn)
    have hf : Rapid (fun X ↦ φ (r • X)) :=
      ((Lin.const_smul r).tame (smul_right_injective _ hr)).rapid hφ
    rw [← h.even hf]
    simpa only [show (-r)^8 = r^8 by rarith, neg_smul, smul_neg] using hm
  exact hp r hn

namespace IsPairOp

private theorem dilation (h : IsPairOp K) {r : ℝ} (hr : r ≠ 0)
    (hf : Rapid f) (hg : Rapid g) :
    form K (dilate r f) (dilate r g) = form K f g := by
  let φ := tile f g
  have hφ : Rapid φ := rapid_tile hf hg
  have hrφ : Rapid (fun X ↦ φ (r • X)) :=
    ((Lin.const_smul r).tame (smul_right_injective _ hr)).rapid hφ
  have e : tile (dilate r f) (dilate r g) =
      (r^8) • (fun X ↦ φ (r • X)) := by
    funext X
    simp only [tile, dilate_apply, map_mul, map_pow, Complex.conj_ofReal,
      Pi.smul_apply, Complex.real_smul, Complex.ofReal_pow]
    rw [mul_mul_mul_comm, ← pow_add]
    rfl
  rw [← h.kernel_tile (rapid_dilate r hf), e, h.kernel_obs.smul _ hrφ,
    h.wardSym.scale hφ hr, h.kernel_tile hf]

theorem comm_dilate (h : IsPairOp K) (r : ℝ) (hf : Rapid f) :
    K (dilate r f) = dilate r (K f) := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [dilate_zero, dilate_zero]
    exact h.zero
  refine ip2_ext (h.rapid (rapid_dilate r hf)) (rapid_dilate r (h.rapid hf))
    fun g hg ↦ ?_
  rw [← dilate_dilate_inv r g hr, ip2_dilate hr]
  exact dilation h hr hf (rapid_dilate _ hg)

theorem form_dilate (h : IsPairOp K) {r : ℝ} (hr : r ≠ 0)
    (hf : Rapid f) (g) :
    form K (dilate r f) (dilate r g) = form K f g := by
  rw [form, h.comm_dilate r hf, ip2_dilate hr]
  rfl

end IsPairOp

/-! ## Representation theorem interface -/

/-- Continuous quartics with the given symmetries are represented by pair
operators. -/
class KernelAPI : Prop where
  represents {B : Quartic} (h : IsQuartic B) :
    ∃ K, Represents K B ∧ IsPairOp K ∧ Hermitian K

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

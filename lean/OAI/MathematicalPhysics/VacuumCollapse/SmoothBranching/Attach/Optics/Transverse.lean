module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Optics.Tripod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManGlueGerms
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The second optical function

We start with the incoming optical function `u` and a label on `u=0`
that increases along its generators. We construct the transverse family
of photons, producing an optical extension of that label; the projection
back to `u=0` transports angles.

This is a local construction through the face in the germ sense, also
at its terminal edge. We include matching of prescribed data and local
nondegeneracy arguments, and assemble the cap tripod.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Optics

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Host Far Static
open _root_.Matrix Bichar
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section LocalInverse

/-- A continuous section of a local homeomorphism extends to
the inverse of a single open partial homeomorphism through the set. -/
lemma extend_section {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [RegularSpace Y] [SecondCountableTopology Y] [Nonempty X]
    {f : X → Y} {s : Y → X} {K : Set Y}
    (hc : ContinuousOn s K) (hs : ∀ y ∈ K, f (s y) = y)
    (hf : ∀ y ∈ K, ∃ e : OpenPartialHomeomorph X Y, ↑e = f ∧ s y ∈ e.source) :
    ∃ e : OpenPartialHomeomorph X Y, ↑e = f ∧ MapsTo s K e.source := by
  let P y (g : Y → X) := ∀ᶠ x in 𝓝 (s y), g (f x) = x
  have hl : ∀ y ∈ K, ∃ g, ∀ᶠ z in 𝓝 y, z ∈ K → P z g := by
    intro y hy
    obtain ⟨e, he, hey⟩ := hf y hy
    refine ⟨e.symm, eventually_nhdsWithin_iff.mp ?_⟩
    filter_upwards [(hc y hy).eventually (e.open_source.mem_nhds hey)] with z hz
    unfold P
    rw [← he]
    exact e.eventually_left_inverse hz
  obtain ⟨g, hg⟩ := glue_germs P hl (fun y hy u v hu hv => by
    obtain ⟨e, he, hey⟩ := hf y hy
    rw [show 𝓝 y = Filter.map f (𝓝 (s y)) by
      conv_lhs => rw [← hs y hy]
      rw [← he, e.map_nhds_eq hey]]
    exact eventually_map.mpr ((hu.and hv).mono fun _ a => a.1.trans a.2.symm))
  let U := interior {x | Filter.map f (𝓝 x) = 𝓝 (f x) ∧ g (f x) = x}
  have ho : IsOpen U := isOpen_interior
  have hm {x} (hx : x ∈ U) : Filter.map f (𝓝 x) = 𝓝 (f x) := (interior_subset hx).1
  have hi {x} (hx : x ∈ U) : g (f x) = x := (interior_subset hx).2
  let e : OpenPartialHomeomorph X Y := {
    toFun := f
    invFun := g
    source := U
    target := f '' U
    map_source' := fun _ hx => ⟨_, hx, rfl⟩
    map_target' := by rintro _ ⟨x,hx,rfl⟩; rwa [hi hx]
    left_inv' := fun _ hx => hi hx
    right_inv' := by rintro _ ⟨x,hx,rfl⟩; rw [hi hx]
    open_source := ho
    open_target := isOpen_iff_mem_nhds.mpr (by
      rintro _ ⟨x,hx,rfl⟩
      rw [← hm hx]
      exact image_mem_map (ho.mem_nhds hx))
    continuousOn_toFun := fun _ hx => ContinuousAt.continuousWithinAt (hm hx).le
    continuousOn_invFun := by
      rintro _ ⟨x,hx,rfl⟩
      suffices Tendsto g (𝓝 (f x)) (𝓝 (g (f x))) from
        ContinuousAt.continuousWithinAt this
      rw [hi hx, ← hm hx, tendsto_map'_iff]
      exact tendsto_id.congr' ((ho.eventually_mem hx).mono fun _ hy => (hi hy).symm)
  }
  refine ⟨e, rfl, fun y hy => mem_interior_iff_mem_nhds.mpr ?_⟩
  obtain ⟨u, hu, hgu⟩ := hg y hy
  obtain ⟨d, hd, hdy⟩ := hf y hy
  have ht : Tendsto f (𝓝 (s y)) (𝓝 y) := by
    conv_rhs => rw [← hs y hy]
    rw [← hd]
    exact (d.map_nhds_eq hdy).le
  filter_upwards [hu, ht.eventually hgu, d.open_source.mem_nhds hdy] with x hx he hm
  exact ⟨by rw [← hd]; exact d.map_nhds_eq hm, he.trans hx⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x : E} {n : ℕ∞ω}

private lemma cle_of_ker (hf : DifferentiableAt ℝ f x)
    (h : ∀ v, fderiv ℝ f x v = 0 → v = 0) :
    ∃ A : E ≃L[ℝ] E, HasFDerivAt f A.toContinuousLinearMap x := by
  have hi : Function.Injective (fderiv ℝ f x).toLinearMap :=
    (injective_iff_map_eq_zero _).mpr h
  exact ⟨(LinearEquiv.ofBijective _ ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
    ).toContinuousLinearEquiv, hf.hasFDerivAt⟩

lemma local_chart (hn : n ≠ 0) (hf : ContDiffAt ℝ n f x)
    (h : ∀ v, fderiv ℝ f x v = 0 → v = 0) :
    ∃ e : OpenPartialHomeomorph E E, ↑e = f ∧ x ∈ e.source := by
  obtain ⟨_, hd⟩ := cle_of_ker (hf.differentiableAt hn) h
  exact ⟨_, rfl, hf.mem_toOpenPartialHomeomorph_source hd hn⟩

lemma cd_symm (e : OpenPartialHomeomorph E E) (hn : n ≠ 0)
    (hx : x ∈ e.source) (hf : ContDiffAt ℝ n e x)
    (h : ∀ v, fderiv ℝ e x v = 0 → v = 0) :
    ContDiffAt ℝ n e.symm (e x) := by
  obtain ⟨_, hd⟩ := cle_of_ker (hf.differentiableAt hn) h
  exact e.contDiffAt_symm (e.map_source hx) (by rwa [e.left_inv hx]) (by rwa [e.left_inv hx])

end LocalInverse

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Met} {u t t' : V 4 → ℝ} {p : V 4}

private lemma constant_deriv {I : Set ℝ} (ho : IsOpen I) (hc : IsPreconnected I)
    {f : ℝ → E} (hf : ∀ t ∈ I, HasDerivAt f 0 t) {a b} (ha : a ∈ I) (hb : b ∈ I) :
    f a = f b :=
  ho.is_const_of_deriv_eq_zero hc
    (fun t h => (hf t h).differentiableAt.differentiableWithinAt)
    (fun _ h => (hf _ h).deriv) ha hb

/-- Local transport uniqueness on an initial surface `u=0`. -/
private lemma transport {X : V 4 → V 4} {f : V 4 → E}
    (h0 : u p = 0) (hu : ContDiffAt ℝ 2 u p) (hx : ContDiffAt ℝ 1 X p)
    (ht : fderiv ℝ u p (X p) ≠ 0)
    (hf : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q ∧
      fderiv ℝ f q (X q) = 0 ∧ (u q = 0 → f q = 0)) :
    ∀ᶠ q in 𝓝 p, f q = 0 := by
  let a q := fderiv ℝ u q (X q)
  have ha : ContDiffAt ℝ 1 a p := (hu.fderiv_right le_rfl).clm_apply hx
  let Y q := (a q)⁻¹ • X q
  have hy : ContDiffAt ℝ 1 Y p := (ha.inv ht).smul hx
  obtain ⟨D, hs, ho, hp⟩ := mem_nhds_iff.mp
    ((hy.eventually (by decide)).and ((hu.eventually (by decide)).and
      ((ha.continuousAt.eventually_ne ht).and hf)))
  let P := ode (Prod.snd ⁻¹' D) (Y ∘ Prod.snd)
  have hg : P.Good := ode_good_of_contDiffOn (ho.preimage continuous_snd)
    (fun z hz => ((hs (show z.2 ∈ D from hz)).1.comp z contDiffAt_snd).contDiffWithinAt)
  have he : (u p, p, 0) ∈ P.flowSet := by
    rw [h0]; exact hg.lives_refl hp
  filter_upwards [(hu.continuousAt.prodMk
    (continuousAt_id.prodMk continuousAt_const)).eventually
      (hg.isOpen_flowSet.mem_nhds he)] with q hq
  let c := P.flow (u q) q
  have hq0 : 0 ∈ P.life (u q) q := hq
  have hqq := hg.uIcc_life hq0 left_mem_uIcc
  have hc0 : c (u q) = q := P.flow_self ..
  have hcu : u (c 0) = 0 := by
    have he := constant_deriv (f := fun t => u (c t) - t)
      (hg.isOpen_life _ _) (hg.isPreconnected_life _ _) ?_ hq0 hqq
    · simpa [hc0] using he
    · intro t ht
      obtain ⟨-, hu, ha, -⟩ := hs (show c t ∈ D from hg.finish ht)
      have hd : HasDerivAt (u ∘ c) (fderiv ℝ u (c t) (Y (c t))) t :=
        (hu.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ (hg.hasDerivAt ht)
      have he : fderiv ℝ u (c t) (Y (c t)) = 1 := by
        unfold Y
        rw [map_smul]
        exact inv_mul_cancel₀ ha
      rw [he] at hd
      have hh := hd.sub (hasDerivAt_id' t)
      rw [sub_self] at hh; exact hh
  have he := constant_deriv (f := f ∘ c)
    (hg.isOpen_life _ _) (hg.isPreconnected_life _ _) ?_ hqq hq0
  · rw [Function.comp_apply, hc0] at he
    exact he.trans ((hs (show c 0 ∈ D from hg.finish hq0)).2.2.2.2.2 hcu)
  · intro t ht
    obtain ⟨-, -, -, hd, he, -⟩ := hs (show c t ∈ D from hg.finish ht)
    have hh : HasDerivAt (f ∘ c) (fderiv ℝ f (c t) (Y (c t))) t :=
      hd.hasFDerivAt.comp_hasDerivAt _ (hg.hasDerivAt ht)
    unfold Y at hh
    rwa [map_smul, he, smul_zero] at hh

/-- An optical function `t` transverse to `u`. -/
structure Cross (g : Met) (u t : V 4 → ℝ) (p : V 4) : Prop where
  cd : ContDiffAt ℝ 2 t p
  opt : ∀ᶠ q in 𝓝 p, Optical g t q
  pair : bil (g p)⁻¹ (grad t p) (grad u p) < 0

lemma Cross.neg (ht : Cross g u t p) (hg : Regular g p) :
    fderiv ℝ u p (up g t p) < 0 := by
  rw [← grad_dot]
  exact lt_of_eq_of_lt (hg.sliced.toLorentz.inv.bil_comm ..) ht.pair

lemma Cross.cd_up (ht : Cross g u t p) (hg : Regular g p) :
    ContDiffAt ℝ 1 (up g t) p :=
  Optics.cd_up (hg.cd.of_le (by decide)) hg.sliced ht.cd

lemma Cross.unique (ht : Cross g u t p) (ht' : Cross g u t' p)
    (hg : Regular g p) (hu : ContDiffAt ℝ 2 u p) (h0 : u p = 0)
    (he : ∀ᶠ q in 𝓝 p, u q = 0 → t q = t' q) :
    t =ᶠ[𝓝 p] t' := by
  suffices ∀ᶠ q in 𝓝 p, (t - t') q = 0 from this.mono fun _ h => sub_eq_zero.mp h
  apply transport h0 hu ((ht.cd_up hg).add (ht'.cd_up hg))
  · rw [map_add]
    exact (add_neg (ht.neg hg) (ht'.neg hg)).ne
  · filter_upwards [he, ht.opt, ht'.opt, hg.sliced_near,
      ht.cd.eventually (by decide), ht'.cd.eventually (by decide)] with q he ho ho' hs d d'
    have hd := d.differentiableAt (by decide)
    have hd' := d'.differentiableAt (by decide)
    refine ⟨hd.sub hd', ?_, fun h => sub_eq_zero.mpr (he h)⟩
    rw [fderiv_sub hd hd', _root_.sub_apply, map_add, map_add,
      optical_up ho, optical_up ho', zero_add, add_zero,
      ← grad_dot, ← grad_dot, sub_eq_zero]
    exact hs.toLorentz.inv.bil_comm ..

lemma Cross.unique_transport (ht : Cross g u t p)
    (hg : Regular g p) (hu : ContDiffAt ℝ 2 u p) (h0 : u p = 0)
    {f f' : V 4 → E}
    (hf : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q ∧ fderiv ℝ f q (up g t q) = 0)
    (hf' : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f' q ∧ fderiv ℝ f' q (up g t q) = 0)
    (he : ∀ᶠ q in 𝓝 p, u q = 0 → f q = f' q) :
    f =ᶠ[𝓝 p] f' := by
  suffices ∀ᶠ q in 𝓝 p, (f - f') q = 0 from this.mono fun _ h => sub_eq_zero.mp h
  apply transport h0 hu (ht.cd_up hg) (ht.neg hg).ne
  filter_upwards [hf, hf', he] with q h h' he
  refine ⟨h.1.sub h'.1, ?_, fun hz => sub_eq_zero.mpr (he hz)⟩
  rw [fderiv_sub h.1 h'.1, _root_.sub_apply, h.2, h'.2, sub_self]

end Uniqueness

/-- Girders for shooting the transverse family.
Here `u` is optical, `ν` increases along its generators. -/
structure Launch (k : ℕ) (g : Met) (u ν : V 4 → ℝ) (p : V 4) : Prop where
  hg : Regular g p
  cd_g : ContDiffAt ℝ (k + 21 : ℕ) g p
  cd_u : ContDiffAt ℝ (k + 21 : ℕ) u p
  opt : Optical g u p
  cd : ContDiffAt ℝ (k + 21 : ℕ) ν p
  pair : bil (g p)⁻¹ (grad ν p) (grad u p) < 0

/-- Projection to `u=0` such that the transported label is itself optical. -/
structure Project (k : ℕ) (g : Met) (u ν : V 4 → ℝ) (Q : V 4 → V 4)
    (p : V 4) : Prop where
  cd : ContDiffAt ℝ (k + 20 : ℕ) Q p
  zero : u (Q p) = 0
  opt : Optical g (ν ∘ Q) p
  trans : fderiv ℝ Q p (up g (ν ∘ Q) p) = 0
  fix : u p = 0 → Q p = p
  tang (w) : u p = 0 → fderiv ℝ u p w = 0 → fderiv ℝ Q p w = w

namespace Launch

/-! We bundle inputs purely to shorten notation. -/

structure Plot where
  g : Met
  u : V 4 → ℝ
  ν : V 4 → ℝ

namespace Plot
variable (b : Plot)

def coeff (p : V 4) : ℝ :=
  -bil (b.g p)⁻¹ (grad b.ν p) (grad b.ν p) /
    (2 * bil (b.g p)⁻¹ (grad b.ν p) (grad b.u p))

def conormal (p : V 4) : V 4 := grad b.ν p + b.coeff p • grad b.u p

def phase (p : V 4) : Phase := (sp p, sp (b.conormal p))

def shoot (r : V 4 × ℝ) : V 4 × ℝ :=
  (event b.g (r.1 0) (b.phase r.1) (r.1 0 + r.2), b.u r.1)

lemma shoot_zero (p : V 4) : b.shoot (p, 0) = (p, b.u p) := by
  simp [shoot, event, phase]

end Plot

variable {b : Plot} {p : V 4} {k : ℕ}
    (h : Launch k b.g b.u b.ν p)
include h

lemma pair_neg : bil (b.g p)⁻¹ (b.conormal p) (grad b.u p) < 0 := by
  rw [Plot.conormal, bil_add_left, bil_smul_left, h.opt.1, mul_zero, add_zero]
  exact h.pair

lemma wav : Wav (b.g p) (b.conormal p) := by
  refine wav_of_pair h.hg.sliced (optical_wav h.opt) ?_ h.pair_neg
  rw [Plot.conormal, bil_add_left, bil_add_right, bil_add_right,
    bil_smul_smul, bil_smul_left, bil_smul_right, h.opt.1,
    h.hg.sliced.toLorentz.inv.bil_comm (grad b.u p) (grad b.ν p)]
  have he := div_mul_cancel₀ (-bil (b.g p)⁻¹ (grad b.ν p) (grad b.ν p))
    (mul_ne_zero two_ne_zero h.pair.ne)
  unfold Plot.coeff
  linear_combination he

lemma sp_ne : (b.phase p).2 ≠ 0 := h.wav.sp_ne h.hg.sliced

lemma lives : Lives b.g (p 0) (b.phase p) (p 0) := by
  apply lives_refl
  exact ⟨by rw [Plot.phase, tx_sp]; exact h.hg, h.sp_ne⟩

lemma cov_eq : cov b.g (p 0) (b.phase p) = b.conormal p := by
  rw [cov, Plot.phase, tx_sp]
  exact (h.wav.eq h.hg.sliced).symm

lemma cd_phase : ContDiffAt ℝ (k + 20 : ℕ) b.phase p := by
  have hg := h.cd_g.of_le (cast_order (by omega : k + 20 ≤ k + 21))
  have hi := hg.matrix_inv h.hg.sliced.det_ne
  have hu : ContDiffAt ℝ (k + 20 : ℕ) (grad b.u) p := h.cd_u.grad le_rfl
  have hv : ContDiffAt ℝ (k + 20 : ℕ) (grad b.ν) p := h.cd.grad le_rfl
  have hc : ContDiffAt ℝ (k + 20 : ℕ) b.coeff p :=
    (hi.bil hv hv).neg.div (contDiffAt_const.mul (hi.bil hv hu))
      (mul_ne_zero two_ne_zero h.pair.ne)
  exact contDiff_sp.contDiffAt.prodMk (hv.add (hc.smul hu)).sp

lemma cd_shoot : ContDiffAt ℝ (k + 20 : ℕ) b.shoot (p, 0) := by
  let s (r : V 4 × ℝ) := r.1 0
  have hs : ContDiffAt ℝ (k + 20 : ℕ) s (p, 0) :=
    (contDiff_apply ℝ _ _).contDiffAt.comp _ contDiffAt_fst
  have ht := hs.add contDiffAt_snd
  have hr := h.lives.cd (k := (k + 20 : ℕ))
    (by exact_mod_cast (by omega : 1 ≤ k+20)) (by simp) (by
      intro u hu
      rw [uIcc_self, mem_singleton_iff] at hu
      rw [hu, event_self, Plot.phase, tx_sp]
      exact h.cd_g)
  apply ContDiffAt.prodMk
  · apply ht.tx
    refine ((show ContDiffAt ℝ (k + 20 : ℕ) (inputs (ray b.g)) _ from ?_).comp _
      (hs.prodMk ((h.cd_phase.comp _ contDiffAt_fst).prodMk ht))).fst
    simpa [s] using hr
  · exact (h.cd_u.of_le (cast_order (by omega : k+20 ≤ k+21))).comp _ contDiffAt_fst

lemma diff : DifferentiableAt ℝ b.shoot (p, 0) :=
  h.cd_shoot.differentiableAt (plus_ne 20 (by decide))

lemma diff_u : DifferentiableAt ℝ b.u p :=
  h.cd_u.differentiableAt (plus_ne 21 (by decide))

lemma horizontal (w : V 4) :
    fderiv ℝ b.shoot (p, 0) (w, 0) = (w, fderiv ℝ b.u p w) := by
  have hd := h.diff.hasFDerivAt.comp p (f := fun q => (id q, (0:ℝ)))
    ((hasFDerivAt_id p).prodMk (hasFDerivAt_const (0:ℝ) p))
  rw [show b.shoot ∘ (fun q => (id q, (0:ℝ))) = (fun q => (id q, b.u q)) from
    funext b.shoot_zero] at hd
  have he := hd.unique ((hasFDerivAt_id p).prodMk h.diff_u.hasFDerivAt)
  exact DFunLike.congr_fun he w

omit h in
lemma vertical {r : ℝ} (hl : Lives b.g (p 0) (b.phase p) (p 0 + r)) :
    HasDerivAt (fun s => b.shoot (p, s))
      (tang (b.g (b.shoot (p, r)).1) (ray b.g (p 0) (b.phase p) (p 0 + r)).2, 0) r := by
  exact (hl.base_deriv.comp_const_add _ _).prodMk (hasDerivAt_const r (b.u p))

lemma vertical_zero :
    fderiv ℝ b.shoot (p, 0) (0, 1) = (tang (b.g p) (b.phase p).2, 0) := by
  have hd := h.diff.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_const _ p).prodMk (hasDerivAt_id' _))
  convert hd.unique (vertical (by rw [add_zero]; exact h.lives)) using 1
  simp [b.shoot_zero]

lemma tangent_ne : fderiv ℝ b.u p (tang (b.g p) (b.phase p).2) ≠ 0 := by
  intro hz
  apply h.pair_neg.ne
  have hw : b.conormal p = Bichar.wav (b.g p) (b.phase p).2 :=
    h.wav.eq h.hg.sliced
  rw [h.hg.sliced.toLorentz.inv.bil_comm, hw, bil, raise_wav h.hg.sliced h.sp_ne,
    grad_dot, map_smul, hz, smul_zero]

lemma ker : ∀ z, fderiv ℝ b.shoot (p, 0) z = 0 → z = 0 := by
  rintro ⟨w,r⟩ he
  rw [show (w,r) = (w,(0:ℝ)) + r • ((0:V 4),(1:ℝ)) from by ext <;> simp,
    map_add, h.horizontal, map_smul, h.vertical_zero] at he
  have he₁ : w = -(r • tang (b.g p) (b.phase p).2) :=
    eq_neg_of_add_eq_zero_left (congrArg Prod.fst he)
  have he₂ : fderiv ℝ b.u p w = 0 := by simpa using congrArg Prod.snd he
  rw [he₁, map_neg, map_smul, neg_eq_zero, smul_eq_zero_iff_left h.tangent_ne] at he₂
  rw [he₁, he₂, zero_smul, neg_zero]; rfl

end Launch

namespace Shot

open Launch

abbrev Chart5 := OpenPartialHomeomorph (V 4 × ℝ) (V 4 × ℝ)

def Q (e : Chart5) (p : V 4) := (e.symm (p, 0)).1
def delay (e : Chart5) (p : V 4) := (e.symm (p, 0)).2
def time (e : Chart5) (p : V 4) := Q e p 0 + delay e p
def mom (b : Plot) (e : Chart5) (p : V 4) :=
  (ray b.g (Q e p 0) (b.phase (Q e p)) (time e p)).2

/-- Local inverse regime. -/
structure Hit (b : Plot) (k : ℕ) (e : Chart5) (p : V 4) : Prop where
  eq : ↑e = b.shoot
  target : (p, 0) ∈ e.target
  source : (p, 0) ∈ e.source
  cd : ContDiffAt ℝ (k + 20 : ℕ) e.symm (p, 0)
  launch : Launch k b.g b.u b.ν (Q e p)
  lives : Lives b.g (Q e p 0) (b.phase (Q e p)) (time e p)

namespace Hit

variable {b : Plot} {k : ℕ} {e : Chart5} {p : V 4} (h : Hit b k e p)
include h

lemma right :
    ∀ᶠ q in 𝓝 p, b.shoot (Q e q, delay e q) = (q, 0) := by
  rw [← h.eq]
  exact (continuousAt_id.prodMk continuousAt_const).eventually
    (e.eventually_right_inverse h.target)

lemma event_id : (fun q =>
    event b.g (Q e q 0) (b.phase (Q e q)) (time e q)) =ᶠ[𝓝 p] id :=
  h.right.mono fun _ he => congrArg Prod.fst he

lemma finish : Regular b.g p ∧ mom b e p ≠ 0 := by
  have he : Regular b.g (event _ _ _ _) ∧ mom b e p ≠ 0 := h.lives.finish
  rw [h.event_id.eq_of_nhds] at he
  exact he

lemma zero : (b.u ∘ Q e) =ᶠ[𝓝 p] fun _ => 0 :=
  h.right.mono fun _ he => congrArg Prod.snd he

lemma cd_Q : ContDiffAt ℝ (k + 20 : ℕ) (Q e) p :=
  (h.cd.comp p (f := fun q => (id q, (0:ℝ))) (contDiffAt_id.prodMk contDiffAt_const)).fst

lemma diff_Q : DifferentiableAt ℝ (Q e) p :=
  h.cd_Q.differentiableAt (plus_ne 20 (by decide))

lemma diff_symm : DifferentiableAt ℝ e.symm (p, 0) :=
  h.cd.differentiableAt (plus_ne 20 (by decide))

lemma dQ (w : V 4) :
    fderiv ℝ (Q e) p w = (fderiv ℝ e.symm (p, 0) (w, 0)).1 := by
  have hd := (h.diff_symm.hasFDerivAt.comp p (f := fun q => (id q, (0:ℝ)))
    ((hasFDerivAt_id p).prodMk (hasFDerivAt_const _ p))).fst
  exact DFunLike.congr_fun hd.fderiv w

lemma fix (hz : b.u p = 0) : Q e p = p := by
  have he : e (p, 0) = (p, 0) := by rw [h.eq, b.shoot_zero, hz]
  rw [Q, ← he, e.left_inv h.source]

lemma dQ_fix (hz : b.u p = 0) {w} (hw : fderiv ℝ b.u p w = 0) :
    fderiv ℝ (Q e) p w = w := by
  have hl := h.launch
  rw [h.fix hz] at hl
  have he : e (p, 0) = (p, 0) := by rw [h.eq, b.shoot_zero, hz]
  have hd : DifferentiableAt ℝ e.symm (e (p, 0)) := he.symm ▸ h.diff_symm
  have he' : e.symm ∘ e =ᶠ[𝓝 (p, 0)] id := e.eventually_left_inverse h.source
  have hc := he'.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hd (by rw [h.eq]; exact hl.diff),
    fderiv_id, he, h.eq] at hc
  have hf := DFunLike.congr_fun hc (w,0)
  rw [ContinuousLinearMap.comp_apply, hl.horizontal, hw] at hf
  rw [h.dQ, hf]
  rfl

lemma vertical_zero :
    fderiv ℝ (Q e) p (tang (b.g p) (mom b e p)) = 0 := by
  have hv := Launch.vertical h.lives
  have hr := h.right.self_of_nhds
  rw [hr] at hv
  let c (s : ℝ) := (Q e p, s)
  have hd : HasDerivAt (e.symm ∘ (b.shoot ∘ c))
      (fderiv ℝ e.symm (p, 0) (tang (b.g p) (mom b e p), 0)) (delay e p) :=
    HasFDerivAt.comp_hasDerivAt _ (by
      change HasFDerivAt _ _ (b.shoot (Q e p, delay e p))
      rw [hr]
      exact h.diff_symm.hasFDerivAt) hv
  have hc : HasDerivAt c (0, 1) (delay e p) :=
    (hasDerivAt_const ..).prodMk (hasDerivAt_id' _)
  have he : e.symm ∘ (b.shoot ∘ c) =ᶠ[𝓝 (delay e p)] c := by
    rw [← h.eq]
    exact hc.continuousAt.eventually (e.eventually_left_inverse (e.map_target h.target))
  rw [h.dQ, hd.unique (hc.congr_of_eventuallyEq he)]

lemma grad_Q : grad (b.ν ∘ Q e) p = Bichar.wav (b.g p) (mom b e p) := by
  let s q := Q e q 0
  have d0 := (hasFDerivAt_apply 0 (Q e p)).comp p h.diff_Q.hasFDerivAt
  have ds : DifferentiableAt ℝ s p := d0.differentiableAt
  have dph : DifferentiableAt ℝ (b.phase ∘ Q e) p :=
    (h.launch.cd_phase.differentiableAt (plus_ne 20 (by decide))).comp p h.diff_Q
  have dt : DifferentiableAt ℝ (time e) p := ds.add
    ((h.diff_symm.comp p (f := fun q => (id q, (0:ℝ)))
      (differentiableAt_id.prodMk (differentiableAt_const _))).snd)
  refine ext_dot fun w => ?_
  have he := Lives.contact_comp (by exact h.lives) ds dph dt w
  change cov b.g (time e p) (ray _ (Q e p 0) (b.phase (Q e p)) _) ⬝ᵥ
      fderiv ℝ (fun q => event _ (Q e q 0) (b.phase (Q e q)) _) p w =
    cov _ (Q e p 0) (b.phase (Q e p)) ⬝ᵥ _ at he
  rw [h.event_id.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply,
    h.launch.cov_eq] at he

  have he₁ : fderiv ℝ s p w = fderiv ℝ (Q e) p w 0 := DFunLike.congr_fun d0.fderiv _
  have he₂ : (fderiv ℝ (b.phase ∘ Q e) p w).1 = sp (fderiv ℝ (Q e) p w) :=
    DFunLike.congr_fun
      (dph.hasFDerivAt.fst.unique ((spCLM 3).hasFDerivAt.comp p h.diff_Q.hasFDerivAt)) w
  rw [he₁, he₂, tx_sp] at he
  change Bichar.wav (b.g (event _ _ _ _)) (mom b e p) ⬝ᵥ w = _ at he
  rw [h.event_id.eq_of_nhds, id_eq] at he
  have hz := h.zero.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ h.launch.diff_u h.diff_Q, fderiv_const_apply] at hz
  have hz' := DFunLike.congr_fun hz w
  change fderiv ℝ b.u _ (fderiv ℝ (Q e) p w) = 0 at hz'
  rw [he, Plot.conormal, add_dotProduct, smul_dotProduct, grad_dot,
    grad_dot, grad_dot, hz', smul_zero, add_zero, fderiv_comp p
    (h.launch.cd.differentiableAt (plus_ne 21 (by decide))) h.diff_Q]
  rfl

lemma project : Project k b.g b.u b.ν (Q e) p where
  cd := h.cd_Q
  zero := h.zero.eq_of_nhds
  opt := by
    have hw := wav_spec h.finish.1.sliced h.finish.2
    rw [Optical, h.grad_Q]
    exact ⟨hw.null, hw.neg⟩
  trans := by rw [up, h.grad_Q, raise_wav h.finish.1.sliced h.finish.2,
      map_smul, h.vertical_zero, smul_zero]
  fix := h.fix
  tang _ := fun hz => h.dQ_fix hz

end Hit

lemma hit_near {b : Plot} {k : ℕ} {e : Chart5} {p : V 4}
    (he : ↑e = b.shoot) (hs : (p, 0) ∈ e.source) (hz : b.u p = 0)
    (hl : ∀ᶠ q in 𝓝 p, Launch k b.g b.u b.ν q) :
    ∀ᶠ q in 𝓝 p, Hit b k e q := by
  have heq : e (p, 0) = (p, 0) := by rw [he, b.shoot_zero, hz]
  have hei : e.symm (p, 0) = (p, 0) := by rw [← heq, e.left_inv hs, heq]
  have ht : (p, 0) ∈ e.target := heq ▸ e.map_source hs
  have hp := hl.self_of_nhds
  have hc : ContDiffAt ℝ (k + 20 : ℕ) e.symm (p, 0) :=
    heq ▸ cd_symm e (plus_ne 20 (by decide)) hs (he.symm ▸ hp.cd_shoot) (he.symm ▸ hp.ker)
  have hi : ContinuousAt (fun q => (q, (0:ℝ))) p :=
    continuousAt_id.prodMk continuousAt_const
  have hh : Tendsto (fun q => e.symm (q, 0)) (𝓝 p) (𝓝 (p, 0)) :=
    (by have hh := hc.continuousAt.tendsto; rw [hei] at hh; exact hh.comp hi)
  rw [nhds_prod_eq] at hh
  have hf : Tendsto (Q e) (𝓝 p) (𝓝 p) := hh.fst
  have h0 : Tendsto (fun q => Q e q 0) (𝓝 p) (𝓝 (p 0)) :=
    (continuous_apply _).continuousAt.tendsto.comp hf
  have htime : Tendsto (time e) (𝓝 p) (𝓝 (p 0)) := by
    unfold time
    simpa using (h0.add (show Tendsto (delay e) (𝓝 p) (𝓝 0) from hh.snd))
  filter_upwards [hi.eventually (e.open_source.mem_nhds hs),
    hi.eventually (e.open_target.mem_nhds ht),
    hi.eventually (hc.eventually (cast_ne _)), hf.eventually hl,
    (h0.prodMk_nhds ((hp.cd_phase.continuousAt.tendsto.comp hf).prodMk_nhds htime)).eventually
      hp.lives.eventually] with q hs ht hc hl hv
  exact ⟨he, ht, hs, hc, hl, hv⟩

lemma project {b : Plot} {k : ℕ} {K : Set (V 4)}
    (hz : ∀ p ∈ K, b.u p = 0) (hl : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, Launch k b.g b.u b.ν q) :
    ∃ Q, ∀ p ∈ K, ∀ᶠ q in 𝓝 p, Project k b.g b.u b.ν Q q := by
  let K' := (fun p => (p, (0:ℝ))) '' K
  obtain ⟨e, he, hs⟩ := extend_section (f := b.shoot) (K := K') continuousOn_id
    (by rintro _ ⟨p,hp,rfl⟩; rw [id_eq, b.shoot_zero, hz p hp])
    (by
      rintro _ ⟨p,hp,rfl⟩
      have h := (hl p hp).self_of_nhds
      exact local_chart (plus_ne 20 (by decide)) h.cd_shoot h.ker)
  refine ⟨Q e, fun p hp => ?_⟩
  exact (hit_near he (hs ⟨p,hp,rfl⟩) (hz p hp) (hl p hp)).mono fun _ h => h.project

end Shot

/-! ## The local chart near compact Scri -/

/-- Typed properties of a collar gauge at a point, needed in germs. -/
structure Framed (v : Kite) (k : ℕ) (F : V 4 → V 4) (w : V 4 → ℝ) (p : V 4) : Prop where
  tripod : Tripod v.c.g F p
  cd : ContDiffAt ℝ (k + 20 : ℕ) F p
  cd_w : ContDiffAt ℝ (k + 20 : ℕ) w p
  pos : 0 < w p
  relates : v.c.Ω p = w p * y (F p)

/-- Local step before attaching to the wedge. -/
structure Local (v : Kite) (k : ℕ) (F : V 4 → V 4) (w : V 4 → ℝ) : Prop where
  frame {p} : p ∈ S v → ∀ᶠ q in 𝓝 p, Framed v k F w q
  seam {p} : p ∈ S v → p 0 = 0 → ∀ᶠ q in 𝓝 p, F q = static v q ∧ w q = v.R
  label {p} : p ∈ S v → v.h p ≤ v.a → T F =ᶠ[𝓝 p] endT v
  low {p} : p ∈ S v → v.a < v.h p → T F p < -(v.a / 2)

/-- Requirements on the interpolating label. -/
structure Marker (v : Kite) (k : ℕ) (ν : V 4 → ℝ) : Prop where
  cd {p} : p ∈ S v → ContDiffAt ℝ (k + 30 : ℕ) ν p
  pos {p} : p ∈ S v → 0 < fderiv ℝ ν p (Ldir v p)
  seam {p} : p ∈ S v → p 0 = 0 → ν =ᶠ[𝓝 p] T (static v)
  label {p} : p ∈ S v → v.h p ≤ v.a → ν =ᶠ[𝓝 p] endT v
  low {p} : p ∈ S v → v.a < v.h p → ν p < -(v.a / 2)

lemma pair_persists {g : Met} {u t : V 4 → ℝ} {p} (hg : Regular g p)
    (hu : ContDiffAt ℝ 2 u p) (ht : ContDiffAt ℝ 2 t p)
    (hp : bil (g p)⁻¹ (grad t p) (grad u p) < 0) :
    ∀ᶠ q in 𝓝 p, bil (g q)⁻¹ (grad t q) (grad u q) < 0 :=
  (((hg.cd.matrix_inv hg.sliced.det_ne).of_le (by decide : (1:ℕ∞ω) ≤ 2)).bil
    (ht.grad le_rfl) (hu.grad le_rfl)).continuousAt.eventually (gt_mem_nhds hp)

/-- Bundled transverse optical setup. -/
structure Rig (v : Kite) (k : ℕ) (u μ ν : V 4 → ℝ) (Q : V 4 → V 4) : Prop where
  i : Incoming v k u μ
  m : Marker v k ν
  proj {p} : p ∈ S v → ∀ᶠ q in 𝓝 p, Project k v.c.g u ν Q q

variable {v : Kite} {k : ℕ} {u μ ν : V 4 → ℝ} {Q : V 4 → V 4} {p : V 4}

lemma Marker.rig (hm : Marker v k ν) (hi : Incoming v k u μ) :
    ∃ Q, Rig v k u μ ν Q := by
  refine (Shot.project (b := ⟨v.c.g, u, ν⟩) (k := k)
    (fun _ => hi.zero) ?_).imp (fun _ h => ⟨hi, hm, fun hp => h _ hp⟩)
  change ∀ p ∈ S v, ∀ᶠ q in 𝓝 p, Launch k v.c.g u ν q
  intro p hp
  have hs := hi.sol hp
  have ht := hm.cd hp
  filter_upwards [pair_persists hs.regular hs.cd
    (ht.of_le (cast_order (by omega : 2 ≤ k+30)))
    ((hi.pair_pos hp).mpr (hm.pos hp)), hs.optical_near, hs.regular.eventually,
    ht.eventually (cast_ne _), (hi.cd hp).eventually (cast_ne _),
    (hi.vac hp.1).cd_g.eventually (cast_ne _)] with q a b c d e f
  exact ⟨c, f.of_le (cast_order (by omega)), e.of_le (cast_order (by omega)),
    b, d.of_le (cast_order (by omega)), a⟩

namespace Rig
variable (h : Rig v k u μ ν Q)
include h

lemma fix (hp : p ∈ S v) : Q p = p :=
  (h.proj hp).self_of_nhds.fix (h.i.zero hp)

lemma cd_Q (hp : p ∈ S v) : ContDiffAt ℝ (k + 20 : ℕ) Q p :=
  (h.proj hp).self_of_nhds.cd

lemma diff_Q (hp : p ∈ S v) : DifferentiableAt ℝ Q p :=
  (h.cd_Q hp).differentiableAt (plus_ne 20 (by decide))

lemma tends (hp : p ∈ S v) : Tendsto Q (𝓝 p) (𝓝 p) := by
  have ht := (h.cd_Q hp).continuousAt.tendsto
  rwa [h.fix hp] at ht

lemma cd_t (hp : p ∈ S v) : ContDiffAt ℝ (k + 20 : ℕ) (ν ∘ Q) p :=
  ContDiffAt.comp _ (by rw [h.fix hp]; exact (h.m.cd hp).of_le (cast_order (by omega)))
    (h.cd_Q hp)

lemma pos (hp : p ∈ S v) : 0 < fderiv ℝ (ν ∘ Q) p (Ldir v p) := by
  have hd : DifferentiableAt ℝ ν (Q p) := by
    rw [h.fix hp]
    exact (h.m.cd hp).differentiableAt (plus_ne 30 (by decide))
  rw [fderiv_comp _ hd (h.diff_Q hp), h.fix hp, ContinuousLinearMap.comp_apply,
    (h.proj hp).self_of_nhds.tang _ (h.i.zero hp) (by
      rw [← h.i.dir hp, direction_up, map_smul, optical_up (h.i.opt hp), smul_zero])]
  exact h.m.pos hp

lemma cross (hp : p ∈ S v) : Cross v.c.g u (ν ∘ Q) p :=
  ⟨(h.cd_t hp).of_le (cast_order (by omega : 2 ≤ k+20)),
    (h.proj hp).mono (fun _ hq => hq.opt), (h.i.pair_pos hp).mpr (h.pos hp)⟩

lemma unique (hp : p ∈ S v) {f} (hf : ν =ᶠ[𝓝 p] f)
    (ho : ∀ᶠ q in 𝓝 p, Optical v.c.g f q) :
    ν ∘ Q =ᶠ[𝓝 p] f := by
  have hc : Cross v.c.g u f p := by
    refine ⟨((h.m.cd hp).of_le (cast_order (by omega : 2 ≤ k+30))).congr_of_eventuallyEq hf.symm,
      ho, (h.i.pair_pos hp).mpr ?_⟩
    rw [← hf.fderiv_eq]
    exact h.m.pos hp
  apply (h.cross hp).unique hc (h.i.sol hp).regular (h.i.sol hp).cd (h.i.zero hp)
  filter_upwards [hf, h.proj hp] with q he hq hz
  rw [Function.comp_apply, hq.fix hz, he]

variable [Static.API] [Eikonal.API]

lemma cd_angle (hp : p ∈ S v) :
    ContDiffAt ℝ (k + 20 : ℕ) (angle v u ∘ Q) p :=
  ContDiffAt.comp _ (by rw [h.fix hp]; exact (h.i.cd_angle hp).of_le (cast_order (by omega)))
    (h.cd_Q hp)

lemma rad_angle (hp : p ∈ S v) :
    ∀ᶠ q in 𝓝 p, rad ((angle v u ∘ Q) q) = 1 := by
  filter_upwards [(h.tends hp).eventually (h.i.angle_rad hp), h.proj hp] with q ha hq
  exact ha hq.zero

lemma pair (hp : p ∈ S v) :
    ∀ᶠ q in 𝓝 p, Pair v.c.g u (ν ∘ Q) (angle v u ∘ Q) q := by
  have hs := h.i.sol hp
  have hc := h.cross hp
  filter_upwards [hs.optical_near, h.proj hp, h.i.angle_transport hp,
    (h.tends hp).eventually ((h.i.cd_angle hp).eventually (cast_ne _)),
    pair_persists hs.regular hs.cd hc.cd hc.pair] with q ho hq ha hd hpr
  have he := fderiv_comp _ (hd.differentiableAt (plus_ne 29 (by decide)))
    (hq.cd.differentiableAt (plus_ne 20 (by decide)))
  refine ⟨ho, hq.opt, hpr, ?_, fun hz => ?_⟩
  · rw [he, ContinuousLinearMap.comp_apply, hq.trans, map_zero]
  · rw [he, ContinuousLinearMap.comp_apply, hq.fix hz,
      hq.tang _ hz (optical_up ho)]
    exact ha

local notation "F" => assemble u (ν ∘ Q) (angle v u ∘ Q)

lemma cd (hp : p ∈ S v) :
    ContDiffAt ℝ (k + 20 : ℕ) F p :=
  assemble_cd ((h.i.cd hp).of_le (cast_order (by omega))) (h.cd_t hp) (h.cd_angle hp)

/-- Nondegeneracy: on Scri, `Q` fixes Scri tangents; angle catches such
tangents modulo the incoming generators; outgoing label increases on
the generators. -/
lemma det (hp : p ∈ S v) : (jacmat F p).det ≠ 0 := by
  apply assemble_det (h.rad_angle hp) ((h.cd hp).differentiableAt (plus_ne 20 (by decide)))
  intro w hu ht ha
  have hd : DifferentiableAt ℝ (angle v u) (Q p) := by
    rw [h.fix hp]
    exact (h.i.cd_angle hp).differentiableAt (plus_ne 29 (by decide))
  rw [fderiv_comp _ hd (h.diff_Q hp), ContinuousLinearMap.comp_apply,
    h.fix hp, (h.proj hp).self_of_nhds.tang _ (h.i.zero hp) hu] at ha
  have he := h.i.angle_ker hp ha
  rw [he, map_smul, smul_eq_zero_iff_left (h.pos hp).ne'] at ht
  rw [he, ht, zero_smul]

lemma frame (hp : p ∈ S v) :
    ∀ᶠ q in 𝓝 p, Framed v k F μ⁻¹ q := by
  have hd := h.cd hp
  have hc := hd.jacmat (r := (k+19 : ℕ)) le_rfl
  filter_upwards [hd.eventually (cast_ne _), (h.i.cd_μ hp).eventually (cast_ne _),
    h.pair hp, (h.rad_angle hp).eventually_nhds, h.i.prop hp, h.i.positive hp,
    hc.matrix_det.continuousAt.eventually_ne (h.det hp)]
    with q hd hm hp' ha he hpos hdet
  refine ⟨assemble_tripod ha (hd.differentiableAt (plus_ne 20 (by decide))) hp' hdet,
    hd, (hm.inv hpos.ne').of_le (cast_order (by omega)), inv_pos.mpr hpos, ?_⟩
  have hu : -y (F q) = u q := (assemble_coords _ _ ha.self_of_nhds).2.1
  rw [← neg_neg (y (F q)), hu, he, Pi.mul_apply, Pi.neg_apply, Pi.inv_apply,
    mul_neg, inv_mul_cancel_left₀ hpos.ne', neg_neg]

lemma T_eq (hp : p ∈ S v) : T F =ᶠ[𝓝 p] ν ∘ Q :=
  (h.rad_angle hp).mono fun _ ha => (assemble_coords _ _ ha).2.2.1

variable [Quiet.EdgeAPI]

lemma seam (hp : p ∈ S v) (h0 : p 0 = 0) :
    ∀ᶠ q in 𝓝 p, F q = static v q ∧ μ⁻¹ q = v.R := by
  have hs := h.i.tripod_static (h.i.seam_wedge hp h0)
  have ht : ν ∘ Q =ᶠ[𝓝 p] T (static v) :=
    h.unique hp (h.m.seam hp h0) (hs.mono fun _ e => e.1.optT)
  have ha : angle v u ∘ Q =ᶠ[𝓝 p] A ∘ static v := by
    have hu := h.i.sol hp
    apply (h.cross hp).unique_transport hu.regular hu.cd (h.i.zero hp)
    · filter_upwards [h.pair hp, (h.cd_angle hp).eventually (cast_ne _)] with q hq hd
      exact ⟨hd.differentiableAt (plus_ne 20 (by decide)), hq.transT⟩
    · filter_upwards [hs, ht.eventuallyEq_nhds] with q hq he
      rw [up_congr _ he]
      exact ⟨(dA hq.1.sp_ne).comp q hq.1.diff, hq.1.transT⟩
    · filter_upwards [h.i.angle_seam hp h0, h.proj hp] with q he hq hz
      rw [Function.comp_apply, hq.fix hz]; exact he hz
  filter_upwards [hs, h.i.seam_u hp h0, ht, ha, h.i.seam_μ hp h0]
    with q hq hu ht ha hm
  exact ⟨assemble_eq hq.1.sp_ne hu ht ha, by rw [Pi.inv_apply, hm, inv_inv]⟩

lemma get : Local v k F μ⁻¹ where
  frame := h.frame
  seam := h.seam
  label hp hb := (h.T_eq hp).trans (h.unique hp (h.m.label hp hb)
    ((h.i.band hp.1 hb).mono fun _ h => h.2))
  low hp hb := by
    rw [(h.T_eq hp).eq_of_nhds, Function.comp_apply, h.fix hp]
    exact h.m.low hp hb

end Rig

lemma Marker.gauge [Static.API] [Quiet.EdgeAPI] [Eikonal.API]
    (hm : Marker v k ν) (h : Ready v k) : ∃ F w, Local v k F w := by
  obtain ⟨_, _, hi⟩ := h.incoming
  obtain ⟨_, hr⟩ := hm.rig hi
  exact ⟨_, _, hr.get⟩

/-! ## Interpolating the label on Scri

Start with a middle time increasing on the generators. Attach first the
static label near the lower edge; the cutoff between them can be steep,
but helps rather than hurts monotonicity. Next attach the end label;
its own levels localize the cutoff.
-/

namespace Mark

structure Rising (v : Kite) (k : ℕ) (f : V 4 → ℝ) (p : V 4) : Prop where
  cd : ContDiffAt ℝ (k + 30 : ℕ) f p
  pos : 0 < fderiv ℝ f p (Ldir v p)

variable {f g z : V 4 → ℝ}

lemma Rising.congr (h : Rising v k f p) (he : g =ᶠ[𝓝 p] f) : Rising v k g p :=
  ⟨h.cd.congr_of_eventuallyEq he, by rw [he.fderiv_eq]; exact h.pos⟩

lemma Rising.diff (h : Rising v k f p) : DifferentiableAt ℝ f p :=
  h.cd.differentiableAt (plus_ne 30 (by decide))

lemma Rising.eventually (h : Rising v k f p) (hc : ContinuousAt (Ldir v) p) :
    ∀ᶠ q in 𝓝 p, Rising v k f q := by
  have hd : ContDiffAt ℝ (k+29 : ℕ) (fderiv ℝ f) p := h.cd.fderiv_right le_rfl
  filter_upwards [h.cd.eventually (cast_ne _),
    (hd.continuousAt.clm_apply hc).eventually (lt_mem_nhds h.pos)]
  exact fun _ => Rising.mk

private lemma convex_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < b + t * (a - b) := by
  rcases ht.eq_or_lt with h|h
  · rwa [← h, zero_mul, add_zero]
  · linarith only [mul_pos h ha, mul_nonneg (sub_nonneg.mpr ht') hb.le]

private def blend (χ : ℝ → ℝ) (z f g : V 4 → ℝ) (p : V 4) :=
  g p + χ (z p) * (f p - g p)

private lemma blend_rising {χ : ℝ → ℝ}
    (hf : Rising v k f p) (hg : Rising v k g p)
    (hz : ContDiffAt ℝ (k + 30 : ℕ) z p)
    (hc : ContDiff ℝ (k + 30 : ℕ) χ) (hr : χ (z p) ∈ Icc 0 1) (hm : Monotone χ)
    (hp : 0 ≤ fderiv ℝ z p (Ldir v p) * (f p - g p)) :
    Rising v k (blend χ z f g) p := by
  refine ⟨hg.cd.add ((hc.contDiffAt.comp p hz).mul (hf.cd.sub hg.cd)), ?_⟩
  have he := (hg.diff.hasFDerivAt.add (((hc.differentiable
    (plus_ne 30 (by decide)) _).hasDerivAt.comp_hasFDerivAt p
      (hz.differentiableAt (plus_ne 30 (by decide))).hasFDerivAt).mul
        (hf.diff.hasFDerivAt.sub hg.diff.hasFDerivAt))).fderiv
  change fderiv ℝ (blend χ z f g) p = _ at he
  rw [he]
  simp

  rw [← add_assoc, mul_comm (f p - g p), mul_assoc (deriv _ _)]
  exact add_pos_of_pos_of_nonneg (convex_pos hf.pos hg.pos hr.1 hr.2)
    (mul_nonneg hm.deriv_nonneg hp)

/-- Modify from `f` to `g` near the closed part cut out by `z≤0`.
Away from there no regularity of the cutoff coordinate is assumed. -/
private lemma modify (P : V 4 → Prop) (h : Ready v k)
    (hz : IsClosed {p | p ∈ S v ∧ z p ≤ 0})
    (hf : ∀ p ∈ S v, Rising v k f p)
    (hg : ∀ p ∈ S v, z p ≤ 0 → ∀ᶠ q in 𝓝 p, q ∈ S v →
      Rising v k g q ∧ ContDiffAt ℝ (k + 30 : ℕ) z q ∧
        0 ≤ fderiv ℝ z q (Ldir v q) * (f q - g q) ∧ P q) :
    ∃ ν, (∀ p ∈ S v, Rising v k ν p) ∧
      (∀ p ∈ S v, z p ≤ 0 → ν =ᶠ[𝓝 p] g) ∧
      ∀ p ∈ S v, ν =ᶠ[𝓝 p] f ∨ (P p ∧ ∀ a, f p < a → g p < a → ν p < a) := by
  classical
  obtain ⟨D, ho, hD, hcl⟩ := normal_exists_closure_subset hz isOpen_interior
    (fun p hp => mem_interior_iff_mem_nhds.mpr (hg p hp.1 hp.2))
  have ok := fun (p : V 4) (hp : p ∈ S v) (hc : p ∈ closure D) =>
    interior_subset (hcl hc) hp
  obtain ⟨a, ha, hmin⟩ := ((h.compact.inter_right (isClosed_closure (s := D))).diff ho
      ).exists_forall_le' (f := z)
      (fun p hp => (ok p hp.1.1 hp.1.2).2.1.continuousAt.continuousWithinAt)
      (fun p hp => lt_of_not_ge fun he => hp.2 (hD ⟨hp.1.1, he⟩))
  let r := a / 4
  have hr : 0 < r := div_pos ha (by norm_num)
  let χ (t : ℝ) := Real.smoothTransition (t / r - 1)
  have hc : ContDiff ℝ (k + 30 : ℕ) χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.div_const r).sub contDiff_const)
  have hm : Monotone χ := fun _ _ he =>
    Real.smoothTransition.monotone (sub_le_sub_right (by gcongr) _)
  have hrange (t) : χ t ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let b := blend χ z f g
  let ν := D.piecewise b f
  have hin {p} (hd : p ∈ D) : ν =ᶠ[𝓝 p] b :=
    (ho.eventually_mem hd).mono fun _ hy => piecewise_eq_of_mem _ _ _ hy
  have hout {p} (hp : p ∈ S v) (hd : p ∉ D) : ν =ᶠ[𝓝 p] f := by
    by_cases he : p ∈ closure D
    · have hl : 2*r < z p :=
        lt_of_lt_of_le (by dsimp [r]; linarith only [ha]) (hmin _ ⟨⟨hp, he⟩, hd⟩)
      filter_upwards [(ok _ hp he).2.1.continuousAt.eventually (lt_mem_nhds hl)] with q hq

      have ho : χ (z q) = 1 :=
        Real.smoothTransition.one_of_one_le (by
          rw [le_sub_iff_add_le, le_div_iff₀ hr]; linarith only [hq])
      by_cases hqd : q ∈ D
      · rw [(hin hqd).eq_of_nhds]
        simp [b, blend, ho]
      · exact piecewise_eq_of_notMem _ _ _ hqd
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds he] with q hq
      exact piecewise_eq_of_notMem _ _ _ (fun hd => hq (subset_closure hd))
  refine ⟨ν, fun p hp => ?_, fun p hp hz => ?_, fun p hp => ?_⟩
  · by_cases hd : p ∈ D
    · obtain ⟨hg,hz,hp',-⟩ := ok _ hp (subset_closure hd)
      exact (blend_rising (hf _ hp) hg hz hc (hrange _) hm hp').congr (hin hd)
    · exact (hf _ hp).congr (hout hp hd)
  · have hd := hD ⟨hp, hz⟩
    filter_upwards [hin hd, (ok _ hp (subset_closure hd)).2.1.continuousAt.eventually
      (gt_mem_nhds (hz.trans_lt hr))] with q he hl
    have hz : χ (z q) = 0 := Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((div_lt_one hr).mpr hl).le)
    rw [he]; simp [b, blend, hz]
  · by_cases hd : p ∈ D
    · right
      refine ⟨(ok _ hp (subset_closure hd)).2.2.2, fun s hf hg => ?_⟩
      rw [(hin hd).eq_of_nhds]
      unfold b blend
      linarith only [convex_pos (sub_pos.mpr hf) (sub_pos.mpr hg)
        (hrange (z p)).1 (hrange _).2]
    · exact Or.inl (hout hp hd)

private def mid (p : V 4) := -1 - Real.exp (-p 0) * 2⁻¹

private lemma mid_bounds (h : Ready v k) (hp : p ∈ S v) : mid p ∈ Ioo (-2) (-1) := by
  have ha := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h.K hp.1).1)
  unfold mid
  exact ⟨by linarith only [ha], sub_lt_self _ (by positivity)⟩

private lemma mid_rising (h : Ready v k) (hp : p ∈ S v) : Rising v k mid p := by
  refine ⟨contDiffAt_const.sub ((contDiff_apply ℝ _ (0:Fin 4)).contDiffAt.neg.exp.mul contDiffAt_const), ?_⟩
  have he := ((hasFDerivAt_const (-1:ℝ) p).sub
    ((hasFDerivAt_apply (𝕜 := ℝ) 0 p).neg.exp.mul (hasFDerivAt_const (2:ℝ)⁻¹ p))).fderiv
  change fderiv ℝ mid p = _ at he
  rw [he]
  simp [h.dir_zero hp]; positivity

private lemma start [Static.API] [Quiet.EdgeAPI] [Eikonal.API] (h : Ready v k) :
    ∃ f, (∀ p ∈ S v, Rising v k f p) ∧
      (∀ p ∈ S v, p 0 = 0 → f =ᶠ[𝓝 p] T (static v)) ∧
      ∀ p ∈ S v, f p < -1 := by
  obtain ⟨u, μ, hi⟩ := h.incoming
  have hh := modify (g := T (static v)) (z := fun p => p 0)
    (fun p => T (static v) p < -1) h
    (h.compact.isClosed.inter (isClosed_le (continuous_apply _) continuous_const))
    (fun _ => mid_rising h) ?_
  · obtain ⟨f,hf,he,hb⟩ := hh
    refine ⟨f, hf, fun p hp h0 => he p hp h0.le, fun p hp => ?_⟩
    rcases hb p hp with ha|ha
    · rw [ha.eq_of_nhds]; exact (mid_bounds h hp).2
    exact ha.2 _ (mid_bounds h hp).2 ha.1
  · intro p hp hn
    have hz := le_antisymm hn (h.K hp.1).1
    have hw := h.seam_wedge hp hz
    have ht := (h.tripod_static hw).self_of_nhds.1
    have hr : Rising v k (T (static v)) p := by
      refine ⟨cd_T ht.sp_ne (h.cd_static hw), (hi.pair_pos hp).mp ?_⟩
      rw [grad_congr (hi.seam_u hp hz)]
      exact ht.pair
    filter_upwards [hr.eventually (h.continuous_dir hp),
      hr.cd.continuousAt.eventually (gt_mem_nhds (h.seam_T hp hz))] with q hr hl hq
    refine ⟨hr, (contDiff_apply ℝ _ (0:Fin 4)).contDiffAt, ?_,
      lt_trans hl (by norm_num)⟩
    rw [(hasFDerivAt_apply (𝕜 := ℝ) 0 q).fderiv]
    exact mul_nonneg (show 0 ≤ Ldir v q 0 by rw [h.dir_zero hq]; exact zero_le_one)
      (sub_nonneg.mpr (le_trans hl.le (mid_bounds h hq).1.le))

lemma marker [Static.API] [Quiet.EdgeAPI] [Eikonal.API] (h : Ready v k) :
    ∃ ν, Marker v k ν := by
  obtain ⟨f, hf, he, hb⟩ := start h
  let z p := -(v.a / 2) - endT v p
  have hz p : z p ≤ 0 ↔ v.h p ≤ v.a := by
    unfold z endT; constructor <;> intro <;> linarith
  have hcl : IsClosed {p | p ∈ S v ∧ z p ≤ 0} := by
    simp only [hz]
    refine isClosed_iff_frequently.mpr fun p hp => ?_
    have hs := h.compact.isClosed.mem_of_frequently_of_tendsto
      (hp.mono fun _ e => e.1) tendsto_id
    refine ⟨hs, le_of_not_gt fun hl => ?_⟩
    obtain ⟨_, hle, hlt⟩ := (hp.and_eventually (h.future.outside hs.1 hl)).exists
    exact hlt.not_ge hle.2
  have hh := modify (g := endT v) (fun p => 0 < p 0) h hcl hf ?_
  · obtain ⟨ν, hν, he', hb'⟩ := hh
    refine ⟨ν, fun hp => (hν _ hp).cd, fun hp => (hν _ hp).pos,
      fun {p} hp h0 => ?_, fun hp hh => he' _ hp ((hz _).mpr hh), fun {p} hp hl => ?_⟩
    · rcases hb' p hp with ha|ha
      · exact ha.trans (he p hp h0)
      exact (ha.1.ne' h0).elim
    · have hm : f p < -(v.a / 2) := (hb p hp).trans (by linarith only [h.width.2])
      rcases hb' p hp with ha|ha
      · rwa [ha.eq_of_nhds]
      exact ha.2 _ hm (by unfold endT; linarith only [hl])
  · intro p hp hn
    have ha := (hz p).mp hn
    have hr : Rising v k (endT v) p :=
      ⟨(h.band hp.1 ha).self_of_nhds.1, h.band_pos hp ha⟩
    have hl : -1 < endT v p := by unfold endT; linarith only [ha, h.width.2]
    have h0 := (h.future.transverse hp.1 ha hp.2).1
    filter_upwards [hr.eventually (h.continuous_dir hp),
      hr.cd.continuousAt.eventually (lt_mem_nhds hl),
      (continuous_apply _).continuousAt.eventually (lt_mem_nhds h0)]
      with q hr hl h0 hq
    refine ⟨hr, contDiffAt_const.sub hr.cd, ?_, h0⟩
    unfold z
    rw [fderiv_const_sub, _root_.neg_apply]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hr.pos.le)
      (sub_nonpos.mpr (le_trans (hb q hq).le hl.le))

end Mark

lemma Ready.gauge [Static.API] [Quiet.EdgeAPI] [Eikonal.API]
    (h : Ready v k) : ∃ F w, Local v k F w :=
  (Mark.marker h).elim fun _ hm => hm.gauge h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Optics

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Differential
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Plane
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian

/-!
# Pair symbol

Detection algebra (Md3.2), with spin.

* `Mean`: opposite-wave Einstein identity.
* `Fan`: choose probe directions and polarizations.
* `Diapason.atom` will compute the primary contribution in the mixed
  measurement; here use at formal wavelength zero, on plane-wave data.
* `Gong.Tuned.detecting`: some limiting resonance is detected.
  `choir` gives actual voice pairs for an arbitrarily large matrix,
  detected on the diagonal.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Probe

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.WJ SmoothBranching.Rig.Zoom _root_.Filter
open _root_.Matrix
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Carrier

/-! ## Mean stress -/

local notation "T" => Ten ℝ
local notation "J" => Jet2 (Ten ℝ)

namespace Mean

variable {g : T} {k : V 4} {h : T}

def flat (g : T) : J := ((g, 0), 0)

def lit (k : V 4) (h : T) : J := ((h, 0), fun i j => -(k i * k j) • h)

def dark (k : V 4) (h : T) : J := ((0, fun i => k i • h), 0)

private lemma twice (dg : (mat g).det ≠ 0) (v : J) {y w : T} {f : ℝ → T}
    (eqn : ∀ t, ein 0 (flat g + t • v) = t • f t) (hf : ContDiffAt ℝ 2 f 0)
    (df : Varies f y w) :
    eh (flat g) v v = (2 : ℝ) • w := by
  have cd : ContDiffAt ℝ 2 (ein 0) (flat g) := ein_cd contDiffAt_const contDiffAt_id dg
  have dd := (cd.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
  have z := Varies.line (flat g) v
  have q := ((z.map dd).apply_const v)
  have d' := (hf.derivWithin (m := 1) le_rfl).differentiableAt (by decide)
  have a : Varies (deriv f) w _ := ⟨df.deriv.deriv, d'.hasDerivAt⟩
  have i : Varies (fun t => t) 0 1 := ⟨rfl, hasDerivAt_id' _⟩
  refine q.unique ((((i.smul a).add df).change_deriv
    (by rw [one_smul, zero_smul, add_zero, two_smul])).congr ?_)
  filter_upwards [z.tendsto.eventually (cd.eventually (by decide)),
    hf.eventually (by decide)] with t d e
  have b : HasDerivAt (fun t : ℝ => flat g + t • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add (flat g))
  have c := (d.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t b
  simp only [Function.comp_def, eqn] at c
  rw [← one_smul ℝ (f t), ← (hasDerivAt_id' t).deriv,
    ← deriv_fun_smul (hasDerivAt_id' t).differentiableAt (e.differentiableAt (by decide)), c.deriv]

private def s (g : T) (k : V 4) := fderiv ℝ (fun a => einSymbol a k) g

private lemma s_eq (dg : (mat g).det ≠ 0) :
    s g k h = ∑ i, ∑ j, (k i * k j) • dA g i j h := by
  have cd := einSymbol_cd (n := 1) (ζ := fun _ => k) contDiffAt_id contDiffAt_const dg
  have e := (Varies.line g h).map (cd.differentiableAt (by decide))
  have z := Varies.sum fun i => Varies.sum fun j => ((Varies.line g h).map
    ((einA_cd (n := 1) contDiffAt_id dg i j).differentiableAt (by decide))).const_smul (k i * k j)
  exact e.unique (z.congr (.of_forall fun _ => (einSymbol_eq _ _).symm))

private lemma eh_lit (dg : (mat g).det ≠ 0) :
    eh (flat g) (lit k h) (lit k h) = (2 : ℝ) • (s g k h *ᵥ h) := by
  have cd := einSymbol_cd (n := 2) (ζ := fun _ => k) contDiffAt_id contDiffAt_const dg
  have e := ((Varies.line g h).map (cd.differentiableAt (by decide))).mv (Varies.const h)
  rw [mulVec_zero, add_zero] at e
  refine twice dg _ ?_ ?_ e
  · intro t
    simp [ein, flat, lit, moms, einSymbol_eq, mulVec_smul, smul_mulVec,
      sum_mulVec, Finset.smul_sum, mulVec_neg]
    rfl
  · exact (einSymbol_cd (by fun_prop) contDiffAt_const (by simpa)).matrix_mulVec contDiffAt_const

private lemma eh_dark (dg : (mat g).det ≠ 0) :
    eh (flat g) (dark k h) (dark k h) = (2 : ℝ) • ein 0 (flat g + dark k h) := by
  refine twice dg _ (f := fun t => t • ein 0 (flat g + dark k h)) (y := 0) ?_ (by fun_prop) ?_
  · intro t
    rw [smul_smul, ← sq, ← ein_scale_zero]
    simp [flat, dark, scaleJet2, scaleJet1]
  · simpa using Varies.line 0 (ein 0 (flat g + dark k h))

private lemma eh_both (dg : (mat g).det ≠ 0) (v : T) :
    (eh (flat g) (lit k h) (lit k h) + eh (flat g) (dark k h) (dark k h)) ⬝ᵥ v =
    h ⬝ᵥ s g k v *ᵥ h := by
  rw [eh_lit dg, eh_dark dg, ein, ← smul_add, smul_dotProduct, add_dotProduct,
    sub_dotProduct, sub_dotProduct, moms_fst_dot]
  simp [flat, dark, s_eq dg, sum_mulVec, smul_mulVec, mulVec_smul, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, smul_smul, ← mul_assoc, mul_comm (k _) (k _)]
  ring

lemma quadD (dg : (mat g).det ≠ 0) (v : T) :
    fderiv ℝ (fun a => quadChar a k) g v = - ((mat g)⁻¹ *ᵥ k ⬝ᵥ mat v *ᵥ (mat g)⁻¹ *ᵥ k) := by
  have d := quadChar_cd (n := 1) (ζ := fun _ => k) contDiffAt_id contDiffAt_const dg
  have z := Varies.line g v
  have p := (z.map (d.differentiableAt (by decide))).unique
    ((Varies.const k).dot (((z.clm mat).map (differentiableAt_matrix_inv dg)).mv (.const k)))
  rw [fderiv_matrix_inv dg, zero_dotProduct, mulVec_zero, add_zero,
    zero_add, neg_mulVec, dotProduct_neg,
    ← mulVec_mulVec, ← mulVec_mulVec, dot_mv, transpose_nonsing_inv, (isSymm_mat g).eq] at p
  exact p

lemma both (dg : (mat g).det ≠ 0) (nk : quadChar g k = 0) (ph : lorenz g k *ᵥ h = 0) :
    eh (flat g) (lit k h) (lit k h) + eh (flat g) (dark k h) (dark k h) =
    -(h ⬝ᵥ dewitt g *ᵥ h / dvol g) • (dewitt g *ᵥ symGauge k *ᵥ k) := by
  refine ext_dot fun v => ?_
  have u := simple_dot dg ((mat g)⁻¹ *ᵥ k) ((mat g)⁻¹ *ᵥ k) v
  unfold quadChar at nk
  rw [rev, map_sub, map_smul, sub_mulVec, smul_mulVec, mv_inv dg, dotProduct_sub,
    dotProduct_smul, dotProduct_comm _ k, nk, smul_zero, sub_zero] at u
  rw [eh_both dg, smul_dotProduct, mv_dot, (dewitt_sym dg).eq, u]
  have c := einSymbol_crossing contDiffAt_id contDiffAt_const dg nk ph ph v
  refine c.trans ?_
  simp only [id_eq, quadD dg, smul_eq_mul]
  field_simp [(dvol_pos dg).ne']

end Mean

def flash (k : V 4) (h : Ten ℂ) : Jet2 (Ten ℂ) :=
  ((h, fun i => Complex.I • (k i : ℂ) • h), fun i j => -((k i : ℂ) * k j) • h)

lemma flash_smul (k : V 4) (h : Ten ℂ) (z : ℂ) : flash k (z • h) = z • flash k h := by
  unfold flash
  refine Prod.ext (Prod.ext rfl (funext fun _ => ?_)) (funext fun _ => funext fun _ => ?_) <;>
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, ← smul_comm z]

lemma re_flash (k : V 4) (h : T) : reJ (flash k (cv h)) = Mean.lit k h := by
  refine Prod.ext (Prod.ext rfl (funext fun i => funext fun m => ?_))
    (funext fun i => funext fun j => funext fun m => ?_)
  · show (Complex.I * ((k i : ℂ) * (h m : ℂ))).re = 0
    simp
  · show (-((k i : ℂ) * k j) * (h m : ℂ)).re = -(k i * k j) * h m
    simp

lemma im_flash (k : V 4) (h : T) : imJ (flash k (cv h)) = Mean.dark k h := by
  refine Prod.ext (Prod.ext rfl (funext fun i => funext fun m => ?_))
    (funext fun i => funext fun j => funext fun m => ?_)
  · show (Complex.I * ((k i : ℂ) * (h m : ℂ))).im = k i * h m
    simp
  · show (-((k i : ℂ) * k j) * (h m : ℂ)).im = 0
    simp

/-- Scaled physical pitch ζ = rad • pitch paired with polarization. -/
abbrev Tone := V 4 × Ten ℂ

def knock (g : T) (a b : Tone) (r : V 4) : Ten ℂ :=
  invert g (cv r) *ᵥ polarize (eh (Mean.flat g)) (flash a.1 a.2) (flash b.1 b.2)

lemma knock_opposite {g h : T} {k : V 4} (dg : (mat g).det ≠ 0) (nk : quadChar g k = 0)
    (ph : lorenz g k *ᵥ h = 0) (r : V 4) (z : ℂ) :
    knock g (k, z • cv h) (-k, cv h) r =
    z • cv (((quadChar g r)⁻¹ * (h ⬝ᵥ dewitt g *ᵥ h / dvol g)) • (symGauge k *ᵥ k)) := by
  have cd : ContDiffAt ℝ 2 (ein 0) (Mean.flat g) := ein_cd contDiffAt_const contDiffAt_id dg
  have sy (u v) : eh (Mean.flat g) u v = eh (Mean.flat g) v u :=
    cd.isSymmSndFDerivAt (by simp) u v
  have r1 : Mean.lit (-k) h = Mean.lit k h := by simp [Mean.lit]
  have r2 : Mean.dark (-k) h = -Mean.dark k h := by ext <;> simp [Mean.dark]
  have r3 (a : T) : packC (a, 0) = cv a := rfl
  simp only [knock, flash_smul, polarize_left]
  simp only [polarize, re_flash, im_flash]
  rw [r1, r2, map_neg, map_neg, sub_neg_eq_add, Mean.both dg nk ph,
    sy, add_neg_cancel, r3, mulVec_smul,
    invert, quad_cv, dedon, smul_mulVec, ← cv_mulVec, mulVec_smul, inv_mv (dewitt_det dg),
    ← Complex.ofReal_inv, ← Complex.ofReal_neg, ← cv_smul, smul_smul, neg_mul_neg]

/-! ## Null geometry -/

private lemma thin (p q : V 3) : ∃ᶠ z in 𝓝 p, z ∉ Submodule.span ℝ {q} := by
  intro h
  simp only [not_not] at h
  have e : Submodule.span ℝ {q} = ⊤ := by
    refine top_unique fun v _ => ?_
    obtain ⟨t, tn, m⟩ := (((show ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 from self_mem_nhdsWithin).and
      (((Varies.line p v).tendsto.eventually h).filter_mono nhdsWithin_le_nhds)) :
        ∀ᶠ t in 𝓝[≠] (0 : ℝ), _).exists
    have u := (Submodule.span ℝ {q}).smul_mem t⁻¹ ((Submodule.span ℝ {q}).sub_mem m h.self_of_nhds)
    rwa [add_sub_cancel_left, inv_smul_smul₀ (show t ≠ 0 from tn)] at u
  have a := finrank_span_le_card (R := ℝ) ({q} : Set (V 3))
  rw [e, finrank_top, Module.finrank_pi] at a
  norm_num at a

section
variable {s : Scene}
local notation "g" => met s.g s.x
local notation "b" => bil g

variable (s) in
def Window (k : V 4) : Prop :=
  ∀ᶠ z in 𝓝 k, b z z = 0 → Access s (g *ᵥ z)

lemma Window.near {k} (h : Window s k) : ∀ᶠ z in 𝓝 k, Window s z := h.eventually_nhds

lemma find_window (h : Sliced g)
    (a : Aperture s.α s.p s.g s.ν s.x s.Y s.Z)
    {l : V 4} (nl : b l l = 0) (ne : l ≠ 0) :
    ∃ k, Window s k ∧ b k k = 0 ∧ b l k = 1 := by
  obtain ⟨p, y, u⟩ := a.sky
  let d (q : V 3) := rad q * rad s.x
  have yd : 0 < d p := zero_lt_one.trans_eq y.symm
  have c : ContinuousAt d p := continuous_rad.continuousAt.mul continuousAt_const
  have f : Tendsto (fun q => (d q)⁻¹ • q) (𝓝 p) (𝓝 p) := by
    simpa [d, y] using (c.tendsto.inv₀ yd.ne').smul tendsto_id
  have r : ∀ᶠ q in 𝓝 p, q ≠ 0 ∧ Access s (wav g q) := by
    filter_upwards [f.eventually u, c.eventually (lt_mem_nhds yd)] with q uq m
    have e : rad ((d q)⁻¹ • q) * rad s.x = 1 := by
      rw [rad_smul, abs_of_pos (inv_pos.mpr m), mul_assoc]
      exact inv_mul_cancel₀ m.ne'
    exact ⟨fun eq => by rw [eq] at e; simp at e, _, _, e, uq e, m.ne',
      by rw [wav_smul g q (inv_pos.mpr m).le, smul_inv_smul₀ m.ne']⟩
  obtain ⟨q, z, u⟩ := ((thin p (sp (g *ᵥ l))).and_eventually r.eventually_nhds).exists
  have w := wav_spec h u.self_of_nhds.1
  let k := g⁻¹ *ᵥ wav g q
  have e := mv_inv h.det_ne (wav g q)
  change g *ᵥ k = _ at e
  have n : b k k = 0 := by rw [← bil_lower h.isSymm h.det_ne, e, w.null]
  have j : b l k ≠ 0 := by
    intro m
    have s : l 0 ≠ 0 := fun h' => ne (h.spacelikeTime l nl.le h')
    let t := k 0 / l 0
    have o := h.spacelikeTime (k - t • l) (by
      rw [bil_sub_left, bil_sub_right, bil_smul_right, bil_smul_left,
        bil_sub_right, bil_smul_right, n,
        bil_comm h.isSymm k l, m, nl]; simp) (sub_eq_zero.mpr (div_mul_cancel₀ _ s).symm)
    exact z (Submodule.mem_span_singleton.mpr ⟨t, by
      rw [← sp_smul, ← mulVec_smul, ← sub_eq_zero.mp o, e, sp_wav]⟩)
  refine ⟨(b l k)⁻¹ • k, ?_,
    by rw [bil_smul_smul, n, mul_zero], by rw [bil_smul_right, inv_mul_cancel₀ j]⟩
  let P v := g *ᵥ (b l k • v)
  have cp : Continuous P := by unfold P; fun_prop
  have f : Tendsto P (𝓝 ((b l k)⁻¹ • k)) (𝓝 (wav g q)) := by
    have t := cp.tendsto ((b l k)⁻¹ • k)
    rw [show P _ = wav g q by unfold P; rw [smul_inv_smul₀ j, e]] at t
    exact t
  have t : ∀ᶠ y in 𝓝 (wav g q), (g⁻¹ *ᵥ y) 0 < 0 ∧ Access s (wav g (sp y)) := by
    have c : Continuous (fun y => (g⁻¹ *ᵥ y) 0) := by fun_prop
    have d : Continuous (@sp 3) := continuous_pi fun _ => continuous_apply _
    exact ((c.tendsto _).eventually (gt_mem_nhds w.neg)).and ((d.tendsto (wav g q)).eventually (by
      rw [sp_wav]; exact u.mono fun _ h => h.2))
  filter_upwards [f.eventually t] with v tv m
  have a : Wav g (P v) :=
    ⟨by unfold P; rw [bil_lower h.isSymm h.det_ne, bil_smul_smul, m, mul_zero], tv.1⟩
  have r := tv.2.smul (inv_ne_zero j)
  rwa [← a.eq h, show P v = _ from mulVec_smul .., inv_smul_smul₀ j] at r

end

structure Fan (s : Scene) where
  l : V 4
  e : Fin 2 → V 4
  slice : Sliced (mat (s.g s.x))
  null : bil (mat (s.g s.x)) l l = 0
  ne : l ≠ 0
  perp : ∀ i, bil (mat (s.g s.x)) l (e i) = 0
  gram : ∀ i j, bil (mat (s.g s.x)) (e i) (e j) = if i = j then 1 else 0

namespace Fan

variable {s : Scene} (f : Fan s)
local notation "m" => s.g s.x
local notation "g" => mat m
local notation "b" => bil g

structure Key (k : V 4) : Prop where
  win : Window s k
  null : b k k = 0
  norm : b f.l k = 1

structure Diff (k v : V 4) : Prop where
  key : f.Key k
  flat : b f.l v = 0
  perp : b v k = 0
  non : b v v ≠ 0

lemma first (a : Aperture s.α s.p s.g s.ν s.x s.Y s.Z) : ∃ k, f.Key k := by
  obtain ⟨k, p, q, r⟩ := find_window f.slice a f.null f.ne
  exact ⟨k, p, q, r⟩

def w (k : V 4) (i : Fin 2) := f.e i - b (f.e i) k • f.l

def pol (k : V 4) := EAlg.polar m (f.w k) *ᵥ (Pi.single 0 1)

lemma pol_cont : Continuous f.pol := by
  refine continuous_iff_continuousAt.mpr fun k => ?_
  exact (polar_cd (n := 0) contDiffAt_const
    (by unfold Fan.w bil mulVec dotProduct; fun_prop)).continuousAt.matrix_mulVec continuousAt_const

lemma perp_w (k i) : b f.l (f.w k i) = 0 := by
  rw [w, bil_sub_right, bil_smul_right, f.perp, f.null, mul_zero, sub_zero]

lemma gram_w (k i j) : b (f.e i) (f.w k j) = if i = j then 1 else 0 := by
  rw [w, bil_sub_right, bil_smul_right, bil_comm (isSymm_mat m) _ f.l,
    f.perp, mul_zero, sub_zero, f.gram]

lemma w_w (k i j) : b (f.w k i) (f.w k j) = if i = j then 1 else 0 := by
  rw [w, bil_sub_left, bil_smul_left, f.perp_w, mul_zero, sub_zero, f.gram_w]

variable {f} {k v : V 4}

lemma Key.on (h : f.Key k) (i) : b (f.w k i) k = 0 := by
  rw [w, bil_sub_left, bil_smul_left, h.norm, mul_one, sub_self]

lemma Key.diff (h : f.Key k) (i) : f.Diff k (f.w k i) :=
  ⟨h, f.perp_w .., h.on i, by rw [f.w_w, ite_eq_left rfl]; norm_num⟩

lemma Key.screen (h : f.Key k) (a : ℝ) : IsScreen m (a • (g *ᵥ k)) (f.w k) :=
  ⟨fun i => by rw [dotProduct_comm, dotProduct_smul, ← bil, h.on, smul_zero], f.w_w _⟩

lemma Key.lor (h : f.Key k) (a : ℝ) : lorenz m (a • (g *ᵥ k)) *ᵥ f.pol k = 0 := by
  rw [pol, mulVec_mulVec, (h.screen a).lorenz_polar f.slice.det_ne, zero_mulVec]

lemma Key.mag (h : f.Key k) : f.pol k ⬝ᵥ dewitt m *ᵥ f.pol k = dvol m := by
  rw [pol, (h.screen 1).polar_dot f.slice.det_ne, mulVec_mulVec,
    (h.screen 1).screen_polar, one_mulVec]
  simp

lemma quad_low (f : Fan s) (k : V 4) (a : ℝ) :
    quadChar m (a • (g *ᵥ k)) = a ^ 2 * b k k := by
  rw [quadChar, ← bil, bil_smul_smul, bil_lower (isSymm_mat m) f.slice.det_ne]

lemma Key.quad (h : f.Key k) (a : ℝ) : quadChar m (a • (g *ᵥ k)) = 0 := by
  rw [quad_low f, h.null, mul_zero]

lemma axial_pol (f : Fan s) (k : V 4) : axial f.l *ᵥ f.pol k = 0 := by
  rw [axial_mulVec]
  refine ext_dot fun z => ?_
  rw [dotProduct_comm, pol, polar_mulVec]
  simp only [map_add, map_smul, map_sub, add_mulVec, smul_mulVec, sub_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_sub, eval_symGauge]
  have r := f.perp_w k
  unfold bil at r
  simp [r]

lemma Key.voice (h : f.Key k) {a : ℝ} (ha : a ≠ 0) (z : ℂ) {L : VField} (l : L s.x = f.l) :
    ∃ v, Script s v ∧ pitchCov s v = a • (g *ᵥ k) ∧ v.L = L ∧ v.H = z • cv (f.pol k) := by
  have w := h.win
  unfold Window at w
  have t : Access s (g *ᵥ k) := w.self_of_nhds h.null
  refine (t.smul ha).voice ?_ ?_ ?_
  · rw [l, smul_dotProduct, dotProduct_comm, ← bil, h.norm, smul_eq_mul, mul_one]
    exact ha
  · rw [mulVec_smul, ← cv_mulVec, einSymbol, h.quad, zero_smul, zero_sub, neg_mulVec,
      ← mulVec_mulVec, h.lor, mulVec_zero, neg_zero, cv_zero, smul_zero]
  · rw [l, mulVec_smul, ← cv_mulVec, axial_pol, cv_zero, smul_zero]

variable (f)

def shift (k v : V 4) (t : ℝ) :=
  k + t • v - (t • b v k + t ^ 2 / 2 * b v v) • f.l

lemma shift_zero (k v) : f.shift k v 0 = k := by simp [shift]

lemma shift_cont (k) : Continuous (fun p : V 4 × ℝ => f.shift k p.1 p.2) := by
  unfold shift bil
  fun_prop

variable {f}

lemma Key.shift (h : f.Key k) (p : b f.l v = 0) {t : ℝ} (w : Window s (f.shift k v t)) :
    f.Key (f.shift k v t) := by
  have n : b f.l (k + t • v) = 1 :=
    by rw [bil_add_right, bil_smul_right, p, h.norm, mul_zero, add_zero]
  refine ⟨w, ?_, by rw [Fan.shift, bil_sub_right, n, bil_smul_right, f.null, mul_zero, sub_zero]⟩
  rw [Fan.shift, bil_sub_left, bil_sub_right, bil_smul_right, bil_comm (isSymm_mat m) _ f.l,
    n, bil_smul_left, bil_sub_right, n, bil_smul_right, f.null,
    bil_add_left, bil_smul_left, bil_add_right, bil_add_right, h.null, bil_smul_right,
      bil_smul_right, bil_comm (isSymm_mat m) k v, smul_eq_mul]
  ring

lemma Diff.turn (h : f.Diff k v) : ∀ᶠ t in 𝓝 (0 : ℝ), f.Key (f.shift k v t) := by
  have c := ((f.shift_cont k).tendsto (v, 0)).comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  simp only [shift_zero] at c
  exact (c.eventually h.key.win.near).mono fun _ => h.key.shift h.flat

lemma Diff.sum (h : f.Diff k v) (δ : ℝ) :
    f.shift k v (δ / 2) - f.shift k v (-(δ / 2)) = δ • v := by
  simp only [shift, h.perp, smul_zero, neg_sq]
  module

def area (f : Fan s) (k v : V 4) :=
  b (f.e 1) v * b (f.e 0) k - b (f.e 0) v * b (f.e 1) k

lemma diff_area (h : f.Key k) :
    ∃ v l, f.Diff k v ∧ f.Diff l v ∧ f.area k v ≠ f.area l v := by
  have u := h.diff 0
  obtain ⟨t, c, n⟩ := ((show ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 from self_mem_nhdsWithin).and
    ((h.diff 1).turn.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨_, _, u, ⟨n, u.flat, ?_, u.non⟩, ?_⟩
  · rw [shift, bil_sub_right, bil_smul_right, bil_comm (isSymm_mat m) _ f.l,
      u.flat, bil_add_right, bil_smul_right, u.perp, f.w_w]
    norm_num
  · simp [area, f.gram_w, shift, bil_sub_right, bil_add_right, bil_smul_right,
      bil_comm (isSymm_mat m) _ f.l, f.perp, c]

lemma Diff.open (h : f.Diff k v) :
    ∀ᶠ d in 𝓝 v, b f.l d = 0 → ∃ z, f.Diff z d := by
  have a : Continuous (fun d => b d d) := by unfold bil; fun_prop
  have c : Continuous (fun d => b d k) := by unfold bil; fun_prop
  have t : Tendsto (fun d => -(b d k / b d d)) (𝓝 v) (𝓝 0) := by
    simpa [h.perp] using ((c.tendsto v).div (a.tendsto v) h.non).neg
  have e := ((f.shift_cont k).tendsto (v, 0)).comp (tendsto_id.prodMk_nhds t)
  simp only [id_eq, shift_zero, Function.comp_def] at e
  filter_upwards [a.continuousAt.eventually_ne h.non, e.eventually h.key.win.near] with d n w p
  refine ⟨_, h.key.shift p w, p, ?_, n⟩
  rw [shift, bil_sub_right, bil_smul_right, bil_comm (isSymm_mat m) _ f.l, p,
    mul_zero, sub_zero, bil_add_right, bil_smul_right,
    neg_mul, div_mul_cancel₀ _ n, add_neg_cancel]

end Fan

/-! ## The two current components, in scaled physical jets -/

namespace Diapason

open ContinuousLinearMap
variable (c : Ch) (y : V 4)

def decode : T →L[ℝ] Mat 4 4 := LinearMap.toContinuousLinearMap
  { toFun := fun h => pull (mat h) (frame c y)
    map_add' := by intros; rw [map_add, add_pull]
    map_smul' := by intros; rw [map_smul, smul_pull]; rfl }

lemma symm (h : T) : (decode c y h).IsSymm := by
  show (pull _ _).IsSymm
  simp [Matrix.IsSymm, pull, (isSymm_mat h).eq, Matrix.mul_assoc]

lemma decode_cd : ContDiff ℝ ∞ (decode c) := by
  have k := (frame_cd c).comp (contDiff_fst (F := T))
  have d : ContDiff ℝ ∞ (Function.uncurry (fun y h => decode c y h)) :=
    (mat.contDiff.comp contDiff_snd).pull k
  simpa using d.fderiv (contDiff_const (c := 0)) (by decide)

def stack : (Fin 4 → T) →L[ℝ] V 4 →L[ℝ] T := LinearMap.toContinuousLinearMap
  { toFun := fun p => ∑ i, (ContinuousLinearMap.proj i : V 4 →L[ℝ] ℝ).smulRight (p i)
    map_add' := by intros; ext; simp [Pi.add_apply, Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [mul_left_comm, Finset.mul_sum] }

lemma stack_basis (p : Fin 4 → T) (i) : stack p (Pi.single i 1) = p i := by
  show (∑ j, (ContinuousLinearMap.proj j : V 4 →L[ℝ] ℝ).smulRight (p j)) _ = _
  simp [Pi.single_apply, ite_smul]

def scope := (rad (place c y))⁻¹ • fderiv ℝ (place c) y

lemma scope_cd : ContDiff ℝ ∞ (scope c) := by
  have e := contDiff_place c
  exact ((contDiff_iff_contDiffAt.mpr fun y => (contDiffAt_rad (place_ne c y)).comp _
    e.contDiffAt).inv (fun y => (rad_pos_iff.mpr (place_ne c y)).ne')).smul
      (e.fderiv_right (by decide))

def sheet (v : J) := decode c y v.1.1

def stripe₀ (p : Fin 4 → T) :=
  (decode c y).comp ((stack p).comp (scope c y))

def stripe (r : ℝ) (v : J) :=
  stripe₀ c y v.1.2 + r • (apply ℝ (Mat 4 4) v.1.1).comp (fderiv ℝ (decode c) y)

lemma stripe_zero (v : J) : stripe c y 0 v = stripe₀ c y v.1.2 := by simp [stripe]

lemma snap_stripe {g : Fabric} (d : DifferentiableAt ℝ g (place c y)) (r : ℝ) :
    stripe c y r (snap r g (place c y)) = r • fderiv ℝ (back c g) y := by
  have a : stack (snap r g (place c y)).1.2 = r • rad (place c y) • fderiv ℝ g (place c y) := by
    apply DFunLike.ext
    intro u
    induction u using Pi.single_induction with
    | zero => simp
    | add u v a b => simp only [map_add, a, b]
    | single i r =>
      have m : (Pi.single i r : V 4) = r • Pi.single i 1 :=
        by rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [m, map_smul, map_smul, stack_basis]; rfl
  have e := (((decode_cd c).differentiable (by decide) y).hasFDerivAt.clm_apply
    (d.hasFDerivAt.comp _ (((contDiff_place c).differentiable (by decide) y).hasFDerivAt))).fderiv
  change fderiv ℝ (back c g) y = _ at e
  rw [e, stripe, stripe₀, a]
  apply DFunLike.ext
  intro u
  simp only [scope, _root_.add_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply]
  rw [map_smul (fderiv ℝ g _), smul_inv_smul₀ (rad_pos_iff.mpr (place_ne c y)).ne',
    map_smul, smul_add]
  rfl

abbrev Tail := Phase →L[ℝ] ℝ

/-- The spin part linear in metric derivatives, including the force contribution. -/
def arm (k : Fin 3) (G : Mat 4 4) (p : V 3) (a : Tail) (D : V 4 →L[ℝ] Mat 4 4) :=
  Spin.turnJet k G D p + a (0, Spin.kick G D p)

lemma arm_smul {k G p} (h : Spin.Patch k G p) (a : Tail) (D) (r : ℝ) :
    arm k G p a (r • D) = r * arm k G p a D := by
  simp only [arm, Spin.turnJet_smul h, Spin.kick_smul, mul_add]
  rw [show ((0 : V 3), r • _) = r • (0, Spin.kick G D p) by rw [Prod.smul_mk, smul_zero]]
  rw [map_smul]; rfl

/-- Hamiltonian and scaled spin rate plus contribution to final angle
from baseline transport after the point. -/
def atom (c : Ch) (k : Fin 3) (y : V 4) (p : V 3) (a : Tail) (r : ℝ) (v : J) : V 2 :=
  let G := sheet c y v
  ![ham G p, arm k G p a (stripe c y r v) + r * a (Bichar.vel G p, 0)]

lemma arm_cd {k G p} (h : Sliced G) (hp : p k ≠ 0) (a D) :
    ContDiffAt ℝ ∞ (fun x => arm k x.1 x.2.1 x.2.2.1 x.2.2.2) (G, p, a, D) := by
  have d : ContDiffAt ℝ ∞ (fun x => (x.1, x.2.2.2, x.2.1)) (G, p, a, D) := by fun_prop
  exact ((Spin.cd_turnJet h hp D).comp (G, p, a, D) d).add
    (contDiffAt_snd.snd.fst.clm_apply
      (contDiffAt_const.prodMk ((Spin.cd_kick h (Spin.ne_zero_of_patch hp) D).comp (G, p, a, D) d)))

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {y : E → V 4} {p : E → V 3} {a : E → Tail} {r : E → ℝ} {v : E → J}

lemma atom_cd {k} (cy : ContDiffAt ℝ ∞ y x) (cp : ContDiffAt ℝ ∞ p x)
    (ca : ContDiffAt ℝ ∞ a x) (cr : ContDiffAt ℝ ∞ r x) (cv : ContDiffAt ℝ ∞ v x)
    (h : Sliced (sheet c (y x) (v x))) (hp : p x k ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => atom c k (y z) (p z) (a z) (r z) (v z)) x := by
  have d := (decode_cd c).contDiffAt.comp x cy
  have g : ContDiffAt ℝ ∞ (fun z => sheet c (y z) (v z)) x := d.clm_apply cv.fst.fst
  have gp := g.prodMk cp
  have n := Spin.ne_zero_of_patch hp
  have s : ContDiffAt ℝ ∞ (fun z => stripe c (y z) (r z) (v z)) x :=
    (d.clm_comp ((stack.contDiff.contDiffAt.comp x cv.fst.snd).clm_comp
      ((scope_cd c).contDiffAt.comp x cy))).add
      (cr.smul (((ContinuousLinearMap.apply ℝ (Mat 4 4)).contDiff.contDiffAt.comp
        x cv.fst.fst).clm_comp
        (((decode_cd c).fderiv_right (by decide)).contDiffAt.comp x cy)))
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact (cd_ham h n).comp x gp
  · exact ((arm_cd h hp _ _).comp x (g.prodMk (cp.prodMk (ca.prodMk s)))).add
      (cr.mul (ca.clm_apply (((cd_vel h n).comp x gp).prodMk contDiffAt_const)))

end

lemma atom_snap {k p} (g : Fabric) (a : Tail) (r : ℝ) (d : DifferentiableAt ℝ g (place c y))
    (h : Sliced (back c g y)) (hp : p k ≠ 0) :
    atom c k y p a r (snap r g (place c y)) = ![ham (back c g y) p,
      r * (Spin.turn k (back c g) y p + a (Bichar.vel (back c g y) p, force (back c g) y p))] := by
  have e := ((decode_cd c).differentiable (by decide) y).clm_apply
    (d.comp y ((contDiff_place c).differentiable (by decide) y))
  change DifferentiableAt ℝ (back c g) y at e
  have l := Spin.patch h hp
  simp only [atom, show sheet c y (snap r g (place c y)) = _ from (rfl : _ = back c g y),
    snap_stripe _ _ d, arm_smul l,
    Spin.turn_jet l e, Spin.force_eq_kick e (l.ham.differentiableAt (by decide))]
  rw [arm, ← mul_add, add_assoc, ← map_add]
  simp

variable {c y}

lemma ham_plain {G H : Mat 4 4} {p : V 3} (h : Sliced G) (hp : p ≠ 0) (sym : H.IsSymm) :
    fderiv ℝ (fun x => ham x.1 x.2) (G, p) (H, 0) = hamVar G p H := by
  have i := Varies.line G H
  have a := (i.prodMk (Varies.const p)).map ((cd_ham (n := 1) h hp).differentiableAt (by decide))
  have s := i.tendsto.eventually_sliced h (.of_forall fun _ => h.isSymm.add (sym.smul _))
  simpa using a.deriv.unique (deriv_ham i.deriv (hasDerivAt_const 0 p) s hp)

lemma atom_D {k p m} (h : Sliced (decode c y m)) (hp : p k ≠ 0) (a : Tail) (v : J) :
    fderiv ℝ (atom c k y p a 0) (Mean.flat m) v =
    ![hamVar (decode c y m) p (sheet c y v),
      arm k (decode c y m) p a (stripe₀ c y v.1.2)] := by
  have n := Spin.ne_zero_of_patch hp
  have i := Varies.line (Mean.flat m) v
  have g := i.fst.fst.clm (decode c y)
  have cd : ContDiffAt ℝ ∞ (atom c k y p a 0) (Mean.flat m) :=
    atom_cd _ contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_id h hp
  have d := i.map (cd.differentiableAt (by decide))
  ext l
  fin_cases l
  · exact ((d.clm (ContinuousLinearMap.proj 0)).unique
      ((g.prodMk (Varies.const p)).map ((cd_ham (n := 1) h n).differentiableAt (by decide)))).trans
        (ham_plain h n (symm ..))
  · have s := ((g.prodMk (Varies.const (p, a, stripe₀ c y v.1.2))).map
      ((arm_cd h hp _ _).differentiableAt (by decide)))
    have t : Varies (fun t : ℝ => t) 0 1 := ⟨rfl, hasDerivAt_id' _⟩
    have z := t.smul s
    simp only [smul_eq_mul, one_mul, zero_mul, add_zero] at z
    refine (d.clm (ContinuousLinearMap.proj 1)).unique (z.congr ?_)
    filter_upwards [(g.prodMk (Varies.const p)).tendsto.eventually (Spin.patch h hp).eventually]
      with t gt
    symm
    show arm _ _ _ _ _ + 0 * _ = _
    simp only [zero_mul, add_zero, stripe_zero]
    change Spin.Patch k _ p at gt
    rw [← arm_smul gt]
    congr 1
    simp [stripe₀, Mean.flat]

end Diapason

open Diapason

/-- Event data for symbol responses. -/
structure Gong where
  s : Scene
  c : Ch
  y : V 4
  k : Fin 3
  p : V 3
  a : Tail

namespace Gong

variable (d : Gong)

def m := d.s.g d.s.x

def g := mat d.m

def F := frame d.c d.y

def G := decode d.c d.y d.m

def l := tang d.G d.p

def L := d.F *ᵥ d.l

def e := Spin.std d.k d.G d.p

def rho := Real.exp (-(scaleLog d.c d.y))

def R := d.rho * rad d.s.x

def K (v : V 4) := d.Fᵀ *ᵥ d.g *ᵥ v

def freq (v : V 4) := d.rho • (d.g *ᵥ v)

def ζ (v : V 4) := d.R • (d.g *ᵥ v)

structure Tuned : Prop where
  base : place d.c d.y = d.s.x
  slice : Sliced d.g
  localSlice : Sliced d.G
  patch : d.p d.k ≠ 0

lemma pair (v u) : d.K v ⬝ᵥ u = bil d.g (d.F *ᵥ u) v := by
  rw [K, ← dot_mv, dotProduct_comm]; rfl

lemma push (v u) : d.freq v ⬝ᵥ fderiv ℝ (place d.c) d.y u = d.K v ⬝ᵥ u := by
  rw [freq, smul_dotProduct, ← dotProduct_smul, ← jacmat_mulVec, ← smul_mulVec, dot_mv]; rfl

lemma ζ_of (v) : d.ζ v = rad d.s.x • d.freq v := by rw [ζ, R, freq, smul_smul, mul_comm]

def square (k : V 4) := (2 : ℝ)⁻¹ • (symGauge (d.g *ᵥ k) *ᵥ d.g *ᵥ k)

lemma square_bil (k u v) : bil (decode d.c d.y (d.square k)) u v = (d.K k ⬝ᵥ u) * (d.K k ⬝ᵥ v) := by
  show bil (pull _ d.F) _ _ = _
  rw [square, bil_pull, d.pair, d.pair, map_smul]
  simp only [bil, smul_mulVec, dotProduct_smul, eval_symGauge, smul_eq_mul]
  ring

def stripe (k v : V 4) :=
  stripe₀ d.c d.y (fun i => d.ζ v i • d.square k)

def weight := -(aff d.G d.p / 2)

namespace Tuned

variable {d} (h : d.Tuned)
include h

lemma rad_pos : 0 < rad d.s.x := rad_pos_iff.mpr (by rw [← h.base]; exact place_ne _ _)

lemma radius : d.R ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) h.rad_pos.ne'

lemma mom : d.p ≠ 0 := Spin.ne_zero_of_patch h.patch

lemma weight : d.weight ≠ 0 := neg_ne_zero.mpr
    (div_ne_zero (aff_neg h.localSlice h.mom).ne (by norm_num))

def fan (h : d.Tuned) : Fan d.s where
  l := d.L
  e i := d.F *ᵥ d.e i
  slice := h.slice
  null := by
    rw [L, ← bil_pull]
    exact tang_null h.localSlice h.mom
  ne := by
    intro hh
    have z : d.l = 0 := mv_inj (frame_det d.c d.y) (hh.trans (mulVec_zero _).symm)
    simpa [l, tang_time] using congrFun z 0
  perp i := by
    rw [L, ← bil_pull]
    exact Spin.Beam.bil_zero ⟨h.localSlice, h.mom⟩ ((Spin.std_pos h.localSlice h.patch).trans i)
  gram i j := by rw [← bil_pull]; exact (Spin.std_pos h.localSlice h.patch).gram i j

lemma stripe_apply (k v u) : d.stripe k v u = (d.K v ⬝ᵥ u) • decode d.c d.y (d.square k) := by
  have z (w : V 4) : stack (fun i => d.ζ v i • d.square k) w = (d.ζ v ⬝ᵥ w) • d.square k := by
    induction w using Pi.single_induction with
    | zero => simp
    | add x y i j => rw [map_add, i, j, dotProduct_add, add_smul]
    | single i t =>
      rw [show Pi.single i t = t •
        (Pi.single i 1 : V 4) by rw [← Pi.single_smul, smul_eq_mul, mul_one],
        map_smul, stack_basis, dotProduct_smul]
      simp [smul_smul]
  rw [Gong.stripe, stripe₀, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, z, map_smul, ζ_of,
    scope, _root_.smul_apply, smul_dotProduct, dotProduct_smul,
      h.base, smul_inv_smul₀ h.rad_pos.ne', push]

lemma stripe_bil (k v x y z) : bil (d.stripe k v x) y z =
    d.K v ⬝ᵥ x * (d.K k ⬝ᵥ y) * (d.K k ⬝ᵥ z) := by
  rw [h.stripe_apply, mul_assoc, ← d.square_bil, bil, smul_mulVec, dotProduct_smul]; rfl

lemma strike {k v} (b : h.fan.Diff k v) :
    Spin.kick d.G (d.stripe k v) d.p = (-d.weight) • sp (d.K v) := by
  ext i
  rw [Spin.kick, ham_plain h.localSlice h.mom (by rw [h.stripe_apply]; exact (symm ..).smul _),
    hamVar, h.stripe_bil,
    show d.K k ⬝ᵥ tang d.G d.p = 1 from (d.pair ..).trans b.key.norm]
  simp [sp, Gong.weight]

lemma hamSquare {k} (b : h.fan.Key k) :
    hamVar d.G d.p (decode d.c d.y (d.square k)) = d.weight := by
  rw [hamVar, d.square_bil, show d.K k ⬝ᵥ tang d.G d.p = 1 from (d.pair ..).trans b.norm,
    one_mul, mul_one]; rfl

/-- Spin is an area term plus a function of v only. -/
lemma arm_area [CurvatureAPI] (v) :
    ∃ b, ∀ k, h.fan.Diff k v → arm d.k d.G d.p d.a (d.stripe k v) = b + h.fan.area k v / 2 := by
  let f : Phase := (0, (-d.weight) • sp (d.K v))
  let g := fderiv ℝ (fun x => Spin.std d.k x.1 x.2 1) (d.G, d.p)
  refine ⟨bil d.G (g (0, f.2)) (d.e 0) + d.a f, fun k t => ?_⟩
  rw [arm, h.strike t,
    Spin.turnJet_plane h.localSlice h.mom _ _ _ (h.stripe_bil k v) ((d.pair ..).trans t.flat),
    show d.K k ⬝ᵥ tang d.G d.p = 1 from (d.pair ..).trans t.key.norm, one_pow, mul_one,
    show aff d.G d.p / 2 = -d.weight by rw [Gong.weight, neg_neg]]
  simp only [d.pair]
  rw [add_right_comm, mul_comm (1 / 2), ← mul_div_assoc, mul_one]
  rfl

end Tuned
end Gong

/-! ## The response to a pair of tones -/

local notation "Ω" => Fin 2 → ℂ
local notation "CJ" => Jet2 (Ten ℂ)

/-- First and second differential. -/
abbrev Pairing := (J →L[ℝ] V 2) × (J →L[ℝ] J →L[ℝ] V 2)

def oneNote (P : Pairing) (w : CJ) : Ω := packC (P.1 (reJ w), P.1 (imJ w))

def bothNotes (P : Pairing) (u v w : CJ) : Ω :=
  oneNote P w + polarize P.2 u v

lemma oneNote_smul (P : Pairing) (z : ℂ) (w : CJ) : oneNote P (z • w) = z • oneNote P w := by
  simp [oneNote, pack_smul, reJ_smul, imJ_smul]

lemma one_real (P : Pairing) (δ : ℝ) (w : CJ) : oneNote P (δ • w) = δ • oneNote P w := by
  simpa using oneNote_smul P (δ : ℂ) w

lemma both_smul (P : Pairing) (a b : ℂ) (u v w : CJ) :
    bothNotes P (a • u) (b • v) ((a * b) • w) = (a * b) • bothNotes P u v w := by
  rw [bothNotes, bothNotes, oneNote_smul, polarize_left, polarize_right, smul_smul, smul_add]

def chord (c : Ch) (k : Fin 3) (y : V 4) (p : V 3) (a : Tail) (r : ℝ) (v : J) : Pairing :=
  (fderiv ℝ (atom c k y p a r) v, fderiv ℝ (fderiv ℝ (atom c k y p a r)) v)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma joint_D {f : E → J → F} {x v} (h : ContDiffAt ℝ ∞ (Function.uncurry f) (x, v)) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun x => fderiv ℝ (f x))) (x, v) := by
  apply ContDiffAt.fderiv (f := fun z => f z.1) _ contDiffAt_snd (by decide : (∞ : ℕ∞ω) + 1 ≤ ∞)
  exact h.comp ((x, v), v) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
end

lemma chord_cd {c k y p a r v} (h : Sliced (sheet c y v)) (hp : p k ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => chord c k z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2)
      ((y, p, a, r), v) := by
  have d : ContDiffAt ℝ ∞ (Function.uncurry (fun z => atom c k z.1 z.2.1 z.2.2.1 z.2.2.2))
    ((y, p, a, r), v) :=
    atom_cd c contDiffAt_fst.fst contDiffAt_fst.snd.fst contDiffAt_fst.snd.snd.fst
      contDiffAt_fst.snd.snd.snd contDiffAt_snd h hp
  exact (joint_D d).prodMk (joint_D (joint_D d))

lemma knock_scale (g : T) (a b : Tone) (r : V 4) (δ : ℝ) :
    knock g a b (δ • r) = (δ ^ 2)⁻¹ • knock g a b r := by
  unfold knock invert
  rw [quad_cv, quad_cv, quadChar, ← bil, bil_smul_smul,
    Complex.ofReal_mul, mul_inv, neg_mul_eq_mul_neg,
    smul_mulVec, smul_mulVec, ← smul_smul, ← Complex.ofReal_inv, Complex.coe_smul]; rfl

namespace Gong

variable (d : Gong)

def base := chord d.c d.k d.y d.p d.a 0 (Mean.flat d.m)

/-- Primary symbol for a pair. Primary jet response (`chord`) applied via
`bothNotes` to plane waves, with pair correction amplitude `knock`. -/
def ringOut (a b : Tone) : Ω :=
  bothNotes d.base (flash a.1 a.2) (flash b.1 b.2)
    (flash (a.1 + b.1) (knock d.m a b (a.1 + b.1)))

def damp (δ : ℝ) (v : Ω) : Ω := ![δ ^ 2 • v 0, δ • v 1]

/-- Scaled resonance when the pitch sum is δ • r. Defined even at δ=0. -/
def reson (r : V 4) (a b : Tone) (δ : ℝ) : Ω :=
  oneNote d.base (flash r (knock d.m a b r)) +
  damp δ (polarize d.base.2 (flash a.1 a.2) (flash b.1 b.2))

lemma reson_zero (r : V 4) (a b : Tone) :
    d.reson r a b 0 = oneNote d.base (flash r (knock d.m a b r)) := by
  funext i; fin_cases i <;> simp [reson, damp]

lemma damp_add (δ : ℝ) (u v : Ω) : damp δ (u + v) = damp δ u + damp δ v := by
  funext i; fin_cases i <;> simp [damp, smul_add]

namespace Tuned

variable {d} (h : d.Tuned)
include h

lemma linear (w : J) :
    d.base.1 w = ![hamVar d.G d.p (sheet d.c d.y w), arm d.k d.G d.p d.a (stripe₀ d.c d.y w.1.2)] :=
  atom_D h.localSlice h.patch d.a w

lemma linear_scale {v w : J} (δ : ℝ) (e : v.1.1 = w.1.1) (f : v.1.2 = δ • w.1.2) :
    d.base.1 v 0 = d.base.1 w 0 ∧ d.base.1 v 1 = δ * d.base.1 w 1 := by
  have t : stripe₀ d.c d.y v.1.2 = δ • stripe₀ d.c d.y w.1.2 := by
    rw [f]; simp [stripe₀]
  rw [h.linear, h.linear, sheet, sheet, e, t, arm_smul (Spin.patch h.localSlice h.patch)]
  exact ⟨rfl, rfl⟩

lemma note_scale (r : V 4) (u : Ten ℂ) (δ : ℝ) :
    oneNote d.base (flash (δ • r) u) 0 = oneNote d.base (flash r u) 0 ∧
    oneNote d.base (flash (δ • r) u) 1 = δ • oneNote d.base (flash r u) 1 := by
  have t : (flash (δ • r) u).1.2 = δ • (flash r u).1.2 := by
    funext i
    simp only [Pi.smul_apply, flash, smul_eq_mul, Complex.ofReal_mul, mul_smul, Complex.coe_smul]
    rw [smul_comm Complex.I δ]
  have q (L : Ten ℂ →L[ℝ] Ten ℝ) :=
    h.linear_scale (v := mapJ L (flash (δ • r) u)) (w := mapJ L (flash r u)) δ rfl
      ((congrArg (fourTimes L) t).trans (map_smul _ _ _))
  constructor
  · exact Complex.ext (q realPart).1 (q imagPart).1
  · apply Complex.ext
    · rw [Complex.real_smul, Complex.re_ofReal_mul]; exact (q realPart).2
    · rw [Complex.real_smul, Complex.im_ofReal_mul]; exact (q imagPart).2

lemma reson_actual {a b : Tone} {r : V 4} {δ : ℝ} (n : δ ≠ 0) (s : a.1 + b.1 = δ • r) :
    d.reson r a b δ = damp δ (d.ringOut a b) := by
  rw [reson, ringOut, bothNotes, damp_add, s, knock_scale,
    ← Complex.coe_smul, flash_smul, Complex.coe_smul, one_real]
  congr 1
  funext i; fin_cases i
  · show _ = δ ^ 2 • (δ ^ 2)⁻¹ • oneNote _ _ 0
    rw [smul_inv_smul₀ (pow_ne_zero _ n), (h.note_scale ..).1]; rfl
  · show _ = δ • (δ ^ 2)⁻¹ • oneNote _ _ 1
    rw [(h.note_scale ..).2, smul_comm _ δ, smul_smul δ δ, ← sq,
      smul_inv_smul₀ (pow_ne_zero _ n)]; rfl

end Tuned

section
variable {X : Type} [TopologicalSpace X]

private lemma polar_cont {m : Type} [Fintype m] (Q : J →L[ℝ] J →L[ℝ] (m → ℝ))
    {u v : X → CJ} (hu : Continuous u) (hv : Continuous v) : Continuous
      (fun x => polarize Q (u x) (v x)) :=
  let ru := reJ.continuous.comp hu
  let rv := reJ.continuous.comp hv
  let iu := imJ.continuous.comp hu
  let iv := imJ.continuous.comp hv
  let r := Q.continuous.comp ru
  let i := Q.continuous.comp iu
  packC.continuous.comp (((r.clm_apply rv).sub (i.clm_apply iv)).prodMk
    ((i.clm_apply rv).add (r.clm_apply iv)))

private lemma flash_cont {u : X → V 4} {v : X → Ten ℂ} (a : Continuous u) (b : Continuous v) :
    Continuous (fun x => flash (u x) (v x)) := by
  unfold flash; fun_prop

lemma reson_cont (r : V 4) {a b : X → Tone} {δ : X → ℝ} (ca : Continuous a)
    (cb : Continuous b) (ct : Continuous δ) :
    Continuous (fun x => d.reson r (a x) (b x) (δ x)) := by
  have l := flash_cont ca.fst ca.snd
  have m := flash_cont cb.fst cb.snd
  have n : Continuous (fun x => knock d.m (a x) (b x) r) :=
    continuous_const.matrix_mulVec (polar_cont _ l m)
  have t := flash_cont (continuous_const (y := r)) n
  have p := polar_cont d.base.2 l m
  exact (packC.continuous.comp ((d.base.1.continuous.comp (reJ.continuous.comp t)).prodMk
    (d.base.1.continuous.comp (imJ.continuous.comp t)))).add
    (continuous_pi fun i => by
      fin_cases i
      · exact (ct.pow 2).smul ((continuous_apply 0).comp p)
      · exact ct.smul ((continuous_apply 1).comp p))
end

def normal (v : V 4) := 2 / bil d.g v v

def echo (k v : V 4) := arm d.k d.G d.p d.a (d.stripe k v)

namespace Tuned

variable {d} (h : d.Tuned)

def tone (h : d.Tuned) (k : V 4) (a : ℝ) (z : ℂ) : Tone :=
  (a • d.ζ k, z • cv (h.fan.pol k))

lemma tone_cont (z : ℂ) : Continuous (fun p : V 4 × ℝ => h.tone p.1 p.2 z) := by
  have A := h.fan.pol_cont
  unfold tone cv ζ
  fun_prop

include h
variable {k : V 4}

lemma strike_square (e : h.fan.Key k) (v) (z) :
    knock d.m (h.tone k 1 z) (h.tone k (-1) 1) (d.ζ v) =
    z • (d.normal v : ℂ) • cv (d.square k) := by
  have m : h.fan.pol k ⬝ᵥ dewitt d.m *ᵥ h.fan.pol k / dvol d.m = 1 :=
    (congrArg (·/_) (e.mag)).trans (div_self (dvol_pos h.slice.det_ne).ne')
  have q : quadChar d.m (d.ζ v) = d.R ^ 2 * bil d.g v v := h.fan.quad_low v _
  simp only [tone, _root_.one_smul, neg_smul]
  rw [knock_opposite (k := d.ζ k) h.slice.det_ne (e.quad d.R) (e.lor d.R), m,
    mul_one, q, ζ, symGauge_smul, mulVec_smul, smul_mulVec,
    square, ← cv_smul, smul_smul, smul_smul, smul_smul, normal]
  rw [mul_assoc, ← sq, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h.radius)]
  congr 3
  ring

lemma note_square (e : h.fan.Key k) (v) :
    oneNote d.base (flash (d.ζ v) (cv (d.square k))) =
    ![(d.weight : ℂ), Complex.I * d.echo k v] := by
  rw [oneNote, re_flash, im_flash, h.linear, h.linear]
  have z : arm d.k d.G d.p d.a (stripe₀ d.c d.y 0) = 0 := by
    simpa [stripe₀] using arm_smul (Spin.patch h.localSlice h.patch) d.a 0 0
  simp only [Mean.lit, Mean.dark, sheet, h.hamSquare e, z, map_zero, hamVar_zero]
  funext i
  fin_cases i
  · rfl
  · apply Complex.ext
    · rw [show ![_, _] _ = Complex.I * d.echo k v from rfl]
      simp
    · show _ = (Complex.I * (d.echo k v : ℂ)).im
      simp; rfl

lemma reson_limit (e : h.fan.Key k) (v) (z) :
    d.reson (d.ζ v) (h.tone k 1 z) (h.tone k (-1) 1) 0 =
    z • (d.normal v : ℂ) • ![(d.weight : ℂ), Complex.I * d.echo k v] := by
  rw [reson_zero, h.strike_square e, flash_smul, flash_smul,
    oneNote_smul, oneNote_smul, h.note_square e]

end Tuned
end Gong

/-! ## Choosing detecting voices -/

abbrev Slot (j : ℕ) := (Tap Phase j → ℝ) × ℝ

def pattern (j : ℕ) (v : V 3) (w : Tap Phase j) : ℝ :=
  if w.ord = j then ∏ i, v ⬝ᵥ (w.letters i).1 else 0

lemma pattern_smul (j : ℕ) (δ : ℝ) (v : V 3) : pattern j (δ • v) = δ ^ j • pattern j v := by
  funext w
  rw [Pi.smul_apply, pattern, pattern]
  split
  · rename_i h
    simp [smul_dotProduct, Finset.prod_mul_distrib, h]
  · simp

/-- Target class: arbitrary pure spatial power; free spin in degree one only. -/
def GoalSlot {j : ℕ} (y : Slot j) : Prop :=
  (∃ (c : ℝ) (v : V 3), y.1 = c • pattern j v) ∧ (j ≠ 1 → y.2 = 0)

variable {j : ℕ}

/-- Predicted observed flash from current components `u` and spatial pitch `v`. -/
def flare (j : ℕ) (v : V 3) (u : Ω) : Slot j :=
  ((Complex.I ^ j * u 0).re • pattern j v, if j = 1 then (u 1).re else 0)

lemma flare_scale (δ : ℝ) (v : V 3) (u : Ω) :
    δ ^ 2 • flare j (δ • v) u = δ ^ j • flare j v (Gong.damp δ u) := by
  simp only [flare, pattern_smul, Gong.damp, Prod.smul_mk]
  rw [Prod.mk.injEq]
  constructor
  · rw [show ![δ ^ 2 • u 0, δ • u 1] 0 = δ ^ 2 • u 0 from rfl, mul_smul_comm,
      Complex.real_smul, Complex.re_ofReal_mul]
    simp only [smul_smul]
    rw [mul_comm _ (δ ^ j), ← mul_assoc, mul_comm _ (δ ^ j), mul_assoc]
  · split
    · subst j
      simp [Complex.real_smul, sq, mul_assoc]
    · simp

lemma flare_cont (j : ℕ) (v : V 3) : Continuous (flare j v) :=
  by by_cases e : j = 1 <;> unfold flare <;> simp only [e, ↓reduceIte] <;> fun_prop

lemma pattern_cd (j : ℕ) : ContDiff ℝ ω (pattern j) := by
  apply contDiff_pi.mpr
  intro w
  by_cases e : w.ord = j <;> simp only [pattern, e, ↓reduceIte, dotProduct] <;> fun_prop

namespace Gong

variable (d : Gong)

def spatial (v : V 4) := sp (d.K v)

lemma spatial_cd : ContDiff ℝ ω d.spatial := by
  unfold spatial sp K mulVec dotProduct
  fun_prop

namespace Tuned

variable {d} (h : d.Tuned)
include h

lemma spatial_surj (r : V 3) : ∃ v, d.spatial v = r ∧ bil d.g d.L v = 0 := by
  let w := tx (-(sp d.l ⬝ᵥ r)) r
  let v := d.g⁻¹ *ᵥ d.Fᵀ⁻¹ *ᵥ w
  have e : d.K v = w := by
    rw [K, mv_inv h.slice.det_ne,
      mv_inv (show d.Fᵀ.det ≠ 0 by rw [det_transpose]; exact frame_det _ _)]
  refine ⟨v, by rw [spatial, e]; simp [w], ?_⟩
  rw [L, ← d.pair, e, dotProduct_comm, dot_tx, l, tang_time, one_mul, neg_add_cancel]

variable {k v : V 4} (L : Slot j →L[ℝ] ℝ)

lemma spread (e : h.fan.Diff k v)
    (a : ∀ k v, h.fan.Diff k v → L (pattern j (d.spatial v), 0) = 0) (r : V 3) :
    L (pattern j r, 0) = 0 := by
  obtain ⟨w, rfl, f⟩ := h.spatial_surj r
  let u (t : ℝ) := v + t • (w - v)
  have c : ContDiff ℝ ω u := by unfold u; fun_prop
  have m : Tendsto u (𝓝 0) (𝓝 v) := by simpa [u] using c.continuous.tendsto 0
  have d0 : bil d.g d.L v = 0 := e.flat
  have g : ContDiff ℝ ω (fun t => L (pattern j (d.spatial (u t)), 0)) :=
    L.contDiff.comp (((pattern_cd j).comp (d.spatial_cd.comp c)).prodMk contDiff_const)
  have b : ∀ᶠ t in 𝓝 (0 : ℝ), L (pattern j (d.spatial (u t)), 0) = 0 := by
    filter_upwards [m.eventually e.open] with t ht
    have n : bil d.g d.L (u t) = 0 :=
      by simp [u, bil_add_right, bil_sub_right, bil_smul_right, f, d0]
    obtain ⟨k, p⟩ := ht n
    exact a k _ p
  have k := g.analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ
    (Set.mem_univ 0) b (Set.mem_univ 1)
  simpa [u] using k

lemma photo_zero (e : h.fan.Diff k v) :
    flare j (d.spatial v) (d.reson (d.ζ v) (h.tone k 1 (Plane.color j)) (h.tone k (-1) 1) 0) =
    d.normal v • (d.weight • pattern j (d.spatial v), if j = 1 then d.echo k v else (0 : ℝ)) := by
  rw [h.reson_limit e.key, flare, Plane.color, Prod.smul_mk, Prod.mk.injEq]
  simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, Matrix.cons_val_zero]
  constructor
  · rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ Complex.I_ne_zero), one_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re, smul_smul]
  · split
    · subst j
      rw [pow_one, mul_left_comm, inv_mul_cancel_left₀ Complex.I_ne_zero,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    · rw [mul_zero]

lemma detecting [CurvatureAPI] (start : h.fan.Key k) {y : Slot j}
    (g : GoalSlot y) (see : L y ≠ 0) :
    ∃ k v, h.fan.Diff k v ∧
    L (flare j (d.spatial v) (d.reson (d.ζ v) (h.tone k 1 (Plane.color j)) (h.tone k (-1) 1) 0))
      ≠ 0 := by
  by_contra! b
  have p (k v) (e : h.fan.Diff k v) :
    d.weight * L (pattern j (d.spatial v), 0) +
      (if j = 1 then d.echo k v else 0) * L (0, 1) = 0 := by
    have f := b k v e
    rw [h.photo_zero e, map_smul, smul_eq_mul] at f
    rw [← smul_eq_mul, ← map_smul, ← smul_eq_mul, ← map_smul, ← map_add]
    simpa only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add, smul_eq_mul, mul_zero,
      mul_one] using (mul_eq_zero.mp f).resolve_left (div_ne_zero (by norm_num) e.non)
  have spin (j1 : j = 1) : L (0, 1) = 0 := by
    obtain ⟨v, l, r, s, n⟩ := Fan.diff_area start
    obtain ⟨c, t⟩ := h.arm_area v
    have z := add_left_cancel ((p k v r).trans (p l v s).symm)
    rw [ite_eq_left j1, ite_eq_left j1, echo, echo, t _ r, t _ s] at z
    by_contra h
    exact n (by linarith only [mul_right_cancel₀ h z])
  have a k v (e : h.fan.Diff k v) : L (pattern j (d.spatial v), 0) = 0 := by
    have z := p k v e
    split at z
    · rw [spin (by assumption), mul_zero] at z
      simpa [h.weight] using z
    · simpa [h.weight] using z
  obtain ⟨c, r, t⟩ := g.1
  apply see
  have s : y.2 * L (0, 1) = 0 :=
    by by_cases j1 : j = 1; rw [spin j1, mul_zero]; rw [g.2 j1, zero_mul]
  rw [show y = c • (pattern j r, (0 : ℝ)) + y.2 • ((0, 1) : Slot j) from Prod.ext
    (by simpa) (by simp), map_add, map_smul, map_smul,
    h.spread L (start.diff 0) a, smul_zero, zero_add]
  exact s

lemma nearby {l} {δ : ℝ}
    (a : h.fan.Key k) (b : h.fan.Key l) (n : δ ≠ 0) (nv : v ≠ 0) (e : k - l = δ • v)
    (s : L (flare j (d.spatial v)
      (d.reson (d.ζ v) (h.tone k 1 (Plane.color j)) (h.tone l (-1) 1) δ)) ≠ 0) :
    k ≠ l ∧ (h.fan.Key k ∧ h.fan.Key l) ∧
    ∀ᶠ u in 𝓝 (1 : ℝ), u ≠ 0 ∧
      L (flare j (d.spatial (u • k + (-u) • l))
        (d.ringOut (h.tone k u (Plane.color j)) (h.tone l (-u) 1))) ≠ 0 := by
  refine ⟨fun f => smul_ne_zero n nv (e.symm.trans (sub_eq_zero.mpr f)), ⟨a, b⟩, ?_⟩
  have c := L.continuous.comp ((flare_cont j (d.spatial v)).comp (d.reson_cont (d.ζ v)
    ((h.tone_cont (Plane.color j)).comp ((continuous_const (y := k)).prodMk continuous_id'))
    ((h.tone_cont 1).comp ((continuous_const (y := l)).prodMk continuous_id'.neg))
    (continuous_id'.mul (continuous_const (y := δ)))))
  simp only [Function.comp_def] at c
  filter_upwards [c.continuousAt (x := 1)|>.eventually_ne (by simpa),
    eventually_ne_nhds one_ne_zero] with u t m
  refine ⟨m, fun z => ?_⟩
  have r : u • k + (-u) • l =
    (u * δ) • v := by rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, e, smul_smul]
  rw [r, spatial, K, mulVec_smul, mulVec_smul, sp_smul] at z
  have q := mul_ne_zero m n
  apply mul_ne_zero (pow_ne_zero j q) t
  simp only [Pi.mul_apply, Pi.neg_apply]
  rw [← smul_eq_mul, ← map_smul, h.reson_actual q, ← flare_scale,
    map_smul, spatial, K, z, smul_zero]
  have g := congrArg d.ζ r
  simpa only [tone, ζ, mulVec_add, mulVec_smul, smul_add, smul_comm d.R] using g

lemma twins [CurvatureAPI] (start : h.fan.Key k) {y : Slot j} (g : GoalSlot y) (see : L y ≠ 0) :
    ∃ k l, k ≠ l ∧ (h.fan.Key k ∧ h.fan.Key l) ∧
    ∀ᶠ u in 𝓝 (1 : ℝ), u ≠ 0 ∧
      L (flare j (d.spatial (u • k + (-u) • l))
        (d.ringOut (h.tone k u (Plane.color j)) (h.tone l (-u) 1))) ≠ 0 := by
  obtain ⟨k, v, e, t⟩ := h.detecting L start g see
  have r : Continuous (fun x : ℝ => x / 2) := by fun_prop
  have a : Tendsto (fun x : ℝ => x / 2) (𝓝 0) (𝓝 0) := by simpa using r.tendsto 0
  have b : Tendsto (fun x : ℝ => -(x / 2)) (𝓝 0) (𝓝 0) := by simpa using a.neg
  have c : Continuous (h.fan.shift k v) :=
    (h.fan.shift_cont k).comp (continuous_const.prodMk continuous_id')
  have q := L.continuous.comp ((flare_cont j (d.spatial v)).comp (d.reson_cont (d.ζ v)
    ((h.tone_cont (Plane.color j)).comp ((c.comp r).prodMk (continuous_const (y := 1))))
    ((h.tone_cont 1).comp ((c.comp r.neg).prodMk (continuous_const (y := -1))))
    continuous_id'))
  have u := q.continuousAt (x := 0)|>.eventually_ne (y := 0) (by simpa [Fan.shift_zero])
  have f : ∃ᶠ t : ℝ in 𝓝 0, t ≠ 0 :=
    (show ∀ᶠ t : ℝ in 𝓝[≠] 0,
      t ≠ 0 from self_mem_nhdsWithin).frequently.filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, n, w, x, y⟩ :=
    (f.and_eventually ((a.eventually e.turn).and ((b.eventually e.turn).and u))).exists
  have m : v ≠ 0 := by intro z; apply e.non; rw [z]; simp [bil]
  exact ⟨_, _, h.nearby L w x n m (e.sum δ) y⟩

end Tuned

def sound (a : Voice) : Tone := (rad d.s.x • pitchCov d.s a, a.H)

def note (a : Voice) := (jacmat (place d.c) d.y)ᵀ *ᵥ pitchCov d.s a

lemma note_dot (a u) : d.note a ⬝ᵥ u = pitchCov d.s a ⬝ᵥ fderiv ℝ (place d.c) d.y u := by
  rw [note, ← dot_mv, jacmat_mulVec]

def hit (a b : Voice) : Ω := d.ringOut (d.sound a) (d.sound b)

def rattle (j : ℕ) (a b : Voice) : Slot j :=
  flare j (sp (d.note a + d.note b)) (d.hit a b)

def speed (a : Voice) := d.note a ⬝ᵥ d.l

structure Choir (L : Slot j →L[ℝ] ℝ) (f : VField) (a b : ℕ → Voice) : Prop where
  left i : Script d.s (a i) ∧ (a i).L = f
  right i : Script d.s (b i) ∧ (b i).L = f
  split i k : (a i).p ≠ (b k).p
  station i k : d.speed (a i) + d.speed (b k) = 0 ↔ i = k
  detects i : L (d.rattle j (a i) (b i)) ≠ 0

namespace Tuned

variable {d} (h : d.Tuned) {f : VField}

structure Plays (h : d.Tuned) (f : VField) (k : V 4) (z : ℂ) (t : ℝ) (a : Voice) : Prop where
  script : Script d.s a
  axis : a.L = f
  non : t ≠ 0
  pitch : pitchCov d.s a = t • d.freq k
  speed : d.speed a = t
  note : d.note a = t • d.K k
  sound : d.sound a = h.tone k t z

lemma play (y : f d.s.x = d.L) {k} (e : h.fan.Key k) (z : ℂ) {t : ℝ} (n : t ≠ 0) :
    ∃ a, Plays h f k z t a := by
  obtain ⟨a, w, r, l, u⟩ := e.voice (mul_ne_zero n (show d.rho ≠ 0 from Real.exp_ne_zero _)) z y
  have p : pitchCov d.s a = t • d.freq k := by rw [r, Gong.freq, smul_smul]; rfl
  have m : d.note a = t • d.K k :=
    ext_dot fun v => by rw [note_dot, p, smul_dotProduct, smul_dotProduct, d.push]
  refine ⟨a, w, l, n, p, ?_, m, ?_⟩
  · rw [speed, m, smul_dotProduct, (d.pair ..).trans e.norm, smul_eq_mul, mul_one]
  · rw [sound, p, u, tone, smul_comm, ζ_of]

variable {h}

lemma apart {a b k l z w s t} (n : k ≠ l)
    (p : Plays h f k z s a) (q : Plays h f l w t b) : a.p ≠ b.p := by
  intro e
  have z : b.freq • pitchCov d.s a = a.freq • pitchCov d.s b :=
    by rw [pitchCov_eq, pitchCov_eq, e, smul_comm]
  have r : b.freq * s = a.freq * t := by
    rw [← p.speed, ← q.speed, speed, speed, note_dot, note_dot, ← smul_eq_mul,
      ← smul_dotProduct, z, smul_dotProduct, smul_eq_mul]
  rw [p.pitch, q.pitch, smul_smul, smul_smul, r] at z
  have m := smul_right_injective _ (mul_ne_zero p.script.freq q.non) z
  exact n (mv_inj h.slice.det_ne (smul_right_injective _ (Real.exp_ne_zero _) m))

variable (h)
include h

omit h in
private lemma lanes {P : ℝ → Prop} (a : ∀ᶠ x in 𝓝 1, P x) :
    ∃ u : ℕ → ℝ, Function.Injective u ∧ ∀ i, P (u i) := by
  let v := Set.Infinite.natEmbedding {x|P x} (infinite_of_mem_nhds 1 a)
  exact ⟨fun i => v i, Subtype.val_injective.comp v.injective, fun i => (v i).2⟩

lemma choir [CurvatureAPI] (L : Slot j →L[ℝ] ℝ)
    (a : Aperture d.s.α d.s.p d.s.g d.s.ν d.s.x d.s.Y d.s.Z) (m : f d.s.x = d.L)
    {y} (g : GoalSlot y) (see : L y ≠ 0) :
    ∃ a b, d.Choir L f a b := by
  obtain ⟨_, r⟩ := h.fan.first a
  obtain ⟨k, l, n, ⟨e, t⟩, v⟩ := h.twins L r g see
  obtain ⟨u, inj, s⟩ := lanes v
  choose A p using fun i => h.play m e (Plane.color j) (s i).1
  choose B q using fun i => h.play m t 1 (neg_ne_zero.mpr (s i).1)
  refine ⟨A, B, fun i => ⟨(p i).script, (p i).axis⟩, fun i => ⟨(q i).script, (q i).axis⟩,
    fun i k => apart n (p i) (q k), fun i k => ?_, fun i => ?_⟩
  · rw [(p i).speed, (q k).speed, ← sub_eq_add_neg, sub_eq_zero, inj.eq_iff]
  · rw [rattle, hit, (p i).note, (q i).note, (p i).sound, (q i).sound]
    simpa only [spatial, K, mulVec_add, mulVec_smul] using (s i).2

end Tuned
end Gong

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian

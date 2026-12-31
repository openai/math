module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Boardwalk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserNormal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WKB
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.ClipAPI

/-!
# First-order model of the deleted equation (exterior construction)

Specialization to the deck equations. We construct the concrete
linear solver coefficients and prove `Rigged`. We also verify the
pointwise identities: the resulting linear system is exactly the
first variation of the deleted and eikonal expressions at no fast
field and zero wavelength, with the parameters coming in through
the environment (which we will estimate separately). This includes
the transport channel of the model.

Next we justify the approximation using the price map in pointwise
jet variables (`TicketJet`). We have to estimate both secant errors
and mixed increments of the two residuals (the "fee"). For the
passage from local calculations on this jet space to estimates on
fields we use a small abstraction (`Chart` to `Ledger`), hiding
this particular large jet structure.

Finally (`gain`) we deal with environmental parameter dependence
through evaluation. This completes the gain estimate for the concrete
model (`improves`), needed to justify the Picard iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Deck

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ha WJ EAlg Ground Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open EAlg.Reduced (Param)
open ContinuousLinearMap Filter
open scoped ContDiff

variable {d : Deck} {q b k j : ℕ} {flag : Prop} {A : Set Sp} {a : Hy ℝ}

namespace Knot
open scoped FilterAll

theorem order : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

abbrev T := Ten ℝ
abbrev StateJet := Param × Jet2 T
abbrev TicketJet := QForm.Args Param SymIx

-- Instance shortcuts on some of the larger jet spaces.

@[reducible] local instance (priority := 2000) : NormedAddCommGroup T := by infer_instance
@[reducible] local instance (priority := 2000) : NormedSpace ℝ T := by infer_instance
@[reducible] local instance (priority := 2000) : NormedAddCommGroup Param := by infer_instance
@[reducible] local instance (priority := 2000) : NormedSpace ℝ Param := by infer_instance
@[reducible] local instance (priority := 2000) : NormedAddCommGroup TicketJet := by infer_instance
@[reducible] local instance (priority := 2000) : NormedSpace ℝ TicketJet := by infer_instance

/-! ## Regular coefficients

A bookkeeping device for the periodic coefficients in our model.
-/

section
open Ultra.Extensions
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Fixed (d : Deck) (k : ℕ) (f : Sp → E) : Prop where
  per : Function.Periodic f d.jump
  cd : ∀ x ∈ closure d.active, ContDiffAt ℝ k f x

variable {f : Sp → E} {g : Sp → F}

theorem Fixed.voice (hf : Fixed d k f) (hd : d.Firm q b) :
    Voice flag d.active d.jump k 1 f :=
  ⟨(hd.folds_active.bound hf.per hf.cd).restrict subset_closure,
    fun _ => .of_forall (fun _ _ => hf.per _)⟩

theorem Fixed.prod (hf : Fixed d k f) (hg : Fixed d k g) :
    Fixed d k (fun x => (f x, g x)) :=
  ⟨fun x => Prod.ext (hf.per x) (hg.per x), fun x hx => (hf.cd x hx).prodMk (hg.cd x hx)⟩

theorem Fixed.comp (hf : Fixed d k f) {H : E → F}
    (hc : ∀ x ∈ closure d.active, ContDiffAt ℝ k H (f x)) :
    Fixed d k (H ∘ f) :=
  ⟨hf.per.comp H, fun x hx => (hc x hx).comp x (hf.cd x hx)⟩

theorem Fixed.const (e : E) : Fixed d k (fun _ => e) :=
  ⟨fun _ => rfl, fun _ _ => contDiffAt_const⟩

theorem Fixed.near (hf : Fixed d k f) (hd : d.Firm q b)
    {x : Hy Sp} (hx : Ev (x ∈ d.active)) :
    ∃ y ∈ closure d.active, Near (𝓝 (f y)) (f x) := by
  have hc := hd.folds_active.image hf.per
    (fun x hx => (hf.cd x hx).continuousAt.continuousWithinAt)
  obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := hc.exists_near
    (hx.mono fun h => mem_image_of_mem _ (subset_closure h))
  exact ⟨y, hy, he⟩

end

variable (hd : d.Firm q b)

include hd in
theorem fixed_base (hk : k < q) : Fixed d k d.u.uncurry :=
  ⟨jump_periodic hd.base_per, fun x _ => hd.cd_base hk x⟩

include hd in
theorem fixed_φ (hk : k < q) : Fixed d k d.beam.φ :=
  ⟨hd.rays.per_φ, fun x hx => (hd.rays.cd_φ x hx).of_le (by exact_mod_cast hk.le)⟩

include hd in
theorem calm_cost (hk : k < q) : RepCost d.active k 1 d.calm.2 :=
  ⟨((fixed_base hd hk).voice hd (flag := True)).jb, JB.zero,
    ((fixed_φ hd hk).voice hd (flag := True)).jb⟩

include hd in
theorem fixed_jet (hk : k + 2 < q) : Fixed d k (j2 d.u.uncurry) where
  per :=
    let h : Shifts univ d.jump d.u.uncurry := fun _ _ => jump_periodic hd.base_per _
    fun x => h.j2 isOpen_univ x trivial
  cd x _ := reads_j2.cd (by exact_mod_cast hd.cd_base hk x)

abbrev cov (d : Deck) := jCov d.beam.φ
abbrev dryAir (d : Deck) := (d.env d.ξ d.u).uncurry

include hd in
theorem fixed_cov (hk : k + 2 < q) : Fixed d k (cov d) where
  per :=
    let h : Shifts univ d.jump d.beam.φ := fun _ _ => hd.rays.per_φ _
    fun x => h.jCov isOpen_univ x trivial
  cd x hx := reads_jCov.cd (by exact_mod_cast (fixed_φ hd hk).cd x hx)

include hd in
theorem fixed_air [CableAPI] (hk : k < q) : Fixed d k (dryAir d) where
  per := jump_periodic (hd.cable.env_per hd.valid fun _ _ => jump_periodic hd.base_per _)
  cd _ _ :=
    (hd.cable.env_profile _ _).cd.contDiffAt.of_le (by
      have le : k ≤ b - 1 := Nat.le_sub_one_of_lt (hk.trans_le hd.levels)
      exact_mod_cast le)

def head (d : Deck) (x : Sp) : StateJet := (dryAir d x, j2 d.u.uncurry x)

def origin (d : Deck) (x : Sp) : TicketJet := ((0, head d x), cov d x, 0)

include hd in
theorem fixed_head [CableAPI] (hk : k + 2 < q) : Fixed d k (head d) :=
  (fixed_air hd (by omega)).prod (fixed_jet hd hk)

include hd in
theorem fixed_origin [CableAPI] (hk : k + 2 < q) : Fixed d k (origin d) :=
  ((Fixed.const _).prod (fixed_head hd hk)).prod ((fixed_cov hd hk).prod (Fixed.const _))

/-! ## Wave -/

abbrev Switch := Dial × TenField

open Classical in
/-- Formal linearization of the environment; on the collar
this is zero even off the regularity domain. -/
def airSlope (d : Deck) : Switch →ₗ[ℝ] (Sp → Param) :=
  .pi fun x => if x ∈ d.collar then 0 else
    total (fun s => d.Senses (curry s.2)) (fun s => (d.de d.u (curry s.2) s.1).uncurry x)

theorem airSlope_collar {x} (hx : x ∈ d.collar) (s) : airSlope d s x = 0 := by
  unfold airSlope
  rw [LinearMap.pi_apply, ite_eq_left hx]
  rfl

include hd in
theorem base_small : JB d.active 1 1 d.u.uncurry :=
  ((fixed_base hd (lt_of_lt_of_le (by decide) hd.large)).voice hd (flag := True)).jb

include hd in
theorem airSlope_eq [CableAPI] {f} (hf : d.Senses (curry f)) (η) :
    airSlope d (η, f) = (d.de d.u (curry f) η).uncurry := by
  have hu : d.Senses d.u := fun x _ => by
    simpa using hd.cd_base (show 1 < q from lt_of_lt_of_le (by decide) hd.large) x
  funext x
  by_cases hx : x ∈ d.collar
  · rw [airSlope_collar hx,
      hd.cable.de_collar _ _ _ (mem_cube.mpr (Walk.narrow hd.radius hx.1.1).le) (.inr hx.2)]
  unfold airSlope
  rw [LinearMap.pi_apply, ite_eq_right hx]
  refine total_eq ?_ ?_ hf
  · exact fun _ _ h k =>
      ⟨fun x hx => (h x hx).add (k x hx), congrArg (·.uncurry x) (hd.cable.de_add hu h k _ _)⟩
  · exact fun r _ h =>
      ⟨fun x hx => (h x hx).const_smul r, congrArg (·.uncurry x) (hd.cable.de_smul _ _ _ r)⟩

theorem quiet_of_jb {f : Hy State} (h : JB d.active j a f.uncurry) :
    d.Quiet a f :=
  .inl fun _ hx => h.val hx

theorem senses_of_jb {f : Hy State} (h : JB d.active 1 a f.uncurry) :
    Ev (d.Senses f) := by
  simpa [Senses] using h.cd

include hd in
theorem air_voice [CableAPI] (ha : d.Boxed A) (hk : k < q) {f : Hy TenField}
    (hf : Voice flag A d.jump 1 a f) {η : Hy Dial}
    (cost : η ≲g[slotsGauge] a) (valid : flag → Ev (d.setup.Valid d.P η)) :
    Voice flag A d.jump k a (airSlope d (η, f)) := by
  rcases ha with rfl|rfl
  · have h : JB d.active 1 a (curry f).uncurry := by simpa using hf.jb
    have he : Ev (airSlope d (η, f) = (d.de d.u (curry f) η).uncurry) :=
      (senses_of_jb h).mono fun h => airSlope_eq hd h _
    refine ⟨?_, fun p => ?_⟩
    · have hb := hd.cable.de_jb (base_small hd) (senses_of_jb h) (quiet_of_jb h) cost
      exact ((hb.restrict (subset_univ _)).lower
        (Nat.le_sub_one_of_lt (hk.trans_le hd.levels))).congr (he.mono (·.symm))
    · filter_upwards [he, valid p, hf.echo p] with _ he hv hs
      rw [he]
      exact fun x _ => jump_periodic (hd.cable.de_per hv
        (fun _ _ => jump_periodic hd.base_per _) (by simpa using hs)) x
  · exact ⟨JB.zero.eqOn hd.open_collar (.of_forall (fun hx => (airSlope_collar hx _).symm)),
      fun _ => .of_forall (fun x hx =>
        (airSlope_collar ((hd.jump_collar x).mpr hx) _).trans (airSlope_collar hx _).symm)⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def touch : (Sp → E) →ₗ[ℝ] (Sp → Jet2 E) :=
  .pi fun x => total (ContDiffAt ℝ 2 · x) (fun f => j2 f x)

theorem touch_eq {f : Sp → E} {x} (hf : ContDiffAt ℝ 2 f x) : touch f x = j2 f x := by
  rw [touch, LinearMap.pi_apply]
  refine total_eq ?_ ?_ hf
  · exact fun _ _ h k => ⟨h.add k, reads_j2.add h k⟩
  · exact fun r _ h => ⟨h.const_smul r, reads_j2.smul h r⟩

theorem touch_congr {f g : Sp → E} {x} (he : f =ᶠ[𝓝 x] g) : touch f x = touch g x := by
  rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
  have h : f - g =ᶠ[𝓝 x] 0 := he.mono fun _ => sub_eq_zero.mpr
  have hc : ContDiffAt ℝ 2 (f-g) x := contDiffAt_const.congr_of_eventuallyEq h
  rw [touch_eq hc, j2_congr h, reads_j2.zero]

theorem touch_voice {f : Hy (Sp → E)} (hf : Voice flag A d.jump (k+2) a f)
    (ho : IsOpen A) (hm : MapsTo (· + d.jump) A A) :
    Voice flag A d.jump k a (touch f) := by
  have he : Ev (EqOn (j2 f) (touch f) A) :=
    hf.jb.cd.mono fun h _ hx => (touch_eq
      ((h _ hx).of_le (by exact_mod_cast Nat.le_add_left 2 k))).symm
  exact ⟨(hf.jb.read reads_j2).eqOn ho he, fun p => filter_all _i =>
    ((¡(hf.echo p)).j2 ho).congr ¡he hm⟩

end

/-- The coefficient acting on slow state and environment jets
(for environment, only on the value). -/
def press (d : Deck) (x : Sp) :=
  fderiv ℝ (clip d.γ).form.resid (head d x)

include hd in
theorem fixed_press [CableAPI] [ClipAPI] (hk : k + 2 < q) : Fixed d k (press d) :=
  (fixed_head hd hk).comp fun _ _ =>
    ((ClipAPI.resid_cd d.γ).fderiv_right (by rw [← Nat.cast_succ]; exact order)).contDiffAt

def wave (d : Deck) : Switch →ₗ[ℝ] TenField where
  toFun s x := press d x (airSlope d s x, touch s.2 x)
  map_add' _ _ := by
    funext x; rw [map_add, Prod.snd_add, map_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, ← map_add]; rfl
  map_smul' _ _ := by
    funext x; rw [map_smul, Prod.smul_snd, map_smul, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, ← map_smul]; rfl

theorem wave_at (s x) : wave d s x = press d x (airSlope d s x, touch s.2 x) := rfl

include hd in
theorem wave_row {f g} (h : EqOn f g d.row) :
    EqOn (wave d (0, f)) (wave d (0, g)) d.row := by
  intro x hx
  have he := touch_congr (h.eventuallyEq_of_mem (hd.open_row.mem_nhds hx))
  rw [wave_at, wave_at, airSlope_collar (d.row_collar hx), airSlope_collar (d.row_collar hx)]
  exact congrArg _ (Prod.ext rfl he)

theorem dF_uncurry (d : Deck) (v η x) :
    (d.dF d.ξ d.u v η).uncurry x =
      press d x ((d.de d.u v η).uncurry x, j2 v.uncurry x) := by
  unfold press head
  rw [← uncurry_j2, ← uncurry_j2]
  rfl

include hd in
theorem wave_eq [CableAPI] {f η} (hf : ∀ x ∈ d.active, ContDiffAt ℝ 2 f x) :
    EqOn (wave d (η, f)) (d.dF d.ξ d.u (curry f) η).uncurry d.active := by
  have hc : d.Senses (curry f) := by
    unfold Senses
    rw [uncurry_curry]
    exact fun x hx => (hf x hx).of_le (by decide)
  intro x hx
  rw [wave_at, airSlope_eq hd hc, dF_uncurry, uncurry_curry, ← touch_eq (hf x hx)]

include hd in
theorem wave_voice [CableAPI] [ClipAPI] (ha : d.Boxed A) (hk : k + 2 < q)
    {f : Hy TenField} (hf : Voice flag A d.jump (k+2) a f)
    {η : Hy Dial} (cost : η ≲g[slotsGauge] a) (valid : flag → Ev (d.setup.Valid d.P η)) :
    Voice flag A d.jump k a (wave d (η, f)) := by
  have hm : MapsTo (· + d.jump) A A := by
    rcases ha with rfl|rfl
    exact fun _ => (hd.jump_active _).mpr
    exact fun _ => (hd.jump_collar _).mpr
  have h := air_voice hd ha (show k < q by omega) (hf.lower (by omega)) cost valid
  have e := touch_voice hf (hd.open_box ha) hm
  exact (Voice.clm (((fixed_press hd hk).voice hd).restrict ha.subset)
    ⟨h.jb.prod e.jb, fun p => filter_all _i => (¡(h.echo p)).prod ¡(e.echo p)⟩).mono (by ugrow [])

/-! ## Transport coefficients -/

def symbol (w : T × Sp) : ℝ := symb (Reduced.psym w.1) w.2

theorem symbol_cd {w} (hw : Reduced.Good w.1) :
    ContDiffAt ℝ ∞ symbol w :=
  cd_symb (Reduced.psym_cd contDiffAt_fst hw) contDiffAt_snd

def kick (d : Deck) (x : Sp) : T →L[ℝ] ℝ :=
  (fderiv ℝ symbol (d.u.uncurry x, (cov d x).1)).comp (.inl ..)

include hd in
theorem fixed_kick (hk : k + 2 < q) : Fixed d k (kick d) := by
  have kw : k < q := by omega
  have kc := (fixed_cov hd hk).comp (fun _ _ => contDiffAt_fst)
  exact ((fixed_base hd kw).prod kc).comp (H := fun z => (fderiv ℝ symbol z).comp (.inl ..))
    fun x hx => ((symbol_cd (hd.good hx)).fderiv_right
      (by rw [← Nat.cast_succ]; exact order)).clm_comp contDiffAt_const

abbrev localWave (d : Deck) (x : Sp) := Reduced.form.lin (head d x)

def half : Matrix SymIx SymIx ℝ →L[ℝ] T →L[ℝ] T :=
  (2 : ℝ)⁻¹ • LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ))

def breezeB (d : Deck) (x : Sp) : T →L[ℝ] T :=
  half ((localWave d x).phasePot (cov d x))

include hd in
theorem fixed_localWave [CableAPI] (hk : k + 2 < q) : Fixed d k (localWave d) :=
  (fixed_head hd hk).comp fun _ hx => (Reduced.lin_cd (hd.good hx)).of_le order

include hd in
theorem fixed_breeze [CableAPI] (hk : k + 2 < q) : Fixed d k (breezeB d) :=
  ((fixed_localWave hd hk).prod (fixed_cov hd hk)).comp
    fun _ _ => (half.contDiff.comp LC.phasePot_cd).contDiffAt

def rig (d : Deck) : Rig := ⟨wave d, breezeB d, kick d⟩

include hd in
theorem rigged [CableAPI] [ClipAPI] : d.Rigged (rig d) q b where
  firm := hd
  B_periodic := (fixed_breeze hd (show 0 + 2 < q from lt_of_lt_of_le (by decide) hd.large)).per
  B_cd _ := (fixed_breeze hd (by omega)).cd
  tilt _ := (fixed_kick hd (by omega)).voice hd
  wave hf := wave_eq hd hf
  wave_voice ha _ := wave_voice hd ha (by omega)
  hit_row h := wave_row hd h

/-! ## The derivative of the deleted equation -/

theorem Dlin_diff {f : Carrier} {z} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (Dlin f) z ∧
    dTheta (Dlin f) z = fderiv ℝ (dTheta f) z := by
  have he : Dlin f =ᶠ[𝓝 z] fderiv ℝ f := (hf.eventually (by decide)).mono
    fun _ h => Dlin_eq (h.differentiableAt (by decide))
  have h := (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  refine ⟨h.congr_of_eventuallyEq he, ?_⟩
  unfold dTheta
  rw [he.fderiv_eq]
  have hder : fderiv ℝ (dTheta f) z = (fderiv ℝ (fderiv ℝ f) z).flip (0, 1) := by
    unfold dTheta
    simpa using fderiv_clm_apply h (differentiableAt_const ((0, 1) : Pad))
  apply Eq.trans _ hder.symm
  exact DFunLike.ext _ _ fun v => hf.isSymmSndFDerivAt (by simp) (0,1) v

private theorem breeze_derivative {f : Carrier} {z} (hf : ContDiffAt ℝ 2 f z)
    {r : Rig} (hb : DifferentiableAt ℝ r.B z.1) (hv : DifferentiableAt ℝ d.ray z.1) :
    twirl (d.breeze r f) z = (-2 : ℝ) •
      (fderiv ℝ (dTheta f) z (d.ray z.1, 0) + r.B z.1 (dTheta f z)) := by
  have h := Dlin_diff hf
  have df := hf.differentiableAt (by decide)
  have hd : DifferentiableAt ℝ (d.breeze r f) z :=
    ((h.1.clm_apply ((hv.comp z differentiableAt_fst).prodMk (differentiableAt_const 0))).add
      ((hb.comp z differentiableAt_fst).clm_apply df)).const_smul (-2 : ℝ)
  rw [← h.2]
  exact (twirl_deriv hd).unique (((apply ℝ T (d.ray z.1, 0)).hasFDerivAt.comp_hasDerivAt _
    (dTheta_slice h.1) |>.add ((r.B z.1).hasFDerivAt.comp_hasDerivAt _
      (dTheta_slice df))).const_smul _)

private theorem transport_phase (f : Carrier) (z : Pad) :
    (localWave d z.1).transport (cov d z.1) (jFast f z).2.1 = (-2 : ℝ) •
      (fderiv ℝ (dTheta f) z (d.ray z.1, 0) + (rig d).B z.1 (dTheta f z)) := by
  have he : (localWave d z.1).vec (cov d z.1).1 = (-2 : ℝ) • d.ray z.1 :=
    LC.vec_eq _ (Reduced.lin_a_sym _) _
  rw [LC.transport_eq_vec, he]
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  have e : fderiv ℝ (dTheta f) z (d.ray z.1, 0) = ∑ i, d.ray z.1 i • (jFast f z).2.1.2 i :=
    clm_apply_eq_sum ((fderiv ℝ (dTheta f) z).comp (.inl ..)) (d.ray z.1)
  have b : (rig d).B z.1 (dTheta f z) =
      (2 : ℝ)⁻¹ • ((localWave d z.1).phasePot (cov d z.1) *ᵥ (jFast f z).2.1.1) := rfl
  rw [← e, b, smul_add, smul_smul, neg_mul, mul_inv_cancel₀ (by norm_num), neg_one_smul,
    ← sub_eq_add_neg]

include hd in
theorem twist [CableAPI] {f : Carrier} {z : Pad} (hz : z.1 ∈ closure d.active)
    (hf : ContDiffAt ℝ 2 f z) :
    (localWave d z.1).transport (cov d z.1) (jFast f z).2.1 =
      twirl (d.breeze (rig d) f) z := by
  have hs : 1 + 2 < q := lt_of_lt_of_le (by decide) hd.large
  exact (transport_phase f z).trans (breeze_derivative hf
    (((fixed_breeze hd hs).cd _ hz).differentiableAt (by decide))
    ((hd.ray_cd (show 1 < q by omega) hz).differentiableAt (by decide))).symm

abbrev load (p : ℝ) (env : Sp → Param) (r : Rep) (z : Pad) : TicketJet :=
  ((p, env z.1, j2 r.g z.1), jCov r.φ z.1, jFast r.amp z)

abbrev velocity (d : Deck) (y : Cargo) :=
  load 0 (airSlope d (y.1, y.2.g)) y.2

include hd in
theorem smooth_head {x} (hx : x ∈ closure d.active) :
    Reduced.qform.Smooth ((head d x).1, (head d x).2.1.1) :=
  Reduced.qform_smooth (hd.good hx)

include hd in
theorem press_eq [ClipAPI] {x} (hx : x ∈ closure d.active) :
    press d x = fderiv ℝ Reduced.form.resid (head d x) :=
  (ClipAPI.resid_eq (z := head d x) (hd.safe _ hx)).fderiv_eq

include hd in
theorem del_derivative [CableAPI] [ClipAPI] [Reduced.ReducedAPI]
    {y : Cargo} {z : Pad} (hz : z.1 ∈ closure d.active)
    (hg : ContDiffAt ℝ 2 y.2.g z.1) (ha : ContDiffAt ℝ 2 y.2.amp z) :
    Reduced.qform.dDel (origin d z.1) (velocity d y z) = (d.system (rig d) y).1 z := by
  rw [origin, QForm.dDel_origin _ _ _ _ (smooth_head hd hz), Reduced.qform_one, ← press_eq hd hz]
  exact congrArg₂ (· + ·) (congrArg _ (Prod.ext rfl (touch_eq hg).symm)) (twist hd hz ha)

/-! ## Eikonal derivative -/

private theorem symb_dot (a : Mat 4 4) (v : Sp) : symb a v = v ⬝ᵥ (a *ᵥ v) := by
  simp only [Matrix.mulVec, dotProduct, symb, boxJet, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

private theorem symb_add {a : Mat 4 4} (ha : a.IsSymm) (k v : Sp) (t : ℝ) :
    symb a (k + t • v) = symb a k + t * (2 * ((a *ᵥ k) ⬝ᵥ v) + t * symb a v) := by
  have h : k ⬝ᵥ a *ᵥ v = (a *ᵥ k) ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, ha.eq]
  simp only [symb_dot, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, h, dotProduct_comm v (a *ᵥ k)]
  ring

theorem partial_symbol {u} (hu : Reduced.Good u) (k v : Sp) :
    fderiv ℝ symbol (u, k) (0, v) = 2 * ((Reduced.psym u *ᵥ k) ⬝ᵥ v) := by
  have e : HasDerivAt (fun t : ℝ => (u, k + t • v)) (0, v) 0 := by
    have h := ((hasDerivAt_id' (0:ℝ)).smul_const ((0,v) : T × Sp)).const_add (u,k)
    simpa only [one_smul, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using h
  refine (((symbol_cd (w := (u,k)) hu).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq _ e (by simp)).unique ?_
  unfold Function.comp symbol
  simp only [symb_add (Reduced.psym_sym _)]
  let a := Reduced.psym u
  have hi := hasDerivAt_id' (0 : ℝ)
  simpa using ((hi.mul ((hi.mul_const (symb a v)).const_add (2 * ((a *ᵥ k) ⬝ᵥ v)))).const_add
    (symb a k))

include hd in
theorem symbol_derivative {y : Cargo} {x} (hx : x ∈ closure d.active)
    (hf : DifferentiableAt ℝ y.2.φ x) :
    fderiv ℝ symbol (d.u.uncurry x, (cov d x).1) (y.2.g x, grad y.2.φ x) =
      (d.system (rig d) y).2 x := by
  rw [show (y.2.g x, grad y.2.φ x) = ((0, grad y.2.φ x) + (y.2.g x, 0)) by simp,
    map_add, partial_symbol (hd.good hx)]
  have h : Dlin y.2.φ x (d.ray x) = d.ray x ⬝ᵥ grad y.2.φ x := by
    rw [Dlin_eq hf]
    exact fderiv_apply_eq_sum_pd ..
  exact congrArg₂ (· + ·) (congrArg (fun z : ℝ => 2 * z) h.symm) rfl

/-! ## Combined expression -/

def topJet : TicketJet →L[ℝ] T × Sp :=
  ((fst ..).comp ((fst ..).comp ((snd ..).comp ((snd ..).comp (fst ..))))).prod
    ((fst ..).comp ((fst ..).comp (snd ..)))

def price (w : TicketJet) : T × ℝ :=
  (Reduced.qform.Del w, symbol (topJet w))

include hd in
theorem price_cd {x} (hx : x ∈ closure d.active) :
    ContDiffAt ℝ ∞ price (origin d x) :=
  (Reduced.qform.cd_Del_zero _ _ _ (smooth_head hd hx)).prodMk
    ((symbol_cd (hd.good hx)).comp _ topJet.contDiff.contDiffAt)

/-- Reading a defect on the padded domain. -/
abbrev pair (s : Defect) (z : Pad) := (s.1 z, s.2 z.1)

include hd in
theorem price_derivative [CableAPI] [ClipAPI] [Reduced.ReducedAPI]
    {y : Cargo} {z : Pad} (hz : z.1 ∈ closure d.active)
    (hg : ContDiffAt ℝ 2 y.2.g z.1) (ha : ContDiffAt ℝ 2 y.2.amp z)
    (hf : ContDiffAt ℝ 2 y.2.φ z.1) :
    fderiv ℝ price (origin d z.1) (velocity d y z) = pair (d.system (rig d) y) z := by
  have hs : DifferentiableAt ℝ symbol (topJet (origin d z.1)) :=
    (symbol_cd (hd.good hz)).differentiableAt (by simp)
  have ht : DifferentiableAt ℝ Reduced.qform.Del (origin d z.1) :=
    (price_cd hd hz).fst.differentiableAt (by simp)
  have he := (ht.hasFDerivAt.prodMk (hs.hasFDerivAt.comp _ topJet.hasFDerivAt)).fderiv
  exact (DFunLike.congr_fun he _).trans (Prod.ext (del_derivative hd hz hg ha)
    (symbol_derivative hd hz (hf.differentiableAt (by decide))))

/-! ## Bounds via the price map -/

abbrev base (d : Deck) (z : Pad) := origin d z.1

variable {μ : Hy ℝ} {r : Scale}

private theorem peel {f : Hy Scalar}
    (h : JB (padded A) j a (fun z => f z.1)) : JB A j a f := by
  intro x hx
  refine JetAt.comp_centered (x := x) (f := fun z => (z, (0:ℝ))) (h _ hx) ?_ (.const _)
  let L := ContinuousLinearMap.inl ℝ Sp ℝ
  refine (JetAt.of_hasFDerivAt (k := j) (JetAt.const (c := L) (.const _)) ?_ ?_).of_le
    (.of_forall (Nat.le_succ _))
  · simp only [sub_self, norm_zero]; exact .zero
  · exact .of_forall (Eventually.of_forall fun _ => L.hasFDerivAt.sub_const _)

def Cost (A : Set Sp) (j : ℕ) (a : Hy ℝ) (s : Hy Defect) :=
  JB (padded A) j a (pair s)

theorem Cost.jb {s : Hy Defect} (h : Cost A j a s) :
    JB (padded A) j a s.1 ∧ JB A j a s.2 :=
  ⟨JB.fst h, peel (JB.snd h)⟩

include hd in
theorem base_appears [CableAPI] (hj : j + 2 < q) {z : Hy Pad} (hz : Ev (z.1 ∈ d.active)) :
    ∃ x ∈ closure d.active, Appears j (base d) z (origin d x) := by
  obtain ⟨x, hx, he⟩ := (fixed_origin hd hj).near hd hz
  exact ⟨x, hx, ((fixed_origin hd hj).voice hd (flag := True)).jb.pad z hz, he⟩

/-! To pass from pointwise prices to the estimates we'll need, isolate
an interface that won't expose the details of the price jet space.
An operand contains everything but frequency that's relevant for a
bill. -/

abbrev Operand := (Sp → Param) × Rep

abbrev fee (K : ℝ) (x : Operand) : Defect :=
  x.2.defect Reduced.qform K x.1

abbrev idle (d : Deck) : Operand := (dryAir d, d.calm.2)

abbrev actual (d : Deck) (K : ℝ) (x : Cargo) : Operand := (d.air K x, x.2)

abbrev trend (d : Deck) (y : Cargo) : Operand := (airSlope d (y.1, y.2.g), y.2)

structure Budgeted (A : Set Sp) (j : ℕ) (a : Hy ℝ) (x : Hy Operand) : Prop where
  env : JB A j a x.1
  rep : RepCost A (j+2) a x.2

def Twice (r : Rep) (z : Pad) : Prop :=
  ContDiffAt ℝ 2 r.g z.1 ∧ ContDiffAt ℝ 2 r.amp z ∧ ContDiffAt ℝ 2 r.φ z.1

def SmoothRep (A : Set Sp) (x : Hy Operand) :=
  Ev (∀ z ∈ padded A, Twice x.2 z)

/-- Interface to our price map and jet space. -/
structure Chart (d : Deck) (A : Set Sp) (j : ℕ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  L : ℝ → Operand → Pad → E
  F : E → T × ℝ
  sub {x y : Operand} {z} (p q : ℝ) (hx : Twice x.2 z) (hy : Twice y.2 z) :
    L (p-q) (x-y) z = L p x z - L q y z
  bound {p a : Hy ℝ} {x : Hy Operand} (hp : p ≲ a) (hx : Budgeted A j a x) :
    JB (padded A) j a (L p x)
  sounds (K x) : F ∘ L K⁻¹ x = pair (fee K x)
  appears {z : Hy Pad} (hz : Ev (z ∈ padded A)) :
    ∃ w, Appears j (L 0 (idle d)) z w ∧ ContDiffAt ℝ (j+2 : ℕ) F w
  change {z} (hz : z ∈ padded A) {y : Cargo} (hy : Twice y.2 z) :
    fderiv ℝ F (L 0 (idle d) z) (L 0 (trend d y) z) = pair (d.system (rig d) y) z

theorem load_idle (d : Deck) : load 0 (idle d).1 (idle d).2 = base d := by
  funext z
  exact Prod.ext rfl (Prod.ext rfl (reads_jFast.zero z))

def chart [CableAPI] [ClipAPI] [Reduced.ReducedAPI] (ha : A ⊆ d.active)
    (hj : j + 2 < q) : Chart d A j TicketJet where
  L p x := load p x.1 x.2
  F := price
  sub _ _ hx hy := Prod.ext
    (Prod.ext rfl (Prod.ext rfl (reads_j2.sub hx.1 hy.1)))
    (Prod.ext (reads_jCov.sub hx.2.2 hy.2.2) (reads_jFast.sub hx.2.1 hy.2.1))
  bound hp hx :=
    ((JB.const (by simp only [Real.norm_eq_abs]; ugrow [hp])).prod (hx.env.prod (hx.rep.g.read reads_j2)).pad).prod
      ((hx.rep.φ.read reads_jCov).pad.prod (hx.rep.amp.read reads_jFast))
  sounds _ _ := rfl
  appears {z} hz := by
    rw [load_idle]
    obtain ⟨x, hx, e⟩ := base_appears hd hj (z := z) (hz.mono fun h => ha h)
    exact ⟨_, e, (price_cd hd hx).of_le order⟩
  change {_} hz {_} hy := by
    rw [load_idle]
    exact price_derivative hd (subset_closure (ha hz)) hy.1 hy.2.1 hy.2.2

section

variable {x y : Hy Operand}

theorem Budgeted.add (hx : Budgeted A j a x) (hy : Budgeted A j a y) :
    Budgeted A j a (x+y) :=
  ⟨hx.env.add hy.env, hx.rep.add hy.rep⟩

theorem Budgeted.mono (hx : Budgeted A j a x) (ha : a ≲ μ) : Budgeted A j μ x :=
  ⟨hx.env.mono ha, hx.rep.mono ha⟩

theorem Budgeted.of_diff (hy : Budgeted A j a y) (h : Budgeted A j μ (x-y)) (ha : μ ≲ a) :
    Budgeted A j a x := by
  simpa only [sub_add_cancel] using (h.mono ha).add hy

theorem twice_of_cost {f : Hy Rep} (hf : RepCost A (j+2) a f) :
    Ev (∀ z ∈ padded A, Twice f z) := by
  have t := hf.lower (Nat.le_add_left 2 j)
  filter_upwards [t.g.cd, t.amp.cd, t.φ.cd] with _ hg ha hf z hz
  exact ⟨by simpa using hg z.1 hz, by simpa using ha z hz, by simpa using hf z.1 hz⟩

theorem Budgeted.smooth (hx : Budgeted A j a x) : SmoothRep A x :=
  twice_of_cost hx.rep

def Vicinity (d : Deck) (r : Scale) (A : Set Sp) (j : ℕ) (x : Hy Operand) :=
  Budgeted A j (β r) (x - idle d)

theorem Vicinity.of_diff (hy : Vicinity d r A j y)
    (h : Budgeted A j μ (x-y)) (ha : μ ≲ β r) : Vicinity d r A j x := by
  refine Budgeted.of_diff hy ?_ ha
  simpa only [sub_sub_sub_cancel_right]

include hd in
theorem idle_budget [CableAPI] (ha : A ⊆ d.active) (hj : j + 2 < q) :
    Budgeted A j 1 (idle d) :=
  ⟨((fixed_air hd (by omega)).voice hd (flag := True)).jb.restrict ha,
    (calm_cost hd hj).restrict ha⟩

/-- Taylor estimates once operand changes are known:
within an O(β) vicinity admit
* Lipschitz estimate;
* product estimate on mixed increments (with the mixed error in
  the operands also of product size);
* secant estimate against the linear model (when also paying the
  error against the trend for the operands).

Here `trend` combines representative variations (which pass through
unchanged) with a slow linear environment response; the model is
exactly what would be induced in the fee, at rest and zero wavelength. -/
structure Ledger (d : Deck) (r : Scale) (A : Set Sp) (j : ℕ) : Prop where
  lip {x y : Hy Operand} {a : Hy ℝ}
    (hx : Vicinity d r A j x) (hy : Vicinity d r A j y) (h : Budgeted A j a (x-y)) :
    Cost A j a (fee r.K x - fee r.K y)
  mixed {x y x' y' : Hy Operand} {a μ : Hy ℝ}
    (hx : Vicinity d r A j x) (hy : Vicinity d r A j y)
    (hx' : Vicinity d r A j x') (hy' : Vicinity d r A j y')
    (h : Budgeted A j μ (x-y))
    (hxx : Budgeted A j a (x'-x)) (hyy : Budgeted A j a (y'-y))
    (hm : Budgeted A j (a*μ) (x' - y' - (x-y))) :
    Cost A j (a*μ) (fee r.K x' - fee r.K y' - (fee r.K x - fee r.K y))
  linear {x y : Hy Operand} {a : Hy ℝ} {v : Hy Cargo}
    (hx : Vicinity d r A j x) (hy : Vicinity d r A j y)
    (h : Budgeted A j a (x-y)) (hv : SmoothRep A (trend d v))
    (hv' : Budgeted A j (β r * a) (x - y - trend d v)) :
    Cost A j (β r * a) (d.system (rig d) v - (fee r.K x - fee r.K y))

namespace Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : Chart d A j E) (ho : IsOpen A)

theorem eqOn_sub (hx : SmoothRep A x) (hy : SmoothRep A y) (s t : Hy ℝ) :
    Ev (EqOn (c.L (s-t) (x-y)) (c.L s x - c.L t y) (padded A)) :=
  filter_all _i => fun _ hz => c.sub _ _ ((¡hx) _ hz) ((¡hy) _ hz)

theorem eqOn_diff (hx : SmoothRep A x) (hy : SmoothRep A y) (s : Hy ℝ) :
    Ev (EqOn (c.L 0 (x-y)) (c.L s x - c.L s y) (padded A)) := by
  simpa only [sub_self] using c.eqOn_sub hx hy s s

structure Entry (c : Chart d A j E) (r : Scale) (x : Hy Operand) : Prop where
  smooth : SmoothRep A x
  near : JB (padded A) j (β r) (c.L r.K⁻¹ x - c.L 0 (idle d))

include ho

theorem entry (hi : Budgeted A j 1 (idle d)) (hx : Vicinity d r A j x) : Entry c r x := by
  have h := (hi.of_diff hx (β_tiny r).bound).smooth
  exact ⟨h, (c.bound (by simpa only [sub_zero] using (Kinv_β r).bound) hx).eqOn
    (padded_open ho) (c.eqOn_sub h hi.smooth _ _)⟩

theorem diff (hx : c.Entry r x) (hy : c.Entry r y) (h : Budgeted A j a (x-y)) :
    JB (padded A) j a (c.L r.K⁻¹ x - c.L r.K⁻¹ y) :=
  (c.bound .zero h).eqOn (padded_open ho) (c.eqOn_diff hx.smooth hy.smooth _)

omit ho in
theorem Entry.shift {c : Chart d A j E} {z : Hy Pad} {p} (hx : c.Entry r x)
    (e : Appears j (c.L 0 (idle d)) z p) (hz : Ev (z ∈ padded A)) :
    Appears j (c.L r.K⁻¹ x) z p :=
  e.shift (hx.near z hz) (β_tiny _)

omit ho in
private theorem smooth_sub (hx : SmoothRep A x) (hy : SmoothRep A y) :
    SmoothRep A (x-y) := by
  unfold SmoothRep
  filter_upwards [hx, hy] with _ hx hy z hz
  have g := hx z hz
  have h := hy z hz
  exact ⟨g.1.sub h.1, g.2.1.sub h.2.1, g.2.2.sub h.2.2⟩

theorem remainder {v : Hy Operand} (hx : c.Entry r x) (hy : c.Entry r y)
    (hv : SmoothRep A v) (hm : Budgeted A j a (x-y-v)) :
    JB (padded A) j a (c.L r.K⁻¹ x - c.L r.K⁻¹ y - c.L 0 v) :=
  (c.bound .zero hm).eqOn (padded_open ho)
    (filter_all _i =>
      (¡(c.eqOn_diff (smooth_sub hx.smooth hy.smooth) hv 0)).trans
        (fun _ hz => congrArg₂ (· - ·) ((¡(c.eqOn_diff hx.smooth hy.smooth r.K⁻¹)) hz) rfl))

theorem lip (hx : c.Entry r x) (hy : c.Entry r y) (h : Budgeted A j a (x-y)) :
    JB (padded A) j a (c.F ∘ c.L r.K⁻¹ x - c.F ∘ c.L r.K⁻¹ y) := by
  intro z hz
  obtain ⟨_, e, hc⟩ := c.appears hz
  exact (hx.shift e hz).lip (hy.shift e hz) (c.diff ho hx hy h z hz)
    (hc.of_le (by exact_mod_cast (j+1).le_succ))

theorem mixed {x' y' : Hy Operand}
    (hx : c.Entry r x) (hy : c.Entry r y) (hx' : c.Entry r x') (hy' : c.Entry r y')
    (h : Budgeted A j μ (x-y))
    (hxx : Budgeted A j a (x'-x)) (hyy : Budgeted A j a (y'-y))
    (hm : Budgeted A j (a*μ) (x' - y' - (x-y))) :
    JB (padded A) j (a*μ) (c.F ∘ c.L r.K⁻¹ x' - c.F ∘ c.L r.K⁻¹ y' -
      (c.F ∘ c.L r.K⁻¹ x - c.F ∘ c.L r.K⁻¹ y)) := by
  intro z hz
  obtain ⟨_, e, hc⟩ := c.appears hz
  exact (hx.shift e hz).mixed (hy.shift e hz) (hx'.shift e hz) (hy'.shift e hz)
    (c.diff ho hx hy h z hz) (c.diff ho hx' hx hxx z hz) (c.diff ho hy' hy hyy z hz)
    ((c.remainder ho hx' hy' (smooth_sub hx.smooth hy.smooth) hm).eqOn (padded_open ho)
      ((c.eqOn_diff hx.smooth hy.smooth _).mono fun e _ hz => congrArg₂ (· - ·) rfl (e hz)) z hz) hc

theorem linear {v : Hy Cargo} (hx : c.Entry r x) (hy : c.Entry r y) (h : Budgeted A j a (x-y))
    (hv : SmoothRep A (trend d v)) (hv' : Budgeted A j (β r * a) (x-y-trend d v)) :
    JB (padded A) j (β r * a)
      (pair (d.system (rig d) v) - (c.F ∘ c.L r.K⁻¹ x - c.F ∘ c.L r.K⁻¹ y)) := by
  intro z hz
  obtain ⟨_, e, hc⟩ := c.appears hz
  have t := (hx.shift e hz).linear (hy.shift e hz) e (c.diff ho hx hy h z hz)
    (hx.near z hz) (hy.near z hz) hc
  have u := e.comp (hc.fderiv_right (by exact_mod_cast (j+1).le_succ))
  have w := u.jet.clm_apply (c.remainder ho hx hy hv hv' z hz) (.const _)
  simp only [one_mul] at w
  refine (t.add w).neg.congr ?_
  filter_upwards [hz, hv] with _ hz hv
  filter_upwards [(padded_open ho).eventually_mem hz] with z hz
  simp only [Pi.sub_apply, Function.comp_apply]
  rw [← c.change hz (hv z hz), map_sub _ (_ - _) _, sub_add_sub_cancel, neg_sub]

include c in
theorem ledger (hi : Budgeted A j 1 (idle d)) : Ledger d r A j where
  lip hx hy h := by
    have e := c.lip ho (c.entry ho hi hx) (c.entry ho hi hy) h
    simp only [c.sounds] at e
    exact e
  mixed hx hy hx' hy' h hxx hyy hm := by
    have e := c.mixed ho (c.entry ho hi hx) (c.entry ho hi hy)
      (c.entry ho hi hx') (c.entry ho hi hy') h hxx hyy hm
    simp only [c.sounds] at e
    exact e
  linear hx hy h hv hv' := by
    have e := c.linear ho (c.entry ho hi hx) (c.entry ho hi hy) h hv hv'
    simp only [c.sounds] at e
    exact e

end Chart

include hd in
theorem ledger [CableAPI] [ClipAPI] [Reduced.ReducedAPI] (ha : d.Boxed A)
    (hj : j + 2 < q) :
    Ledger d r A j :=
  (chart hd ha.subset hj).ledger (hd.open_box ha) (idle_budget hd ha.subset hj)

end

/-! ## The nonlocal part

Now verify the estimates for the air input in `actual`. The
environment is very smooth compared to the other variables; the
cable estimates allow us to charge value distances, which is
important due to phase sensitivity in evaluation.
-/

variable {x y : Hy Cargo}

structure Anchored (d : Deck) (r : Scale) (j : ℕ) (x : Hy Cargo) : Prop where
  dial : x.1 - d.ξ ≲g[slotsGauge] β r
  rep : RepCost d.active j (β r) (x.2 - d.calm.2)
  budget : RepCost d.active j 1 x.2

abbrev output (K : ℝ) (x : Cargo) := curry (x.2.eval K)

include hd in
theorem anchored (hk : j < q) (h : d.Packed flag d.active j (β r) (x - d.calm)) :
    Anchored d r j x :=
  ⟨h.dial, h.rep, RepCost.of_diff h.rep (calm_cost hd hk) (β_tiny r).bound⟩

attribute [local irreducible] Doctrine.env Doctrine.denvξ

namespace Anchored

theorem lower (hx : Anchored d r j x) (le : k ≤ j) : Anchored d r k x :=
  ⟨hx.dial, hx.rep.lower le, hx.budget.lower le⟩

theorem small (hx : Anchored d r 1 x) :
    JB d.active 1 (β r) (output r.K x - d.u).uncurry := by
  have h := RepCost.diff_low (one_le_K r) hx.rep hx.budget
  change JB _ _ _ ((output r.K x).uncurry - _)
  simpa [output]

theorem low (hx : Anchored d r 1 x) :
    JB d.active 1 1 (output r.K x).uncurry := by
  simpa [output] using hx.budget.low (one_le_K r)

/-- Evaluation has a fast shift. In value it still has a gain,
even for the difference between two anchors. -/
theorem quiet (hx : Anchored d r 1 x) (hy : Anchored d r 1 y)
    (h : RepCost d.active 1 μ (x.2 - y.2)) :
    d.Quiet μ (output r.K x - output r.K y) ∧
    d.Quiet (β r * μ) (output r.K x - output r.K y - curry (x.2.g - y.2.g)) := by
  have hf {z : Hy Sp} := RepCost.diff_fast (x := z) (one_le_K r)
    (hx.budget.lower (Nat.zero_le _)) (hy.budget.lower (Nat.zero_le _))
    hy.rep.amp_rest (h.lower (Nat.zero_le _)) (c := β r * μ) (by ugrow [Kinv_β r]) .rfl
  constructor
  · left; intro z hz
    have hg := ((hf hz).to_jet (one_le_K r)).relax (b := μ) (by ugrow [β_tiny r])
    have hi := Budget.bound_base.mp (hg.add ((h.lower (Nat.zero_le _)).g z hz)).val
    change ‖((output r.K x).uncurry - (output r.K y).uncurry) z‖ ≲ μ
    simpa only [Rep.g, Prod.fst_sub, Pi.sub_apply, sub_add_cancel, output, uncurry_curry] using hi
  · left; intro z hz
    change ‖((output r.K x).uncurry - (output r.K y).uncurry - (curry (x.2.g - y.2.g)).uncurry) z‖ ≲ _
    simpa only [output, uncurry_curry] using (hf hz).value

variable [CableAPI]
include hd

theorem vicinity (hx : Anchored d r (j+2) x) (hk : j < q) :
    Vicinity d r d.active j (actual d r.K x) := by
  have hu := hx.lower (show 1 ≤ j+2 by omega)
  exact ⟨(((hd.cable.lip (base_small hd) hu.low (quiet_of_jb hu.small) hx.dial).lower
    (Nat.le_sub_one_of_lt (hk.trans_le hd.levels))).restrict (subset_univ _)), hx.rep⟩

theorem diff (hx : Anchored d r (j+2) x) (hy : Anchored d r (j+2) y)
    (h : RepCost d.active (j+2) μ (x.2 - y.2)) (hη : x.1 - y.1 ≲g[slotsGauge] μ) (hk : j < q) :
    Budgeted d.active j μ (actual d r.K x - actual d r.K y) := by
  have le : 1 ≤ j+2 := by omega
  have hu := hx.lower le
  have hv := hy.lower le
  exact ⟨(((hd.cable.lip hv.low hu.low (hu.quiet hv (h.lower le)).1 hη).lower
    (Nat.le_sub_one_of_lt (hk.trans_le hd.levels))).restrict (subset_univ _)), h⟩

private theorem merge {u v : State} {f : TenField}
    (hu : d.Senses (u-v-curry f)) (hf : d.Senses (curry f)) (η ζ) :
    (d.env η u - d.env ζ v - d.de d.u (u-v) (η-ζ)).uncurry +
      (d.de d.u (u-v-curry f) 0).uncurry =
    (d.env η u).uncurry - (d.env ζ v).uncurry - airSlope d (η-ζ, f) := by
  have hb : d.Senses d.u := fun x _ => by
    simpa using hd.cd_base (show 1 < q from lt_of_lt_of_le (by decide) hd.large) x
  have he := hd.cable.de_add hb hf hu (η-ζ) 0
  rw [add_zero, add_sub_cancel] at he
  rw [he, ← sub_sub, airSlope_eq hd hf]
  funext x
  exact sub_add_cancel _ _

theorem air_remainder (hx : Anchored d r 1 x) (hy : Anchored d r 1 y)
    (h : RepCost d.active 1 μ (x.2-y.2)) :
    JB univ (b-1) (β r * μ) (d.air r.K x - d.air r.K y -
      airSlope d (x.1-y.1, x.2.g-y.2.g)) := by
  have hs : Ev (d.Senses (curry (x.2.g-y.2.g))) :=
    senses_of_jb (by simpa using h.g)
  have ht : Ev (d.Senses (output r.K x - output r.K y - curry (x.2.g-y.2.g))) :=
    filter_all _i => fun z hz =>
      (((¡(senses_of_jb hx.low)) z hz).sub ((¡(senses_of_jb hy.low)) z hz)).sub ((¡hs) z hz)
  have quiet := hx.quiet hy h
  have e := hd.cable.secant (base_small hd) (β_tiny r).bound hy.small hx.small quiet.1 y.1 x.1
  have f := hd.cable.de_jb (base_small hd) ht quiet.2 (η := 0) dial_valid.zero
  exact (e.add f).congr (filter_all _i => merge hd ¡ht ¡hs _ _)

end Anchored

/-! ## Estimates for Picard -/

variable [CableAPI]
include hd

theorem collar_air {z} (hz : z ∈ d.collar) (K) (x : Cargo) :
    d.air K x z = dryAir d z := by
  have hm : sp z ∈ cube := mem_cube.mpr (Walk.narrow hd.radius hz.1.1).le
  exact (hd.cable.env_collar _ _ hm (.inr hz.2)).trans
    (hd.cable.env_collar _ _ hm (.inr hz.2)).symm

theorem vicinity_collar (h : RepCost d.collar (j+2) (β r) (x.2-d.calm.2)) :
    Vicinity d r d.collar j (actual d r.K x) :=
  ⟨JB.zero.eqOn hd.open_collar (.of_forall fun hz =>
    (sub_eq_zero.mpr (collar_air hd hz _ _)).symm), h⟩

theorem diff_collar (r : Scale) (h : RepCost d.collar (j+2) μ (x.2-y.2)) :
    Budgeted d.collar j μ (actual d r.K x - actual d r.K y) :=
  ⟨JB.zero.eqOn hd.open_collar (.of_forall fun hz =>
    (sub_eq_zero.mpr (hd.local_air hz _ _ _)).symm), h⟩

theorem vicinity (ha : d.Boxed A) (hj : j + 2 < q)
    (hx : d.Packed flag A (j+2) (β r) (x-d.calm)) :
    Vicinity d r A j (actual d r.K x) := by
  rcases ha with rfl|rfl
  · exact (anchored hd hj hx).vicinity hd (by omega)
  · exact vicinity_collar hd hx.rep

variable [ClipAPI] [Reduced.ReducedAPI]

theorem gain (ha : d.Boxed A) (hj : j + 2 < q)
    (hx : d.Packed flag A (j+2) (β r) (x-d.calm))
    (hy : d.Packed flag A (j+2) (β r) (y-d.calm))
    (h : d.Packed flag A (j+2) μ (x-y)) :
    Cost A j (β r * μ) (d.system (rig d) (x-y) - (d.bill r.K x - d.bill r.K y)) := by
  refine (ledger hd ha hj (r := r)).linear (a := μ) (v := x-y)
    (x := actual d r.K x) (y := actual d r.K y)
    (vicinity hd ha hj hx) (vicinity hd ha hj hy)
    ?_ (twice_of_cost h.rep) ⟨?_, ?_⟩
  · rcases ha with rfl|rfl
    · exact (anchored hd hj hx).diff hd (anchored hd hj hy) h.rep h.dial (by omega)
    · exact diff_collar hd r h.rep
  · rcases ha with rfl|rfl
    · have le : 1 ≤ j+2 := by omega
      have e := ((anchored hd hj hx).lower le).air_remainder hd
        ((anchored hd hj hy).lower le) (h.rep.lower le)
      have l := hd.levels
      exact (e.lower (by omega)).restrict (subset_univ _)
    · refine JB.zero.eqOn hd.open_collar (.of_forall fun [_] {z} hz => ?_)
      change 0 = d.air r.K x z - d.air r.K y z - airSlope d _ z
      rw [hd.local_air hz _ x y, airSlope_collar hz, sub_zero, sub_self]
  · change RepCost _ _ _ (x.2-y.2-(x.2-y.2))
    simp only [sub_self]
    exact RepCost.zero

theorem improves : d.Improves (rig d) r q := by
  intro x y j A flag μ ha hj small hx hy
  have room : j + 2 < j + loss := Nat.add_lt_add_left (by decide) _
  have hx' : d.Packed flag A (j+loss) (β r) (x+y-d.calm) := by
    simpa only [add_sub_right_comm] using hx.add (hy.mono small)
  have hy' : d.Packed flag A (j+loss) μ (x+y-x) := by simpa using hy
  have h := gain hd ha (room.trans_le hj) (hx'.lower room.le) (hx.lower room.le) (hy'.lower room.le)
  simp only [add_sub_cancel_left] at h
  exact h.jb

end Knot

variable {s t : Hy Defect}

theorem Through.add (hs : d.Through A j a s) (ht : d.Through A j a t) :
    d.Through A j a (s+t) :=
  ⟨hs.del.add ht.del, hs.eik.add ht.eik⟩

theorem Through.restrict (hs : d.Through A j a s) {U} (h : U ⊆ A) :
    d.Through U j a s :=
  ⟨hs.del.restrict (padded_mono h), hs.eik.restrict (fun _ hz => ⟨h hz.1, hz.2⟩)⟩

theorem Knot.Cost.through (h : Knot.Cost A j a s) : d.Through A j a s :=
  ⟨h.jb.1, h.jb.2.restrict (fun _ hz => hz.1)⟩

theorem F_restore [ClipAPI] [Reduced.ReducedAPI] (ξ : Dial) (u : State)
    {z} (hs : Safe d.γ (u.uncurry z)) :
    (d.F ξ u).uncurry z =
      (Reduced.qform.form 1).resid ((d.env ξ u).uncurry z, WJ.j2 u.uncurry z) := by
  rw [Reduced.qform_one]
  refine Eq.trans ?_ ((ClipAPI.resid_eq (z := ((d.env ξ u).uncurry z, WJ.j2 u.uncurry z)) hs).eq_of_nhds)
  rw [← uncurry_j2]
  rfl

theorem calm_eval (d : Deck) (K) : d.calm.2.eval K = d.u.uncurry := by
  change _ + K⁻¹ • (0 : TenField) = _
  rw [smul_zero, add_zero]
  rfl

namespace Knot

variable [ClipAPI] [Reduced.ReducedAPI] (hd : d.Firm q b)
include hd

theorem calm_clear (K) : d.Clear (d.bill K d.calm) := by
  constructor
  · intro z hz
    have he : jFast d.calm.2.amp z = 0 := reads_jFast.zero z
    rw [bill_del, he, QForm.del_no_amp, air, calm_eval, curry_uncurry]
    have hz' : z.1 ∈ d.active := hz
    exact (F_restore d.ξ d.u (hd.safe _ (subset_closure hz'))).symm.trans (hd.equation hz')
  · intro z hz
    rw [bill_eik]
    exact (hd.rays.rays _ (subset_closure hz.1) (hz.2.trans (by norm_num))).null

theorem calm_through (ha : A ⊆ d.active) (K : Hy ℝ) :
    d.Through A j a (d.bill K d.calm) :=
  Through.restrict (s := d.bill K d.calm)
    ⟨JB.zero.eqOn (padded_open hd.open_active) (.of_forall fun h => (calm_clear hd K).1.symm h),
     JB.zero.eqOn hd.open_core (.of_forall fun h => (calm_clear hd K).2.symm h)⟩ ha

/-! ## Stability with respect to the errors of normalization and of editing -/

attribute [local irreducible] Doctrine.env

variable [CableAPI] {x y x' y' : Hy Cargo} {r : Scale} {δ : Hy ℝ}

/-- Retaining the accuracy of a variation on the collar in spite of a
small change in each operand. `a` measures absolute errors and `a*δ`
the errors in the variation. -/
theorem collar_change (hj : j+2 < q) (ha : a ≲ β r)
    (hx : RepCost d.collar (j+2) (β r) (x.2-d.calm.2))
    (hy : RepCost d.collar (j+2) (β r) (y.2-d.calm.2))
    (h : RepCost d.collar (j+2) δ (x.2-y.2))
    (hxx : RepCost d.collar (j+2) a (x'.2-x.2))
    (hyy : RepCost d.collar (j+2) a (y'.2-y.2))
    (hm : RepCost d.collar (j+2) (δ*a) (x'.2-y'.2-(x.2-y.2)))
    (he : d.Through d.collar j (δ*a) (d.bill r.K x - d.bill r.K y)) :
    d.Through d.collar j (δ*a) (d.bill r.K x' - d.bill r.K y') := by
  have lx := vicinity_collar hd hx
  have ly := vicinity_collar hd hy
  have xx := diff_collar hd r hxx
  have yy := diff_collar hd r hyy
  have m : Budgeted d.collar j (a*δ) (actual d r.K x' - actual d r.K y' -
      (actual d r.K x - actual d r.K y)) := by
    refine ⟨JB.zero.eqOn hd.open_collar ?_, hm.mono (by ugrow [])⟩
    apply Ev.of_forall
    intro _ z hz
    change 0 = d.air r.K x' z - d.air r.K y' z - (d.air r.K x z - d.air r.K y z)
    simp only [collar_air hd hz, sub_self]
  have hm' : d.Through d.collar j (a*δ)
      (d.bill r.K x' - d.bill r.K y' - (d.bill r.K x - d.bill r.K y)) := by
    have t := (ledger hd (.inr rfl) hj).mixed lx ly (lx.of_diff xx ha)
      (ly.of_diff yy ha) (diff_collar hd r h) xx yy m
    exact Cost.through t
  simpa only [sub_add_cancel] using (hm'.mono (by ugrow [])).add he

/-- Accuracy is retained if we change environment as induced by
a small error in evaluation, e.g., after a high-order correction. -/
theorem transfer_fee (hj : j + 2 < q) (ha : a ≲ β r)
    (hx : Anchored d r (j+2) x) (he : d.Through d.active j a (d.bill r.K x))
    {u : Hy State}
    (hu : JB d.active 1 a (u.uncurry - x.2.eval r.K)) :
    d.Through d.active j a (d.mark r.K x.1 u x.2).2.1 := by
  have hv := (hx.lower (show 1 ≤ j+2 by omega)).low
  have hh : JB d.active 1 a (u.uncurry - (output r.K x).uncurry) := by simpa [output]
  have k : JB d.active 1 1 u.uncurry := by
    simpa only [sub_add_cancel] using (hh.mono (ha.trans (β_tiny _).bound)).add hv
  let z : Hy Operand := ((d.env x.1 u).uncurry, x.2)
  have hb : Budgeted d.active j a (z - actual d r.K x) := by
    have dials : x.1 - x.1 ≲g[slotsGauge] a := by simpa only [sub_self] using dial_valid.zero
    have h := hd.cable.lip hv k (quiet_of_jb hh) dials
    have room := hd.levels
    refine ⟨(h.lower (by omega)).restrict (subset_univ _), ?_⟩
    change RepCost _ _ _ (x.2-x.2)
    simp only [sub_self]
    exact RepCost.zero
  have lx := hx.vicinity hd (by omega)
  have h := (ledger hd (.inl rfl) hj).lip (lx.of_diff hb ha) lx hb
  have ht : d.Through d.active j a ((d.mark r.K x.1 u x.2).2.1 - d.bill r.K x) :=
    h.through
  simpa only [sub_add_cancel] using ht.add he

end Knot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Deck

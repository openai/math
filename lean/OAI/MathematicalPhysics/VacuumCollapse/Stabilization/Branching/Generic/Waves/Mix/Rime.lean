module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Mix.Kiln
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Model
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Mix

open scoped Names

open_stabilization_methods

/-!
# Certifying the mixed probe

Cd3, Cf, Hj2. From `Kiln` mixed solver output through both signs.
Real projections and slices (including variations) give us
wave-equation certificates.

`Hall`: Region with a closed mixing site and phases suitable there.
`Pairing`: Analysis through both signs of mixing.
* Slice residuals are small by projection and differentiation.
* The outputs themselves and quadratic terms of first jets fade
  against smooth tests by nonstationary phase.
* Throughout: off the site use disjoint support or silence at red line.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves

open Set Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ EAlg.Reduced Test SmoothBranching.CVec SmoothBranching.Generic.Waves.Focus
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed WaveFast

sb_fix_matrix

local notation "X" => V 4
local notation "H" => Ten ℂ
local notation "G" => Ten ℝ

open Branching.Stab SmoothBranching.Stab
variable {θ : Turf} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Plucking a tune -/

def knob (f : E × X → F) (x : X) :=
  fderiv ℝ (fun s => f (s, x)) 0

def pluck (f : E × X → F) (a : ℝ × E) (x) :=
  a.1 • f (0, x) + knob f x a.2

lemma pluck_base (f : E × X → F) :
    pluck f (1, 0) = fun x => f (0, x) := by
  funext x; simp [pluck]

lemma pluck_aim (f : E × X → F) (e) :
    pluck f (0, e) = fun x => knob f x e := by
  funext x; simp [pluck]

lemma Rings.pluck {t} {L : E ≃L[ℝ] E} {f : E × X → F} (h : Rings t L f) (a x) :
    pluck f a (x+t) = pluck f (a.1, L a.2) x := by
  rw [Mix.pluck, h 0 x, map_zero, knob]
  rw [show (fun s => f (s, x+t)) = (fun s => f (s, x)) ∘ L from funext fun _ => h _ _,
    L.comp_right_fderiv, map_zero]
  rfl

lemma pluck_zero {f : E × X → F} {x} (h : ∀ s, f (s, x) = 0) (a) :
    pluck f a x = 0 := by
  simp only [pluck, knob, h]; simp

lemma knob_eq {f : E × X → F} {x} (h : DifferentiableAt ℝ f (0, x)) (e) :
    knob f x e = fderiv ℝ f (0, x) (e, 0) :=
  DFunLike.congr_fun (h.hasFDerivAt.comp (f := fun s => (s, x)) _
    ((hasFDerivAt_id ..).prodMk
    (hasFDerivAt_const ..))).fderiv _

section
variable {b : Budget} {A : Hy ℝ} {x : Hy X}

lemma base_all {f : Hy (E × X → F)} (h : AllJetAt b A f (0, x)) :
    AllJetAt b A (fun y => f (0, y)) x :=
  h.comp_centered (f := fun y => (0, y))
    (.prodMk (AllJetAt.const (x := _) (by simp; ugrow [] : ‖(0:E)-0‖ ≲[b] 1)) (center x))

lemma pluck_all {f : Hy (E × X → F)} (h : AllJetAt b A f (0, x)) (a : Hy (ℝ × E)) :
    AllJetAt b (A * ‖a‖) (pluck f a) x := by
  have q := AllJetAt.const (x := x) (c := a) (b := b) (A := ‖a‖) (by ugrow [])
  have r := q.fst.smul (base_all h)
  refine (r.mono (.of_ev_eq (.of_forall (mul_comm ..)))).add
    (((base_all h.fderiv).clm_apply (q.snd.prodMk .zero)).congr ?_)
  filter_upwards [(h 1).cd] with _ h
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (h.eventually (by decide))]
    with y hy using knob_eq (hy.differentiableAt (by decide)) _

lemma pluck_jet {f : Hy (E × X → F)} (h : AllJetAt poly 1 f (0, x)) {a : Hy (ℝ × E)}
    (ha : ‖a‖ ≲[poly] 1) :
    AllJetAt poly 1 (pluck f a) x :=
  (pluck_all h a).mono (by simpa only [one_mul])

end

lemma pluck_demod [UIdx] (f : Tune E) (φ : X → ℝ) (a : ℝ × E) :
    pluck (demod (φ ∘ Prod.snd) f) a = demod φ (pluck f a) := by
  funext x
  rw [demod, pluck, pluck, smul_add, smul_comm (untone _) a.1]
  change _ + (fderiv ℝ (untone (φ x) • fun s => f (s, x)) 0) _ = _
  rw [fderiv_const_smul_field]
  rfl

lemma pluck_amp {f : Hy (Tune E)} {x : Hy X} {φ : X → ℝ}
    (h : AllJetAt .base 1 (demod (φ ∘ Prod.snd) f) (0, x)) (a : Hy (ℝ × E)) :
    AllJetAt .base ‖a‖ (demod φ (pluck f a)) x := by
  simpa only [pluck_demod, one_mul] using pluck_all h a

/-! ## Both signs, both colors -/

def tint (α : ℂ) : H →L[ℝ] G :=
  fanout (Complex.reCLM.comp ((ContinuousLinearMap.lsmul ℝ ℂ) α))

def glaze (α β : ℂ) : H × H →L[ℝ] G :=
  (2⁻¹:ℝ) • (tint (α * β)).coprod (tint (α * star β))

lemma tint_val (α u) : tint α u = reV (α • u) := rfl

lemma glaze_val (α β u v) :
    glaze α β (u, v) = (2⁻¹:ℝ) • (tint (α * β) u + tint (α * star β) v) := rfl

section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B) (b : B →L[ℝ] B →L[ℝ] G)

lemma tint_zip (α β : ℂ) (u v) :
    tint (α * β) (zipper L b u v) =
      b (L (α • u)) (L (β • v)) - b (sine L (α • u)) (sine L (β • v)) := by
  rw [tint_val, ← smul_smul, ← zipper.smul_right, ← zipper.smul_left, zipper.re]

lemma glaze_zip (α β : ℂ) (u v w)
    (hr : L w = L v) (hi : sine L w = -sine L v) :
    glaze α β (zipper L b u v, zipper L b u w) = b (L (α • u)) (L (β • v)) := by
  have r : L (star β • w) = L (β • v) := by simp [mul_port, hr, hi]
  have i : sine L (star β • w) = -sine L (β • v) := by simp [mul_sine, hr, hi]; abel

  rw [glaze_val, tint_zip, tint_zip, r, i, map_neg, sub_neg_eq_add, ← add_assoc]
  rw [add_right_comm, sub_add_cancel, ← two_smul ℝ, inv_smul_smul₀ (by norm_num)]

def zipperMap [FiniteDimensional ℝ A] : A →L[ℝ] A →L[ℝ] H :=
  LinearMap.toContinuousLinearMap <| LinearMap.toContinuousLinearMap.toLinearMap.comp <|
    LinearMap.mk₂ ℝ (zipper L b)
      (fun _ _ _ => zipper.add_left ..)
      (by intros; rw [← Complex.coe_smul, zipper.smul_left, Complex.coe_smul])
      (fun _ _ _ => zipper.add_right ..)
      (by intros; rw [← Complex.coe_smul, zipper.smul_right, Complex.coe_smul])

end

lemma sine_mirror (v) : sine port (mirror v) = -sine port v := by
  rw [sine_port, sine_port]; rfl

lemma sine_mirror₁ (v) :
    sine (port₁ port) (port₁ mirror v) = -sine (port₁ port) v :=
  Prod.ext (sine_mirror _) (funext fun _ => sine_mirror _)

lemma sine_mirror₂ (v) :
    sine (port₂ port) (port₂ mirror v) = -sine (port₂ port) v :=
  Prod.ext (sine_mirror₁ _) (funext fun _ => funext fun _ => sine_mirror _)

def runR (z : State) : Jet2 G →L[ℝ] G :=
  LC.residL _ _ (form.lin z)

lemma tint_run (z α v) :
    tint α (run z v) = runR z (port₂ (tint α) v) :=
  resid_window _ _ _

section
variable {m n : X → H} {x} (hm : ContDiffAt ℝ 2 m x) (hn : ContDiffAt ℝ 2 n x)
include hm hn

lemma glaze_run (z α β) :
    glaze α β (run z (j2 m x), run z (j2 n x)) =
      runR z (j2 (fun y => glaze α β (m y, n y)) x) := by
  rw [glaze_val, tint_run, tint_run]
  let L := tint (α * β)
  let R := tint (α * star β)
  change _ = runR z (j2 ((2⁻¹ : ℝ) • (L ∘ m + R ∘ n)) x)
  rw [j2_smul, j2_add (L.contDiff.contDiffAt.comp x hm) (R.contDiff.contDiffAt.comp x hn),
    j2_linear _ hm, j2_linear _ hn, map_smul, map_add]
  rfl

lemma glaze_bill (z α β) :
    glaze α β (bill z (j2 m x) (j2 n x), bill z (j2 m x) (j2 (mirror ∘ n) x)) =
      Test.H z (j2 (tint α ∘ m) x) (j2 (tint β ∘ n) x) := by
  rw [j2_linear _ hn, j2_linear _ hm, j2_linear _ hn]
  change glaze α β (zipper (port₂ port) (Test.H z) (j2 m x) (j2 n x),
    zipper (port₂ port) (Test.H z) (j2 m x) (port₂ mirror (j2 n x))) = _
  rw [glaze_zip (port₂ port) (Test.H z) α β (j2 m x) (j2 n x) (port₂ mirror (j2 n x)) rfl
    (sine_mirror₂ _)]
  rfl

end

lemma tax_one [ReducedAPI] : tax 1 = Test.H := by
  funext z
  rw [tax, qform_one]
  have e : zoom 1 z = z := Prod.ext rfl (by change scaleJ 1 z.2 = _; simp [scaleJ])
  simp only [e]
  rfl

lemma h_cd [ReducedAPI] {z} (h : Good (readU z)) : ContDiffAt ℝ ∞ Test.H z := by
  rw [← tax_one]
  exact (tax_cd h 1).comp z (contDiffAt_const.prodMk contDiffAt_id)

/-! ## Slicing the residual -/

def along (e : E) (x : X) (t : ℝ) := (t • e, x)

lemma along_zero (e : E) x : along e x 0 = (0, x) := by rw [along, zero_smul]

lemma along_lim (e : E) x : Tendsto (along e x) (𝓝 0) (𝓝 (0, x)) := by
  rw [← along_zero e x]
  exact (continuousAt_id.smul continuousAt_const).prodMk_nhds tendsto_const_nhds

lemma along_knob {f : E × X → F} {x} (h : DifferentiableAt ℝ f (0, x)) (e) :
    HasDerivAt (f ∘ along e x) (knob f x e) 0 := by
  rw [knob_eq h]
  refine HasFDerivAt.comp_hasDerivAt_of_eq _ h.hasFDerivAt ?_ (along_zero e x).symm
  simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const e).prodMk (hasDerivAt_const _ x)

lemma along_joint {f : E × X → G} {e x} {d : X → G}
    (h : ContDiffAt ℝ 3 f (0, x)) (hd : ∀ᶠ y in 𝓝 x, HasDerivAt (f ∘ along e y) (d y) 0) :
    HasDerivAt (joint f ∘ along e x) (j2 d x) 0 := by
  let u := bend (f ∘ ray e)
  have g : Wedge.delta u =ᶠ[𝓝 x] d :=
    hd.mono fun _ hy => hy.deriv
  rw [← jet_eq g]
  refine First.dj2 (f := u) ?_
  exact ContDiffAt.comp _ (by rw [origin]; exact h) (ray_cd e).contDiffAt

abbrev ink (α : ℂ) (f : Tune E) (a : ℝ × E) :=
  tint α ∘ pluck f a

abbrev enamel (α β : ℂ) (m n : Tune E) (a : ℝ × E) :=
  fun y => glaze α β (pluck m a y, pluck n a y)

abbrev coat (α β : ℂ) (m n : Tune E) :=
  fun p => glaze α β (m p, n p)

lemma enamel_base (α β) (m n : Tune E) :
    enamel α β m n (1, 0) = fun x => coat α β m n (0, x) := by
  unfold enamel
  rw [pluck_base, pluck_base]

lemma along_tint {f : Tune E} {x} (h : ContDiffAt ℝ 3 f (0, x)) (α e) :
    HasDerivAt (joint (tint α ∘ f) ∘ along e x) (j2 (ink α f (0, e)) x) 0 := by
  refine along_joint ((tint α).contDiff.contDiffAt.comp _ h) ?_
  rw [ink, pluck_aim]
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (h.eventually (by decide))]
    with y hy
  exact (tint α).hasFDerivAt.comp_hasDerivAt _ (along_knob (hy.differentiableAt (by decide)) _)

lemma along_coat {m n : Tune E} {x} (h : ContDiffAt ℝ 3 m (0, x)) (k : ContDiffAt ℝ 3 n (0, x)) (α β e) :
    HasDerivAt (joint (coat α β m n) ∘ along e x) (j2 (enamel α β m n (0, e)) x) 0 := by
  refine along_joint ((glaze α β).contDiff.contDiffAt.comp _ (h.prodMk k)) ?_
  simp only [enamel, pluck_aim]
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    ((h.eventually (by decide)).and (k.eventually (by decide)))] with y hy

  exact (glaze α β).hasFDerivAt.comp_hasDerivAt _ ((along_knob
    (hy.1.differentiableAt (by decide)) _).prodMk (along_knob (hy.2.differentiableAt (by decide)) _))

def Cast.flip (c : Cast E) : Cast E :=
  ⟨c.φ, -c.ψ, c.z, c.f, mirror ∘ c.g⟩

abbrev duo (α β : ℂ) (c : Cast E) (m n : Tune E) :=
  coat α β (c.res m) (c.flip.res n)

structure Warm (c : Cast E) (m n : Tune E) (p : E × X) : Prop where
  f : ContDiffAt ℝ 3 c.f p
  g : ContDiffAt ℝ 3 c.g p
  m : ContDiffAt ℝ 3 m p
  n : ContDiffAt ℝ 3 n p

namespace Warm

variable {τ : Take θ} {c : Cast E} {m n : Tune E} {p : E × X}

lemma eventually (h : Warm c m n p) : ∀ᶠ q in 𝓝 p, Warm c m n q := by
  filter_upwards [h.f.eventually (by decide), h.g.eventually (by decide),
    h.m.eventually (by decide), h.n.eventually (by decide)]
    with y a b g k using ⟨a, b, g, k⟩

lemma glaze_res (h : Warm c m n p) (α β) :
    duo α β c m n p =
      runR (c.z p) (joint (coat α β m n) p) +
      Test.H (c.z p) (joint (tint α ∘ c.f) p) (joint (tint β ∘ c.g) p) := by
  rw [duo, coat, Cast.res, Cast.res, ← Prod.mk_add_mk, map_add]
  exact congrArg₂ (· + ·)
    (glaze_run ((slice_cd h.m).of_le (by decide)) ((slice_cd h.n).of_le (by decide)) (c.z p) α β)
    (glaze_bill ((slice_cd h.f).of_le (by decide)) ((slice_cd h.g).of_le (by decide)) (c.z p) α β)

variable {x : X} (h : Warm c m n (0, x)) {α β : ℂ} {F₁ F₂ U : Field}
  (hz : c.z (0, x) = state τ x)
  (hf : F₁.uncurry = ink α c.f (1, 0)) (hg : F₂.uncurry = ink β c.g (1, 0))
  (hu : U.uncurry = enamel α β m n (1, 0))

include h hz hf hg hu

lemma base :
    duo α β c m n (0, x) = residual τ U x + Test.bill τ F₁ F₂ x := by
  simp only [ink, enamel_base, pluck_base] at hf hg hu
  rw [glaze_res h, hz, Test.residual, Test.bill, hf, hg, hu]
  rfl

lemma aim [ReducedAPI] {o : Song θ} {e : E} {dF₁ dF₂ dU : Field}
    (good : Good (readU (state τ x)))
    (jz : HasDerivAt (c.z ∘ along e x) (dstate τ o x) 0)
    (jf : dF₁.uncurry = ink α c.f (0, e)) (jg : dF₂.uncurry = ink β c.g (0, e))
    (ju : dU.uncurry = enamel α β m n (0, e)) :
    HasDerivAt (duo α β c m n ∘ along e x)
      (dresidual τ o U dU x + dbill τ o F₁ F₂ dF₁ dF₂ x) 0 := by
  have z0 : (c.z ∘ along e x) 0 = state τ x := by rw [Function.comp_apply, along_zero, hz]
  have ll := ((lin_cd (z := Test.state τ x) good).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq _
    jz z0.symm
  have a := ((LC.residL _ _).hasFDerivAt.comp_hasDerivAt _ ll).clm_apply
    (along_coat h.m h.n α β e)

  have hh := ((h_cd good).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq _
    jz z0.symm
  have b := (hh.clm_apply (along_tint h.f α e)).clm_apply (along_tint h.g β e)
  simp only [Function.comp_apply, along_zero, hz, add_apply] at a b
  simp only [ink, enamel_base, pluck_base] at hf hg hu
  rw [dresidual, add_comm (Test.residual τ dU x)]
  simp only [Test.residual, dbill, Test.bill, hf, hg, hu, jf, jg, ju]
  refine (a.add b).congr_of_eventuallyEq ?_
  filter_upwards [(along_lim e x).eventually h.eventually] with t ht using ht.glaze_res α β

end Warm

lemma Fit.rawF {c : Hy (Cast E)} {p : Hy (E × X)} (h : Fit c p) :
    AllJetAt poly 1 c.f p := restore h.phase (h.left.mono_budget poly.base_le)

lemma Fit.rawG {c : Hy (Cast E)} {p : Hy (E × X)} (h : Fit c p) :
    AllJetAt poly 1 c.g p := restore h.pitch (h.right.mono_budget poly.base_le)

section
variable {c : Hy (Cast E)} {p : Hy (E × X)} {m n : Hy (Tune E)}
  (h : Right c m p) (j : Right c.flip n p)
include h j

lemma warm : Ev (Warm c m n p) := by
  filter_upwards [(h.rawF 3).cd, (h.rawG 3).cd, (h.tune 3).cd, (j.tune 3).cd]
    with _ a b d k using ⟨a, b, d, k⟩

lemma duo_quick (α β) : ∃ a : Hy ℝ, a ≺[poly] 1 ∧ AllJetAt poly a (duo α β c m n) p := by
  obtain ⟨a, t, p⟩ := h.quick
  obtain ⟨b, u, q⟩ := j.quick
  exact ⟨|a|+|b|, by ugrow [t, u], ((p.mono (by ugrow [])).prodMk (q.mono (by ugrow []))).map
    (glaze α β)⟩

end

omit [NormedSpace ℝ F] in
lemma zero_close {v : Hy F} (e : Ev (v = 0)) : Close v 0 := by
  have t : Ev (‖v - 0‖ = 0) := e.mono fun h => by rw [h, sub_self, norm_zero]
  unfold Close
  ugrow [t]

lemma quick_close {f : Hy (E → F)} {x : Hy E} {a : Hy ℝ}
    (j : AllJetAt poly a f x) (t : a ≺[poly] 1)
    {v : Hy F} (e : Ev (f x = v)) : Close v 0 := by
  have p : Ev (‖f x‖ = ‖v - 0‖) := e.mono fun h => by rw [h, sub_zero]
  unfold Close
  ugrow [p, j.val, t]

/-! ## Quadratic weak terms -/

local notation "J" => Jet1 G

lemma pd_amp {x : Hy X} {f : Hy (X → H)} {φ : X → ℝ} {a : Hy ℝ}
    (h : AllJetAt .base a (demod φ f) x) (g : AllJetAt .base 1 φ x) (i : Fin 4) :
    AllJetAt .base (K * a) (demod φ (pd i f)) x := by
  have k : ‖iK‖ ≲[.base] K := by simp [iK]; ugrow []
  have t := AllJetAt.bilinear (ContinuousLinearMap.lsmul ℝ ℂ) (.const k) ((g.pd i).smul h)
  simp only [one_mul] at t
  refine (((h.pd i).mono (by ugrow [oneK (b := .base)])).add t).congr ?_
  filter_upwards [cd_ev h 1, cd_ev g 1] with _ h g
  filter_upwards [h, g] with y u v
  have e := pd_modulate (v.differentiableAt (by decide)) (u.differentiableAt (by decide)) i
  rw [modulate_demod] at e
  rw [demod, e, smul_smul, untone_mul_tone, one_smul]
  rfl

lemma j1_amp {x : Hy X} {f : Hy (X → H)} {φ : X → ℝ} {a : Hy ℝ}
    (h : AllJetAt .base a (demod φ f) x) (g : AllJetAt .base 1 φ x) :
    AllJetAt .base (K * a) (demod φ (j1 f)) x :=
  (h.mono (by ugrow [oneK (b := .base)])).prodMk (.pi (pd_amp h g))

section
variable (b : J →L[ℝ] J →L[ℝ] G)

def tie (f g : X → H) : X → H :=
  fun x => zipper (port₁ port) b (j1 f x) (j1 g x)

lemma tie_amp {x : Hy X} {f g : Hy (X → H)} {φ ψ : X → ℝ} {a d : Hy ℝ}
    (p : AllJetAt .base 1 φ x) (q : AllJetAt .base 1 ψ x)
    (h : AllJetAt .base a (demod φ f) x) (k : AllJetAt .base d (demod ψ g) x) :
    AllJetAt .base ((K*a)*(K*d)) (demod (φ+ψ) (tie b f g)) x := by
  refine ((j1_amp h p).bilinear (zipperMap (port₁ port) b) (j1_amp k q)).congr ?_
  refine .of_forall fun {_} => Eventually.of_forall fun y => ?_
  change _ = zipper _ _ (_ • _) (_ • _)
  rw [zipper.smul_left, zipper.smul_right, smul_smul, demod, tie, Pi.add_apply,
    ← tone_neg, ← tone_neg, ← tone_neg, ← tone_add, neg_add]

lemma tie_zero {f g : X → H} {x} (h : f =ᶠ[𝓝 x] 0 ∨ g =ᶠ[𝓝 x] 0) :
    tie b f g x = 0 := by
  change zipperMap _ _ (j1 f x) (j1 g x) = 0
  rcases h with h|h
  · rw [show j1 f x = 0 from congrArg Prod.fst (jet_zero h), map_zero]; rfl
  · rw [show j1 g x = 0 from congrArg Prod.fst (jet_zero h), map_zero]

lemma glaze_tie {f g : X → H} {x}
    (h : DifferentiableAt ℝ f x) (k : DifferentiableAt ℝ g x) (α β) :
    glaze α β (tie b f g x, tie b f (mirror ∘ g) x) =
      b (j1 (tint α ∘ f) x) (j1 (tint β ∘ g) x) := by
  rw [tie, tie, j1_linear _ k, j1_linear _ h, j1_linear _ k]
  exact glaze_zip (port₁ port) b α β (j1 f x) (j1 g x) (port₁ mirror (j1 g x)) rfl
    (sine_mirror₁ _)

end

/-! ## Geometry interface -/

structure Hall (θ : Turf) where
  s : Show θ
  M : Wedge.Mold
  S : Set X
  φ : X → ℝ
  ψ : X → ℝ

variable (r : Hall θ)
abbrev Hall.t : X := tx r.s.P 0
abbrev Hall.U := r.M.cap 1 ∩ r.S
abbrev Hall.τ := r.s.toTake

abbrev Hall.D : Set X := {x | Bright r.τ r.M x}

structure Room : Prop where
  valid : θ.Valid
  built : r.M.Built r.s.ref
  tip (x : X) : sp x = (r.s.site.shell.red (x 0)).1 → x = r.τ.tip.tip (x 0)
  openD : IsOpen r.D
  move (x : Hy X) : Ev (x ∈ r.M.cap 1) → ∃ k : Hy ℤ, Here r.M (x + k • r.t)

structure StageSet : Prop extends Room r where
  closed : IsClosed r.S
  sub : r.U ⊆ r.D
  left {x} : x ∈ r.U → ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r.φ y
  right {x} : x ∈ r.U → ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r.ψ y

structure Roll (E : Type) where
  z : E × X → State
  f : Tune E
  g : Tune E

def Hall.cast (v : Roll E) : Cast E :=
  ⟨r.φ ∘ Prod.snd, r.ψ ∘ Prod.snd, v.z, v.f, v.g⟩

def quiet (f : Tune E) (x) := ∀ᶠ y in 𝓝 x, ∀ s, f (s, y) = 0

structure Staged (v : Hy (Roll E)) : Prop extends StageSet r where
  base : Ev (∀ x, v.z (0, x) = Test.state r.τ x)
  separate : Ev (∀ x ∈ r.D, x ∉ r.S → quiet v.f x ∨ quiet v.g x)

structure Pairing (v : Hy (Roll E)) (L : E ≃L[ℝ] E) (m n : Hy (Tune E)) : Prop extends Staged r v where
  pos : Fired r.t L r.U r.S (r.cast v) m
  neg : Fired r.t L r.U r.S (r.cast v).flip n

variable {r} {v : Hy (Roll E)} {L : E ≃L[ℝ] E} {m n : Hy (Tune E)}

theorem pair [ReducedAPI] (s : Staged r v) (echo : Ev (Echoes r.t L (r.cast v)))
    (site : ∀ x, x+r.t ∈ r.S ↔ x ∈ r.S)
    (fit : ∀ x : Hy X, On r.U x → Fit (r.cast v) (0, x) ∧ Fit (r.cast v).flip (0, x)) :
    ∃ m n, Pairing r v L m n := by
  have d : Ev (∀ x ∈ r.D, x ∉ r.S → ∀ e, Apart (r.cast v) e x ∧ Apart (r.cast v).flip e x) := by
    filter_upwards [s.separate] with _ a x h k e
    rcases a x h k with t|t

    · exact ⟨.inl (t.mono fun _ j => j e), .inl (t.mono fun _ j => j e)⟩
    · exact ⟨.inr (t.mono fun _ j => j e), .inr (t.mono fun _ j =>
        (congrArg mirror (j e)).trans (map_zero _))⟩
  have re : Ev (Echoes r.t L (r.cast v).flip) := by
    filter_upwards [echo] with _ j
    exact ⟨j.z, j.φ, fun e x => congrArg Neg.neg (j.ψ e x), j.f,
      fun e x => congrArg mirror (j.g e x)⟩
  obtain ⟨m, hm⟩ := solve echo site s.openD s.sub
    (d.mono fun a x h k e => (a x h k e).1) (fun x h => (fit x h).1)
  obtain ⟨n, hn⟩ := solve re site s.openD s.sub
    (d.mono fun a x h k e => (a x h k e).2) (fun x h => (fit x h).2)
  exact ⟨m, n, s, hm, hn⟩

/-! ## Going weak -/

structure Pitch (r : Hall θ) (φ : X → ℝ) : Prop where
  cd {x} : x ∈ r.U → ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y
  grad {x} : x ∈ r.U → grad φ x ≠ 0

lemma Live.grad {d : Cast E} {x} (h : Live (d.bake (0, x)))
    (hp : ContDiffAt ℝ 2 d.φ (0, x)) (hq : ContDiffAt ℝ 2 d.ψ (0, x)) :
    SmoothBranching.grad (fun y => d.χ (0, y)) x ≠ 0 := by
  have e : jCov (fun y => d.χ (0, y)) x = skew (d.bake (0, x)) :=
    jCov_add (slice_cd hp) (slice_cd hq)
  intro z
  apply h.ne
  rw [denom, ← e, show (jCov _ _).1 = 0 from z, symb_bil]
  simp [bil]

lemma Heat.grad {c : Hy (Cast E)} {x} (h : Heat c (0, x)) :
    Ev (SmoothBranching.grad (fun y => c.χ (0, y)) x ≠ 0) := by
  filter_upwards [h.eventuallyLive, (h.phase 2).cd, (h.pitch 2).cd]
    with _ l p q using l.self_of_nhds.grad p q

lemma on_const {U : Set X} {x} (hx : x ∈ U) : On U x :=
  ⟨.of_forall hx, by ugrow []⟩

lemma Pairing.pitch (h : Pairing r v L m n) : Pitch r (r.φ + r.ψ) where
  cd hx := ((h.left hx).and (h.right hx)).mono fun _ j => j.1.add j.2
  grad hx := ev_const.mp (h.pos.right _ (on_const hx)).grad

lemma Pairing.pitch' (h : Pairing r v L m n) : Pitch r (r.φ + -r.ψ) where
  cd hx := ((h.left hx).and (h.right hx)).mono fun _ j => j.1.add j.2.neg
  grad hx := ev_const.mp (h.neg.right _ (on_const hx)).grad

lemma on_of {x : Hy X} (p : Here r.M x) (q : Ev (x ∈ r.S)) : On r.U x :=
  ⟨p.1.and q, p.2⟩

lemma Room.area (h : Room r) {x} (hx : x ∈ r.D) :
    ∃ W ∈ 𝓝 x, ∀ z : Hy X, Ev (z ∈ W) → On r.D z := by
  let C := |x 0|+1
  have k : ∀ᶠ y in 𝓝 x, |y 0| < C := (continuous_apply 0).abs.continuousAt.eventually
    (gt_mem_nhds (lt_add_one _))
  refine ⟨_, inter_mem (h.openD.mem_nhds hx) k, fun _ e => ⟨e.mono fun a => a.1, C, by unfold C; positivity,
    e.mono fun a => ?_⟩⟩
  rw [abs_one, mul_one]; exact le_of_lt a.2

lemma Room.transfer (h : Room r) {f g : Hy (X → F)}
    (e : ∀ z : Hy X, On r.D z → Ev (g z = f z))
    {x} (hx : x ∈ r.D) (q : Fades f x) : Fades g x := by
  obtain ⟨W, w, t⟩ := h.area hx
  exact q.congr w (ev_forall.mpr fun z => ev_imp.mpr fun k => e z (t z k))

lemma StageSet.fades [FadesAPI] (s : StageSet r) {f : Hy (X → H)} {φ : X → ℝ}
    (p : Pitch r φ) {A : Hy ℝ} (a : A ≲[poly] 1)
    (off : Ev (∀ x ∈ r.D, x ∉ r.S → f x = 0))
    (amp : ∀ z : Hy X, On r.U z → AllJetAt .base A (demod φ f) z)
    {x} (hx : x ∈ r.D) : Fades f x := by
  have empty : IsOpen (r.D \ r.S) := s.openD.sdiff s.closed
  by_cases h : x ∈ r.S
  · have t : x ∈ r.U := ⟨hx.1, h⟩
    refine FadesAPI.nonstationary (p.cd t) (p.grad t) a ?_
    obtain ⟨W, w, j⟩ := s.area hx
    filter_upwards [eventually_eventually_nhds.mpr w] with y hy z n
    have b := j z (n.ev hy)
    by_cases k : Ev (z ∈ r.S)
    · exact amp z (on_of ⟨b.1.mono (fun d => d.1), b.2⟩ k)
    refine AllJetAt.zero.congr ?_
    filter_upwards [off, b.1, ev_not.mpr k] with _ a d k
    filter_upwards [empty.mem_nhds (show z ∈ r.D \ r.S from ⟨d, k⟩)] with q e
    rw [demod, a q e.1 e.2, smul_zero]
  · exact (Fades.zero x).congr (empty.mem_nhds ⟨hx, h⟩)
      (off.mono fun a _ e => a _ e.1 e.2)

lemma null_map {f : X → E} {x} (h : f =ᶠ[𝓝 x] 0) (T : E →L[ℝ] F) :
    T ∘ f =ᶠ[𝓝 x] 0 :=
  h.mono fun _ a => (congrArg T a).trans (map_zero T)

section
variable {φ ψ : X → ℝ} {f g : Hy (X → H)}

structure Knots (r : Hall θ) (φ ψ : X → ℝ) (f g : Hy (X → H)) : Prop where
  left : ∀ z : Hy X, On r.U z → AllJetAt .base 1 φ z
  right : ∀ z : Hy X, On r.U z → AllJetAt .base 1 ψ z
  west : ∃ A : Hy ℝ, A ≲[poly] 1 ∧
    ∀ z : Hy X, On r.U z → AllJetAt .base A (demod φ f) z
  east : ∃ A : Hy ℝ, A ≲[poly] 1 ∧
    ∀ z : Hy X, On r.U z → AllJetAt .base A (demod ψ g) z
  off : Ev (∀ x ∈ r.D, x ∉ r.S → f =ᶠ[𝓝 x] 0 ∨ g =ᶠ[𝓝 x] 0)

namespace Knots

variable (h : Knots r φ ψ f g)
include h

lemma mirror_right : Knots r φ (-ψ) f (mirror ∘ g) where
  left := h.left
  right z u := (h.right z u).neg
  west := h.west
  east := by
    obtain ⟨A, a, d⟩ := h.east
    refine ⟨A, a, fun z u => ?_⟩
    simp only [demod_mirror]
    exact (d z u).map mirror
  off := h.off.mono fun k x a b => (k x a b).imp_right (null_map · mirror)

variable (b : J →L[ℝ] J →L[ℝ] G)

omit h in
private lemma diff {A : Hy ℝ} {z : Hy X}
    (p : AllJetAt .base 1 φ z) (j : AllJetAt .base A (demod φ f) z) :
    Ev (DifferentiableAt ℝ f z) := by
  have k := modulate_all (p.mono_budget poly.base_le) (j.mono_budget poly.base_le)
  simp only [modulate_demod] at k
  exact (k 1).cd.mono fun e => e.differentiableAt (by decide)

lemma project (α β) {z : Hy X} (hz : On r.D z) :
    Ev (b (j1 (tint α ∘ f) z) (j1 (tint β ∘ g) z) =
      glaze α β (tie b f g z, tie b f (mirror ∘ g) z)) := by
  by_cases q : Ev (z ∈ r.S)
  · have u := on_of ⟨hz.1.mono (fun d => d.1), hz.2⟩ q
    obtain ⟨_, _, i⟩ := h.west
    obtain ⟨_, _, j⟩ := h.east
    filter_upwards [diff (h.left z u) (i z u), diff (h.right z u) (j z u)]
      with _ l k using (glaze_tie b l k α β).symm
  filter_upwards [h.off, h.mirror_right.off, hz.1, ev_not.mpr q] with _ j k d q
  rw [tie_zero b (j z d q), tie_zero b (k z d q), Prod.mk_zero_zero, map_zero]
  rcases j z d q with p|p
  · rw [show j1 _ _ = 0 from congrArg Prod.fst (jet_zero (null_map p (tint α))), map_zero]
    rfl
  · rw [show j1 _ _ = 0 from congrArg Prod.fst (jet_zero (null_map p (tint β))), map_zero]

variable [FadesAPI] (s : StageSet r) (p : Pitch r (φ+ψ))
include s p

lemma fades {x} (hx : x ∈ r.D) : Fades (tie b f g) x := by
  obtain ⟨A, a, j⟩ := h.west
  obtain ⟨B, d, k⟩ := h.east
  exact s.fades p (by ugrow [a, d, K_poly])
    (h.off.mono fun t x e q => tie_zero b (t x e q))
    (fun z u => tie_amp b (h.left z u) (h.right z u) (j z u) (k z u)) hx

lemma real (q : Pitch r (φ + -ψ)) {x} (hx : x ∈ r.D) (α β) :
    Fades (fun y => b (j1 (tint α ∘ f) y) (j1 (tint β ∘ g) y)) x :=
  s.transfer (fun _ d => h.project b α β d) hx
    (((h.fades b s p hx).prod (h.mirror_right.fades b s q hx)).map (glaze α β))

open ContinuousLinearMap in
lemma weak (q : Pitch r (φ + -ψ)) {l t : Hy Field} {α β}
    (hl : Ev (l.uncurry = tint α ∘ f)) (ht : Ev (t.uncurry = tint β ∘ g)) :
    CrossWeak r.τ r.M l t := by
  intro b x hx
  let inG : ℝ →L[ℝ] G := pi (fun _ => ContinuousLinearMap.id ..)
  have d := h.real ((compL _ _ _ _ inG).comp b) s p q hx α β
  refine (d.map (ContinuousLinearMap.proj 0)).congr univ_mem ?_
  filter_upwards [hl, ht] with _ a e y _
  dsimp only
  rw [a, e]
  rfl

end Knots
end

lemma quiet.pluck {f : Tune E} {x} (h : quiet f x) (a) :
    pluck f a =ᶠ[𝓝 x] 0 := h.mono fun _ k => pluck_zero k a

namespace Pairing

variable (h : Pairing r v L m n)
include h

lemma knots {a d : Hy (ℝ × E)} (ha : ‖a‖ ≲[poly] 1) (hd : ‖d‖ ≲[poly] 1) :
    Knots r r.φ r.ψ (pluck v.f a) (pluck v.g d) where
  left z u := base_all (h.pos.right z u).phase
  right z u := base_all (h.pos.right z u).pitch
  west := ⟨_, ha, fun z u => pluck_amp (h.pos.right z u).left a⟩
  east := ⟨_, hd, fun z u => pluck_amp (h.pos.right z u).right d⟩
  off := h.separate.mono fun j x e q => (j x e q).imp (quiet.pluck · a) (quiet.pluck · d)

end Pairing

/-! ## Both beats on and off site -/

namespace Fired

variable {c : Hy (Cast E)} (h : Fired r.t L r.U r.S c m)
include h

lemma pluck_off (a : Hy (ℝ × E)) :
    Ev (∀ x ∉ r.S, pluck m a x = 0) :=
  h.support.mono fun k x q => pluck_zero (k x q) _

lemma away (s : IsClosed r.S) :
    Ev (∀ p : E × X, p.2 ∉ r.S → m =ᶠ[𝓝 p] 0) := by
  filter_upwards [h.support] with _ k p q
  filter_upwards [continuous_snd.continuousAt.eventually (s.isOpen_compl.mem_nhds q)]
    with y t using k _ t _

lemma raw (s : IsClosed r.S) {x : Hy X} (hx : Here r.M x) :
    AllJetAt poly 1 m (0, x) := by
  by_cases q : Ev (x ∈ r.S)
  · exact (h.right x (on_of hx q)).tune
  · exact AllJetAt.zero.congr (((h.away s).and (ev_not.mpr q)).mono fun a => a.1 _ a.2)

lemma amp (s : IsClosed r.S) {x : Hy X} (hx : Here r.M x) :
    AllJetAt .base 1 (c.lift m) (0, x) := by
  by_cases q : Ev (x ∈ r.S)
  · exact (h.right x (on_of hx q)).amp
  refine AllJetAt.zero.congr ?_
  filter_upwards [h.away s, ev_not.mpr q] with _ e d
  filter_upwards [e (0, x) d] with y z
  rw [Cast.lift, demod, z, Pi.zero_apply, smul_zero]

lemma fades [FadesAPI] (s : StageSet r) {φ} (p : Pitch r φ)
    (e : ∀ [UIdx], c.χ = φ ∘ Prod.snd)
    {a : Hy (ℝ × E)} (ha : ‖a‖ ≲[poly] 1) {x} (hx : x ∈ r.D) :
    Fades (pluck m a) x := by
  refine s.fades p ha ((h.pluck_off a).mono fun k y _ => k y) (fun z u => ?_) hx
  refine pluck_amp ?_ _
  simpa only [Cast.lift, e] using (h.right z u).amp

end Fired

structure Card (r : Hall θ) (f : Hy Field) : Prop where
  fades {x} : x ∈ r.D → Fades f.uncurry x
  jet {x : Hy X} : Here r.M x → AllJetAt poly 1 f.uncurry x
  off : Ev (∀ x ∉ r.S, f.uncurry =ᶠ[𝓝 x] 0)

lemma StageSet.not_tip (s : StageSet r) (t : ℝ) : r.τ.tip.tip t ∉ r.S :=
  fun h => (s.sub ⟨(tip_inside s.built t).trans (by norm_num), h⟩).2 rfl

namespace Card

variable {f : Hy Field} (h : Card r f) (s : StageSet r)
include h

lemma silk : Silk θ r.M f :=
  ⟨f, fun _ hx => ⟨h.jet hx _, by simp [Close]; ugrow []⟩⟩

include s

lemma silent : Ev (∀ t, jnorm (precision θ) f.uncurry (r.τ.tip.tip t) = 0) := by
  filter_upwards [h.off] with _ a t
  rw [jnorm_congr (a _ (s.not_tip t)), jnorm_zero_fun]

lemma energy : Energy r.τ r.M f where
  jet hx := h.jet hx _
  red _ := (h.silent s).mono fun a => a _
  fades hx := h.fades hx

lemma stampOn {S} (hs : r.S ⊆ S) :
    Packet.StampOn r.s r.M S (fun t => t ≲ 1) f where
  jet a b := h.jet ⟨a, b⟩ _
  red := (h.silent s).mono fun a x _ hx => by rw [s.tip x hx]; exact a _
  support := h.off.mono fun a x _ _ q => a x (mt (@hs _) q)

lemma stamp {S} (hs : r.S ⊆ S) (echo : Ev (Function.Periodic f.uncurry r.t)) :
    Packet.Stamp r.s r.M S f where
  red := (h.stampOn s hs).red
  support := (h.stampOn s hs).support
  jet {x} a _ := by
    obtain ⟨k, d⟩ := s.move x a
    have j := (h.jet d).comp_centered (f := fun y => y + k • r.t) (by
      simpa only [add_sub_add_right_eq_sub] using center x)
    exact j.congr (echo.mono fun e => Eventually.of_forall fun y => (e.zsmul k y).symm) _

end Card

def sheet (α β : ℂ) (m n : Tune E) (a : ℝ × E) : Field :=
  Ground.curry (enamel α β m n a)

abbrev record (α β : ℂ) (m n : Tune E) := sheet α β m n (1, 0)

lemma sheet_val (α β : ℂ) (m n : Tune E) (a) :
    (sheet α β m n a).uncurry = enamel α β m n a :=
  Ground.uncurry_curry _

lemma sheet_aim (α β : ℂ) (m n : Tune E) (e x) :
    (sheet α β m n (0, e)).uncurry x = glaze α β (knob m x e, knob n x e) := by
  rw [sheet_val, enamel, pluck_aim, pluck_aim]

def reel (α β : ℂ) (m n : Tune E) (ℓ : ℂ →ₗ[ℝ] E) : Cx Field where
  toFun w := sheet α β m n (0, ℓ w)
  map_add' x y := by
    funext t z
    unfold sheet Ground.curry enamel
    simp only [map_add, pluck_aim, ← Prod.mk_add_mk, Pi.add_apply]
  map_smul' r x := by
    funext t z
    unfold sheet Ground.curry enamel
    simp only [map_smul, pluck_aim, ← Prod.smul_mk, Pi.smul_apply, RingHom.id_apply]

lemma reel_val (α β : ℂ) (m n : Tune E) (ℓ : ℂ →ₗ[ℝ] E) (w) :
    reel α β m n ℓ w = sheet α β m n (0, ℓ w) := rfl

namespace Pairing

variable (h : Pairing r v L m n) (α β : ℂ)
include h

lemma card [FadesAPI] {a : Hy (ℝ × E)} (ha : ‖a‖ ≲[poly] 1) :
    Card r (sheet α β m n a) where
  jet hx := by
    simp only [sheet_val]
    exact ((pluck_jet (h.pos.raw h.closed hx) ha).prodMk
      (pluck_jet (h.neg.raw h.closed hx) ha)).map (glaze α β)
  fades hx := by
    simp only [sheet_val]
    exact ((h.pos.fades h.toStageSet h.pitch (by intros; rfl) ha hx).prod
      (h.neg.fades h.toStageSet h.pitch' (by intros; rfl) ha hx)).map (glaze α β)

  off := by
    filter_upwards [h.pos.pluck_off a, h.neg.pluck_off a] with _ u v x hx
    filter_upwards [h.closed.isOpen_compl.mem_nhds hx] with y hy
    rw [sheet_val, enamel, u y hy, v y hy, Prod.mk_zero_zero, map_zero]
    rfl

lemma sheet_rings :
    Ev (∀ x a, (sheet α β m n a).uncurry (x+r.t) = (sheet α β m n (a.1, L a.2)).uncurry x) := by
  filter_upwards [h.pos.rings, h.neg.rings] with _ u v x a
  rw [sheet_val, sheet_val, enamel, enamel, u.pluck, v.pluck]

lemma periodic : Ev (Function.Periodic (record α β m n).uncurry r.t) :=
  (h.sheet_rings α β).mono fun k x => by simpa using k x (1, 0)

lemma card_base [FadesAPI] : Card r (record α β m n) := h.card α β (by ugrow [])

lemma stamp [FadesAPI] {S} (hs : r.S ⊆ S) :
    Packet.Stamp r.s r.M S (record α β m n) :=
  (h.card_base α β).stamp h.toStageSet hs (h.periodic α β)

end Pairing

/-! ## Projection to real certificates -/

lemma red_zero (s : StageSet r) {f : Hy Field} (h : Energy r.τ r.M f) {x : Hy X}
    (hx : Here r.M x) :
    Ev (x = r.τ.tip.tip (x 0) → j2 f.uncurry x = 0) := by
  have b : 2 ≤ precision θ := by have := largeS s.valid; unfold precision; omega
  filter_upwards [h.cd (precision_le _) hx, h.red hx.2] with _ j z ht
  rw [← ht] at z
  have q l (a : l.length ≤ 2) : pds l f.uncurry x = 0 :=
    norm_le_zero_iff.mp ((norm_pds_le_jnorm j (a.trans b)).trans_eq z)
  exact Prod.ext (Prod.ext (q [] (by simp)) (funext fun i => q [i] (by simp)))
    (funext fun i => funext fun k => q [i, k] (by simp))

structure Reading (r : Hall θ) (f : Hy (Tune E)) (α : ℂ) (a : Hy (ℝ × E)) (g : Hy Field) : Prop where
  energy : Energy r.τ r.M g
  val : Ev (g.uncurry = ink α f a)
  cost : ‖a‖ ≲[poly] 1

namespace Pairing

section
variable (h : Pairing r v L m n) {α β : ℂ} {l t : Hy Field} {a d : Hy (ℝ × E)}
  (hl : Reading r v.f α a l) (ht : Reading r v.g β d t) {x : Hy X}
include h hl ht

lemma weak [FadesAPI] : CrossWeak r.τ r.M l t :=
  (h.knots hl.cost ht.cost).weak h.toStageSet h.pitch h.pitch' hl.val ht.val

lemma silent_pair (hx : Here r.M x) (q : Ev (x ∉ r.S)) :
    Ev (j2 l.uncurry x = 0 ∨ j2 t.uncurry x = 0) := by
  filter_upwards [hx.1, q, h.separate, red_zero h.toStageSet hl.energy hx,
    hl.val, ht.val] with _ i q e z u w
  by_cases red : x = r.τ.tip.tip (x 0)
  · exact .inl (z red)
  rw [u, w]
  exact (e x ⟨i, red⟩ q).imp (fun k => jet_zero (null_map (k.pluck a) _))
    (fun k => jet_zero (null_map (k.pluck d) _))

lemma silent_bill (hx : Here r.M x) (q : Ev (x ∉ r.S)) :
    Ev (Test.bill r.τ l t x = 0) := by
  filter_upwards [h.silent_pair hl ht hx q] with _ p
  rw [Test.bill]
  rcases p with e|e
  · rw [e, map_zero]; rfl
  · rw [e, map_zero]

lemma silent_dbill (hx : Here r.M x) (q : Ev (x ∉ r.S)) (o : Song θ)
    {e : Hy E} {dl dt : Hy Field}
    (jl : Reading r v.f α (0, e) dl) (jt : Reading r v.g β (0, e) dt) :
    Ev (dbill r.τ o l t dl dt x = 0) := by
  filter_upwards [h.silent_pair hl ht hx q, h.silent_bill jl ht hx q, h.silent_bill hl jt hx q]
    with _ p b c
  rw [dbill, b, c, add_zero, add_zero]
  rcases p with k|k
  · rw [k, map_zero]; rfl
  · rw [k, map_zero]

end

lemma resid_zero (l : LC SymIx ℝ) : l.resid 0 = 0 :=
  map_zero (LC.residL _ _ l)

variable [FadesAPI] (h : Pairing r v L m n) {α β : ℂ} {l t : Hy Field}
  (hl : Reading r v.f α (1, 0) l) (ht : Reading r v.g β (1, 0) t)
include h hl ht

lemma blend : Blend r.τ r.M l t (record α β m n) where
  energy := (h.card_base α β).energy h.toStageSet
  echo := (h.periodic α β).mono fun k x _ => k x
  silk := (h.card_base α β).silk
  cross := h.weak hl ht
  tiny {x} hx := by
    by_cases on : Ev (x ∈ r.S)
    · have p := h.pos.right x (on_of hx on)
      have q := h.neg.right x (on_of hx on)
      obtain ⟨_, d, j⟩ := duo_quick p q α β
      refine quick_close j d ?_
      filter_upwards [warm p q, h.base, hl.val, ht.val]
        with _ a e f g using a.base (e x) f g (sheet_val ..)
    refine zero_close ?_
    have off := ev_not.mpr on
    filter_upwards [h.silent_bill hl ht hx off, (h.card_base α β).off, off] with _ b c k
    rw [b, add_zero, Test.residual, jet_zero (c x k), resid_zero]

lemma tiny [ReducedAPI] {x : Hy X} (hx : Here r.M x) (o : Song θ)
    {e : Hy E} {dl dt : Hy Field}
    (jl : Reading r v.f α (0, e) dl) (jt : Reading r v.g β (0, e) dt)
    (jz : Ev (HasDerivAt (v.z ∘ along e x) (dstate r.τ o x) 0)) :
    Close (dresidual r.τ o (record α β m n) (sheet α β m n (0, e)) x +
      dbill r.τ o l t dl dt x) 0 := by
  by_cases on : Ev (x ∈ r.S)
  · have p := h.pos.right x (on_of hx on)
    have q := h.neg.right x (on_of hx on)
    obtain ⟨_, d, j⟩ := duo_quick p q α β
    refine quick_close (pluck_all j (0, e)) (by ugrow [d, jl.cost]) ?_
    filter_upwards [warm p q, h.base, hl.val, ht.val, jl.val, jt.val, jz, p.eventuallyLive, (j 1).cd]
      with _ a b f g df dg z c k
    have good : Good (readU (Test.state r.τ x)) := by
      rw [← b x]
      exact c.self_of_nhds.good
    rw [pluck_aim]
    exact (along_knob (k.differentiableAt (by decide)) e).unique
      (a.aim (b x) f g (sheet_val ..) good z df dg (sheet_val ..))
  refine zero_close ?_
  have off := ev_not.mpr on
  filter_upwards [h.silent_dbill hl ht hx off o jl jt, (h.card_base α β).off,
    (h.card α β jl.cost).off, off] with _ b c d k
  rw [b, add_zero, dresidual, Test.residual, jet_zero (c x k), jet_zero (d x k),
    resid_zero, resid_zero, add_zero]

lemma shade [Tracks] [ReducedAPI] {w : Voice} {dl dt : Hy (Cx Field)} (ℓ : Hy (ℂ →ₗ[ℝ] E))
    (jl : ∀ a : ℂ, Reading r v.f α (0, ℓ a) (dl a))
    (jt : ∀ a : ℂ, Reading r v.g β (0, ℓ a) (dt a))
    (jz : ∀ a : ℂ, Ev (∀ x, HasDerivAt (v.z ∘ along (ℓ a) x)
      (dstate r.τ (w.song r.τ a) x) 0))
    (echo : Ev (∀ a, L (ℓ a) = ℓ (a * w.z))) :
    ShadeBlend r.τ r.M l t (record α β m n) w dl dt (reel α β m n ℓ) where
  energy a := (h.card α β (jl a).cost).energy h.toStageSet
  twist := by
    filter_upwards [h.sheet_rings α β, echo] with _ k e x _ a
    rw [reel_val, reel_val, k, e]
  silk a := (h.card α β (jl a).cost).silk
  left a := h.weak (jl a) ht
  right a := h.weak hl (jt a)
  tiny a {_} hx := h.tiny hl ht hx _ (jl a) (jt a) ((jz a).mono fun k => k _)

end Pairing

/-! ## Carrier window -/

lemma time_bounded {x : Hy X} {y} (n : Near (𝓝 y) x) : x 0 ≲ 1 :=
  by
    have t := bounded (b := .base) (n.map (continuous_apply 0).continuousAt)
    have u := Budget.bound_base.mp t
    ugrow [u]

lemma cloud_time {U : Set X} (h : IsCompact (closure U))
    {x : Hy X} (hx : Ev (x ∈ U)) : x 0 ≲ 1 :=
  let ⟨_, _, n⟩ := h.exists_near (hx.mono fun p => subset_closure p)
  time_bounded n

namespace Fired

variable {c : Hy (Cast E)} (h : Fired r.t L r.U r.S c m)
    {e : Hy E} {k l : Hy Key} {y : X}
include h

lemma crown_off (e : Hy E) (k l : Hy Key) :
    Ev (∀ q : Sample, q.2 ∉ r.S → crown e k l m q = 0) :=
  h.support.mono fun u _ a => crown_zero _ _ _ (u _ a)

lemma muted (s : IsClosed r.S) (q : y ∉ r.S) : MutedAmp (crown e k l m) y :=
  ⟨_, continuous_snd.continuousAt.eventually (s.isOpen_compl.mem_nhds q), h.crown_off e k l⟩

lemma active [ReducedAPI] (s : IsClosed r.S) {U : Set X} (sub : U ⊆ r.M.cap 1)
    (t : ∀ z ∈ U, ∀ x : Hy X, Near (𝓝 z) x → On r.U x → Tuneup c e k l x)
    (hy : U ∈ 𝓝 y) :
    ActiveAmp (crown e k l m) y := by
  have i : Prod.snd ⁻¹' U ∈ 𝓝 ((0:ℝ), y) := continuous_snd.continuousAt hy
  obtain ⟨W, a, g, j⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr i)
  refine ⟨W, mem_interior_iff_mem_nhds.mp g, fun p b => ?_⟩
  obtain ⟨q, d, n⟩ := a.exists_near b
  have mem : W ⊆ Prod.snd ⁻¹' U := j.trans interior_subset
  by_cases u : Ev (p.2 ∈ r.S)
  · have on := on_of ⟨b.mono (fun k => sub (mem k)), time_bounded n.snd⟩ u
    exact (t _ (mem d) p.2 n.snd on).crown_jet (h.right _ on) (bounded n.fst)
  refine AllJetAt.zero.congr ?_
  filter_upwards [ev_not.mpr u, h.crown_off e k l] with _ u z
  exact (continuous_snd.continuousAt.eventually (s.isOpen_compl.mem_nhds u)).mono fun _ => z _

end Fired

lemma extend {f : Hy (X → F)} {x : Hy X} {a : Hy E} {b : Budget} {A : Hy ℝ}
    (j : AllJetAt b A f x) :
    AllJetAt b A (f ∘ Prod.snd) (a, x) :=
  j.comp_centered (f := Prod.snd) (center (a, x)).snd

lemma Pairing.retune (h : Pairing r v L m n) {e : Hy E} {k l : Hy Key}
    {x : Hy X} (hx : On r.U x) (he : ‖e‖ ≲[.base] K)
    (left : Display e (r.φ ∘ Prod.snd) v.f k x)
    (right : Display e (r.ψ ∘ Prod.snd) v.g l x)
    (z : AllJetAt .base 1 (v.z ∘ ray e) (0, x)) :
    Tuneup (r.cast v) e k l x ∧ Tuneup (r.cast v).flip e k l.reverse x :=
  ⟨⟨he, left, right, z, extend (base_all (h.pos.right x hx).key)⟩,
    ⟨he, left, right.reverse, z, extend (base_all (h.neg.right x hx).key)⟩⟩

section
variable {C D : Carrier} {p : ℕ} {i j : Fin 2} {e : Hy E} {y : X}

lemma Fired.spark [ReducedAPI] {c : Hy (Cast E)} (h : Fired r.t L r.U r.S c m)
    {g d fr fr'} (hy : y ∈ r.U)
    (u : C.Active y) (q : D.Active y)
    (a : C.Flash p g d y fr) (b : D.Flash p g d y fr')
    (t : Tuneup c e (key C p i) (key D p j).reverse y)
    (z : Lit y (readU ∘ c.z ∘ ray e) (Waves.background g d ∘ freeze p)) :

    jnorm 1 (crown e (key C p i) (key D p j).reverse m - PairSignal.lead p C D g d i j) (0, y)
      ≺ 1 := by
  have l : Lit y (fun v => (phaseJ (key D p j).reverse.φ v).1) (-(D.k ∘ freeze p)) := by
    simpa only [Key.reverse, phaseJ_neg] using! (lit_pitch q p j).neg
  have w := t.spark (h.right _ (on_const hy)) z (lit_pitch u p i) l
    (lit_amp u a i) ((lit_amp q b j).post mirror.contDiff.contDiffAt)
  exact near_zero_iff.mp w.jnorm_sub

lemma real_val [UIdx] (φ) (a : Hy (Sample → H)) (p) (q) :
    realWave p φ a q = reV (modulate (φ ∘ resize p) a q) := by
  funext k
  change _ = (tone _ * _).re
  unfold realWave tone oscillate
  rw [Complex.ofReal_mul, mul_comm _ Complex.I, ← mul_assoc]

lemma signal_glaze [UIdx] (S : PairSignal) :
    S.signal p C D i j =
      fun q => glaze 1 1 (modulate ((key C p i).φ + (key D p j).φ) (S.plus i j) q,
        modulate ((key C p i).φ + (key D p j).reverse.φ) (S.minus i j) q) := by
  funext q
  rw [PairSignal.signal, Pi.smul_apply, Pi.add_apply, real_val, real_val, glaze_val, tint_val, tint_val,
    star_one, mul_one, one_smul, one_smul, add_comm, sub_eq_add_neg]
  rfl

end

structure Mark (f : Sample → F) (x : X) (a b : F) : Prop where
  diff : DifferentiableAt ℝ f (0, x)
  val : f (0, x) = a
  slope : HasDerivAt (fun t => f (t, x)) b 0

lemma Mark.eq {f : Sample → F} {x a b} (h : Mark f x a b) :
    fderiv ℝ f (0, x) (1, 0) = b :=
  (Wedge.delta_eq (f := bend f) h.diff).symm.trans h.slope.deriv

lemma Mark.coat {f g : Sample → H} {x a b u w} (h : Mark f x a b) (j : Mark g x u w) (α β) :
    Mark (fun q => glaze α β (f q, g q)) x (glaze α β (a, u)) (glaze α β (b, w)) where
  diff := (glaze α β).differentiableAt.comp _ (h.diff.prodMk j.diff)
  val := by rw [h.val, j.val]
  slope := (glaze α β).hasFDerivAt.comp_hasDerivAt _ (h.slope.prodMk j.slope)

lemma crown_mark [UIdx] {m : Tune E} {k l : Key} {x}
    (p : ContDiffAt ℝ 2 (k.φ + l.φ) (0, x)) (h : ContDiffAt ℝ 2 m (0, x)) (e) :
    Mark (modulate (k.φ + l.φ) (crown e k l m)) x (m (0, x)) (knob m x e) := by
  obtain ⟨d, s⟩ := crown_same e p h
  refine ⟨d, s.eq.trans (congrArg m (origin ..)), ?_⟩
  exact (s.deriv.trans (along_knob (h.differentiableAt (by decide)) e).deriv) ▸
    s.left.hasDerivAt

section
variable {ι : Type} [Fintype ι]

lemma sum_reels (m n : Tune E) (α β x) (ℓ : ι → ℂ →ₗ[ℝ] E) {e : E} {a : ℝ}
    (g : ∑ i, ℓ i 1 = a • e) :
    ∑ i, (reel α β m n (ℓ i) 1).uncurry x = a • glaze α β (knob m x e, knob n x e) := by
  simp only [reel_val, sheet_aim]
  let T := (glaze α β).comp ((knob m x).prod (knob n x))

  change ∑ i, T _ = a • T e
  rw [← map_sum, g, map_smul]

lemma Pairing.agrees (h : Pairing r v L m n)
    {U : Set X} (sub : U ⊆ r.M.cap 1) (k : IsCompact (closure U))
    {C D : Carrier} {p : ℕ} {i j : Fin 2}
    (a : ∀ y ∈ U, C.Active y) (b : ∀ y ∈ U, D.Active y)
    (e : Hy E) (ℓ : Hy (ι → ℂ →ₗ[ℝ] E))
    (sum : Ev (∑ i, ℓ i 1 = K ^ p • e))
    (S : PairSignal)
    (plus : ∀ [UIdx], S.plus i j = crown e (key C p i) (key D p j) m)
    (minus : ∀ [UIdx], S.minus i j = crown e (key C p i) (key D p j).reverse n) :
    Ev (∀ x ∈ U,
      (record 1 1 m n).uncurry x = S.signal p C D i j (0, x) ∧
      ∑ t, (reel 1 1 m n (ℓ t) 1).uncurry x =
        K ^ p • fderiv ℝ (S.signal p C D i j) (0, x) (1, 0)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have y : Here r.M x := ⟨hx.mono (fun d => sub d), cloud_time k hx⟩
  filter_upwards [hx, (h.pos.raw h.closed y 2).cd, (h.neg.raw h.closed y 2).cd, sum]
    with _ d f g s
  have u := key_cd (a _ d) p i (a := 2)
  have t := key_cd (b _ d) p j (a := 2)
  have hf := crown_mark (u.add t) f e
  have hg := crown_mark (l := (key D p j).reverse) (u.add t.neg) g e
  have w := hf.coat hg 1 1
  rw [signal_glaze, plus, minus, record, sheet_val, enamel_base, sum_reels _ _ _ _ _ _ s, w.eq]
  exact ⟨w.val.symm, rfl⟩

end

lemma display {C : Carrier} {p : ℕ} {i : Fin 2} {U : Set X} (openU : IsOpen U)
    {φ : X → ℝ} (phase : ∀ y ∈ U, C.phase (0, y) = φ y)
    {f : Hy (Tune E)} {e : Hy E}
    (agrees : Ev (∀ y ∈ U,
      f (0, y) = C.wave p i (0, y) ∧
      HasDerivAt (f ∘ along e y) (fderiv ℝ (C.wave p i) (0, y) (1, 0)) 0))
    {z} (hz : z ∈ U) (a : C.Active z) {x} (n : Near (𝓝 z) x) :
    Display e (φ ∘ Prod.snd) f (key C p i) x := by
  have h := key_pitch a p i n
  have j := key_amp a p i n
  refine ⟨h, j, ?_, ?_⟩
  · filter_upwards [n.open openU hz] with _ q
    filter_upwards [openU.mem_nhds q] with y hy
    change C.phase (resize p (0, y)) = φ y
    rw [resize_zero, phase y hy]
  have k := modulate_all (h.mono_budget poly.base_le) (j.mono_budget poly.base_le)
  filter_upwards [agrees, cd_ev k 1, n.open openU hz] with _ eq d q
  filter_upwards [openU.mem_nhds q, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually d]
    with y u w
  have t : DifferentiableAt ℝ (C.wave p i) (0, y) := w.differentiableAt (by decide)
  obtain ⟨v, b⟩ := eq y u
  exact ⟨b.differentiableAt,
    t.comp (f := fun s => (s, y)) 0 (differentiableAt_id.prodMk (differentiableAt_const y)),
    (congrArg f (origin ..)).trans v,
    b.deriv.trans (Wedge.delta_eq (f := bend (C.wave p i)) t).symm⟩

/-! ## PBH beats -/

open Packet.PBH

def color (col b : Bool) : ℂ :=
  if !b then 1 else if col then Complex.I else -Complex.I

lemma color_re (col : Bool) (u) : tint (color col false) u = reV u := by
  rw [tint_val]; simp [color]

lemma color_im (col : Bool) (u) :
    tint (color col true) u = if col then -imV u else imV u := by
  cases col <;> simp [tint_val, color, reV_smul]

lemma color_false (u) :
    up (tint (color false false) u) + Complex.I • up (tint (color false true) u) = u := by
  rw [color_re, color_im]
  funext i
  exact (congrArg (_ + ·) (mul_comm ..)).trans (Complex.re_add_im _)

lemma color_true (u) :
    up (tint (color true false) u) + Complex.I • up (tint (color true true) u) = mirror u := by
  simpa only [color_re, color_im] using! color_false (mirror u)

lemma glaze_isolate (u : H × H) :
    up (glaze (color false false) (color true false) u) -
      up (glaze (color false true) (color true true) u) +
      Complex.I • (up (glaze (color false false) (color true true) u) +
        up (glaze (color false true) (color true false) u)) = u.2 := by
  rcases u with ⟨a, b⟩
  simp only [glaze_val, tint_val, color]
  funext i
  apply Complex.ext <;> simp [up, reV, imV] <;> ring

abbrev beats (m n : Hy (Tune E)) (a b : Bool) : Hy Field :=
  record (color false a) (color true b) m n

lemma beat_val [UIdx] (r : Hall θ) (v : Roll E) (m n : Hy (Tune E)) :
    beat r.φ r.ψ (beats m n) = fun x => (r.cast v).flip.lift n (0, x) := by
  funext x
  unfold Packet.PBH.beat beats record
  simp only [sheet_val, enamel, pluck_base, glaze_isolate]
  rw [sub_eq_add_neg]
  rfl

lemma Pairing.regular (h : Pairing r v L m n)
    {U} (u : U ⊆ r.M.cap 1) (k : IsCompact (closure U)) :
    regular U (beat r.φ r.ψ (beats m n)) := by
  intro x hx
  have q : Here r.M x := ⟨hx.mono (fun e => u e), cloud_time k hx⟩
  refine (base_all (h.neg.amp h.closed q)).congr ?_
  exact .of_forall ((beat_val r v m n).eventuallyEq)

lemma leading_iff {f : Hy (X → H)} {x a} :
    Stack.leading f x a ↔ Near (𝓝 (ofRealV a)) (f x) := by
  rw [Stack.leading, near_nhds_iff]
  simp only [dist_eq_norm]
  rfl

lemma Pairing.leading [ReducedAPI] (h : Pairing r v L m n) {x} (hx : x ∈ r.U)
    {l t : Bool → Hy Single} {a b : G}
    (hl : ∀ c, Reading r v.f (color false c) (1, 0) (l c).2)
    (ht : ∀ c, Reading r v.g (color true c) (1, 0) (t c).2)
    (fa : Stack.leading (solo r.φ false l) x a)
    (fb : Stack.leading (solo r.ψ true t) x b) :
    Stack.leading (beat r.φ r.ψ (beats m n)) x
      (cross (readU (Test.state r.τ x)) (grad r.φ x) (-(grad r.ψ x)) a b) := by
  rw [leading_iff] at fa fb ⊢
  rw [← crossC_ofRealV]
  refine ((h.neg.right x (on_const hx)).leading ?_ (.const _) ?_
    (fa.congr ?_) (fb.congr ?_)).congr (.of_forall (congrFun (beat_val r v m n).symm x))
  · exact (Near.const _).congr (h.base.mono fun k => (congrArg readU (k x)).symm)
  · refine (Near.const _).congr (.of_forall ?_)
    intro
    change _ = (phaseJ (-(r.ψ ∘ Prod.snd) : E × X → ℝ) (0, x)).1
    rw [phaseJ_neg]
    rfl
  · filter_upwards [(hl false).val, (hl true).val] with _ i j
    simp only [Packet.PBH.solo, i, j, ink, pluck_base, Function.comp_apply, color_false]
    rfl
  · filter_upwards [(ht false).val, (ht true).val] with _ i j
    simp only [Packet.PBH.solo, i, j, ink, pluck_base, Function.comp_apply, color_true]
    rfl

lemma Staged.empty (s : Staged r v) (he : r.S = ∅) (L : E ≃L[ℝ] E) :
    Pairing r v L 0 0 := by
  have k (c : Hy (Cast E)) : Fired r.t L r.U r.S c 0 :=
    ⟨.of_forall (fun _ _ => rfl), .of_forall (fun _ _ _ => rfl), fun x hx => False.elim <|
      ev_const.mp (hx.1.mono fun h => by have := h.2; rw [he] at this; exact this)⟩
  exact ⟨s, k _, k _⟩

lemma record_zero (α β) : record α β (E := E) 0 0 = 0 := by
  funext t z
  unfold record sheet Ground.curry
  rw [enamel_base]
  exact map_zero (glaze α β)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Mix

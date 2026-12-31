module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Elastic
public import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.Piola

/-!
# Motion and linearized propagation

In fixed labels the infinitesimal displacement accumulates by an
integral with Jacobi-frame inverse. Although a present Jacobian and
a past inverse may **both** cost Q, adjacent in that product they
only cost a single stretch. This works through all scout jets.

We obtain:

* the motion controls of CO,
* symmetry and linearized symmetry,
* estimates in the middle of the passage, where geometric losses
  are mild,
* a start on the CF hypotheses, not yet using the detailed
  timing of the scan/pilot.

For any Reel we now have a `MaterialKernel.Motion` (`Reel.motion`) and the
corresponding material identities on `times` × `a.domain`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.SensingAperture

open Analysis.AsymptoticField HarmonicTransfer TwoRegionControl Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix Topology

variable [Scale] [p : Params]

section Time

open Function Filter
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]

section

omit p

lemma regular_spatial {f : 𝓡 → AsymptoticVector3 → E}
    (hf : Regular (uncurry f)) (t) : Regular (f t) :=
  hf.after ((RegularOn.const t).prod .id)

lemma regular_time {f : 𝓡 → AsymptoticVector3 → E} (hf : Regular (uncurry f)) (x) :
    Regular (fun t => f t x) :=
  hf.after (RegularOn.id.prod (.const x))

lemma regular_jac {F : Field} (hf : Regular (uncurry F)) : Regular (uncurry (jac F)) :=
  hf.jacobianWithin_slice isOpen_univ

end

lemma cd_times {f : 𝓡 → E} {t df} (hf : Regular f) (ht : t ∈ times)
    (hd : HasDerivWithinAt f df times t) : HasRegularDerivAlongAt t (1 : 𝓡) f df :=
  let hu := col_uniqueDiffOn_Icc approach_pack _ ht
  let r := hf.atPoint (x := t)
  ⟨r, hu.eq_deriv _ (hasDerivAt_dirDerivWithin r.diff).hasDerivWithinAt hd⟩

end Time

namespace Reel

/-! ## Linearized motion -/

variable [FarApart] [Capacity]

variable {c : Scene} (r : Reel c) {t : 𝓡} {x : AsymptoticVector3}

abbrev A := jac r.F
abbrev gradient := jac r.v

/-- Velocity gradient along the labels. -/
def B (t : 𝓡) (x : AsymptoticVector3) := r.gradient t (r.F t x)

/-- Pullback of the velocity variation. -/
def source : Field :=
  fun t x => (r.A t x).adjugate *ᵥ r.dv t (r.F t x)

/-- Pulled-back displacement (Duhamel integral). -/
def displacement : Field :=
  fun t x => intervalIntegral tDwell t (fun s => r.source s x)

/-- Infinitesimal change of the motion. -/
def Y : Field := fun t x => r.A t x *ᵥ r.displacement t x

def motion : MaterialKernel.Motion where
  F := r.F
  Y := r.Y
  t₀ := tApproach
  t₁ := tPack
  star := tDwell
  clock := c.clock

open Function

lemma regular_A : Regular (uncurry r.A) := regular_jac r.reg

lemma regular_source : Regular (uncurry r.source) :=
  r.regular_A.adjugate.mulVec (r.variation.reg.after (RegularOn.id.fst.prod r.reg))

lemma joint_source : Joint times a.domain r.source :=
  r.regular_source.ni.onSet

lemma regular_displacement : Regular (uncurry r.displacement) := by
  rw [Regular, ← univ_prod_univ]
  exact r.regular_source.onSet.intervalIntegral_first
    isOpen_univ isOpen_univ ordConnected_univ trivial

lemma regular_Y : Regular (uncurry r.Y) := r.regular_A.mulVec r.regular_displacement

lemma source_eq (ht : t ∈ times) (hx : x ∈ a.domain) :
    r.source t x = (r.A t x)⁻¹ *ᵥ r.dv t (r.F t x) := by
  rw [source, A, r.ok.inv_eq ht hx]

lemma A_source (ht : t ∈ times) (hx : x ∈ a.domain) :
    r.A t x *ᵥ r.source t x = r.dv t (r.F t x) :=
  mulVec_adj_cancel (r.ok.det ht hx) _

lemma pull_eq (ht : t ∈ times) :
    EqOn (pull r.motion t) (r.displacement t) a.domain :=
  fun _ hx => adj_mulVec_cancel (r.ok.det ht hx) _

lemma pull_anchor (hx : x ∈ a.domain) : pull r.motion tDwell x = 0 := by
  rw [r.pull_eq dwell_mem_times hx, displacement, intervalIntegral_same]

/-! ## Evolution -/

lemma d_F (ht : t ∈ times) (hx : x ∈ a.domain) :
    HasRegularDerivAlongAt t (1 : 𝓡) (fun s => r.F s x) (r.v t (r.F t x)) :=
  cd_times (regular_time r.reg x) ht ((r.traj x hx).deriv t ht)

lemma d_A (ht : t ∈ times) (hx : x ∈ a.domain) :
    HasRegularDerivAlongAt t (1 : 𝓡) (fun s => r.A s x) (r.B t x * r.A t x) :=
  cd_times (regular_time r.regular_A x) ht
    ((r.ok.flow_chart r.vel.reg r.traj Subset.rfl).jacobianWithin_deriv ordConnected_Icc hx ht)

lemma d_displacement :
    HasRegularDerivAlongAt t (1 : 𝓡) (fun s => r.displacement s x) (r.source t x) :=
  ⟨(regular_time r.regular_displacement x).atPoint,
    dirDerivWithin_of_hasDerivAt
      (hasDerivAt_intervalIntegral (regular_time r.regular_source x).ni _ _)⟩

/-- Time derivative of the motion variation. -/
def impulse : Field := fun t x => r.dv t (r.F t x) + r.B t x *ᵥ r.Y t x

lemma d_Y (ht : t ∈ times) (hx : x ∈ a.domain) :
    HasRegularDerivAlongAt t (1 : 𝓡) (fun s => r.Y s x) (r.impulse t x) := by
  rw [impulse, ← r.A_source ht hx, Y, Matrix.mulVec_mulVec, add_comm]
  exact (r.d_A ht hx).mulVec r.d_displacement

/-! ## Sharp and coarse jets -/

lemma gradient_skin (ht : t ∈ times) :
    Skin zone inner (r.gradient t) (old / wi 0.009) :=
  (r.vel.skin ht).jac isOpen_zone zone_roomy.pos Subset.rfl

lemma B_skin (ht : t ∈ times) :
    Skin a.domain (c.scout t) (r.B t) (old / wi 0.009) :=
  r.ok.after ht (r.gradient_skin ht)

lemma external_skin (ht : t ∈ times) :
    Skin a.domain (c.scout t) (fun y => r.dv t (r.F t y)) old :=
  r.ok.after ht (r.variation.skin ht)

lemma source_skin (ht : t ∈ times) :
    Skin a.domain raysWide (r.source t) (Q 3) :=
  let z := (r.ok.inv_skin ht).mulVec (r.external_skin ht)
  ((z.congr domain_roomy.open (fun _ hx => r.source_eq ht hx)).dirs
    (r.script.wide ht)).mono (by trop [])

lemma pull_sub (ht : t ∈ times) {u} (hu : u ∈ times) (hx : x ∈ a.domain) :
    pull r.motion u x - pull r.motion t x = intervalIntegral t u (fun s => r.source s x) := by
  rw [r.pull_eq ht hx, r.pull_eq hu hx]
  exact (intervalIntegral_eq_sub_of_deriv ordConnected_univ (regular_time r.regular_displacement x).ni
    (fun _ _ => r.d_displacement.hasDerivAt) trivial trivial).symm

lemma pull_rate : Rate a.domain raysWide (pull r.motion) (Q 3) := by
  refine rate domain_roomy ?_ ?_
  · intro t ht
    refine Skin.congr ?_ domain_roomy.open (r.pull_eq ht)
    have i := times_sub dwell_mem_times ht
    exact (r.joint_source.skin_intervalIntegral domain_roomy.fits i
      (fun _ hu => r.source_skin (i hu))).mono (by trop [times_diff ht dwell_mem_times])
  · intro t ht u hu x hx
    rw [r.pull_sub ht hu hx, mul_comm]
    have i := times_sub ht hu
    exact norm_intervalIntegral_le
      ((r.joint_source.curve hx).mono i) fun _ hs => (r.source_skin (i hs)).norm hx

/-- Linearized propagation from an earlier time pays just one stretch. -/
lemma Y_skin (ht : t ∈ times) :
    Skin a.domain (c.scout t) (r.Y t) (‖c.k t‖ * old ^ 2) := by
  let g (u : 𝓡) (x : AsymptoticVector3) := r.A t x *ᵥ r.source u x
  have gj : Joint times a.domain g :=
    (r.regular_A.ni.after
      ((NearlyInternalOn.const t).prod NearlyInternalOn.id.snd)).mulVec r.joint_source.ni
  have i := times_sub dwell_mem_times ht
  refine ((gj.skin_intervalIntegral (a := ‖c.k t‖ * old ^ 2)
    (domain_roomy.fits.mono (r.script.wide ht)) i ?_).congr domain_roomy.open ?_).mono
      (by trop [times_diff ht dwell_mem_times])
  · intro u hu
    have k := (r.ok.transition ht hu).mulVec
      ((r.external_skin (i hu)).dirs (r.script.scout_anti ht hu))
    refine (k.congr domain_roomy.open ?_).mono (by trop [])
    intro x hx
    unfold g
    rw [r.source_eq (i hu) hx, Matrix.mulVec_mulVec]
  · intro x hx
    exact (intervalIntegral_const_mulVec ((r.joint_source.curve hx).mono i) _).symm

lemma impulse_skin (ht : t ∈ times) :
    Skin a.domain (c.scout t) (r.impulse t) (‖c.k t‖ * old ^ 4) :=
  ((r.external_skin ht).add ((r.B_skin ht).mulVec (r.Y_skin ht))).mono
    (by trop [r.script.k_one ht])

lemma F_rate : Rate a.domain raysWide r.F old :=
  r.ok.rate r.v r.traj (fun _ ht _ hy => (r.vel.skin ht).norm hy)

/-! ## Infinitesimal incompressibility -/

lemma div_source (ht : t ∈ times) (hx : x ∈ a.domain) :
    (jacobianWithin univ (r.source t) x).trace = 0 := by
  have f := r.ok.regAt ht hx
  have hz := r.ok.in_zone ht hx
  have v := r.variation
  have e := cdiv_pull f ((v.skin ht).jet _ hz).reg
  rw [← trace_jacobianWithin (f := r.dv t), (v.vacuum ht hz).2, mul_zero] at e
  rw [trace_jacobianWithin]
  exact e

lemma sol_pull (ht : t ∈ times) (hx : x ∈ a.domain) :
    (jacobianWithin univ (pull r.motion t) x).trace = 0 := by
  rw [jacobianWithin_congr (Filter.mem_of_superset (domain_roomy.open.mem_nhds hx) (r.pull_eq ht))]
  have i := times_sub dwell_mem_times ht
  have j := r.joint_source
  have d := (j.mono i Subset.rfl).jac_intervalIntegral domain_roomy.fits
    (fun _ hu => r.source_skin (i hu)) hx
  unfold displacement
  rw [d, trace_intervalIntegral (((j.jac domain_roomy.fits
    (fun _ hu => r.source_skin hu)).curve hx).mono i)]
  exact intervalIntegral_eq_zero_of_uIcc fun _ hu => r.div_source (i hu) hx

lemma tangent (ht : t ∈ times) (hx : x ∈ a.domain) :
    (r.motion.dA t x * (r.A t x)⁻¹).trace = 0 := by
  have dy := ((r.Y_skin ht).jet _ hx).reg
  rw [Matrix.trace_mul_comm, A, r.ok.inv_eq ht hx]
  exact (cdiv_piola (r.ok.regAt ht hx) dy).symm.trans
    ((trace_jacobianWithin _ _ _).symm.trans (r.sol_pull ht hx))

/-! ## CO controls -/

lemma stretch (ht : t ∈ times) : MaterialKernel.Stretch a r.motion t (c.κ t) := by
  have h := r.script.budget ht
  have i := c.dirs_scout t
  refine {
    nonneg := Real.exp_le_exp.mp (by trop [h])
    le := Real.exp_le_exp.mp (by trop [h])
    jet_F := (((r.ok.skin ht).dirs i).mono (by trop [a.budget])).jet
    jet_Y := (((r.Y_skin ht).dirs i).mono (by trop [h])).jet
    normal := ?_
    third := ?_
  }
  · intro x hx y hy
    have k := (norm_le_pi_norm _ 1).trans (r.ok.co ht hx hy)
    rw [Script.D, diagonal_act] at k
    change ‖c.k t * (x 1 - y 1)‖ ≤ _ at k
    change _ ≤ ‖r.F t x - r.F t y‖
    trop [h, k, a.budget]
  · intro x hx y hy
    have k := (norm_le_pi_norm _ 2).trans (r.ok.co ht hx hy)
    rw [Script.D, diagonal_act] at k
    change ‖x 2 - y 2‖ ≤ _ at k
    change _ ≤ ‖r.F t x - r.F t y‖
    trop [k, a.budget]

lemma controls : MaterialKernel.Controls a r.motion where
  time := approach_pack
  star := dwell_mem_times
  length := times_length.le
  regular_F := r.reg
  regular_Y := r.regular_Y
  regular_clock := r.sound.reg.gcd _
  clock _ ht := (r.sound.clock _ ht).trans (by trop [])
  det _ ht _ hx := r.ok.det ht hx
  tangent _ ht _ hx := r.tangent ht hx
  stretch _ ht := ⟨_, r.stretch ht⟩

end Reel

/-! ## CF: matrix symmetry and linearized symmetry

By vacuum on both velocity fields. Use an auxiliary perturbation,
varying field and motion simultaneously in the symmetry condition.
-/

open RotatingShear RotatingShear.Decode Filter Function

section Symmetry
omit p

lemma dt_jac {F : Field} (h : Regular (uncurry F)) (t : 𝓡) (x : AsymptoticVector3) :
    HasRegularDerivAlongAt t (1 : 𝓡) (fun s => jac F s x) (jac (dt F) t x) :=
  (h.atPoint (x := (t, x))).cdat_jacobianWithin _

private lemma symm {f v : AsymptoticVector3 → AsymptoticVector3} {x}
    (hf : RegularAt f x) (hv : RegularAt v (f x))
    (s : (jacobianWithin univ v (f x)).IsSymm) :
    ((jacobianWithin univ f x)ᵀ * jacobianWithin univ (v ∘ f) x).IsSymm := by
  unfold Matrix.IsSymm
  rw [jacobianWithin_comp hv.diff hf.diff, Matrix.transpose_mul, Matrix.transpose_mul, s,
    Matrix.transpose_transpose, mul_assoc]

/-- Linearizing the curl-free symmetry for the instantaneous velocity. -/
private lemma symm_variation {f g v w : AsymptoticVector3 → AsymptoticVector3} {x}
    (hf : Regular f) (hg : Regular g) (hv : Regular v) (hw : Regular w)
    (vac : ∀ᶠ y in 𝓝 (f x), (jacobianWithin univ v y).IsSymm ∧ (jacobianWithin univ w y).IsSymm) :
    ((jacobianWithin univ g x)ᵀ * jacobianWithin univ (v ∘ f) x +
      (jacobianWithin univ f x)ᵀ * jacobianWithin univ
        (fun z => w (f z) + jacobianWithin univ v (f z) *ᵥ g z) x).IsSymm := by
  let F : Field := fun s x => f x + s • g x
  let U : Field := fun s x => v x + s • w x
  let G : Field := fun s => U s ∘ F s
  have rf : Regular (uncurry F) :=
    (hf.after RegularOn.id.snd).add (RegularOn.id.fst.smul (hg.after RegularOn.id.snd))
  have ru : Regular (uncurry U) :=
    (hv.after RegularOn.id.snd).add (RegularOn.id.fst.smul (hw.after RegularOn.id.snd))
  have rg : Regular (uncurry G) := ru.after (RegularOn.id.fst.prod rf)
  have zf : F 0 = f := by ext z; simp [F]
  have zg : G 0 = v ∘ f := by ext z; simp [G, U, zf]
  have d (z) : HasRegularDerivAlongAt 0 (1 : 𝓡) (fun s => F s z) (g z) := by
    simpa using! (HasRegularDerivAlongAt.const (f z)).add
      ((HasRegularDerivAlongAt.id (x := (0 : 𝓡)) (v := 1)).smul (.const (g z)))
  have df : dt F 0 = g := funext (fun z => (d z).eqn)
  have dg : dt G 0 = fun z => w (f z) + jacobianWithin univ v (f z) *ᵥ g z := by
    funext z
    have dv := HasRegularDerivAlongAt.comp ⟨hv.atPoint, rfl⟩ (d z)
    have dw := HasRegularDerivAlongAt.comp ⟨hw.atPoint, rfl⟩ (d z)
    have k := (dv.add (HasRegularDerivAlongAt.id.smul dw)).eqn
    rw [one_smul, zero_smul, add_zero, zf] at k
    rw [add_comm, jacobianWithin_mulVec]
    exact k
  have dmat := (dt_jac rf 0 x).transpose.matMul (dt_jac rg 0 x)
  simp only [jac, zf, zg, df, dg] at dmat
  apply dmat.isSymm
  have ct := ((regular_time rf x).atPoint (x := 0)).diff.continuousAt
  rw [← zf] at vac
  filter_upwards [ct.eventually vac] with s hs
  apply symm ((regular_spatial rf s).atPoint) ((regular_spatial ru s).atPoint)
  have w0 := hw.atPoint (x := F s x)
  rw [show U s = v + (fun y => s • w y) by rfl, jacobianWithin_add (hv.atPoint).diff
    ((RegularAt.const s).smul w0).diff, jacobianWithin_smul_left]
  exact hs.1.add (hs.2.smul _)

end Symmetry

variable [FarApart] [Capacity]

namespace Reel

variable {c : Scene} (r : Reel c) {t : 𝓡} {x : AsymptoticVector3}

lemma A'_eq (ht : t ∈ times) (hx : x ∈ a.domain) :
    A' r.motion t x = r.B t x * r.A t x :=
  (r.d_A ht hx).eqn

lemma dA'_eq (ht : t ∈ times) (hx : x ∈ a.domain) :
    dA' r.motion t x = jac r.impulse t x := by
  refine (dt_jac r.regular_Y t x).eqn.trans (jacobianWithin_congr ?_)
  filter_upwards [a.isOpen_domain.mem_nhds hx] with y hy
  exact (r.d_Y ht hy).eqn

lemma A'_jac (ht : t ∈ times) (hx : x ∈ a.domain) :
    A' r.motion t x = jacobianWithin univ (r.v t ∘ r.F t) x :=
  (r.A'_eq ht hx).trans (jacobianWithin_comp ((regular_spatial r.vel.reg t).atPoint).diff
    (r.ok.regAt ht hx).diff).symm

lemma symmetric (ht : t ∈ times) (hx : x ∈ a.domain) :
    ((r.A t x)ᵀ * A' r.motion t x).IsSymm := by
  rw [r.A'_jac ht hx]
  exact symm (r.ok.regAt ht hx) ((regular_spatial r.vel.reg t).atPoint)
    (r.vel.vacuum ht (r.ok.in_zone ht hx)).1

lemma variation_symmetric (ht : t ∈ times) (hx : x ∈ a.domain) :
    ((r.motion.dA t x)ᵀ * A' r.motion t x + (r.A t x)ᵀ * dA' r.motion t x).IsSymm := by
  rw [r.A'_jac ht hx, r.dA'_eq ht hx]
  exact symm_variation (regular_spatial r.reg t) (regular_spatial r.regular_Y t)
    (regular_spatial r.vel.reg t) (regular_spatial r.variation.reg t) (by
      filter_upwards [isOpen_zone.mem_nhds (r.ok.in_zone ht hx)] with y hy
      exact ⟨(r.vel.vacuum ht hy).1, (r.variation.vacuum ht hy).1⟩)

lemma velocity_skin (ht : t ∈ times) :
    Skin a.domain (c.scout t) (dt r.F t) old :=
  (r.ok.after ht (r.vel.skin ht)).congr a.isOpen_domain (fun _ hx => (r.d_F ht hx).eqn)

end Reel

/-! ## CF: estimates in the middle -/

omit [Capacity] in
lemma span_middle (s : Stops) (i : Bool) :
    (win s i).span ⊆ middle :=
  (span_buffer s i).trans ((buffer_scan s i).trans (scan_window.trans shear_middle))

/-- Isotropic scout scale applicable in the middle. -/
abbrev bar := exp (-10 * a.ω)

lemma Script.disk_middle (d : Script) {t} (ht : t ∈ middle) :
    disk bar ⊆ d.scout t := by
  have e : d.κ t = 0 := by simp [Script.κ, d.k_middle ht]
  rw [Script.scout, e, sub_zero]
  exact fun _ g => ⟨g, (norm_le_pi_norm _ _).trans g⟩

namespace Reel

variable {c : Scene} (r : Reel c) {t : 𝓡} {x : AsymptoticVector3}

lemma size_Y (ht : t ∈ middle) :
    Skin a.domain (disk bar) (r.Y t) (old ^ 2) :=
  ((r.Y_skin (middle_times ht)).dirs (c.disk_middle ht)).mono
    (by rw [c.k_middle ht, norm_one, one_mul])

lemma size_impulse (ht : t ∈ middle) :
    Skin a.domain (disk bar) (r.impulse t) (old ^ 4) :=
  ((r.impulse_skin (middle_times ht)).dirs (c.disk_middle ht)).mono
    (by rw [c.k_middle ht, norm_one, one_mul])

lemma size_A (ht : t ∈ middle) :
    Skin a.domain (disk bar) (r.A t) (toll t) :=
  ((r.ok.jac_shape (middle_times ht)).dirs (c.disk_middle ht)).mono
    (by rw [c.k_middle ht, norm_one, mul_one])

lemma size_A' (ht : t ∈ middle) :
    Skin a.domain (disk bar) (A' r.motion t) (old ^ 2) := by
  have h := middle_times ht
  have j := ((r.B_skin h).dirs (c.disk_middle ht)).matMul (r.size_A ht)
  exact (j.congr a.isOpen_domain (fun _ hx => r.A'_eq h hx)).mono (by trop [])

lemma size_dA (ht : t ∈ middle) :
    Skin a.domain (disk bar) (r.motion.dA t) (old ^ 3) :=
  ((r.size_Y ht).jac a.isOpen_domain (Real.exp_pos _) Subset.rfl).mono (by trop [])

lemma size_dA' (ht : t ∈ middle) :
    Skin a.domain (disk bar) (dA' r.motion t) (old ^ 5) :=
  let j := (r.size_impulse ht).jac a.isOpen_domain (Real.exp_pos _) Subset.rfl
  (j.congr a.isOpen_domain (fun _ hx => r.dA'_eq (middle_times ht) hx)).mono (by trop [])

omit [Capacity] in
private lemma dirDerivWithin_bound {M : AsymptoticVector3 → AsymptoticMatrix3} {b}
    (h : Skin a.domain (disk bar) M b) (hb : b ≤ old ^ 3) (hx : x ∈ a.domain) (v) :
    ‖dirDerivWithin univ v M x‖ ≤ exp a.d * ‖v‖ :=
  ((h.jet x hx).dirDerivWithin_of_ball_subset (Real.exp_pos _)
    (fun _ g => mem_closedBall_zero_iff.mp g)
    v).norm.trans (by trop [hb])

end Reel

omit [Scale] [Capacity] in
lemma gain_bounds (i : Bool) : 10 ^ 9 * a.d ≤ gain i ∧ gain i ≤ 1.19 * a.p := by
  cases i <;> simp only [gain, Bool.false_eq_true, ↓reduceIte] <;> constructor <;>
    exact Real.exp_le_exp.mp (by trop [])

/-! ## Partial CF hypotheses -/

def Reel.fields {c} (r : Reel c) (H : Field) : Fields where
  B := r.B
  H := H
  U := r.dv

namespace Reel

variable {c : Scene} (r : Reel c) (i : Bool)

/-- It remains to verify just band and scan hypotheses. -/
lemma window
    (scan : ∃ o, ScanHyp a r.motion (win c.stops i) o)
    (band : ∀ x ∈ a.core,
      Band (win c.stops i) (fun t => r.A t x) (exp a.d) ∧
      Band (win c.stops i) (fun t => A' r.motion t x) (exp a.d)) :
    WindowHyp a r.motion (win c.stops i) c.r where
  omega := rfl
  gain := (gain_bounds i).1
  cost := (gain_bounds i).2
  span := span_times _ _
  regular_r := r.sound.reg
  r_bound _ ht := (r.sound.norm _ (span_times _ _ ht)).trans (by trop [])
  clock _ _ := rfl
  scan := scan
  symm _ hx _ ht := r.symmetric (span_times _ _ ht) (a.core_subset_domain hx)
  tangent _ hx _ ht := r.variation_symmetric (span_times _ _ ht) (a.core_subset_domain hx)
  band_A _ hx := (band _ hx).1
  band_A' _ hx := (band _ hx).2
  var _ hx _ ht :=
    ((r.size_dA (span_middle _ _ ht)).norm (a.core_subset_domain hx)).trans (by trop [])
  var' _ hx _ ht :=
    ((r.size_dA' (span_middle _ _ ht)).norm (a.core_subset_domain hx)).trans (by trop [])
  dir _ hx _ ht := dirDerivWithin_bound (r.size_A (span_middle _ _ ht))
    (by trop []) (a.core_subset_domain hx)
  dir' _ hx _ ht :=
    dirDerivWithin_bound (r.size_A' (span_middle _ _ ht)) (by trop []) (a.core_subset_domain hx)

lemma kinematics {H : Field} (reg : Regular (uncurry H))
    (approx : ∀ t ∈ (win c.stops i).span, ∀ y ∈ zone,
      ‖r.v t y - H t y‖ ≤ exp (-gain i) ∧
      ‖r.gradient t y - jac H t y‖ ≤ exp (-gain i) ∧
      ‖dt H t y‖ ≤ exp a.d)
    (band : ∀ x ∈ a.core, Band (win c.stops i) (fun t => r.B t x) (exp a.d)) :
    Kinematics a r.motion (win c.stops i) (r.fields H) := by
  refine ⟨reg, band, fun x hx t ht => ?_⟩
  have g := a.core_subset_domain hx
  have h := span_times _ _ ht
  have l := span_middle _ _ ht
  obtain ⟨v, w, d⟩ := approx _ ht _ (r.ok.in_zone h g)
  have e : dt r.motion.F t x = r.v t (r.F t x) := (r.d_F h g).eqn
  have f : dt r.motion.Y t x = r.impulse t x := (r.d_Y h g).eqn
  exact {
    pos := ((r.ok.skin h).norm g).trans (by trop [])
    vel := ((r.velocity_skin h).norm g).trans (by trop [])
    posVar := ((r.size_Y l).norm g).trans (by trop [])
    velVar := by rw [f]; exact ((r.size_impulse l).norm g).trans (by trop [])
    velApprox := by rw [e]; exact v
    gradApprox := w
    velRate := d
    tangent := r.A'_eq h g
    variation := f
  }

end Reel

end StableCascade.SensingAperture

end

end OAI.MathematicalPhysics.NavierStokes

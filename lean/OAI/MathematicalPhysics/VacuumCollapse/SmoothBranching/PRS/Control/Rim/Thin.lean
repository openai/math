module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.StabLaserFastJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CircleOp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Constraint wave in a thin slab

Estimates used in closing the radiation control construction (independence
corollary). Compare III.E, “The oscillatory constraints”, of PRS. We
implement a version of the local induction there, directly at the
evaluation frequency. We can work on a very thin collar of the seam
(the annulus); to close, one essentially integrates a single flux.

Main results:

* `Scannable.recover`: If a periodic profile is small after evaluation at
  phase Kφ, recover the bound on the actual profile. Literally move to
  nearby points with specified phase. This doesn't lose powers: we scan at
  wavelength scale while interpolating at larger scale, so we can absorb
  the derivative cost.
* `Thin.Setting.faint`: A periodic profile C evaluated at Kφ solves a
  wave inequality. Have negligible trace at all angles on a seam, and
  negligible mean normal data. Then C itself is negligible throughout a
  thin slab.

Here is the idea for the second result. Use normalized coordinates
`x : V 4`. Write a = K^(−1/4), estimate up to subpower losses, and
continue to write derivatives at fixed angle as in ordinary spacetime.
Let Z = K ∂θC. Since the wave principal coefficient A is symmetric,
we can write the leading terms as a divergence of fluxes

    Fⱼ = ∂ⱼC + 2 ∂ⱼφ Z.

Use the **thin slab** of width a² in the normal direction within a halo
of radius a. We can freeze a vector e (a frozen metric-normal) so that
the jth column of A decomposes precisely into

    Tⱼ + (eⱼ / ∂ₑσ) e,

where σ is the seam defining function, e is transverse and Tⱼ is
tangential to within order a.

Suppose C ≤ a² D and Z ≤ D on this slab (`Prior`), with D a power
scale. Interpolation gives F ≤ D there. Tangential derivatives cost 1/a
rather than 1/a²; in particular that applies to Tⱼ. Thus the leading
piece in the divergence, up to a bounded factor and O(D/a), is simply

    ∂ₑ F(e).

And all other terms from the wave are at most D/a, even the one that has
an extra K, thanks to the eikonal estimate. This gives ∂ₑ F(e) ≤ D/a at
evaluation, hence everywhere by scanning (`flux_de`).

The mean of F(e) is just the mean of ∂ₑ C; and the angular variation
of ∂ₑ C is at most a D by commuting derivatives (`de_of_mean`).

* Thus on the seam F(e) ≤ a D by the data.
* Integrate along e to get the same throughout.
* Thus ∂ₑ C ≤ a D (mean + angular variation).
* Recover improved Z from the flux definition, using phase
  transversality where necessary; recover improved C by integrating
  again.

Hence we can replace D by a D; iterate to prove the claim.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Ultra Stab.Laser Filter
open scoped FastInstances FastInstances.Normed

section Scan

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {b : Budget} {w : Scale}
variable {A B D : Hy ℝ}

/-! ## Iterating a power gain -/

lemma power_save (h : B ≲[w.poly] A) : ∃ k : ℕ, B * w.a ^ k ≲[w.sub] A := by
  obtain ⟨n, hn⟩ := w.poly_iff.mp h
  refine ⟨4*n, .of_abs_le ?_⟩
  filter_upwards [hn, w.a_pow, w.K_pos] with i hi e p
  rw [pow_mul, e, inv_pow, ← div_eq_mul_inv, abs_div, abs_of_pos (pow_pos p n),
    div_le_iff₀ (pow_pos p n), mul_comm]
  exact hi

lemma negl_of_test (h : ∀ A : Hy ℝ, 1 ≲[w.poly] A → B ≲[w.sub] A) :
    B ≺[w.poly] 1 := by
  intro g
  have l : 1 ≲[w.poly] w.a * B := by ugrow [w.a_poly.2, g]
  apply w.a_sub
  ugrow [h _ l, g.nz (.of_forall one_ne_zero)]

lemma test_of_negl (h : B ≺[w.poly] 1) (lo : 1 ≲[w.poly] A) : B ≲[w.sub] A :=
  ((h.trans_bound lo).antitone w.sub_le).bound

lemma ratchet (P : Hy ℝ → Prop)
    (mono : ∀ X Y : Hy ℝ, P X → X ≲[w.sub] Y → P Y)
    (start : P B)
    (step : ∀ D : Hy ℝ, P D → A ≲[w.sub] w.a * D → P (w.a * D))
    (cost : B ≲[w.poly] A) :
    P A := by
  suffices H : ∀ (k : ℕ) (X : Hy ℝ), A ≲[w.sub] X → B * w.a ^ k ≲[w.sub] X → P X from
    let ⟨_, hk⟩ := power_save cost
    H _ _ .rfl hk
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, mul_one]
    exact fun _ _ => mono _ _ start
  | succ k ih =>
    intro X l r
    simp only [pow_succ, ← mul_assoc] at r
    have p : P (X / w.a) := ih _ (by ugrow [l, w.a_sub, w.a_pos]) (by ugrow [r, w.a_pos])
    exact mono _ _ (step _ p (by ugrow [l, w.a_pos])) (by ugrow [])

/-! ## Derivative cost on a small scale -/

/-- Nonzero interpolation scale at most `a`. -/
structure ShortStep (w : Scale) (s : Hy ℝ) : Prop where
  nz : Ev (s ≠ 0)
  bound : s ≲[w.sub] w.a

lemma small_a (w : Scale) : ShortStep w w.a := ⟨w.a_pos.mono ne_of_gt, .rfl⟩

lemma small_sq (w : Scale) : ShortStep w (w.a ^ 2) :=
  ⟨by ugrow [w.a_pos], by ugrow [w.a_sub]⟩

variable {s : Hy ℝ} {f : Hy (E → F)} {x v : Hy E}

lemma interp (hs : ShortStep w s)
    (h : ∀ y : Hy E, ‖y-x‖ ≲[w.sub] s →
      AllJetAt w.sub B f y ∧ ‖f y‖ ≲[w.sub] A)
    (cost : B ≲[w.poly] A) :
    ‖fderiv ℝ f x‖ ≲[w.sub] A / s := by
  obtain ⟨k, hk⟩ := power_save cost
  have cone : InterpCone w.sub (fun y => ‖y-x‖ ≲[w.sub] s) x s :=
    InterpCone.halo'.mono fun _ g => by ugrow [g]
  have g : B * s ^ (k+1) ≲[w.sub] A := by
    simp only [pow_succ, ← mul_assoc]
    exact ((Budget.Bound.rfl.mul (hs.bound.pow k)).trans hk).mul_right
      (hs.bound.trans w.a_sub.bound)
  have r := cone.iter_interp (.const (k+1)) (fun y hy => (h y hy).2)
    (fun y hy => (h y hy).1 _) .rfl g (j := 1) (.of_forall (Nat.succ_le_succ (Nat.zero_le k)))
  simp only [norm_iteratedFDeriv_one, pow_one] at r
  ugrow [r, hs.nz]

lemma center_jet (b : Budget) (x : Hy E) : AllJetAt b 1 (fun y => y-x) x := by
  simp only [sub_eq_neg_add]
  refine AllJetAt.comp_add_left (-x) (.id ?_)
  simp only [neg_add_cancel]
  exact .norm_zero_bound

lemma line_jet {t : Hy ℝ} (hv : ‖v‖ ≲[b] 1)
    (h : AllJetAt b A f (x + t • v)) :
    AllJetAt b A (fun u => f (x + u • v)) t := by
  refine AllJetAt.comp_centered (f := fun u : ℝ => x + u • v) h ?_
  simp only [add_sub_add_left_eq_sub, ← sub_smul]
  simpa only [one_mul] using (center_jet b t).smul (.const hv)

lemma jet_diff (h : AllJetAt b A f x) : Ev (DifferentiableAt ℝ f x) :=
  (h 1).cd.mono fun g => g.differentiableAt (by simp)

lemma line_der {f : E → F} {x v : E} {t : ℝ} (h : DifferentiableAt ℝ f (x + t • v)) :
    HasDerivAt (fun u : ℝ => f (x + u • v)) (fderiv ℝ f (x + t • v) v) t := by
  have a : HasDerivAt (fun u : ℝ => x + u • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  exact h.hasFDerivAt.comp_hasDerivAt t a

lemma interp_dir (hs : ShortStep w s)
    (h : ∀ t : Hy ℝ, t ≲[w.sub] s →
      AllJetAt w.sub B f (x + t • v) ∧ ‖f (x + t • v)‖ ≲[w.sub] A)
    (cost : B ≲[w.poly] A) (hv : ‖v‖ ≲[w.sub] 1) :
    ‖fderiv ℝ f x v‖ ≲[w.sub] A / s := by
  let g : Hy (ℝ → F) := fun t => f (x + t • v)
  have j : ‖fderiv ℝ g 0‖ ≲[w.sub] A / s := by
    refine interp hs (fun t ht => ?_) cost
    obtain ⟨u, v⟩ := h t (by ugrow [ht])
    exact ⟨line_jet hv u, v⟩
  refine .norm_of_le ?_ j
  filter_upwards [jet_diff (h 0 .zero).1] with i hi
  have e : deriv g 0 = fderiv ℝ f x v :=
    (line_der hi).deriv.trans (by rw [zero_smul, add_zero])
  rw [← e, ← fderiv_apply_one_eq_deriv]
  simpa only [norm_one, mul_one] using (fderiv ℝ g 0).le_opNorm 1

/-! ## Mean value estimates and hitting a level -/

open Set

private lemma of_uIcc {t : Hy ℝ} (ht : Ev (t ∈ uIcc 0 s)) : t ≲[b] s :=
  .of_abs_le (ht.mono fun h => by simpa only [sub_zero] using abs_sub_left_of_mem_uIcc h)

lemma along_real {g g' : Hy (ℝ → F)}
    (h : ∀ t : Hy ℝ, t ≲[b] s →
      Ev (HasDerivAt g (g' t) t) ∧ ‖g' t‖ ≲[b] A) :
    ‖g s - g 0‖ ≲[b] A * s := by
  have d : Ev (∀ t ∈ uIcc 0 s, HasDerivAt g (g' t) t) :=
    ev_forall.mpr fun t => ev_imp.mpr fun e => (h t (of_uIcc e)).1
  obtain ⟨M, m, pos, e⟩ := b.uniform (· ∈ uIcc 0 s) (fun t => ‖g' t‖) (fun _ => A)
    (fun t e => (h t (of_uIcc e)).2)
  refine ⟨M, m, pos, ?_⟩
  filter_upwards [d, e] with i d e
  have q := (convex_uIcc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (d t ht).hasDerivWithinAt)
    (fun t ht => (le_abs_self _).trans (e t ht)) left_mem_uIcc right_mem_uIcc
  rw [abs_of_nonneg (norm_nonneg _), abs_mul, ← mul_assoc]
  rwa [sub_zero, Real.norm_eq_abs] at q

lemma along
    (h : ∀ t : Hy ℝ, t ≲[b] s →
      Ev (DifferentiableAt ℝ f (x + t • v)) ∧ ‖fderiv ℝ f (x + t • v) v‖ ≲[b] A) :
    ‖f (x + s • v) - f x‖ ≲[b] A * s := by
  simpa only [zero_smul, add_zero] using
    along_real (g := fun t => f (x + t • v)) (g' := fun t => fderiv ℝ f (x + t • v) v)
      (fun t e => ⟨(h t e).1.mono line_der, (h t e).2⟩)

variable {y : Hy E}

lemma move_cost (hy : ‖y-x‖ ≲[b] s)
    (h : ∀ z : Hy E, ‖z-x‖ ≲[b] s → Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z‖ ≲[b] A) :
    ‖f y - f x‖ ≲[b] A * s := by
  suffices ‖f (x + (1:ℝ) • (y-x)) - f x‖ ≲[b] (A * s) * 1 by
    simpa only [one_smul, add_sub_cancel, mul_one]
  refine along (fun t e => ?_)
  obtain ⟨d, r⟩ := h (x + t • (y-x)) (by simp only [add_sub_cancel_left]; vgrow [e, hy])
  exact ⟨d, .norm_of_le (.of_forall (ContinuousLinearMap.le_opNorm ..)) (r.mul hy)⟩

lemma move_one (hy : ‖y-x‖ ≲[b] s)
    (h : ∀ z : Hy E, ‖z-x‖ ≲[b] s → AllJetAt b 1 f z) :
    ‖f y - f x‖ ≲[b] s := by
  simpa only [one_mul] using
    move_cost hy fun z e => ⟨jet_diff (h z e), (h z e).fderiv.val⟩

lemma move_two (hy : ‖y-x‖ ≲[b] s)
    (h : ∀ z : Hy E, ‖z-x‖ ≲[b] s → AllJetAt b 1 f z) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≲[b] s ^ 2 := by
  let g : Hy (E → F) := fun z => f z - fderiv ℝ f x z
  have eq : Ev (f y - f x - fderiv ℝ f x (y-x) = g y - g x) :=
    .of_forall (by
      intro
      rw [map_sub, sub_sub_sub_comm])
  simp only [sq]
  refine (Budget.Bound.norm_ev_eq eq).trans ?_
  refine move_cost (f := g) hy fun z e => ?_
  have d : Ev (HasFDerivAt g (fderiv ℝ f z - fderiv ℝ f x) z) :=
    (jet_diff (h z e)).mono fun d => d.hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt
  refine ⟨d.mono HasFDerivAt.differentiableAt, ?_⟩
  exact (Budget.Bound.norm_ev_eq (d.mono HasFDerivAt.fderiv)).trans
    (move_one e fun z e => (h z e).fderiv)

private lemma between_dbl {p q d : ℝ} (h : |q-p-2*d| ≤ |d|) :
    p+d ∈ uIcc p q := by
  rw [abs_le] at h
  rw [mem_uIcc]
  rcases le_total 0 d with l|l
  · rw [abs_of_nonneg l] at h
    left; constructor <;> linarith
  · rw [abs_of_nonpos l] at h
    right; constructor <;> linarith

variable {φ : Hy (E → ℝ)}

/-- Find a level set in a specified direction. -/
lemma hit (hs : s ≺[b] 1)
    (h : ∀ z : Hy E, ‖z-x‖ ≲[b] s → AllJetAt b 1 φ z)
    (hv : ‖v‖ ≲[b] 1) (low : 1 ≲[b] fderiv ℝ φ x v)
    {d : Hy ℝ} (hd : d ≲[b] s) :
    ∃ t : Hy ℝ, t ≲[b] s ∧ Ev (φ (x + t • v) = φ x + d) := by
  let t : Hy ℝ := 2*d / fderiv ℝ φ x v
  have td : t ≲[b] d := by unfold t; ugrow [low]
  have close {u : Hy ℝ} {r : Hy ℝ} (hu : u ≲[b] r) :
      ‖x + u • v - x‖ ≲[b] r := by
    simp only [add_sub_cancel_left]
    vgrow [hu, hv]
  have err := move_two (close td) fun z e => h z (e.trans hd)
  simp only [add_sub_cancel_left, map_smul, smul_eq_mul, Real.norm_eq_abs] at err

  have lt : Ev (|φ (x + t • v) - φ x - t * fderiv ℝ φ x v| ≤ |d|) := by
    ugrow [err, hd.trans_strict hs]
  have cont : Ev (ContinuousOn (fun u : ℝ => φ (x + u • v)) (uIcc 0 t)) :=
    ev_forall.mpr fun u => ev_imp.mpr fun e =>
      (jet_diff (h _ (close (((of_uIcc e).trans td).trans hd)))).mono fun g =>
        (line_der g).continuousAt.continuousWithinAt
  have found : Ev (∃ u ∈ uIcc 0 t, φ (x + u • v) = φ x + d) := by
    filter_upwards [lt, cont, low.nz (.of_forall one_ne_zero)] with i li ci nz
    apply intermediate_value_uIcc ci
    rw [zero_smul, add_zero]
    rw [show t * fderiv ℝ φ x v = 2*d from div_mul_cancel₀ _ nz] at li
    exact between_dbl li
  obtain ⟨u, e⟩ := ev_exists.mp found
  obtain ⟨eu, ep⟩ := ev_and.mp e
  exact ⟨u, ((of_uIcc eu).trans td).trans hd, ep⟩

/-! ## Phase scanning -/

open scoped Real

private lemma hit_phase (h : ∀ z : Hy E, ‖z-x‖ ≲[w.sub] w.K⁻¹ → AllJetAt w.sub 1 φ z)
    (hv : ‖v‖ ≲[w.sub] 1) (low : 1 ≲[w.sub] fderiv ℝ φ x v) (θ : Hy ℝ) :
    ∃ (y : Hy E) (n : Hy ℤ), ‖y-x‖ ≲[w.sub] w.K⁻¹ ∧ Ev (w.K * φ y = θ + n • (2*π)) := by
  have turn : Ev (∃ n : ℤ, θ + n • (2*π) ∈ Ico (w.K * φ x) (w.K * φ x + 2*π)) :=
    .of_forall (existsUnique_add_zsmul_mem_Ico Real.two_pi_pos ..).exists
  obtain ⟨n, hn⟩ := ev_exists.mp turn
  let gap : Hy ℝ := θ + n • (2*π) - w.K * φ x
  have g : gap ≲[w.sub] 1 := by
    refine (Budget.Bound.of_le (hn.mono fun e => sub_nonneg.mpr e.1) ?_).trans (.const (2*π))
    exact hn.mono fun e => sub_le_iff_le_add'.mpr e.2.le
  have d : gap / w.K ≲[w.sub] w.K⁻¹ := by ugrow [g]
  obtain ⟨t, ht, e⟩ := hit (by ugrow [w.K_sub]) h hv low d
  refine ⟨x + t • v, n, ?_, ?_⟩
  · simp only [add_sub_cancel_left]
    vgrow [ht, hv]
  · filter_upwards [e, w.K_pos] with i e p
    rw [e, mul_add, mul_div_cancel₀ _ p.ne']
    exact add_sub_cancel ..

variable {g : Hy (E × ℝ → F)}

lemma slice_jet {θ : Hy ℝ} (h : AllJetAt b A g (x, θ)) :
    AllJetAt b A (fun y => g (y, θ)) x := by
  refine AllJetAt.comp_centered (f := fun y => (y, θ)) h ?_
  simp only [Prod.mk_sub_mk, sub_self]
  exact (center_jet b x).prodMk .zero

/-- At points where the phase may degenerate, require the profile not to
depend on the angle. -/
structure Scannable (w : Scale) (P : Hy ℝ) (S : Hy E → Prop)
    (φ : Hy (E → ℝ)) (g : Hy (E × ℝ → F)) : Prop where
  thick {x y : Hy E} : S x → ‖y-x‖ ≲[w.sub] w.a ^ 2 → S y
  phase {x : Hy E} : S x → AllJetAt w.sub 1 φ x
  jet {x : Hy E} (θ : Hy ℝ) : S x → AllJetAt w.sub P g (x, θ)
  per {x : Hy E} : S x → Ev (Function.Periodic (fun u => g (x, u)) (2*π))
  either {x : Hy E} : S x →
    (∃ v : Hy E, ‖v‖ ≲[w.sub] 1 ∧ 1 ≲[w.sub] fderiv ℝ φ x v) ∨
    Ev (∀ u t, g (x, u) = g (x, t))

namespace Scannable

variable {P : Hy ℝ} {S : Hy E → Prop} (H : Scannable w P S φ g)
include H

private lemma across {θ : Hy ℝ} (hx : S x) (hy : ‖y-x‖ ≲[w.sub] w.K⁻¹)
    (h : ∀ z : Hy E, S z → ‖g (z, θ)‖ ≲[w.sub] A) (cost : P ≲[w.poly] A) :
    ‖g (x, θ) - g (y, θ)‖ ≲[w.sub] w.a * A := by
  have e : A / w.a^2 * w.K⁻¹ ≲[w.sub] w.a * A := by ugrow [w.a_pow, w.a_sub]
  refine .norm_gap_symm ((move_cost (f := fun z => g (z, θ)) hy ?_).trans e)
  intro z hz
  have sz := H.thick hx (hz.trans (by ugrow [w.a_pow, w.a_sub]))
  refine ⟨jet_diff (slice_jet (H.jet θ sz)), interp (small_sq w) (fun u hu => ?_) cost⟩
  have su := H.thick sz hu
  exact ⟨slice_jet (H.jet θ su), h _ su⟩

theorem recover
    (he : ∀ x : Hy E, S x → ‖g (x, w.K * φ x)‖ ≲[w.sub] A)
    (cost : P ≲[w.poly] A) (θ : Hy ℝ) :
    ∀ x : Hy E, S x → ‖g (x, θ)‖ ≲[w.sub] A := by
  refine ratchet (fun D => ∀ x : Hy E, S x → ‖g (x, θ)‖ ≲[w.sub] D)
    (fun _ _ p c _ hx => (p _ hx).trans c)
    (fun _ hx => (H.jet _ hx).val) ?_ cost
  intro D h side x hx
  rcases H.either hx with ⟨v, hv, low⟩|quiet
  · have thick {y : Hy E} (hy : ‖y-x‖ ≲[w.sub] w.K⁻¹) : S y :=
      H.thick hx (hy.trans (by ugrow [w.a_pow, w.a_sub]))
    obtain ⟨y, n, hy, hn⟩ := hit_phase (fun z e => H.phase (thick e)) hv low θ
    have sy := thick hy
    have eq : Ev (g (y, θ) = g (y, w.K * φ y)) := by
      filter_upwards [H.per sy, hn] with i p n'
      rw [n']
      exact (p.zsmul n θ).symm
    have pc : P ≲[w.poly] D := cost.trans ((side.trans
      (w.a_sub.bound.mul_left .rfl)).mono w.sub_le)
    simpa only [sub_add_cancel] using
      (H.across hx hy h pc).norm_add
        ((Budget.Bound.norm_ev_eq eq).trans ((he _ sy).trans side))
  · refine (Budget.Bound.norm_ev_eq ?_).trans ((he _ hx).trans side)
    exact quiet.mono fun e => e _ _

theorem recover_negl
    (he : ∀ x : Hy E, S x → ‖g (x, w.K * φ x)‖ ≺[w.poly] 1)
    (cost : P ≲[w.poly] 1) (θ : Hy ℝ) (hx : S x) :
    ‖g (x, θ)‖ ≺[w.poly] 1 :=
  negl_of_test fun _ lo =>
    H.recover (fun _ h => test_of_negl (he _ h) lo) (cost.trans lo) θ x hx

end Scannable

end Scan

/-! ## A thin slab around the seam -/

open WJ
open scoped Real Topology Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

namespace Thin

local notation "X" => V 4
local notation "Xθ" => X × ℝ
local notation "Idx" => Fin 4

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Profile evaluated on the fast phase. -/
def field (K : ℝ) (φ : X → ℝ) (C : Xθ → E) (x : X) : E :=
  C (x, K * φ x)

/-- Scaled angular derivative of profile. -/
def zeta (K : ℝ) (C : Xθ → E) : Xθ → E := K • dTheta C

def dx (v : X) (f : Xθ → E) (z : Xθ) : E :=
  fderiv ℝ f z (v, 0)

def flux (K : ℝ) (φ : X → ℝ) (C : Xθ → E) (v : X) (z : Xθ) : E :=
  dx v C z + (2 * fderiv ℝ φ z.1 v) • zeta K C z

structure Scene (E : Type) where
  /-- Seam defining function. -/
  σ : Hy (X → ℝ)
  /-- Center. -/
  o : Hy X
  /-- Direction of integration. -/
  e : Hy X
  /-- Wave coefficient. -/
  A : Hy (X → Mat 4 4)
  /-- Phase. -/
  φ : Hy (X → ℝ)
  /-- Profile. -/
  C : Hy (Xθ → E)
  /-- Fixed polynomial bound for slow-variable jets. -/
  P : Hy ℝ

/-- Halo in normalized coordinates. -/
def Halo (w : Scale) (s : Scene E) (x : Hy X) : Prop :=
  ‖x - s.o‖ ≲[w.sub] w.a

def Slab (w : Scale) (s : Scene E) (x : Hy X) : Prop :=
  Halo w s x ∧ s.σ x ≲[w.sub] w.a ^ 2

/-- Assumptions of the thin slab lemma. Pointwise, in a halo of the
center point. The direction `e` is frozen and close to `A∇σ` throughout.
Require phase transversality and an eikonal estimate; waive these
where `C` locally has no oscillation. The evaluated field solves a wave
estimate homogeneous up to negligible error — expressed
here by allowing a floor at any power, so no uniform witness required. -/
structure Setting (w : Scale) (s : Scene E) : Prop where
  poor : s.P ≲[w.poly] 1
  dir : ‖s.e‖ ≲[w.sub] 1
  level {x : Hy X} : Halo w s x → AllJetAt w.sub 1 s.σ x
  mat {x : Hy X} : Halo w s x → ‖s.A x‖ ≲[w.sub] 1
  sym {x : Hy X} : Halo w s x → Ev (s.A x).IsSymm
  normal {x : Hy X} : Halo w s x → ∀ j : Idx,
    fderiv ℝ s.σ x (fun i => s.A x i j) - s.e j ≲[w.sub] w.a
  crosses {x : Hy X} : Halo w s x → 1 ≲[w.sub] fderiv ℝ s.σ x s.e
  phase {x : Hy X} : Halo w s x → AllJetAt w.sub 1 s.φ x
  jet {x : Hy X} : Halo w s x → ∀ θ : Hy ℝ, AllJetAt w.sub s.P s.C (x, θ)
  per {x : Hy X} : Halo w s x →
    Ev (∀ᶠ y in 𝓝 x, Function.Periodic (fun t => s.C (y, t)) (2*π))
  activity {x : Hy X} : Halo w s x →
    ((1 ≲[w.sub] fderiv ℝ s.φ x s.e) ∧ (symb (s.A x) (grad s.φ x) ≲[w.sub] w.K⁻¹))
      ∨ Ev (∀ᶠ y in 𝓝 x, ∀ t u, s.C (y, t) = s.C (y, u))
  wave {x : Hy X} {D : Hy ℝ} : Halo w s x → 1 ≲[w.poly] D →
    ‖j1 (field w.K s.φ s.C) x‖ ≲[w.sub] D →
    ‖boxJet (s.A x) (hess (field w.K s.φ s.C) x)‖ ≲[w.sub] D
  trace {x : Hy X} : Halo w s x → Ev (s.σ x = 0) →
    ∀ θ : Hy ℝ, ‖s.C (x, θ)‖ ≺[w.poly] 1
  trace_mean {x : Hy X} : Halo w s x → Ev (s.σ x = 0) →
    ‖fderiv ℝ (fun y => circleMean (fun θ => s.C (y, θ))) x‖ ≺[w.poly] 1

def basis (i : Idx) : X := Pi.single i 1
def column (a : Mat 4 4) (j : Idx) : X := fun i => a i j
def tangent (a : Mat 4 4) (e : X) (c : ℝ) (j : Idx) : X :=
  column a j - (e j / c) • e

section Algebra
open SmoothBranching.Extensions

/-! ### Exact identities for the flux -/

variable {x v : X} {φ : X → ℝ} {C : Xθ → E} {K : ℝ}

lemma jet_eq
    (hc : ContDiffAt ℝ 2 C (x, K * φ x))
    (hp : ContDiffAt ℝ 2 φ x) :
    j2 (field K φ C) x =
      beatFull 1 0 (K • jCov φ x) (jFast C (x, K * φ x)) := by
  have a : angle (K • φ) 1 = fun y => (y, K * φ y) := by
    funext y
    simp only [angle, inv_one, one_mul, Pi.smul_apply, smul_eq_mul]
  have h := jet_modulated (v := C) (φ := K • φ) (g := 0)
    one_ne_zero contDiffAt_const (contDiffAt_const.smul hp) (by rw [a]; exact hc)
  rw [a, one_smul, zero_add, jCov_smul, reads_j2.zero] at h
  exact h

lemma grad_eq
    (hc : ContDiffAt ℝ 2 C (x, K * φ x))
    (hp : ContDiffAt ℝ 2 φ x) (i : Idx) :
    grad (field K φ C) x i =
      dx (basis i) C (x, K * φ x) + grad φ x i • zeta K C (x, K * φ x) := by
  change (j2 _ _).1.2 i = _
  rw [jet_eq hc hp]
  simp only [beatFull, beat, zero_add, one_smul]
  rw [zeta, Pi.smul_apply, ← mul_smul, mul_comm _ K]
  rfl

variable {z : Xθ}

lemma dx_flux
    (hc : ContDiffAt ℝ 2 C z)
    (hp : ContDiffAt ℝ 2 φ z.1) (K : ℝ) (i j : Idx) :
    dSpace i (flux K φ C (basis j)) z =
      dSpace i (dSpace j C) z +
      ((2 * grad φ z.1 j) • dSpace i (zeta K C) z + (2 * hess φ z.1 i j) • zeta K C z) := by
  have hd := (cd_dSpace hc j (m := 1) le_rfl).differentiableAt one_ne_zero
  have ht : DifferentiableAt ℝ (zeta K C) z :=
    ((cd_dTheta hc (m := 1) le_rfl).differentiableAt one_ne_zero).const_smul K
  have hj := (hp.pd j (m := 1) le_rfl).differentiableAt one_ne_zero
  have hs := (hj.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ))).const_smul (2 : ℝ)
  exact DFunLike.congr_fun (hd.hasFDerivAt.add (hs.smul ht.hasFDerivAt)).fderiv (basis i, 0)

lemma hess_eq
    (hc : ContDiffAt ℝ 2 C (x, K * φ x))
    (hp : ContDiffAt ℝ 2 φ x) (i j : Idx) :
    let z := (x, K * φ x)
    hess (field K φ C) x i j =
      dSpace i (flux K φ C (basis j)) z +
      (grad φ x i • dSpace j (zeta K C) z - grad φ x j • dSpace i (zeta K C) z) -
      hess φ x i j • zeta K C z +
      (grad φ x i * grad φ x j) • K • dTheta (zeta K C) z := by
  intro z
  change (j2 _ _).2 i j = _
  rw [jet_eq hc hp, dx_flux hc hp]
  simp only [beatFull, beat, zero_add, one_smul, inv_one, zeta,
    dSpace_smul, dTheta_smul, Pi.smul_apply]
  change dSpace i (dSpace j C) z +
      ((K * grad φ x i) • dSpace j (dTheta C) z +
        (K * grad φ x j) • dSpace i (dTheta C) z +
        (K * hess φ x i j) • dTheta C z) +
      ((K * grad φ x i) * (K * grad φ x j)) • dTheta (dTheta C) z = _
  refine congrArg₂ (· + ·) ?_ ?_

  · rw [mul_comm K (grad φ x i), mul_comm K (grad φ x j), mul_comm K (hess φ x i j)]
    simp only [mul_smul, two_smul ℝ, z]
    abel
  · rw [mul_mul_mul_comm, mul_comm (K * K), mul_smul, mul_smul K]

variable {a : Mat 4 4}

lemma skew (ha : a.IsSymm) (T : Idx → Idx → E) :
    (∑ i, ∑ j, a i j • T i j) = ∑ i, ∑ j, a i j • T j i := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [ha.apply]

lemma wave_as_div
    (ha : a.IsSymm) (hc : ContDiffAt ℝ 2 C (x, K * φ x))
    (hp : ContDiffAt ℝ 2 φ x) :
    let z := (x, K * φ x)
    boxJet a (hess (field K φ C) x) =
      boxJet a (fun i j => dSpace i (flux K φ C (basis j)) z)
        - boxJet a (hess φ x) • zeta K C z
        + symb a (grad φ x) • K • dTheta (zeta K C) z := by
  dsimp only
  simp only [symb, boxJet, hess_eq hc hp, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [skew ha (fun i j => grad φ x i • dSpace j (zeta K C) (x, K * φ x)), sub_self, add_zero]
  simp only [smul_eq_mul, Finset.sum_smul, mul_smul]

lemma dx_expand (v : X) (C : Xθ → E) (z : Xθ) :
    dx v C z = ∑ i, v i • dSpace i C z :=
  clm_apply_eq_sum ((fderiv ℝ C z).comp (ContinuousLinearMap.inl ℝ X ℝ)) v

lemma flux_expand (v : X) :
    flux K φ C v = ∑ j, v j • flux K φ C (basis j) := by
  funext z
  rw [Finset.sum_apply]
  exact clm_apply_eq_sum
    (((fderiv ℝ C z).comp (ContinuousLinearMap.inl ℝ X ℝ)) +
      ((2:ℝ) • fderiv ℝ φ z.1).smulRight (zeta K C z)) v

lemma dx_expand_flux (e : X)
    (hd : ∀ j, DifferentiableAt ℝ (flux K φ C (basis j)) z) :
    dx e (flux K φ C e) z = ∑ j, e j • dx e (flux K φ C (basis j)) z := by
  rw [flux_expand, dx, fderiv_sum (fun j _ => (hd j).const_smul _),
    sum_apply]
  simp only [fderiv_const_smul_field]
  rfl

lemma div_eq (a : Mat 4 4) (e : X) (c : ℝ)
    (hd : ∀ j, DifferentiableAt ℝ (flux K φ C (basis j)) z) :
    boxJet a (fun i j => dSpace i (flux K φ C (basis j)) z) =
      (∑ j, dx (tangent a e c j) (flux K φ C (basis j)) z) +
        c⁻¹ • dx e (flux K φ C e) z := by
  rw [dx_expand_flux _ hd, Finset.smul_sum, ← Finset.sum_add_distrib, boxJet, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => (dx_expand (column a j) _ _).symm.trans ?_
  have t : (tangent a e c j, 0) =
      (column a j, (0:ℝ)) - (c⁻¹ * e j) • (e, 0) := by
    simp [tangent, div_eq_inv_mul]
  simp only [dx, t, map_sub, map_smul, mul_smul, sub_add_cancel]

lemma dx_dTheta (v : X) (hc : ContDiffAt ℝ 2 C z) :
    dTheta (dx v C) z = dx v (dTheta C) z := by
  have d := (hc.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  unfold dTheta dx
  have q (u : Xθ) : fderiv ℝ (fun y => fderiv ℝ C y u) z =
      (ContinuousLinearMap.apply ℝ E u).comp (fderiv ℝ (fderiv ℝ C) z) :=
    ((ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp z d.hasFDerivAt).fderiv
  rw [q, q]
  exact hc.isSymmSndFDerivAt (by simp) _ _

lemma fderiv_turn {r : ℝ}
    (h : ∀ᶠ y in 𝓝 x, Function.Periodic (fun t => C (y, t)) r)
    (t : ℝ) :
    fderiv ℝ C (x, t+r) = fderiv ℝ C (x, t) := by
  rw [show (x, t+r) = (x, t) + (0, r) by simp, ← fderiv_comp_add_right]
  refine EventuallyEq.fderiv_eq ?_
  have u : ContinuousAt Prod.fst (x, t) := continuousAt_fst
  filter_upwards [u.eventually h] with z hz
  rcases z with ⟨y, t⟩
  rw [Prod.mk_add_mk, add_zero]
  exact hz t

lemma period_dx_flux {r : ℝ}
    (h : ∀ᶠ y in 𝓝 x, Function.Periodic (fun t => C (y, t)) r)
    (K : ℝ) (φ : X → ℝ) (v : X) :
    Function.Periodic (fun t => dx v (flux K φ C v) (x, t)) r := by
  have hp : ∀ᶠ y in 𝓝 x, Function.Periodic (fun t => flux K φ C v (y, t)) r :=
    h.eventually_nhds.mono fun _ hy t => by
      simp only [flux, dx, zeta, Pi.smul_apply, dTheta, fderiv_turn hy]
  intro t
  simp only [dx, fderiv_turn hp]

lemma zeta_quiet (hc : ∀ t, DifferentiableAt ℝ C (x, t))
    (hz : ∀ t, DifferentiableAt ℝ (zeta K C) (x, t))
    (h : ∀ t u, C (x, t) = C (x, u)) (t : ℝ) :
    zeta K C (x, t) = 0 ∧ dTheta (zeta K C) (x, t) = 0 := by
  have e (s : ℝ) : zeta K C (x, s) = 0 := by
    change K • dTheta C (x, s) = _
    rw [← (dTheta_slice (hc s)).deriv]
    dsimp only
    rw [show (fun t => C (x, t)) = fun _ => C (x, 0) from funext fun t => h t _,
      deriv_const, smul_zero]
  refine ⟨e t, ?_⟩
  rw [← (dTheta_slice (hz t)).deriv]
  simp only [e, deriv_const]

lemma dx_slice (t : ℝ) (h : DifferentiableAt ℝ C (x, t)) (v : X) :
    dx v C (x, t) = fderiv ℝ (fun y => C (y, t)) x v :=
  (DFunLike.congr_fun (h.hasFDerivAt.comp (f := fun y => (y, t)) x
    ((hasFDerivAt_id ..).prodMk (hasFDerivAt_const ..))).fderiv v).symm

lemma mean_pair [CompleteSpace E]
    (hc : ∀ t, ContDiffAt ℝ 1 C (x, t))
    (hp : Function.Periodic (fun t => C (x, t)) (2*π))
    (K : ℝ) (φ : X → ℝ) (v : X) :
    circleMean (fun t => dx v C (x, t)) =
      fderiv ℝ (fun y => circleMean (fun t => C (y, t))) x v ∧
    circleMean (fun t => dx v C (x, t)) =
      circleMean (fun t => flux K φ C v (x, t)) := by
  have d t := (hc t).differentiableAt one_ne_zero
  refine ⟨?_, ?_⟩
  · rw [fderiv_circleMean_apply (f := fun y t => C (y, t)) hc]
    exact circleMean_congr fun t => dx_slice t (d t) _
  have cf : Continuous (fun t => fderiv ℝ C (x, t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((hc t).fderiv_right (m := 0) (by simp)).continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)
  have cx : Continuous (fun t => dx v C (x, t)) := cf.clm_apply continuous_const
  have ct : Continuous (fun t => dTheta C (x, t)) := cf.clm_apply continuous_const
  simp only [flux, zeta, Pi.smul_apply]
  have cs : Continuous (fun t => (2 * fderiv ℝ φ x v) • K • dTheta C (x, t)) :=
    continuous_const.smul (continuous_const.smul ct)
  rw [circleMean_add cx cs,
    circleMean_smul, circleMean_smul,
    circleMean_zero_of_hasDerivAt hp ct (fun t => dTheta_slice (d t)),
    smul_zero, smul_zero, add_zero]

end Algebra

/-! ### Estimates -/

variable {b : Budget} {A D : Hy ℝ}

open Set

lemma circle_budget {f : Hy (ℝ → E)}
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 (2*π)) → ‖f t‖ ≲[b] A) :
    ‖circleMean f‖ ≲[b] A := by
  obtain ⟨M, m, p, g⟩ := b.uniform (· ∈ Icc 0 (2*π)) (fun t => ‖f t‖) (fun _ => A) h
  refine ⟨M, m, p, ?_⟩
  filter_upwards [g] with i g
  rw [abs_of_nonneg (norm_nonneg _)]
  exact norm_circleMean_le_of_forall_mem (fun t ht => (le_abs_self _).trans (g t ht))

lemma circle_osc [CompleteSpace E] {f f' : Hy (ℝ → E)}
    (per : Ev (Function.Periodic f (2*π)))
    (h : ∀ t : Hy ℝ, Ev (HasDerivAt f (f' t) t) ∧ ‖f' t‖ ≲[b] A) (θ : Hy ℝ) :
    ‖f θ - circleMean f‖ ≲[b] A := by
  have d : Ev (∀ t, HasDerivAt f (f' t) t) := ev_forall.mpr fun t => (h t).1
  have cont : Ev (Continuous f) :=
    d.mono fun g => continuous_iff_continuousAt.mpr fun t => (g t).continuousAt
  have eq : Ev (f θ - circleMean f = circleMean (fun t => f θ - f (θ+t))) := by
    filter_upwards [per, cont] with i per cont
    have c : Continuous (fun t => f (θ+t)) := cont.comp (continuous_const.add continuous_id)
    rw [circleMean_sub continuous_const c, circleMean_const, circleMean_add_left per]
  refine (Budget.Bound.norm_ev_eq eq).trans (circle_budget fun t ht => ?_)
  have r : t ≲[b] 1 := (.trans (.of_le (ht.mono And.left) (ht.mono And.right)) (.const _))
  refine .norm_gap_symm ?_
  suffices ‖f (θ+t) - f (θ+0)‖ ≲[b] A * t by
    simp only [add_zero] at this
    exact this.trans (.mul_right .rfl r)
  refine along_real (g := fun s => f (θ+s)) (g' := fun s => f' (θ+s))
    (fun s _ => ⟨(h (θ+s)).1.mono ?_, (h _).2⟩)
  intro i g
  simpa only [one_smul] using! HasDerivAt.scomp s g ((hasDerivAt_id' s).const_add θ)

omit [NormedSpace ℝ E] in
lemma sum_budget {ι : Type*} {t : Finset ι} {f : Hy (ι → E)}
    (h : ∀ i, ‖f i‖ ≲[b] A) : ‖∑ i ∈ t, f i‖ ≲[b] A := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .norm_zero_bound
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).norm_add ih

omit [NormedSpace ℝ E] in
lemma pi_budget {ι : Type} [Fintype ι] {f : Hy (ι → E)}
    (h : ∀ i, ‖f i‖ ≲[b] A) : ‖f‖ ≲[b] A := by
  classical
  suffices ‖∑ i, Pi.single i (f i)‖ ≲[b] A by simpa only [Finset.univ_sum_single]
  exact sum_budget (fun i => by simpa only [Pi.norm_single] using h i)

omit [NormedSpace ℝ E] in
lemma budget_eq {p q : Hy E} (e : Ev (p = q)) (h : ‖q‖ ≲[b] A) :
    ‖p‖ ≲[b] A := (Budget.Bound.norm_ev_eq e).trans h

lemma d_budget {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (E → F)} {x v : Hy E}
    (h : AllJetAt b A f x) (hv : ‖v‖ ≲[b] 1) :
    AllJetAt b A (fun y => fderiv ℝ f y v) x := by
  simpa only [one_mul] using h.fderiv.clm_apply_const hv

lemma smul_budget {p : Hy ℝ} {q : Hy E} (hp : p ≲[b] 1) (hq : ‖q‖ ≲[b] A) :
    ‖p • q‖ ≲[b] A := by
  simp only [norm_smul, Real.norm_eq_abs]
  exact hp.abs.mul_left hq

lemma cd₂ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (E → F)} {x : Hy E} (h : AllJetAt b A f x) :
    Ev (ContDiffAt ℝ 2 f x) := (h 2).cd

/-! ### Geometry of moves -/

variable {w : Scale} {s : Scene E} {x y v : Hy X} {θ : Hy ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Halo.move (h : Halo w s x) (hy : ‖y-x‖ ≲[w.sub] w.a) : Halo w s y :=
  hy.norm_gap_trans h

namespace Setting

variable (H : Setting w s)
include H

lemma move (h : Slab w s x) (hy : ‖y-x‖ ≲[w.sub] w.a^2) : Slab w s y := by
  have r := (small_sq w).bound
  refine ⟨h.1.move (hy.trans r), ?_⟩
  have g := move_one hy fun z hz => H.level (h.1.move (hz.trans r))
  ugrow [g, h.2]

lemma tangent_step (h : Slab w s x) (hv : ‖v‖ ≲[w.sub] 1)
    (low : fderiv ℝ s.σ x v ≲[w.sub] w.a)
    {t : Hy ℝ} (ht : t ≲[w.sub] w.a) :
    Slab w s (x + t • v) := by
  have g : ‖x + t • v - x‖ ≲[w.sub] w.a := by
    simp only [add_sub_cancel_left]
    vgrow [ht, hv]
  have e := move_two g fun z hz => H.level (h.1.move hz)
  simp only [add_sub_cancel_left, map_smul, smul_eq_mul] at e
  exact ⟨h.1.move g, by ugrow [e, low, ht, h.2]⟩

lemma from_seam {B : Hy ℝ} {f : Hy (Xθ → E)}
    (trace : ∀ x : Hy X, Slab w s x → Ev (s.σ x = 0) → ‖f (x, θ)‖ ≲[w.sub] A)
    (der : ∀ x : Hy X, Slab w s x →
      Ev (DifferentiableAt ℝ f (x, θ)) ∧ ‖dx s.e f (x, θ)‖ ≲[w.sub] B)
    (room : B * w.a^2 ≲[w.sub] A)
    (hx : Slab w s x) : ‖f (x, θ)‖ ≲[w.sub] A := by
  obtain ⟨t, ht, e⟩ := hit (d := - s.σ x) (by ugrow [w.a_sub])
    (fun _ g => H.level (H.move hx g).1) H.dir (H.crosses hx.1)
    (by ugrow [hx.2])
  simp only [add_neg_cancel] at e
  have p (u : Hy ℝ) (g : u ≲[w.sub] t) : Slab w s (x + u • s.e) := by
    apply H.move hx
    simp only [add_sub_cancel_left]
    vgrow [g.trans ht, H.dir]
  have m : ‖f (x + t • s.e, θ) - f (x, θ)‖ ≲[w.sub] B * t := by
    refine along (f := fun z => f (z, θ)) fun u g => ?_
    obtain ⟨d, r⟩ := der _ (p u g)
    exact ⟨d.mono fun h => h.comp (f := fun z => (z, θ)) _
        (differentiableAt_id.prodMk (differentiableAt_const _)),
      budget_eq (d.mono fun h => (dx_slice θ h s.e).symm) r⟩
  have g := m.trans ((Budget.Bound.rfl.mul ht).trans room)
  simpa only [sub_sub_cancel] using (trace _ (p _ .rfl) e).norm_sub g

lemma dz_jet (hx : Halo w s x) (θ : Hy ℝ) :
    AllJetAt w.sub (w.K * s.P) (zeta w.K s.C) (x, θ) :=
  (d_budget (H.jet hx θ) (v := (0,1)) (.const _)).const_smul .rfl

lemma dx_jet (hv : ‖v‖ ≲[w.sub] 1) (hx : Halo w s x) (θ : Hy ℝ) :
    AllJetAt w.sub s.P (dx v s.C) (x, θ) :=
  d_budget (H.jet hx θ) (by vgrow [hv])

lemma factor_jet (hv : ‖v‖ ≲[w.sub] 1) (hx : Halo w s x) (θ : Hy ℝ) :
    AllJetAt w.sub 1 (fun z : Xθ => 2 * fderiv ℝ s.φ z.1 v) (x, θ) := by
  have r := d_budget (H.phase hx) hv
  refine AllJetAt.comp_centered (f := fun z : Xθ => z.1)
    (g := fun y => 2 * fderiv ℝ s.φ y v) ?_
    (center_jet _ _).fst
  simpa only [one_mul, smul_eq_mul] using r.const_smul (.const 2)

lemma flux_jet (hv : ‖v‖ ≲[w.sub] 1) (hx : Halo w s x) (θ : Hy ℝ) :
    AllJetAt w.sub (w.K * s.P) (flux w.K s.φ s.C v) (x, θ) := by
  have d := (H.factor_jet hv hx θ).smul (H.dz_jet hx θ)
  simp only [one_mul] at d
  exact ((H.dx_jet hv hx θ).mono (by ugrow [w.K_sub])).add d

lemma scanner : Scannable w (w.K * s.P) (Slab w s) s.φ
    (dx s.e (flux w.K s.φ s.C s.e)) where
  thick := H.move
  phase hx := H.phase hx.1
  jet θ hx := d_budget (H.flux_jet H.dir hx.1 θ) (by vgrow [H.dir])
  per hx := (H.per hx.1).mono fun h => period_dx_flux h _ _ _
  either {x} hx := by
    rcases H.activity hx.1 with h|h
    · exact .inl ⟨s.e, H.dir, h.1⟩
    · right
      filter_upwards [h] with i h
      intro u t
      have r : ∀ᶠ y in 𝓝 x, Function.Periodic (fun z => s.C (y,z)) (u-t) :=
        h.mono fun _ q _ => q _ _
      simpa only [add_sub_cancel] using period_dx_flux r w.K s.φ s.e t

lemma cost : w.K * s.P ≲[w.poly] 1 :=
  w.K_poly.1.mul_right H.poor

lemma activity' (hx : Halo w s x) :
    ((1 ≲[w.sub] fderiv ℝ s.φ x s.e) ∧ (symb (s.A x) (grad s.φ x) ≲[w.sub] w.K⁻¹))
      ∨ Ev (∀ t, zeta w.K s.C (x,t) = 0 ∧ dTheta (zeta w.K s.C) (x,t) = 0) := by
  refine (H.activity hx).imp_right fun h => ?_
  have dc : Ev (∀ t, DifferentiableAt ℝ s.C (x,t)) := ev_forall.mpr fun t => jet_diff (H.jet hx t)
  have dz : Ev (∀ t, DifferentiableAt ℝ (zeta w.K s.C) (x,t)) :=
    ev_forall.mpr fun t => jet_diff (H.dz_jet hx t)
  filter_upwards [dc, dz, h] with _ dc dz mute
  exact zeta_quiet dc dz mute.self_of_nhds

lemma tangent_cost (hx : Halo w s x) (j : Idx) :
    let v : Hy X := tangent (s.A x) s.e (fderiv ℝ s.σ x s.e) j
    ‖v‖ ≲[w.sub] 1 ∧ fderiv ℝ s.σ x v ≲[w.sub] w.a := by
  have col : ‖column (s.A x) j‖ ≲[w.sub] 1 :=
    pi_budget fun i => .norm_of_le (.of_forall fun [UIdx] =>
      Matrix.norm_entry_le_entrywise_sup_norm (s.A x) (i := i) (j := j))
      (H.mat hx)
  have ejn : ‖s.e j‖ ≲[w.sub] 1 :=
    .norm_of_le (.of_forall fun [UIdx] => norm_le_pi_norm s.e j) H.dir
  simp only [tangent, map_sub, map_smul, smul_eq_mul]
  have ej : s.e j ≲[w.sub] 1 := by ugrow [ejn]
  refine ⟨col.norm_sub (smul_budget (ej.div_unit (H.crosses hx)) H.dir), ?_⟩
  refine (Budget.Bound.of_ev_eq ?_).trans (H.normal hx j)
  filter_upwards [(H.crosses hx).nz (.of_forall one_ne_zero)] with i hi
  rw [div_mul_cancel₀ _ hi]
  rfl

end Setting

lemma interp_dx {s : Hy ℝ} {B : Hy ℝ} {g : Hy (Xθ → E)}
    (hs : ShortStep w s)
    (h : ∀ t : Hy ℝ, t ≲[w.sub] s →
      AllJetAt w.sub B g (x + t • v, θ) ∧ ‖g (x + t • v, θ)‖ ≲[w.sub] A)
    (cost : B ≲[w.poly] A) (hv : ‖v‖ ≲[w.sub] 1) :
    ‖dx v g (x,θ)‖ ≲[w.sub] A / s := by
  refine interp_dir hs (fun t ht => ?_) cost (by vgrow [hv])
  simpa only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using h t ht

lemma interp_angle {B : Hy ℝ} {g : Hy (Xθ → E)}
    (h : ∀ t : Hy ℝ, AllJetAt w.sub B g (x,t) ∧ ‖g (x,t)‖ ≲[w.sub] A)
    (cost : B ≲[w.poly] A) :
    ‖dTheta g (x,θ)‖ ≲[w.sub] A / w.a := by
  refine interp_dir (small_a w) (fun t _ => ?_) cost (.const _)
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  exact h _

/-- Prior estimate in the thin slab. -/
structure Prior (w : Scale) (s : Scene E) (D : Hy ℝ) : Prop where
  H : Setting w s
  lo : 1 ≲[w.poly] D
  c {x : Hy X} : Slab w s x → ∀ θ : Hy ℝ, ‖s.C (x,θ)‖ ≲[w.sub] w.a^2 * D
  z {x : Hy X} : Slab w s x → ∀ θ : Hy ℝ, ‖zeta w.K s.C (x,θ)‖ ≲[w.sub] D

namespace Prior

variable (h : Prior w s D)
include h

lemma mono (r : D ≲[w.sub] A) : Prior w s A where
  H := h.H
  lo := h.lo.trans (r.mono w.sub_le)
  c g θ := (h.c g θ).trans (.mul .rfl r)
  z g θ := (h.z g θ).trans r

lemma dx_c (hx : Slab w s x) (θ : Hy ℝ) (hv : ‖v‖ ≲[w.sub] 1) :
    ‖dx v s.C (x,θ)‖ ≲[w.sub] D := by
  have r : w.a ^ 2 * D / w.a ^ 2 ≲[w.sub] D := by ugrow []
  have cost : s.P ≲[w.poly] w.a ^ 2 * D :=
    h.H.poor.trans (by ugrow [w.a_poly.2, h.lo])
  refine (interp_dx (small_sq w) (fun t ht => ?_) cost hv).trans r
  have g : Slab w s (x + t • v) := by
    apply h.H.move hx
    simp only [add_sub_cancel_left]
    vgrow [ht, hv]
  exact ⟨h.H.jet g.1 _, h.c g _⟩

lemma dx_z (hx : Slab w s x) (θ : Hy ℝ) (hv : ‖v‖ ≲[w.sub] 1) :
    ‖dx v (zeta w.K s.C) (x,θ)‖ ≲[w.sub] D / w.a ^ 2 := by
  refine interp_dx (small_sq w) (fun t ht => ?_) (h.H.cost.trans h.lo) hv
  have g : Slab w s (x + t • v) := by
    apply h.H.move hx
    simp only [add_sub_cancel_left]
    vgrow [ht, hv]
  exact ⟨h.H.dz_jet g.1 _, h.z g _⟩

lemma factor (hx : Slab w s x) (hv : ‖v‖ ≲[w.sub] 1) :
    2 * fderiv ℝ s.φ x v ≲[w.sub] 1 := by
  ugrow [(h.H.factor_jet hv hx.1 0).val]

lemma flux_base (hx : Slab w s x) (θ : Hy ℝ) (hv : ‖v‖ ≲[w.sub] 1) :
    ‖flux w.K s.φ s.C v (x,θ)‖ ≲[w.sub] D :=
  (h.dx_c hx θ hv).norm_add (smul_budget (h.factor hx hv) (h.z hx θ))

lemma tangent_flux (hx : Slab w s x) (θ : Hy ℝ) (j : Idx) :
    ‖dx (tangent (s.A x) s.e (fderiv ℝ s.σ x s.e) j)
      (flux w.K s.φ s.C (basis j)) (x,θ)‖ ≲[w.sub] D / w.a := by
  obtain ⟨hv, low⟩ := h.H.tangent_cost hx.1 j
  refine interp_dx (small_a w) (fun t ht => ?_) (h.H.cost.trans h.lo) hv
  have g := h.H.tangent_step hx hv low ht
  exact ⟨h.H.flux_jet (.const _) g.1 _, h.flux_base g _ (.const _)⟩

lemma actual_j1 (hx : Slab w s x) :
    ‖j1 (field w.K s.φ s.C) x‖ ≲[w.sub] D := by
  have val : ‖field w.K s.φ s.C x‖ ≲[w.sub] D := (h.c hx _).trans (by ugrow [w.a_sub])
  have gra : ‖grad (field w.K s.φ s.C) x‖ ≲[w.sub] D := by
    refine pi_budget (fun i => ?_)
    have b : ‖basis i‖ ≲[w.sub] 1 := .const _
    have low : grad s.φ x i ≲[w.sub] 1 := by
      change fderiv ℝ s.φ x (basis i) ≲[w.sub] _
      ugrow [h.factor hx b]
    let t : Hy ℝ := w.K * s.φ x
    refine budget_eq ?_ ((h.dx_c hx t b).norm_add (smul_budget low (h.z hx t)))
    filter_upwards [cd₂ (h.H.jet hx.1 t), cd₂ (h.H.phase hx.1)] with _ c p using grad_eq c p i
  unfold j1
  vgrow [val, gra]

lemma phase_box (hx : Slab w s x) :
    boxJet (s.A x) (hess s.φ x) ≲[w.sub] 1 := by
  have hh : ‖hess s.φ x‖ ≲[w.sub] 1 :=
    (reads_jCov.allJetAt (h.H.phase hx.1)).snd.val
  simp only [← boxJetL_apply]
  vgrow [h.H.mat hx.1, hh]

lemma top (hx : Slab w s x) (θ : Hy ℝ) :
    ‖symb (s.A x) (grad s.φ x) • w.K • dTheta (zeta w.K s.C) (x,θ)‖ ≲[w.sub] D / w.a := by
  rcases h.H.activity' hx.1 with live | quiet
  · simp only [← mul_smul]
    refine smul_budget (by ugrow [live.2]) ?_
    exact interp_angle (fun t => ⟨h.H.dz_jet hx.1 t, h.z hx t⟩) (h.H.cost.trans h.lo)
  · refine budget_eq ?_ .norm_zero_bound
    filter_upwards [quiet] with i q
    rw [(q _).2, smul_zero, smul_zero]

lemma div_flux (hx : Slab w s x) :
    ‖boxJet (s.A x)
      (fun i j => dSpace i (flux w.K s.φ s.C (basis j)) (x, w.K * s.φ x))‖
      ≲[w.sub] D / w.a := by
  have r : D ≲[w.sub] D / w.a := by ugrow [w.a_sub, w.a_pos]
  let t : Hy ℝ := w.K * s.φ x
  have g := (h.H.wave hx.1 h.lo (h.actual_j1 hx)).trans r
  refine budget_eq ?_ ((g.norm_sub (h.top hx t)).norm_add
    (smul_budget (h.phase_box hx) ((h.z hx t).trans r)))
  filter_upwards [h.H.sym hx.1, cd₂ (h.H.jet hx.1 t), cd₂ (h.H.phase hx.1)] with _ a c p
  unfold t at *
  rw [wave_as_div a c p, add_sub_cancel_right, sub_add_cancel]

/-- The leading divergence differentiates in direction e, because
tangential moves gain. Then we can demodulate. -/
lemma flux_de (θ : Hy ℝ) (hx : Slab w s x) :
    ‖dx s.e (flux w.K s.φ s.C s.e) (x,θ)‖ ≲[w.sub] D / w.a := by
  have cost : w.K * s.P ≲[w.poly] D / w.a := h.H.cost.trans (by ugrow [h.lo, w.a_poly])
  refine h.H.scanner.recover ?_ cost θ x hx
  intro y g
  let c : Hy ℝ := fderiv ℝ s.σ y s.e
  have mc : c ≲[w.sub] 1 := by
    ugrow [(d_budget (h.H.level g.1) h.H.dir).val]
  have nz : Ev (c ≠ 0) := (h.H.crosses g.1).nz (.of_forall one_ne_zero)
  let t : Hy ℝ := w.K * s.φ y
  have d : Ev (∀ j, DifferentiableAt ℝ (flux w.K s.φ s.C (basis j)) (y,t)) :=
    eventually_all.mpr fun _ => jet_diff (h.H.flux_jet (.const _) g.1 _)
  refine budget_eq ?_ (smul_budget mc ((h.div_flux g).norm_sub
    (sum_budget (t := Finset.univ) (h.tangent_flux g t))))
  filter_upwards [d, nz] with _ d nz
  unfold t at *
  rw [div_eq _ s.e c d, add_sub_cancel_left, smul_inv_smul₀ nz]

lemma z_seam (hx : Slab w s x) (hs : Ev (s.σ x = 0)) (θ : Hy ℝ) :
    ‖zeta w.K s.C (x,θ)‖ ≲[w.sub] w.a * D := by
  have r : 1 ≲[w.poly] w.a^2 * D / w.K := by ugrow [h.lo, w.K_poly, w.a_poly]
  have b : ‖dTheta s.C (x,θ)‖ ≲[w.sub] w.a ^ 2 * D / w.K / w.a :=
    interp_angle (fun t => ⟨h.H.jet hx.1 t, test_of_negl (h.H.trace hx.1 hs t) r⟩)
      (h.H.poor.trans r)
  simp only [zeta, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  ugrow [b]

lemma de_theta (hx : Slab w s x) (θ : Hy ℝ) :
    ‖dTheta (dx s.e s.C) (x,θ)‖ ≲[w.sub] w.a * D := by
  have g : ‖w.K • dTheta (dx s.e s.C) (x,θ)‖ ≲[w.sub] D / w.a^2 := by
    refine budget_eq ?_ (h.dx_z hx θ h.H.dir)
    filter_upwards [cd₂ (h.H.jet hx.1 θ)] with i c
    rw [dx_dTheta _ c, dx, dx, zeta, fderiv_const_smul_field]
    rfl
  simp only [norm_smul, Real.norm_eq_abs] at g
  ugrow [g, w.a_pow, w.a_sub, w.K_pos]

variable [CompleteSpace E]

lemma means (hx : Slab w s x) :
    Ev (circleMean (fun t => dx s.e s.C (x,t)) =
          fderiv ℝ (fun y => circleMean (fun t => s.C (y,t))) x s.e) ∧
    Ev (circleMean (fun t => dx s.e s.C (x,t)) =
          circleMean (fun t => flux w.K s.φ s.C s.e (x,t))) := by
  have c : Ev (∀ t, ContDiffAt ℝ 1 s.C (x,t)) := ev_forall.mpr fun t => (h.H.jet hx.1 t 1).cd
  rw [← ev_and]
  filter_upwards [c, h.H.per hx.1] with _ c p
  exact mean_pair c p.self_of_nhds _ _ _

lemma de_of_mean (hx : Slab w s x)
    (low : ‖circleMean (fun t => dx s.e s.C (x,t))‖ ≲[w.sub] w.a * D) (θ : Hy ℝ) :
    ‖dx s.e s.C (x,θ)‖ ≲[w.sub] w.a * D := by
  have p : Ev (Function.Periodic (fun t => dx s.e s.C (x,t)) (2*π)) := by
    filter_upwards [h.H.per hx.1] with i q
    intro t
    simp only [dx, fderiv_turn q]
  have r := circle_osc (f' := fun t => dTheta (dx s.e s.C) (x,t)) p
    (fun t => ⟨(jet_diff (h.H.dx_jet h.H.dir hx.1 t)).mono fun g => dTheta_slice g,
      h.de_theta hx t⟩) θ
  simpa only [sub_add_cancel] using r.norm_add low

lemma flux_gain (hx : Slab w s x) (θ : Hy ℝ) :
    ‖flux w.K s.φ s.C s.e (x,θ)‖ ≲[w.sub] w.a * D := by
  refine h.H.from_seam (fun y g hs => ?_)
    (fun y g => ⟨jet_diff (h.H.flux_jet h.H.dir g.1 θ), h.flux_de θ g⟩)
    (by ugrow []) hx
  refine (h.de_of_mean g ?_ θ).norm_add (smul_budget (h.factor g h.H.dir) (h.z_seam g hs θ))
  refine budget_eq (h.means g).1 ?_
  have r : 1 ≲[w.poly] w.a * D := by ugrow [w.a_poly.2, h.lo]
  exact .norm_of_le (.of_forall (ContinuousLinearMap.le_opNorm ..))
    ((test_of_negl (h.H.trace_mean g.1 hs) r).mul_right h.H.dir)

lemma de_gain (hx : Slab w s x) (θ : Hy ℝ) :
    ‖dx s.e s.C (x,θ)‖ ≲[w.sub] w.a * D :=
  h.de_of_mean hx (budget_eq (h.means hx).2
    (circle_budget fun t _ => h.flux_gain hx t)) θ

lemma z_gain (hx : Slab w s x) (θ : Hy ℝ) :
    ‖zeta w.K s.C (x,θ)‖ ≲[w.sub] w.a * D := by
  rcases h.H.activity' hx.1 with live | quiet
  · have g := (h.flux_gain hx θ).norm_sub (h.de_gain hx θ)
    simp only [flux, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at g
    ugrow [g, live.1]
  · exact budget_eq (quiet.mono fun q => (q θ).1) .norm_zero_bound

lemma gain : Prior w s (w.a * D) where
  H := h.H
  lo := by ugrow [w.a_poly.2, h.lo]
  z := h.z_gain
  c hx θ := by
    refine h.H.from_seam (fun y g hs => test_of_negl (h.H.trace g.1 hs θ) ?_)
      (fun y g => ⟨jet_diff (h.H.jet g.1 _), h.de_gain g _⟩) (by ugrow []) hx
    ugrow [w.a_poly.2, h.lo]

end Prior

variable [CompleteSpace E]

/-- **Thin slab lemma**. With `Setting` hypotheses the full profile
is negligible throughout a thin slab. -/
theorem Setting.faint (H : Setting w s) (hx : Slab w s x) (θ : Hy ℝ) :
    ‖s.C (x,θ)‖ ≺[w.poly] 1 := by
  apply negl_of_test
  intro A low
  suffices Prior w s A from (this.c hx θ).trans (by ugrow [w.a_sub])
  let D : Hy ℝ := |w.K * s.P| + 1
  have start : Prior w s D :=
    { H := H
      lo := by unfold D; ugrow []
      c := fun g t => (H.jet g.1 t).val.trans (by unfold D; ugrow [w.a_pow, w.a_sub, w.a_pos])
      z := fun g t => (H.dz_jet g.1 t).val.trans (by unfold D; ugrow []) }
  exact ratchet (Prior w s) (fun _ _ h => h.mono) start (fun _ h _ => h.gain)
    ((H.cost.abs.add .rfl).trans low)

end Thin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim

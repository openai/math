module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Dial.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.DilationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Dial.Solve
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Dial.CenterBlock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.StationLinks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.WDZ.WDZ
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect.Lens
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SpherePureStress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

/-!
# Operating the interior dial

Stopping by adiabatic passage, and eventual resolution by a regular
core. Provider for `Dial.API`.

File:

* Normalization of the stop (or resolution) problem to the full cylinder.
  We're working with the Einstein tensor in spacetime, not Cauchy data;
  localization for a gluing here is very simple, using a fixed annulus.
* Selection: reducing convergence at the junction, etc., to ability to
  meet a simple correction request at the ultrafilter. This handles e.g.
  varying regularity, independence of the sublens from accuracy, avoiding
  compatibility requirements along an infinite end.
* Galleries: profile hypotheses for solving such problems; getting them
  from the path and cap; getting density, kernel test, etc. from a gallery.
* Stop and resolution: using the nonlinear iteration to fulfill requests,
  putting it all together.
* The remaining job for resolution: upgrading a core by a separate
  application of the iteration, again using a gallery.

Here and in Profiles the puncture end (the one we operate on)
is on the left.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Dial

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Cyl Render Filter Set Ultra Rect Center Engine Outward.Exact
open scoped Topology ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-!
## Working in a normalized lens

Getting into the small-perturbation regime for a stop or resolution.
Zoom at sufficiently small scale that the old metric on a unit
window can be cut off to the initial echo with small global jet error.
After the construction of the approximants as an adiabatic `Film`
(cf. Profiles), zooming back gives the properties required on some
smaller lens by the rectangle argument.
-/

section Normalize

variable {n m k p : ℕ} {W : unitInterval → Tensor}
variable {A C F e g : Tensor}
variable {x : V 4}

/-! ### The defect annulus -/

/-- Where divergence corrections to the stress may be supported. -/
def annulus : Set (V 4) := {x | rad x ∈ Icc (1 / 128) (3 / 16)}

theorem closed_annulus : IsClosed annulus :=
  isClosed_Icc.preimage continuous_rad

theorem radial {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ χ : V 4 → ℝ, (∀ k, Cb k χ) ∧
      (∀ ⦃x⦄, x ≠ 0 → rad x ≤ a → χ x = 1) ∧ (∀ ⦃x⦄, b ≤ rad x → χ x = 0) := by
  obtain ⟨χ, hc, h₀, h₁⟩ := switch .low (neg_lt_neg (Real.log_lt_log ha hab))
  exact ⟨χ, hc,
    fun x hx hr => h₁ hx (neg_le_neg (Real.log_le_log
      (by rw [← exp_ell hx]; positivity) hr)),
    fun x hr => h₀ (neg_le_neg (Real.log_le_log (ha.trans hab) hr))⟩

theorem low_tail : End.low.tail = 𝓝[≠] 0 := by
  apply le_antisymm
  · have h : Tendsto (ell (n := 4)) End.low.tail atBot :=
      tendsto_neg_atTop_iff.mp End.low.tendsto_coord
    apply tendsto_id'.mp
    refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_, End.low.tail_ne⟩
    intro ε hε
    filter_upwards [End.low.tail_ne,
      (Real.tendsto_exp_atBot.comp h).eventually (gt_mem_nhds hε)] with x hx hr
    rw [dist_zero_right]
    exact (norm_le_rad x).trans_lt (by rwa [← exp_ell hx])
  · apply tendsto_id'.mp
    have h : Tendsto rad (𝓝[≠] (0 : V 4)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [rad_zero] using
          (continuous_rad.tendsto (0 : V 4)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        rw [← exp_ell hx]
        exact Real.exp_pos _
    exact tendsto_comap_iff.mpr (tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp h))

theorem low_tends : Tendsto rad End.low.tail (𝓝 0) := by
  rw [low_tail]
  simpa using (continuous_rad.tendsto (0 : V 4)).mono_left nhdsWithin_le_nhds

theorem high_tends : Tendsto rad End.high.tail atTop :=
  (Real.tendsto_exp_atTop.comp End.high.tendsto_coord).congr'
    (End.high.tail_ne.mono fun _ hx => exp_ell hx)

theorem escape {a b : ℝ} (ha : 0 < a) (s : End) :
    ∀ᶠ x in s.tail, rad x ∉ Icc a b := by
  cases s
  · exact (low_tends.eventually (gt_mem_nhds ha)).mono fun _ hx hr => hr.1.not_gt hx
  · exact (high_tends.eventually (eventually_gt_atTop b)).mono fun _ hx hr => hr.2.not_gt hx

theorem escape_annulus (s : End) : ∀ᶠ x in s.tail, x ∉ annulus :=
  escape (by norm_num) s

theorem fade_zero {E : Type*} [NormedAddCommGroup E] (s : End) :
    Fades s (0 : V 4 → E) := tendsto_const_nhds

theorem belt {a b c d : ℝ} (ha : 0 < a) (hac : a < c)
    (hcd : c ≤ d) (hdb : d < b) :
    ∃ ψ : V 4 → ℝ, (∀ k, Cb k ψ) ∧ (∀ s, Fades s ψ) ∧
      Function.support ψ ⊆ {x | rad x ∈ Icc a b} ∧
      ∀ ⦃x⦄, rad x ∈ Icc c d → ψ x = 1 := by
  obtain ⟨χ, hc, h₁, h₀⟩ := radial ha hac
  have hd := hac.trans_le hcd
  obtain ⟨θ, hd', h₁', h₀'⟩ := radial (ha.trans hd) hdb
  have he {x : V 4} (hr : rad x ∉ Icc a b) : (θ - χ) x = 0 := by
    rw [Pi.sub_apply, sub_eq_zero]
    by_cases hx : x = 0
    · rw [hx, (hc 0).origin, (hd' 0).origin]
    rcases le_total (rad x) a with h | h
    · rw [h₁ hx h, h₁' hx (h.trans hd.le)]
    · have h' : b ≤ rad x := le_of_not_gt fun h' => hr ⟨h, h'.le⟩
      rw [h₀' h', h₀ (hcd.trans (hdb.le.trans h'))]
  refine ⟨θ - χ, fun k => (hd' k).sub (hc k), fun s =>
    (fade_zero s).congr ((escape ha s).mono fun _ hr => (he hr).symm),
    fun x hx => of_not_not fun hr => hx (he hr), ?_⟩
  intro x hr
  have hx := rad_eq_zero.not.mp (((ha.trans hac).trans_le hr.1).ne')
  rw [Pi.sub_apply, h₁' hx hr.2, h₀ hr.1, sub_zero]

structure Shield (ψ : V 4 → ℝ) : Prop where
  cb : ∀ k, Cb k ψ
  fade : ∀ s, Fades s ψ
  support : Function.support ψ ⊆ annulus
  one : ∀ ⦃x⦄, rad x ∈ Icc (1 / 32) (1 / 16) → ψ x = 1

theorem shield : ∃ ψ, Shield ψ :=
  (belt (a := 1 / 128) (b := 3 / 16) (c := 1 / 32) (d := 1 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).imp
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- An auxiliary cutoff covering the whole annulus. -/
theorem cover_annulus :
    ∃ θ : V 4 → ℝ, (∀ k, Cb k θ) ∧ (∀ s, Fades s θ) ∧
      ∀ x ∈ annulus, ∀ᶠ y in 𝓝 x, θ y = 1 := by
  obtain ⟨θ, hc, hf, -, h₁⟩ := belt (a := 1 / 512) (b := 1) (c := 1 / 256) (d := 1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨θ, hc, hf, fun x hx => ?_⟩
  have h : rad x ∈ Ioo (1 / 256) (1 / 2) :=
    ⟨lt_of_lt_of_le (by norm_num) hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
  exact ((continuous_rad.tendsto x).eventually (Icc_mem_nhds h.1 h.2)).mono fun _ hr => h₁ hr

/-! ### Entering the annulus -/

/-- The small old error `e`, after continuation by the initial echo outside. -/
structure Old (ψ : V 4 → ℝ) (A e : Tensor) : Prop where
  fade : ∀ s, Fades s e
  good : Good (A + e)
  carry : ψ • grav (A + e) = grav (A + e)

/-- To zoom back, use `jump p i`. The old field is then exact on the smaller lens. -/
structure Entrance (R : ℝ) (p : ℕ) (i : ℤ) (A e g : Tensor) : Prop where
  misses : ∀ x ∈ lens R, dy (i*p) x ∉ annulus
  eqOn : EqOn (jump p i (A + e)) g (lens R)

variable {R T : ℝ} {ψ : V 4 → ℝ} {i : ℤ}

theorem zoom (hp : 0 < p) {P : V 4 → Prop} (h : ∀ᶠ x in End.low.tail, P x) :
    ∃ j : ℤ, ∀ x, x ≠ 0 → rad x ≤ 1 → P (dy (j * p) x) := by
  obtain ⟨a, ha⟩ := End.beyond h
  obtain ⟨j, hj⟩ := ((End.low.tends_shift.comp (End.low.int_mul
    (Int.natCast_pos.mpr hp))).eventually (eventually_ge_atTop a)).exists
  refine ⟨j, fun x hx hr => ha ?_⟩
  have hle : ell x ≤ 0 := Real.exp_le_exp.mp (by rwa [exp_ell hx, Real.exp_zero])
  rw [End.coord_dy _ hx]
  exact le_add_of_nonneg_of_le (neg_nonneg.mpr hle) hj

theorem low_lens (T : ℝ) : ∀ᶠ x in End.low.tail, x ∈ lens T := by
  have h : filled T ∈ End.low.tail := by
    rw [low_tail]; exact nhdsWithin_le_nhds filled_mem_nhds_zero
  filter_upwards [End.low.tail_ne, h] with x hx h
  exact h.resolve_left hx

theorem entrance_of_tail (he : jump p i (A + e) =ᶠ[End.low.tail] g)
    (T : ℝ) : ∃ R < T, Entrance R p i A e g := by
  have h := (((End.low.translate (i*p)).eventually (escape_annulus .low)).and he)
  rw [low_tail] at h
  obtain ⟨R, hR, hsub⟩ := exists_cap_subset (eventually_nhdsWithin_iff.mp h) T
  exact ⟨R, hR,
    fun x hx => (hsub (lens_subset_cap hx) hx.1).1,
    fun x hx => (hsub (lens_subset_cap hx) hx.1).2⟩

/-- Cut the old solution back to the station in the band where the shield is one,
for station phase zero and arbitrarily small error after zooming enough. -/
theorem enter [EAlg.GeometryAPI] (hp : 0 < p) (hm : 2 ≤ m) (he : Echo p A)
    (hA : Cb m A) (hg : Good A) (hv : grav A = 0)
    (hc : Clear m g (lens T)) (ha : Asym m g A)
    (hs : Shield ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R < T, ∃ e i, CdBall m e ε ∧ Old ψ A e ∧ Entrance R p i A e g := by
  -- Cutoff and zoom level chosen to control global size and stay safe.
  obtain ⟨χ, hχ, h₁, h₀⟩ := radial (by norm_num : (0:ℝ) < 1/32) (b := 1/16) (by norm_num)
  obtain ⟨M, hM : CdBall _ _ _⟩ := hχ m
  obtain ⟨r, hr, hgood⟩ := (safe_echo hp he (hA.lower (by omega)) hg).threshold m
  obtain ⟨δ, hδ, hle⟩ := gap (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^m) hM.nonneg)
    (lt_min hε hr)
  have has : TendsCOn m End.low.ints (fun i => recenter (i*1) (g-A)) 0 X := by
    simp only [mul_one]; exact ha
  obtain ⟨j, hj⟩ := zoom hp ((low_lens T).and (tail_cnorm one_pos has hδ))

  -- The continuation and its size bound.
  let e := χ • jump p j (g-A)
  have high {x : V 4} (hx : 1/16 < rad x) : χ =ᶠ[𝓝 x] 0 :=
    ((continuous_rad.tendsto x).eventually (le_mem_nhds hx)).mono fun _ hy => h₀ hy
  have hb : CdBall m e (min ε r) := by
    refine (cut_ball hM hδ.le ?_).mono hle
    intro x hx
    rcases le_or_gt (rad x) 1 with hr|hr
    · obtain ⟨hx', hδ'⟩ := hj x hx hr
      right
      rw [jump, cnorm_recenter]
      exact ⟨((hc.cd _ hx').sub (hA.cd.contDiffAt hx'.1)).comp x
        (contDiff_dy _).contDiffAt, hδ'⟩
    · exact Or.inl (high (lt_trans (by norm_num) hr))

  -- Exact agreement on the far left; record the entrance map.
  have low : e =ᶠ[End.low.tail] jump p j (g-A) := by
    filter_upwards [End.low.tail_ne,
      low_tends.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/32))] with x hx hr
    simp only [e, Pi.smul_apply', h₁ hx hr, one_smul]
  have key : A + jump p j (g-A) = jump p j g := by
    rw [map_sub, jump_echo he, add_sub_cancel]
  have ht : jump p (-j) (A+e) =ᶠ[End.low.tail] g := by
    have eq : A + e =ᶠ[End.low.tail] jump p j g := by
      rw [← key]
      exact EventuallyEq.rfl.add low
    have : jump p (-j) (A+e) =ᶠ[End.low.tail] jump p (-j) (jump p j g) :=
      eq.comp_tendsto (End.low.translate _)
    simpa only [jump_jump, neg_add_cancel, jump, zero_mul, recenter_zero] using this
  obtain ⟨R, hR, hent⟩ := entrance_of_tail ht T

  -- Finish, in particular the shield identity.
  refine ⟨R, hR, e, -j, hb.mono (min_le_left _ _), ⟨?_, ?_, ?_⟩, hent⟩
  · intro s
    cases s with
    | low => exact ((fades_of_jets one_pos has).recenter _).congr low.symm
    | high =>
      apply (fade_zero _).congr
      filter_upwards [high_tends.eventually (eventually_ge_atTop (1/16))] with x hx
      simp only [e, Pi.smul_apply', h₀ hx, zero_smul, Pi.zero_apply]
  · apply hgood
    simpa only [add_sub_cancel_left] using hb.mono (min_le_right _ _)
  · funext x
    rw [Pi.smul_apply']
    by_cases hsupp : rad x ∈ Icc (1/32) (1/16)
    · rw [hs.one hsupp, one_smul]
    suffices grav (A+e) x = 0 by rw [this, smul_zero]
    rcases eq_or_ne x 0 with rfl|hx
    · exact grav_at_zero _
    rcases lt_or_ge (rad x) (1/32) with h|h
    · have eq : A+e =ᶠ[𝓝 x] jump p j g := by
        rw [← key]
        refine EventuallyEq.rfl.add ?_
        filter_upwards [eventually_ne_nhds hx, (continuous_rad.tendsto x).eventually
          (ge_mem_nhds h)] with y hy hr
        simp only [e, Pi.smul_apply', h₁ hy hr, one_smul]
      rw [grav_congr eq, jump, grav_recenter]
      have hy := (hj x hx (h.le.trans (by norm_num))).1
      exact (grav_eq_zero_iff hy.1 (hc.sliced _ hy).det_ne
        ((hc.cd _ hy).of_le (by exact_mod_cast hm))).mpr (hc.vac _ hy)
    · have eq : A+e =ᶠ[𝓝 x] A := by
        filter_upwards [high (lt_of_not_ge fun h' => hsupp ⟨h, h'⟩)] with y hy
        simp only [e, Pi.add_apply, Pi.smul_apply', hy, Pi.zero_apply, zero_smul, add_zero]
      rw [grav_congr eq, hv]; rfl

/-! ### Zooming back

Suppose we have a film of solutions (up to stress in the annulus),
with end behavior for either application. This is in the zoomed
normalization; we must return to a fixed sublens on the original scale.

`Entrance.stop` translates convergence, tracking, etc. for a stop,
given also the temporal margins and end convergence to the station.
`Entrance.fill` allows any end extending regularly; concludes regularity
on the filled lens and precompactness even under varying zooms at the
puncture.
-/

structure Visit (n : ℕ) (f : Tensor) : Prop where
  cb : Cb (n+2) f
  good : Good f
  vac : Function.support (grav f) ⊆ annulus

def Warm (f : Tensor) : Prop := ∀ x ∈ X, Tempered f x

def Packed (n : ℕ) (f : Tensor) : Prop :=
  ∃ v : Tensor, EqOn f v X ∧ ContDiffAt ℝ (n+2) v 0 ∧ Sliced (met v 0)

theorem jumped {f v : Tensor} (h : EqOn f v X) (j : ℤ) :
    EqOn (recenter j f) (recenter j v) X :=
  fun _ hx => h ((dy_eq_zero j).not.mpr hx)

theorem agree {f v : Tensor} (h : EqOn f v X) (hx : x ≠ 0) :
    f =ᶠ[𝓝 x] v :=
  (eventually_ne_nhds hx).mono fun _ hy => h hy

namespace Entrance

section
variable {f v : Tensor}

theorem clear [EAlg.GeometryAPI] (h : Entrance R p i A e g)
    (hf : Visit n f) (he : EqOn f v X) :
    Clear n (jump p i v) (lens R) := by
  have he' : EqOn (jump p i f) (jump p i v) X := jumped he _
  have hc {x : V 4} (hx : x ≠ 0) : ContDiffAt ℝ ↑(n+2 : ℕ) (jump p i v) x :=
    ((hf.cb.recenter _).cd.contDiffAt hx).congr_of_eventuallyEq (agree he' hx).symm
  have hs {x : V 4} (hx : x ≠ 0) : Sliced (met (jump p i v) x) := by
    change Sliced (EAlg.mat _)
    rw [← he' hx]
    exact good_recenter hf.good _ x hx
  refine ⟨fun x hx => (hc hx.1).of_le (by exact_mod_cast Nat.le_add_right n 2),
    fun x hx => hs hx.1, fun x hx => ?_⟩
  apply (grav_eq_zero_iff hx.1 (hs hx.1).det_ne
    ((hc hx.1).of_le (by exact_mod_cast Nat.le_add_left 2 n))).mp
  rw [← grav_congr (agree he' hx.1), jump, grav_recenter]
  exact of_not_not fun hne => h.misses x hx (hf.vac hne)

theorem clear_center (h : Clear n v (lens R))
    (hc : ContDiffAt ℝ (n+2) v 0) (hs : Sliced (met v 0)) :
    Clear n v (filled R) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x (rfl|hx)
    · exact hc.of_le le_self_add
    · exact h.cd x hx
  · rintro x (rfl|hx)
    · exact hs
    · exact h.sliced x hx
  · rintro x (rfl|hx)
    · have hm : Coord.IsMetricAt (n+2) (met v) 0 := EAlg.mat_isMetricAt hc hs.det_ne
      have hc := (hm.ricci_contDiffAt (s := 0) (by simp)).continuousAt
      apply tendsto_nhds_unique_of_eventuallyEq
        (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) tendsto_const_nhds
      rw [← low_tail]
      exact (low_lens R).mono h.vac
    · exact h.vac x hx

end

variable {a : ℕ → ℕ} {d : ℕ → ℤ} {f : ℕ → Tensor}

theorem converges {v : ℕ → Tensor}
    (h : Entrance R p i (W 0) e g)
    (hf : Film k p W C F e atTop a d f) (hm : m < k)
    (he : ∀ j, EqOn (f j) (v j) X) :
    TendsCOn m atTop (fun j => jump p i (v j)) g (lens R) := by
  intro x hx
  apply (hf.jets_jump (i := fun _ => i) hm (hf.fixed i) x hx.1).congr
  · exact (tendsto_snd.eventually (eventually_ne_nhds hx.1)).mono fun z hz =>
      jumped (he z.1) _ hz
  · filter_upwards [isOpen_lens.mem_nhds hx] with y hy using h.eqOn hy

theorem fill [EAlg.GeometryAPI]
    (h : Entrance R p i (W 0) e g)
    (hf : Film k p W C F e atTop a d f) (hm : m < k)
    (hW : ∀ t, Good (W t)) (hC : Good C) (hF : Good F)
    (hv : ∀ j, Visit n (f j)) (hp : ∀ j, Packed n (f j)) :
    ∃ g' : ℕ → Tensor,
      (∀ j, Clear n (g' j) (filled R)) ∧
      TendsCOn m atTop g' g (lens R) ∧ Deep m g' := by
  choose v he hc hs using hp
  refine ⟨_, fun j => clear_center (h.clear (hv j) (he j)) ?_ ?_, h.converges hf hm he, ?_⟩
  · have h0 : ContDiffAt ℝ (n+2) (v j) (dy (i*p) 0) := by rw [dy_of_zero]; exact hc j
    exact h0.comp 0 (contDiff_dy _).contDiffAt
  · change Sliced (met (v _) (dy _ 0)); rw [dy_of_zero]; exact hs _
  intro j hj r hr
  obtain ⟨φ, A, hφ, hA, hc⟩ := (hf.reindex hj).deep
    (tendsto_atBot_add_const_right _ (i*p) hr) hm (fun _ h => good_recenter h) hW hC hF
  simp only [recenter_add] at hc
  refine ⟨φ, A, hφ, fun x hx => (hc x hx).congr ?_ .rfl, hA⟩
  exact (tendsto_snd.eventually (eventually_ne_nhds hx)).mono fun z hz =>
    jumped (jumped (he _) _) _ hz

theorem timing (hp : 0 < p) (ha : Tendsto a atTop atTop) (i : ℤ) :
    Schedule (fun j k => step (a j) ((k+i)*p)) where
  fixed k := step_fixed ha _
  tail j := by
    have h : Tendsto (fun k => (k+i)*p) atBot atBot :=
      (End.low.int_mul (Int.natCast_pos.mpr hp)).comp
        (tendsto_atBot_add_const_right _ i tendsto_id)
    exact (h.eventually (eventually_le_atBot _)).mono fun _ => step_one
  step k := by
    have e (x : ℤ) : (x+1+i)*p = (x+i)*p+p := by ring
    simp only [e]
    exact step_dist ha (fun j => ((k j)+i)*p) p

theorem stop [EAlg.GeometryAPI]
    (h : Entrance R p i (W 0) e g)
    (hf : Film k p W (W 1) F e atTop a d f) (hm : m < k)
    (hB : Cb (n+2) (W 1))
    (hv : ∀ j, Visit n (f j)) (hw : ∀ j, Warm (f j))
    (hl : ∀ j, Fades .low (f j - W 1)) :
    ∃ g' : ℕ → Tensor,
      (∀ j, Sound n (g' j) (lens R)) ∧
      (∀ j, Asym n (g' j) (W 1)) ∧
      TendsCOn m atTop g' g (lens R) ∧ Track p m W g' := by
  refine ⟨fun j => jump p i (f j), fun j => ⟨h.clear (hv j) (fun _ _ => rfl), ?_⟩,
    fun j => ?_, h.converges hf hm (fun _ _ _ => rfl), ?_⟩
  · exact fun x hx => (hw j _ ((dy_eq_zero _).not.mpr hx.1)).dy_pull
  · have hf' : Fades .low (jump p i (f j) - W 1) := by
      rw [← jump_echo (hf.path.echo 1) i, ← map_sub]
      exact (hl j).recenter _
    exact hf'.jets ((((hv j).cb.recenter _).sub hB).lower (by omega))
  refine ⟨_, timing hf.path.pos hf.slow i, ?_⟩
  intro j hj r hr t ht
  have hc := hf.reindex hj
  have ht' := hc.path_only rfl (s := .low) (tendsto_atBot_add_const_right _ i hr) ht
  have htc := hc.jets_jump hm ht'
  simp only [← jump_jump] at htc
  exact htc

end Entrance

/-- Safety of the tempered test along a stop; to be used on corrected films. -/
theorem Film.warm {a : Hy ℕ} {d : Hy ℤ} {f : Hy Tensor}
    (h : Film k p W (W 1) (W 1) 0 uf @a @d @f)
    (hk : 0 < k) (hg : ∀ t, Good (W t)) (hw : ∀ t, Warm (W t)) :
    Ev (Warm f) := by
  refine everywhere h.path.pos (P := Tempered f) fun i y x hy hx => ?_
  obtain ⟨A, ⟨hA, hT⟩, hn⟩ := h.all (P := fun A => Good A ∧ Warm A)
    (fun t => ⟨hg t, hw t⟩)
    (fun r => by rw [jump_echo (h.path.echo _)]; exact ⟨hg _, hw _⟩) ⟨hg _, hw _⟩
    (fun r => by rw [add_zero, jump_echo (h.path.echo _)]; exact ⟨hg _, hw _⟩) i
  have hc := h.jets_jump (i := @i) hk hn y hy
  have ht : Ev (Tempered (jump p i f) x) :=
    (hT y hy).eventually hy (hA y hy) hx.tendsto (hc.tendsto_apply hx.tendsto)
  exact ht.mono fun h => tempered_dy_iff.mp h

/-! ### Filling the puncture

At the puncture in a filling. With a couple of derivatives to spare the
extension through zero follows immediately by losing one power per derivative.
-/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E} {M : ℝ}

theorem across_deriv (hf : IsCd k f) (hM : 0 ≤ M)
    (hj : ∀ᶠ x in End.low.tail, jnorm k f x ≤ M * rad x ^ 2) :
    HasFDerivAt f (0 : V 4 →L[ℝ] E) 0 := by
  rw [hasFDerivAt_iff_tendsto]
  simp only [sub_zero, hf.at_zero, zero_apply]
  let c := Real.sqrt (↑(4:ℕ))
  have h : Tendsto (fun x : V 4 => M * c * rad x) (𝓝 0) (𝓝 0) := by
    simpa only [rad_zero, mul_zero] using (continuous_rad.tendsto (0 : V 4)).const_mul (M*c)
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ h
  rw [low_tail] at hj
  filter_upwards [eventually_nhdsWithin_iff.mp hj] with x hx
  rcases eq_or_ne x 0 with rfl|hn
  · simp
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hn)]
  apply (norm_le_jnorm k f x).trans ((hx hn).trans _)
  rw [sq, show ‖x‖ * _ = M * (c * ‖x‖ * rad x) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (rad_le x) (rad_nonneg x)) hM

theorem across_j (hf : IsCd k f) (hM : 0 ≤ M)
    (hj : ∀ᶠ x in End.low.tail, jnorm k f x ≤ M * rad x ^ 2) :
    ContDiff ℝ k f := by
  induction k generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    refine continuous_iff_continuousAt.mpr fun x => ?_
    rcases eq_or_ne x 0 with rfl|hx
    · exact (across_deriv hf hM hj).continuousAt
    · exact (hf.contDiffAt hx).continuousAt
  | succ k ih =>
    have hd := across_deriv hf hM hj
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => ?_, by simp, ih ⟨hd.fderiv, fun hx =>
      (hf.contDiffAt hx).fderiv_right (by simp)⟩ (hj.mono fun _ h => jnorm_fderiv_le.trans h)⟩
    rcases eq_or_ne x 0 with rfl|hx
    · exact hd.differentiableAt
    · exact (hf.contDiffAt hx).differentiableAt (by simp)

theorem across (hf : IsCd k f) (hM : 0 ≤ M)
    (hc : ∀ᶠ x in End.low.tail, cnorm k f x ≤ M * rad x ^ (k+2)) :
    ContDiff ℝ k f := by
  refine across_j hf hM ?_
  filter_upwards [hc, low_tends.eventually (ge_mem_nhds one_pos), End.low.tail_ne]
    with x hx hr hn
  apply (jnorm_le_cnorm hf hn).trans
  have hp := rad_pos_iff.mpr hn
  rw [max_eq_right (one_le_inv₀ hp |>.mpr hr)]
  apply (mul_le_mul_of_nonneg_left hx (by positivity)).trans
  rw [mul_left_comm _ M, pow_add, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hp.ne')]

theorem across_smul {w : V 4 → ℝ} (hw : Cb k (puncture w))
    (hf : Cb k f) (hM : 0 ≤ M)
    (hc : ∀ᶠ x in End.low.tail, cnorm k w x ≤ M * rad x ^ (k+2)) :
    ContDiff ℝ k (w • f) := by
  have he : w • f = puncture w • f := by
    funext x
    rw [Pi.smul_apply', Pi.smul_apply']
    rcases eq_or_ne x 0 with rfl|hx
    · simp [hf.origin]
    · rw [puncture_eq _ hx]
  rw [he]
  obtain ⟨D, hD : CdBall _ _ _⟩ := hf
  have hD0 := hD.nonneg
  refine across (hw.ball.smul hD).isCd (M := 2^k * M * D) (by positivity) ?_
  filter_upwards [hc, End.low.tail_ne] with x hx hn
  rw [← cnorm_congr (puncture_ev w hn)] at hx
  rw [mul_right_comm _ D, mul_assoc (2^k)]
  have hr := rad_nonneg x
  exact (jnorm_smul (hw.cd.unit hn) (hD.isCd.unit hn)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hx (by positivity))
      (hD.bound hn) (jnorm_nonneg ..) (by positivity))

end

theorem packed {v : Tensor} (hv : ContDiffAt ℝ (n+2) v 0)
    (hs : Sliced (met v 0)) (he : g =ᶠ[End.low.tail] v) :
    Packed n g := by
  classical
  refine ⟨Function.update g 0 (v 0), fun _ hx => (Function.update_of_ne hx _ _).symm, ?_, ?_⟩
  · refine hv.congr_of_eventuallyEq ?_
    rw [low_tail] at he
    filter_upwards [eventually_nhdsWithin_iff.mp he] with x hx
    rcases eq_or_ne x 0 with rfl|hn
    · simp
    · rw [Function.update_of_ne hn, hx hn]
  · change Sliced (EAlg.mat _)
    rw [Function.update_self]
    exact hs

/-!
## Selection

Separate the quantifiers from the analysis. Our solver will handle problems
in a certain infinitesimal regime (`Request`). Here we show that this suffices
to produce a sequence with the convergence properties used above. See
`Shape.select`.

More precisely the solver takes as input a hyperfield assembled like a
`Film` with *zero* old error, with its defect small relative to the desired
infinitesimal price of the correction. (We also record some exact properties
of the cap and of compatibility with a weight.) We have to produce such an
input while in fact splicing on the right an old field with nonzero, albeit
very small, error. Crucially, for fixed old error we can push down the two
defects as much as desired (we use `Target.defects`). Thus given a positive
infinitesimal price we can really afford a request with any infinitesimal
old error—even one *much larger* than the price.

Thus the quantifier order "for sufficiently small old errors, for every
desired accuracy." Hence a sequence converging back to the old solution
on a fixed lens.
-/

/-- Static splice geometry. -/
structure Shape (k p : ℕ) (W : unitInterval → Tensor) (C F : Tensor) : Prop where
  path : Ribbon k p W
  join : Join k p (W 1) C F
  route : ∀ t, Good (W t) ∧ grav (W t) = 0
  cap : Good C ∧ grav C = 0
  left : Good F ∧ grav F = 0

structure Match (k p : ℕ) (C : Tensor) (w : V 4 → ℝ) (d : ℤ) (g : Tensor) : Prop where
  cb : Cb k g
  end_eq : g =ᶠ[End.low.tail] jump p d C
  zone : ∀ x ∈ annulus, jump p d w x = 1
  off : ∀ x, jump p d w x = 1 ∨ grav g x = 0

/-- The input at high order `k`, low defect-control order `r`. -/
structure Request (k p : ℕ) (W : unitInterval → Tensor) (C F : Tensor)
    (ψ w : V 4 → ℝ) (r : ℕ) (η : Hy ℝ) (j : Hy ℕ) (d : Hy ℤ) (g : Hy Tensor) : Prop where
  pos : Ev (0 < η)
  tiny : η ≺₀ 1
  film : Film (r+4) p W C F 0 uf @j @d @g
  exact : Ev (Match k p C w d g)
  defect : (grav g - ψ • grav g) ≺₀g[cdGauge r] η
  div : divert g (ψ • grav g) ≺₀g[cdGauge r] η

/-- Ability to deliver `P` on request, pricing at order `m`. -/
def Meets (k p : ℕ) (W : unitInterval → Tensor) (C F : Tensor)
    (ψ w : V 4 → ℝ) (r m : ℕ) (P : Tensor → Prop) : Prop :=
  ∀ (η : Hy ℝ) (j : Hy ℕ) (d : Hy ℤ) (g : Hy Tensor),
    Request k p W C F ψ w r η j d g →
    ∃ f : Hy Tensor, (f-g) ≺₀g[cdGauge m] η ∧ Ev (P f)

variable {w : V 4 → ℝ} {r : ℕ}

namespace Shape

variable (h : Shape k p W C F)
include h

theorem target (hs : Shield ψ) (ho : Old ψ (W 0) e) : Target ψ W C F e :=
  ⟨h.route, h.cap, h.left, ho.good, ho.carry, hs.cb, hs.fade⟩

theorem zero (hs : Shield ψ) : Target ψ W C F 0 := by
  apply h.target hs
  exact ⟨fade_zero, by rw [add_zero]; exact (h.route _).1,
    by rw [add_zero, (h.route 0).2, smul_zero]⟩

theorem frame [DilationAPI] (hw : w =ᶠ[End.high.tail] 1) (he : Fades .low e)
    (hc : Cb (n+4) e) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℤ, 2 * (j:ℤ) ≤ d ∧ ∃ g, Match k p C w d g ∧
      CdBall n (g - splice p W C e j d) ε := by
  obtain ⟨e', he', heq, hb⟩ := regularize he hc k hε
  have hl := h.path.before heq C j
  obtain ⟨d, hd, hsep⟩ := ((eventually_ge_atTop (2 * (j:ℤ))).and
    (overlap h.path.pos hw ((escape_annulus _).and hl))).exists
  refine ⟨d, hd, splice p W C e' j d, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨_, hh⟩ := h.path.splice_bound h.join.cb he'
    exact ⟨_, hh _ _⟩
  · exact hl.mono fun _ hx => (hx _).self_of_nhds
  · intro x hx
    have hn := rad_eq_zero.not.mp (lt_of_lt_of_le (by norm_num) hx.1).ne'
    exact (hsep x hn).resolve_right fun h => h.1 hx
  · intro x
    rcases eq_or_ne x 0 with rfl|hx
    · exact Or.inr (grav_at_zero _)
    refine (hsep x hx).imp (fun h => h) fun he => ?_
    rw [grav_congr (he.2 d), jump, grav_recenter, h.cap.2, map_zero]
    rfl
  · simpa only [splice, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub] using hb

/-- With old field fixed, make splice error and both defects arbitrarily small. -/
theorem stage [DilationAPI] [Gravity.API] (hs : Shield ψ)
    (hw : w =ᶠ[End.high.tail] 1) (hk : r+4 ≤ k) (ho : Old ψ (W 0) e)
    (hc : Cb (r+8) e) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j d g, b ≤ j ∧ 2 * (j:ℤ) ≤ d ∧ Match k p C w d g ∧
      CdBall (r+4) (g - splice p W C e j d) ε ∧
      CdBall r (grav g - ψ • grav g) ε ∧ CdBall r (divert g (ψ • grav g)) ε := by
  obtain ⟨t, -, ht, ht'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose d hd g hg hb using fun j => h.frame (n := r+4) hw (ho.fade .low) hc j (ht j)
  have hf : Film (r+4) p W C F e atTop id d g :=
    ⟨h.path.lower hk, h.join.lower hk, hc.lower (by omega), ho.fade, tendsto_id, .of_forall hd,
      fun _ hδ => (ht'.eventually (ge_mem_nhds hδ)).mono fun j => (hb j).mono⟩
  obtain ⟨j, hj, ha, hdef⟩ := ((eventually_ge_atTop b).and
    ((hf.approx _ hε).and ((h.target hs ho).defects hf le_rfl hε))).exists
  exact ⟨j, _, _, hj, hd j, hg j, ha, hdef⟩

variable {P : Tensor → Prop} [DilationAPI] [Gravity.API]
variable (hs : Shield ψ) (hw : w =ᶠ[End.high.tail] 1)
  (hk : r+4 ≤ k) (hm : m ≤ r+4)
  (meet : Meets k p W C F ψ w r m P)
include hs hw hk hm meet

/-- Transfer to infinitesimal old error. Get a genuine solution through
`meet`, still with the desired accuracy. -/
theorem deliver {e : Hy Tensor} (hc : Tiny (r+8) e)
    (ho : Ev (Old ψ (W 0) e))
    {b : Hy ℕ} (hb : Near atTop b) {η : Hy ℝ} (hp : Ev (0 < η)) (ht : η ≺₀ 1) :
    Ev (∃ j d f, b ≤ j ∧ 2 * (j:ℤ) ≤ d ∧ P f ∧
      CdBall m (f - splice p W C e j d) η) := by
  obtain ⟨j, hj⟩ := ev_exists.mp (filter_all _ =>
    h.stage hs hw hk ¡ho ¡hc.bounded.cb b (mul_pos ¡hp ¡hp))
  obtain ⟨d, hd⟩ := ev_exists.mp hj
  obtain ⟨g, hg⟩ := ev_exists.mp hd
  obtain ⟨hle, hg⟩ := ev_and.mp hg
  obtain ⟨hd', hg⟩ := ev_and.mp hg
  obtain ⟨hmatch, hg⟩ := ev_and.mp hg
  have hsquare : η * η ≺₀[Budget.base] η :=
    Budget.little_base.mpr (by simpa only [one_mul] using ht.mul_bound (Bound.refl η))
  have hap : (g - splice p W C e j d) ≺₀g[cdGauge (r+4)] η :=
    ⟨_, hg.left, hsquare⟩
  have h0 : Tiny (r+4) (g - splice p W C 0 j d) := by
    have hsum := (cdGauge_valid _).evValid.add
      (hap.trans (Budget.bound_base.mpr ht.bound)) (hc.lower (by omega))
    have he (e g : Tensor) (j d) :
        g - splice p W C e j d + e = g - splice p W C 0 j d := by unfold splice; abel
    simpa only [he] using hsum
  have hf : Film (r+4) p W C F 0 uf @j @d @g :=
    ⟨h.path.lower hk, h.join.lower hk, .zero, fade_zero,
      tendsto_atTop_mono' uf hle hb.tendsto, hd', tiny_iff.mp h0⟩
  obtain ⟨f, hf', hP⟩ := meet η j d g ⟨hp, ht, hf, hmatch,
    ⟨_, hg.right.left, hsquare⟩, ⟨_, hg.right.right, hsquare⟩⟩
  have he := (cdGauge_valid _).evValid.little_iff.mp
    ((cdGauge_valid _).evValid.add hf' ((cdGauge_drop hm).gbound hap)) _ one_pos
  filter_upwards [hle, hd', hp, hP, he] with _ hle hd hp hP he
  rw [one_mul, abs_of_pos hp, sub_add_sub_cancel] at he
  exact ⟨_, _, _, hle, hd, hP, he⟩

/-- Transfer back out. -/
theorem select :
    ∃ ε > 0, ∀ e, CdBall (r+8) e ε → Old ψ (W 0) e →
      ∃ a d g, Film m p W C F e atTop (a : ℕ → ℕ) d g ∧ ∀ i, P (g i) := by
  obtain ⟨t, -, ht, ht'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hu : ∀ᶠ (z : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, ∀ e, CdBall (r+8) e z.1 → Old ψ (W 0) e →
      ∃ j d f, z.2 ≤ j ∧ 2 * (j:ℤ) ≤ d ∧ P f ∧
        CdBall m (f - splice p W C e j d) (t z.2) := by
    refine eventually_iff_near.mpr fun z hz => ev_forall.mpr fun e =>
      ev_imp.mpr fun hb => ev_imp.mpr fun ho =>
      h.deliver (η := t z.2) hs hw hk hm meet (tiny_iff.mpr ?_) ho (tendsto_snd.comp hz.tendsto)
        (.of_forall (ht _)) ?_
    · intro δ hδ
      filter_upwards [hb, ((tendsto_fst.comp hz.tendsto).mono_right
        nhdsWithin_le_nhds).eventually (ge_mem_nhds hδ)] with _ hb hle
      exact hb.mono hle
    · intro δ hδ
      filter_upwards [(ht'.comp (tendsto_snd.comp hz.tendsto)).eventually
        (ge_mem_nhds hδ)] with _ hle
      rw [abs_one, mul_one, abs_of_pos (ht _)]
      exact hle
  obtain ⟨_, he, _, hn, hq⟩ := eventually_prod_iff.mp hu
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨ε, hε, he⟩ := (hp.and he).exists
  obtain ⟨b, hb⟩ := eventually_atTop.mp hn
  refine ⟨ε, hε, fun e hc ho => ?_⟩
  choose a d g ha hd hg hap using fun i =>
    hq he (hb (max i b) (le_max_right _ _)) e hc ho
  have hi : Tendsto (fun i => max i b) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_left _ _) tendsto_id
  exact ⟨a, d, g, ⟨h.path.lower (hm.trans hk), h.join.lower (hm.trans hk),
    ⟨_, hc.lower (by omega)⟩, ho.fade, tendsto_atTop_mono ha hi, .of_forall hd,
    fun _ hδ => ((ht'.comp hi).eventually (ge_mem_nhds hδ)).mono fun i => (hap i).mono⟩, hg⟩

end Shape

theorem Film.perturb {j : Hy ℕ} {d : Hy ℤ} {f g : Hy Tensor}
    (h : Film k p W C F e uf @j @d @g)
    (ht : Tiny m (f - g)) (hm : m ≤ k) :
    Film m p W C F e uf @j @d @f where
  path := h.path.lower hm
  cap := h.cap.lower hm
  old := h.old.lower hm
  fade := h.fade
  slow := h.slow
  delay := h.delay
  approx ε hε := by
    filter_upwards [tiny_iff.mp ht _ (half_pos hε), h.approx _ (half_pos hε)]
      with _ h₁ h₂
    have h := (cdGauge_valid _).add h₁ (h₂.lower hm)
    rwa [sub_add_sub_cancel, add_halves] at h

end Normalize

/-!
## Profiles for interior surgery

The gallery test: in the distinguished central window we place a global
profile with a compact density test, or just a station. Far away from
center, looking on a lattice of scales, we see periodic profiles with
the twisted density test. This is a common input for our solver in both
the stop construction and the core upgrade. `wiring` converts it
into engine and kernel tests.

Here we build galleries:

* A stationary cap, or core at a dock, gives a `Roof`: a convenient
  package of engine tests for that cap and its left end.
* We can apply a roof to the spliced fields of a `Film` (infinitesimal
  regime). Alternatively, without splicing, just view the one global
  cap as a gallery. Galleries survive infinitesimal perturbations.
-/

section Galleries

local notation "unitW" => Weight.ofPerm 0
local notation "mode" => vacMode 2

/-! ### The test -/

structure Portrait (k : ℕ) (A : Tensor) (w : Weight) : Prop where
  cb : Cb coreLevel A
  good : Good A
  proper : w.Proper
  slant : Slant k w A

/-- The two ways we get a periodic “season” for Stock: either a
vacuum station (and we can draw on the Render package), or we have
the twist test at an echo. -/
def OnTour (k p : ℕ) (A : Tensor) (w : Weight) : Prop :=
  (w = unitW ∧ VacGood k coreLevel p A) ∨
  (Echo p A ∧ Echo p w.omega ∧ TwistDense mode p (clean w A))

def Owner (k p : ℕ) (A : Tensor) (w : Weight) : Prop :=
  CompactDense mode (clean w A) ∨ OnTour k p A w

/-- A pointed profile with extra property `P`. -/
def View (k : ℕ) (P : Tensor → Weight → Prop)
    (g : Hy Tensor) (Ω : Hy Weight) (i : Hy ℤ) : Prop :=
  ∃ A w, Portrait k A w ∧ P A w ∧
    Near (𝓝 A) (recenter i g) ∧ Near (𝓝 w.omega) (recenter i Ω.omega)

/-- At shifts on the period lattice, centered at `j`. -/
structure Gallery (k p : ℕ) (g : Hy Tensor) (Ω : Hy Weight) (j : Hy ℤ) : Prop where
  pos : 0 < p
  here : View k (Owner k p) g Ω (j*p)
  there (s : End) (i : Hy ℤ) : Near s.ints i → View k (OnTour k p) g Ω ((j+i)*p)

/-- Solver and memory inputs after putting the gauge block on. -/
structure Wired (k p : ℕ) (g : Hy Tensor) (Ω : Hy Weight) (j : Hy ℤ) : Prop where
  stock : Stock mode p k (j*p) (clean Ω g)
  safe : Safe g
  robust : Ev (WDZ.Robust g)
  test : Test (clean Ω g)
  bound (n : ℕ) : Bounded (n+1) g → (clean Ω g).body ≲g[bodyC n] 1
  high (n : ℕ) : Ev (Cb (n+1) g) → Ev ((bodyC n).mem (clean Ω g).body)

variable {M H k m p : ℕ} {A C F : Tensor} {w : Weight}
variable {g : Hy Tensor} {Ω : Hy Weight} {i j : Hy ℤ}

/-! ### Light weights -/

namespace Light
variable (h : Light Ω)
include h

theorem put {η : Hy ℝ} (hg : g ≺₀g[cdGauge k] η) : Ω.val • g ≺₀g[cdGauge k] η := by
  obtain ⟨c, _, hb⟩ := (h.size k).ball
  obtain ⟨_, hg, ht⟩ := hg
  exact ⟨_, filter_all _ => Weight.cdGauge_smul ¡hb ¡hg, Budget.little_base.mpr (by
    simpa only [one_mul] using (Bound.const (2^k*c)).mul_little (Budget.little_base.mp ht))⟩

theorem put_high (hg : Ev (Cb k g)) : Ev (Cb k (Ω.val • g)) :=
  filter_all _ => Weight.cd_mem_smul ¡(h.size k).cb ¡hg

end Light

/-! ### Gallery tools -/

theorem core_big : 1000 ≤ coreLevel := by rw [coreLevel_eq, baseLevel_eq]; omega

theorem Portrait.three (h : Portrait k A w) : Cb 3 A :=
  h.cb.lower (le_trans (by decide) core_big)

theorem View.perturb {P : Tensor → Weight → Prop} {g' : Hy Tensor}
    (h : View k P g Ω i) (ht : Tiny m (g'-g)) : View k P g' Ω i :=
  let ⟨_, _, ha, hp, hn, hw⟩ := h
  ⟨_, _, ha, hp, (Tiny.perturb (k := m) (by simpa only [map_sub] using ht.recenter i) hn), hw⟩

theorem Gallery.perturb {g' : Hy Tensor}
    (h : Gallery k p g Ω j) (ht : Tiny m (g'-g)) : Gallery k p g' Ω j where
  pos := h.pos
  here := h.here.perturb ht
  there s i hi := (h.there s i hi).perturb ht

theorem split_window (hp : 0 < p) (j i : Hy ℤ) :
    (∃ n : ℤ, Ev (i = n + j*p)) ∨
    (∃ (n : ℤ) (s : End) (z : Hy ℤ), Near s.ints z ∧ Ev (i = n + (j+z)*p)) := by
  have hp' := Int.natCast_pos.mpr hp
  obtain ⟨n, _, hn⟩ := compact_near (finite_Ico 0 (p:ℤ)).isCompact
    (x := i % p) (.of_forall ⟨Int.emod_nonneg _ hp'.ne', Int.emod_lt_of_pos _ hp'⟩)
  let z : Hy ℤ := i / p - j
  have he : Ev (i = n + (j+z)*p) := by
    filter_upwards [hn.tendsto.eventually (by simp : ∀ᶠ x in 𝓝 n, x = n)] with _ hh
    rw [← hh]
    simp only [z, add_sub_cancel, Int.emod_add_ediv_mul]
  rcases int_cases' z with ⟨s, hz⟩ | ⟨r, hz⟩
  · exact Or.inr ⟨n, s, z, hz, he⟩
  refine Or.inl ⟨n+r*p, ?_⟩
  filter_upwards [he, hz] with _ he hz
  rw [he, hz]
  ring

theorem end_of_abs (h : ∀ n : ℕ, Ev (n < i.natAbs)) : ∃ s : End, Near s.ints i := by
  refine (int_cases' i).resolve_right ?_
  rintro ⟨r, hr⟩
  obtain ⟨u, hlt, he⟩ := ((h r.natAbs).and hr).exists
  rw [he] at hlt
  exact hlt.false

theorem recenter_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {a : V 4 → E}
    (h : Near (𝓝 a) (recenter i f)) {n : ℤ} (he : Ev (j = n+i)) :
    Near (𝓝 (recenter n a)) (recenter j f) := by
  have h' : Near (𝓝 (recenter n a)) (recenter n (recenter i f)) :=
    tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mp h (dy n x)
  refine h'.tendsto.congr' ?_
  filter_upwards [he] with _ he
  rw [he, recenter_add]

theorem Portrait.roll [SlantAPI] (h : Portrait k A w) (n : ℤ) :
    Portrait k (recenter n A) (w.roll n) :=
  ⟨h.cb.recenter _, good_recenter h.good _, h.proper.roll _,
    SlantAPI.roll h.three h.good h.proper h.slant _⟩

theorem View.offset [SlantAPI] {P : Tensor → Weight → Prop} (h : View k P g Ω i)
    {n : ℤ} (he : Ev (j = n+i)) : View k (fun _ _ => True) g Ω j := by
  obtain ⟨_, _, ha, _, hg, hw⟩ := h
  refine ⟨_, _, ha.roll n, trivial, recenter_near hg he, ?_⟩
  rw [Weight.roll_omega]
  exact recenter_near hw he

theorem Gallery.all [SlantAPI] (h : Gallery k p g Ω j) (i : Hy ℤ) :
    View k (fun _ _ => True) g Ω i := by
  rcases split_window h.pos j i with ⟨n, he⟩ | ⟨n, s, z, hz, he⟩
  · exact h.here.offset he
  · exact (h.there s z hz).offset he

theorem View.slantProfile {P : Tensor → Weight → Prop} (h : View k P g Ω i) :
    ∃ B w, Cb 50 B ∧ SlantProfile k g Ω i B w :=
  let ⟨_, _, ha, _, hg, hw⟩ := h
  ⟨_, _, ha.cb.lower (le_trans (by decide) core_big), ha.three, ha.good,
    ha.proper, ha.slant, hg, hw⟩

theorem lattice_slant [SlantAPI]
    (hp : 0 < p) (hc : Cb 3 C) (hg : Good C) (hw : w.Proper)
    (hv : ∀ (s : End) (i : Hy ℤ), Near s.ints i →
      View k (OnTour k p) C w (i*p)) : Slant k w C := by
  refine SlantAPI.ends hc hg hw fun i hi => ?_
  rcases split_window hp 0 i with ⟨n, he⟩ | ⟨n, s, z, hz, he⟩
  · simp only [zero_mul, add_zero] at he
    obtain ⟨_, hlt, he⟩ := ((hi n.natAbs).and he).exists
    rw [he] at hlt
    exact hlt.false.elim
  · simp only [zero_add] at he
    obtain ⟨_, _, _, hs⟩ := ((hv s z hz).offset he).slantProfile
    exact ⟨_, _, hs⟩

theorem station_portrait [SlantAPI]
    (h : VacGood k coreLevel p A) : Portrait k A unitW := by
  have hw := Weight.proper_ofPerm (le_refl 0)
  exact ⟨h.mem, h.good, hw, SlantAPI.stationary h.pos h.echo
    (Cb.lower h.mem (le_trans (by decide) core_big)) h.damped hw⟩

/-! ### Roof: the cap and the left end -/

/-- Besides these data we will have the right limit, a station. -/
structure Tilt (k p : ℕ) (F : Tensor) (w : Weight) : Prop where
  light : Light w
  one : w.val =ᶠ[End.high.tail] 1
  high : ∀ i : Hy ℤ, Near atTop i → Near (𝓝 0) (jump p i w.omega)
  low : ∃ v, Portrait k F v ∧ OnTour k p F v ∧
    ∀ i : Hy ℤ, Near atBot i → Near (𝓝 v.omega) (jump p i w.omega)

structure Roof (k p : ℕ) (C F : Tensor) (w : Weight) : Prop extends Tilt k p F w where
  portrait : Portrait k C w
  owner : Owner k p C w

theorem station_roof [SlantAPI] (h : VacGood k coreLevel p A) :
    Roof k p A A unitW := by
  have hp := station_portrait h
  have ht : OnTour k p A unitW := Or.inl ⟨rfl, h⟩
  have hn (i : Hy ℤ) : Near (𝓝 0) (jump p i (unitW).omega) := by
    simp only [Weight.omega_ofPerm_zero, map_zero]
    exact tendsto_const_nhds
  exact ⟨⟨light_of hp.proper (by simp), by simp, fun i _ => hn i,
    unitW, hp, ht, fun i _ => Weight.omega_ofPerm_zero.symm ▸ hn i⟩, hp, Or.inr ht⟩

variable {σ : ℝ}

theorem high_tail : End.high.tail = comap rad atTop := by
  apply le_antisymm
  · exact tendsto_id'.mp (tendsto_comap_iff.mpr high_tends)
  · exact tendsto_id'.mp (tendsto_comap_iff.mpr (Real.tendsto_log_atTop.comp tendsto_comap))

theorem tenant_join (h : Tenant M H A w σ C F) (p : ℕ) :
    Join H p A C F where
  cb := h.mem
  left_cb := h.flat.mem _
  left_echo := h.flat.echo _
  right := by unfold Fades; rw [high_tail]; exact h.right
  left := by
    obtain ⟨D, hd : CdBall _ _ _⟩ := h.join
    apply fades_iff.mpr
    intro ε hε
    have ht : Tendsto (fun x => w x * D) End.low.tail (𝓝 0) := by
      rw [low_tail]
      simpa only [zero_mul] using h.final.at_zero.mul_const D
    filter_upwards [ht.eventually (ge_mem_nhds hε)] with x hx
    rw [← Weight.val_inv_smul w (C-F), Pi.smul_apply', norm_smul, Real.norm_eq_abs,
      abs_of_pos (w.pos _)]
    exact (mul_le_mul_of_nonneg_left (hd.eval _) (w.pos _).le).trans hx

theorem final_one (h : w.Final σ) :
    w.val =ᶠ[End.high.tail] 1 ∧ w.omega =ᶠ[End.high.tail] 0 :=
  let ⟨R, _, hr⟩ := h.end_value
  eventually_and.mp ((high_tends.eventually (eventually_ge_atTop R)).mono hr)

theorem tenant_tilt (h : Tenant M H A w σ C F) (hp : 0 < p) (hk : k ≤ M) :
    Tilt k p F w := by
  have he : Echo p (Weight.ofPerm σ).omega :=
    fun x => by rw [Weight.omega_ofPerm, Weight.omega_ofPerm, dir_dy]
  refine ⟨light_of h.final.proper h.final.le_one, (final_one h.final).1, fun i hi =>
    ((fade_zero _).congr (final_one h.final).2.symm).escape (by simp) hp hi, Weight.ofPerm σ,
    ⟨h.flat.mem _, h.left, Weight.proper_ofPerm h.final.pos.le, h.slant.of_le hk⟩,
    Or.inr ⟨h.flat.echo _, he, h.twist p hp⟩, fun i hi => ?_⟩
  refine runs_to (i := @i) (s := .low) hp he ((fade_zero _).congr ?_) (by simp) hi
  have ht : Tendsto ell End.low.tail atBot := tendsto_neg_atTop_iff.mp End.low.tendsto_coord
  filter_upwards [ht.eventually h.final.left] with x hx
  rw [Pi.sub_apply, Weight.omega_ofPerm, Weight.omega]
  change _ = w.slope (ell x) • _ - _
  rw [hx, sub_self]
  rfl

theorem Tilt.ends [SlantAPI] (h : Tilt k p F w) (hj : Join coreLevel p A C F)
    (ha : VacGood k coreLevel p A) (s : End) (i : Hy ℤ) (hi : Near s.ints i) :
    View k (OnTour k p) C w (i*p) := by
  cases s with
  | low =>
    obtain ⟨_, hf, ht, hn⟩ := h.low
    exact ⟨_, _, hf, ht, runs_to (i := @i) ha.pos hj.left_echo hj.left
      (hj.cb.sub hj.left_cb).origin hi, hn i hi⟩
  | high =>
    exact ⟨_, _, station_portrait ha, Or.inl ⟨rfl, ha⟩,
      runs_to (i := @i) ha.pos ha.echo hj.right (hj.cb.sub ha.mem).origin hi,
      by rw [Weight.omega_ofPerm_zero]; exact h.high i hi⟩

/-- The dock tests only charged damping at the **ends** of the core;
this is enough for the whole thing. -/
theorem tenant_roof [SlantAPI] (h : Tenant M H A w σ C F)
    (ha : VacGood k coreLevel p A) (hk : k ≤ M) (hc : coreLevel ≤ H) :
    Roof k p C F w := by
  have ht := tenant_tilt h ha.pos hk
  have hj := (tenant_join h p).lower hc
  have hp := h.final.proper
  exact ⟨ht, ⟨hj.cb, h.good, hp, lattice_slant ha.pos
    (hj.cb.lower (le_trans (by decide) core_big)) h.good hp (ht.ends hj ha)⟩, Or.inl h.dense⟩

theorem Roof.gallery [SlantAPI] (h : Roof k p C F w) (hj : Join coreLevel p A C F)
    (ha : VacGood k coreLevel p A) : Gallery k p C w 0 where
  pos := ha.pos
  here := ⟨_, _, h.portrait, h.owner, by simp [Near], by simp [Near]⟩
  there s i hi := by simpa only [zero_add] using h.ends hj ha s i hi

/-- The two scale splices yield engine profiles. Center is the translated
cap; elsewhere we see its left limit or an intermediate station. -/
theorem Roof.film_gallery [SlantAPI] (h : Roof k p C F w)
    {W : unitInterval → Tensor} (ha : ∀ t, VacGood k coreLevel p (W t))
    {n : Hy ℕ} {d : Hy ℤ}
    (hf : Film m p W C F 0 uf @n @d @g) :
    Gallery k p g (w.roll (d*p)) (-d) where
  pos := hf.path.pos
  here := by
    refine ⟨_, _, h.portrait, h.owner, ?_, ?_⟩
    · simpa only [Near, jump, zero_mul, recenter_zero] using
        hf.cap_limit (i := fun u => -@d u) (.of_forall (fun _ => neg_add_cancel _))
    · simp only [Weight.roll_omega, ← recenter_add, neg_mul, neg_add_cancel, recenter_zero]
      exact tendsto_const_nhds
  there s i hi := by
    have he (d i : ℤ) : -d + i + d = i := by omega
    have hi' : Near s.ints (-d + i + d) := by simpa only [he] using hi
    cases s with
    | low =>
      obtain ⟨_, hp, ht, hw⟩ := h.low
      refine ⟨_, _, hp, ht, hf.far_limit (i := fun u => -@d u + @i u) hi', ?_⟩
      simp only [Weight.roll_omega, ← recenter_add, ← add_mul, he]
      exact hw i hi
    | high =>
      obtain ⟨a, hstep⟩ := compact_shadow (step n ((-d + i)*p))
      refine ⟨_, _, station_portrait (ha a), Or.inl ⟨rfl, ha a⟩,
        hf.path_clean (i := fun u => -@d u + @i u) rfl hstep hi', ?_⟩
      simp only [Weight.roll_omega, ← recenter_add, ← add_mul, he, Weight.omega_ofPerm_zero]
      exact h.high i hi

/-! ### Solver tests from a gallery -/

open scoped Render.ModuleShortcut Render.SystemCache

theorem body_bound (hs : Safe g) (hl : Light Ω) (hb : Bounded (k+1) g) :
    (clean Ω g).body ≲g[bodyC k] 1 :=
  ((cdGauge_valid _).evValid.prod_iff ((cdGauge_valid _).prod (cdGauge_valid _)).evValid).mpr
    ⟨hb.lower (by omega), ((cdGauge_valid _).evValid.prod_iff (cdGauge_valid _).evValid).mpr
      ⟨block_bounded hs hb (hl.omega _), hl.omega _⟩⟩

theorem body_high (hs : Safe g) (hl : Light Ω) (hb : Ev (Cb (k+1) g)) :
    Ev ((bodyC k).mem (clean Ω g).body) :=
  filter_all _ =>
    (mem_prod (cdGauge_valid _) ((cdGauge_valid _).prod (cdGauge_valid _))).mpr
      ⟨(¡hb).lower (by omega), (mem_prod (cdGauge_valid _) (cdGauge_valid _)).mpr
        ⟨WDZ.block_mem ¡hs.robust ¡hb ¡(hl.omega k).cb, ¡(hl.omega k).cb⟩⟩

theorem OnTour.season [StationAPI] [BridgeAPI] (h : OnTour k p A w)
    (hk : coreLevel ≤ k) : Season mode p k (clean w A) := by
  rcases h with ⟨rfl, ha⟩ | ⟨he, hw, hd⟩
  · rw [clean, Weight.omega_ofPerm_zero, WDZ.block_zero]
    exact ha.season hk k
  · have ha := (loops_field _).mpr he
    have ho := (loops_field _).mpr hw
    have hb : Loops p (WDZ.block A w.omega) := by
      rw [Loops, ← WDZ.block_scroll, ha, ho]
    exact Season.vac (ha.prod (hb.prod ho)) hd

theorem reg_room : baseReg mode k + 2 ≤ coreLevel := by
  rw [coreLevel_eq]
  change 3000 + baseLevel + 2 ≤ _
  rw [baseLevel_eq]; omega

theorem block_profile (hb : Bounded 2 g)
    (hn : Near (𝓝 A) (scroll i g)) (ha : Good A)
    (hw : Near (𝓝 w.omega) (scroll i Ω.omega)) :
    Near (𝓝 (WDZ.block A w.omega)) (scroll i (WDZ.block g Ω.omega)) := by
  simp only [← WDZ.block_scroll]
  exact block_near (hb.recenter i) hn hw ha

theorem View.sample {P : Tensor → Weight → Prop} (hv : View k P g Ω i)
    (hb : Bounded coreLevel g) (hs : Safe g) (hl : Light Ω) :
    ∃ A w, Sample mode k (clean Ω g) i (clean w A) ∧ P A w := by
  obtain ⟨A, w, ha, hp, hn, hw⟩ := hv
  have := core_big
  have hn' : Near (𝓝 (clean w A).body) (scroll i (clean Ω g).body) :=
    hn.tendsto.prodMk_nhds
      ((block_profile (hb.lower (by omega)) hn ha.good hw).tendsto.prodMk_nhds hw)
  refine ⟨A, w, ⟨ha.proper, ?_, ha.good, WDZ.block_pos .., ha.slant, hn', .zero⟩, hp⟩
  have hr := hb.lower (reg_room (k := k))
  obtain ⟨x, hx, ht⟩ :=
    ((cdGauge_localPair (Nat.lt_succ_self _)).prod
      ((cdGauge_localPair (Nat.lt_succ_self _)).prod
        (cdGauge_localPair (Nat.lt_succ_self _)))).extract
    ((cdGauge_solid.prod (cdGauge_solid.prod cdGauge_solid)).gbound_scroll
      (body_bound hs hl hr) i)
  rw [tendsto_nhds_unique hn' ht]
  exact hx

namespace Gallery
variable (h : Gallery k p g Ω j)
include h

theorem stock [StationAPI] [BridgeAPI] (hk : coreLevel ≤ k)
    (hb : Bounded coreLevel g) (hs : Safe g) (hl : Light Ω) :
    Stock mode p k (j*p) (clean Ω g) where
  hα := rfl
  hp := h.pos
  hk := le_trans (by rw [densityLevel_eq, coreLevel_eq, baseLevel_eq]; omega) hk
  reg := body_bound hs hl (hb.lower (le_trans (by omega) (reg_room (k := k))))
  control := hl.control _
  cool := .zero
  central :=
    let ⟨_, _, hq, ht⟩ := h.here.sample hb hs hl
    ⟨_, hq, ht.imp_right (fun ht => ht.season hk)⟩
  abroad i hi := by
    simp only [← add_mul]
    obtain ⟨s, hi⟩ := end_of_abs hi
    obtain ⟨_, _, hq, ht⟩ := (h.there s i hi).sample hb hs hl
    exact ⟨_, hq, ht.season hk⟩

variable [SlantAPI]

theorem model (hk : 1 ≤ k) (hb : Bounded 1 g) : Safe g ∧ WDZ.Modeled g Ω.omega :=
  models_of_profiles hb hk (fun i => (h.all i).slantProfile)

/-- Weighted DZ test with the gauge block fixed. Although the equation is
tested at a new metric, it has the same models and block fields up to
infinitesimal errors, under all shifts. -/
theorem test [WDZ.API] (hk : 1 ≤ k) (hb : Bounded 3 g) (hs : Safe g) (hl : Light Ω) :
    Test (clean Ω g) := by
  intro t ht
  have ht' : Tiny 3 (g + t - g) := by simp only [add_sub_cancel_left]; exact ht.lower (by decide)
  have hb' := hb.add ((ht.lower (by decide)).bounded)
  obtain ⟨hs', hm⟩ := (h.perturb ht').model hk (hb'.lower (by decide))
  have hc := block_bounded hs hb (hl.omega 2)
  have hc' := block_bounded hs' hb' (hl.omega 2)
  have ht : Tiny 1 (WDZ.block g Ω.omega - WDZ.block (g+t) Ω.omega) := by
    refine (cdGauge_localPair (by decide)).vanish (hc.sub hc') fun i => ?_
    obtain ⟨A, w, ha, _, hn, hw⟩ := h.all i
    have hn' : Near (𝓝 A) (recenter i (g+t)) :=
      Tiny.perturb (k := 3) (by simpa only [map_sub] using ht'.recenter i) hn
    simpa only [Near, map_sub, sub_self] using
      (block_profile (hb.lower (by decide)) hn ha.good hw).tendsto.sub
        (block_profile (hb'.lower (by decide)) hn' ha.good hw)
  have ht0 := WDZ.API.near (hb'.lower (by decide)) (hl.omega _) hc hm (fun x =>
    Little.strict (fun ε hε => by
      filter_upwards [tiny_iff.mp ht _ hε] with _ hb
      rw [abs_norm, abs_one, mul_one]
      exact hb.eval x) (.of_forall one_ne_zero))
  exact filter_all _ => fun _ => (¡ht0).kill (¡hl.proper).wdzLog
    (¡(hl.omega 1).cb).cd (¡(hc.lower (show 1 ≤ 2 by decide)).cb).cd

end Gallery

theorem wiring [SlantAPI] [WDZ.API] [StationAPI] [BridgeAPI]
    (hk : coreLevel ≤ k) (h : Gallery k p g Ω j) (hl : Light Ω)
    (hb : Bounded coreLevel g) : Wired k p g Ω j := by
  have := core_big
  have hs := (h.model (by omega) (hb.lower (by omega))).1
  exact ⟨h.stock hk hb hs hl, hs, hs.robust,
    h.test (by omega) (hb.lower (by omega)) hs hl,
    fun _ => body_bound hs hl, fun _ => body_high hs hl⟩

end Galleries

/-!
## Serving requests

The correction step and proof of Stops and Fills.
-/

section Solve

variable {k p m H n : ℕ} {W : unitInterval → Tensor}
variable {A C F : Tensor} {w : Weight} {ψ : V 4 → ℝ}

/-! ### The annulus -/

theorem Arc.ribbon (h : Arc H p W) : Ribbon H p W :=
  Dial.ribbon (h.good 0).pos (fun t => (h.good t).echo) (fun t => (h.good t).mem) h.cont

theorem Arc.route (h : Arc H p W) (t : unitInterval) : Good (W t) ∧ grav (W t) = 0 :=
  ⟨(h.good t).good, (h.good t).vac⟩

theorem Arc.pump [Bog.API] (h : Arc H p W) (hH : 16 ≤ H) (hk : k < H) :
    ∃ B, (Pump.mk annulus (W 0) B).Law k := by
  have hw := h.witness 0
  rw [scroll_zero] at hw
  have hw' : Bog.Witness (W 0) (Bog.bandU (1 / 128) (3 / 16)) :=
    let ⟨_, _, hr, hs, hn⟩ := hw
    ⟨_, _, hr, hs.trans inter_subset_right, hn⟩
  have ha := h.good 0
  obtain ⟨B, c, _, hi⟩ := Bog.API.annulus (by norm_num) (by norm_num) (by norm_num)
    ha.good ha.pos ha.echo hH ha.cd hw'
  refine ⟨B, closed_annulus, escape_annulus, c, ?_⟩
  intro n hn f r hf hr
  obtain ⟨hs, hb, he⟩ := hi.solves hn.1 (hn.2.trans (by omega)) hf hr
  exact ⟨hs, hb.of_le (by linarith), he⟩

/-- The nonlinear solver's problem data at an approximate metric.
The annulus stress and reference offset use different cutoffs. -/
def draft (Ω : Weight) (ψ θ : V 4 → ℝ) (A g : Tensor) : Draft :=
  ⟨clean Ω g, ψ • grav g, θ • (A-g)⟩

/-- Compatibility and a crucial simplification: one doesn't have to
look at any weight in estimating this gravitational defect. -/
theorem exact_match {g : Tensor} {d : ℤ} (h : Match H p C w.val d g)
    (hv : grav C = 0) (hw : w.Proper) (A : Tensor) (ψ : V 4 → ℝ)
    {θ : V 4 → ℝ} (he : ∀ x ∈ annulus, ∀ᶠ y in 𝓝 x, θ y = 1) (B) :
    let D := draft (w.roll (d*p)) ψ θ A g
    D.R = grav g - ψ • grav g ∧ D.Alignment ⟨annulus, A, B⟩ .low := by
  intro D
  have hr : D.R = grav g - ψ • grav g := by
    change (w.roll (d*p)).val⁻¹ • (grav g - ψ • grav g) = _
    funext x
    rw [hw.roll_val, Pi.smul_apply', Pi.inv_apply]
    rcases h.off x with hx | hx
    · rw [hx, inv_one, one_smul]
    · simp [hx]
  refine ⟨hr, fun _ => rfl, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · change g + θ • (A-g) =ᶠ[𝓝 x] A
    filter_upwards [he x hx] with y hy
    rw [Pi.add_apply, Pi.smul_apply', hy, one_smul, Pi.sub_apply, add_sub_cancel]
  · change (w.roll _).val x = _
    rw [hw.roll_val]
    exact h.zone x hx
  · rw [hr]
    filter_upwards [End.locally h.end_eq] with x hx
    rw [Pi.sub_apply, Pi.smul_apply', grav_congr hx, jump, grav_recenter, hv, map_zero]
    simp

/-! ### Solving on the film -/

/-- Exact cap germ plus a fading, weighted correction. -/
def Tip (n p : ℕ) (C : Tensor) (w : Weight) (f : Tensor) : Prop :=
  ∃ (d : ℤ) (v : Tensor), Cb (n+2) v ∧ Fades .low v ∧
    f =ᶠ[End.low.tail] jump p d C + (w.roll (d*p)).val • v

section
variable [DilationAPI] [Micro.TorBoxAPI] [Micro.MoserAPI]
  [Gravity.API] [SpaceHAPI] [MeterAPI]
  [SlantAPI] [WDZ.API] [StationAPI] [BridgeAPI]

/-- Fulfill a request by verifying nonlinear solver hypotheses `Ready`. -/
theorem Request.solve [Bog.API]
    (hm : coreLevel ≤ m) (hk : m ≤ k) (hn : n+6 ≤ k) (hH : k+30 ≤ H)
    (ha : Arc H p W) (hs : Shape H p W C F) (hr : Roof k p C F w)
    (hψ : Shield ψ)
    {η : Hy ℝ} {j : Hy ℕ} {d : Hy ℤ} {g : Hy Tensor}
    (h : Request H p W C F ψ w.val (m+20) η j d g) :
    ∃ f : Hy Tensor, (f-g) ≺₀g[cdGauge (m-4)] η ∧
      Ev (Visit n f) ∧ Ev (Tip n p C w f) := by
  have := core_big
  obtain ⟨B, hB⟩ := ha.pump (by omega) (by omega : k < H)
  obtain ⟨θ, hθ, hfade, he⟩ := cover_annulus
  let Ω : Hy Weight := w.roll (d*p)
  let D : Hy Draft := draft Ω ψ θ (W 0) g
  let pump : Pump := ⟨annulus, W 0, B⟩
  have hb := h.film.bounded
  have hl : Light Ω := hr.light.roll _
  have wire := wiring (hm.trans hk)
    (hr.film_gallery (fun t => (ha.good t).mono (by omega) (by omega)) h.film)
    hl (hb.lower (by omega))
  have heq : Ev (D.R = grav g - ψ • grav g ∧ D.Alignment pump .low) :=
    filter_all _ => exact_match ¡h.exact hs.cap.2 hr.portrait.proper (W 0) ψ he B
  have hc : Ev (Cb (k+20+1) g) :=
    h.exact.mono fun h => h.cb.lower (by omega)
  obtain ⟨_, _, hmargin⟩ := wire.safe.margin
  have hv : Ev (Cb (k+20+1) (grav g)) :=
    filter_all _ => ((¡h.exact).cb.lower (by omega)).grav ¡hmargin
  have hS : Ev (Cb (k+20+1) D.S) :=
    filter_all _ => (hψ.cb _).smul ¡hv
  have ready : Ready pump .low m k D η :=
    { low := hm
      high := hk
      target := h.tiny.bound
      positive := h.pos
      pump := hB
      alignment := heq.right
      zone := by
        refine filter_all _ => Pump.here_iff.mpr fun x hx => ?_
        change (ψ • grav g) x = _
        rw [Pi.smul_apply', Function.support_subset_iff'.mp hψ.support x hx, zero_smul]
      safe := wire.safe
      light := hl
      stock := ⟨_, _, wire.stock⟩
      test := wire.test
      body := wire.bound _ (hb.lower (by omega))
      body_high := wire.high _ hc
      stress := (hs.zero hψ).tiny_stress h.film rfl (by omega)
      stress_high := hS.mono fun h => h.lower (by omega)
      offset := ((h.film.path.cb 0).bounded.sub hb).localized
        (by simpa only [Near, add_zero, sub_self] using
          (tendsto_const_nhds (x := W 0)).sub h.film.here)
        (by omega) (hθ _) hfade
      offset_high := filter_all _ => (hθ _).smul
        (((hs.path.cb 0).sub (¡h.exact).cb).lower (by omega))
      defect := h.defect.congr (heq.left.mono Eq.symm)
      defect_high := by
        filter_upwards [heq.left, hv, hS] with _ heq hv hS
        rw [heq]
        exact (hv.sub hS).lower (by omega)
      div := h.div
      div_high := filter_all _ => (¡hc).divert ¡hS ¡hmargin }
  obtain ⟨v, hv, hc, hf, he⟩ := ready.solve
  have hu : (g + Ω.val • v - g) ≺₀g[cdGauge (m-4)] η := by
    simpa only [add_sub_cancel_left] using hl.put hv
  have hsafe := wire.safe.perturb (hu.trans (Budget.bound_base.mpr h.tiny.bound))
  refine ⟨g + Ω.val • v, hu, ?_, ?_⟩
  · exact filter_all _ => ⟨((¡h.exact).cb.lower (by omega)).add
      ((¡(hl.put_high hc)).lower (by omega)), ¡hsafe.good, ¡he⟩
  · exact filter_all _ => ⟨d, v, (¡hc).lower (by omega), ¡hf, (¡h.exact).end_eq.add .rfl⟩

end

theorem Tip.stop {f : Tensor} (h : Tip n p C (Weight.ofPerm 0) f)
    (he : Echo p C) : Fades .low (f - C) := by
  obtain ⟨_, _, _, hv, h⟩ := h
  rw [jump_echo he, (Weight.proper_ofPerm le_rfl).roll_val, Weight.val_ofPerm_zero] at h
  apply hv.congr
  filter_upwards [h] with x hx
  rw [Pi.sub_apply, hx, Pi.add_apply, Pi.smul_apply', recenter_apply, Pi.one_apply,
    one_smul, add_sub_cancel_left]

theorem weighted_across {σ : ℝ} (hw : w.Final σ)
    (hk : (k:ℝ)+2 ≤ σ) {v : Tensor} (hv : Cb k v) :
    ContDiff ℝ k (w.val • v) := by
  obtain ⟨c, r, hc, hr, hpow⟩ := hw.power
  obtain ⟨D, hd⟩ := hw.proper.control k
  have hD := zero_le_one.trans hd.one_le
  refine across_smul (hw.cd _) hv (mul_nonneg hD hc.le) ?_
  filter_upwards [End.low.tail_ne, low_tends.eventually (ge_mem_nhds one_pos),
    low_tends.eventually (ge_mem_nhds hr)] with x hx h1 hr
  apply (hd.cnorm_val hx).trans
  rw [hpow x hx hr, mul_assoc, ← Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_left _ hD
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply Real.rpow_le_rpow_of_exponent_ge (rad_pos_iff.mpr hx) h1
  push_cast
  exact hk

/-- Extension through zero, using a translated flat-plus-weighted
description of the cap. Remember that the constant flat tensor in
the cap representation has also been assigned value zero at zero. -/
theorem Tip.fill {σ : ℝ} (ht : Tenant H H A w σ C F)
    (hn : n+4 ≤ H) {f : Tensor} (h : Tip n p C w f) : Packed n f := by
  obtain ⟨d, v, hv, _, he⟩ := h
  have hk : (↑(n+2 : ℕ):ℝ) + 2 ≤ σ := by
    apply le_trans _ ht.tariff.le
    exact_mod_cast hn
  have hc := weighted_across ht.final hk (Cb.lower ht.join (by omega))
  rw [Weight.val_inv_smul] at hc
  have hc' : ContDiff ℝ ↑(n+2 : ℕ) (jump p d (C-F)) :=
    hc.comp (contDiff_dy _)
  obtain ⟨x, hx⟩ := exists_ne (0 : V 4)
  have hd := (((contDiff_const (c := F x)).add hc').add
    (weighted_across (ht.final.roll (d*p)) hk hv))
  push_cast at hd
  refine packed hd.contDiffAt ?_ ?_
  · change Sliced (EAlg.mat _)
    simp only [Pi.smul_apply', jump, recenter_apply, dy_of_zero, Pi.sub_apply,
      hv.origin, Cb.origin ht.mem, ht.flat.1, sub_zero, smul_zero, add_zero]
    exact ht.left _ hx
  · filter_upwards [he, End.low.tail_ne] with y hy hn
    rw [hy, map_sub, jump_echo (ht.flat.echo _), Pi.add_apply, Pi.sub_apply,
      ht.flat.eq hx hn, add_sub_cancel]

/-! ### Stops and fillings -/

section

variable [DilationAPI] [Micro.TorBoxAPI] [Micro.MoserAPI]
  [Gravity.API] [SpaceHAPI] [MeterAPI]
  [SlantAPI] [WDZ.API] [StationAPI] [BridgeAPI] [Bog.API] [EAlg.GeometryAPI]

/-- Common argument: request Visit, Tip, and optionally (stop case)
Warm; selection gets a film of these for sufficiently small old error.
Zoom in to achieve it. -/
theorem Arc.swap (ha : Arc H p W)
    (hs : Shape H p W C F) (hr : Roof k p C F w)
    {l : ℕ} (hl : m+30 ≤ l) (hl' : l ≤ H)
    (hm : coreLevel ≤ m) (hk : m ≤ k) (hn : n+6 ≤ k) (hH : k+30 ≤ H)
    {T : ℝ} {g : Tensor} (hc : Sound l g (lens T)) (ht : Asym l g (W 0)) :
    ∃ R < T, ∃ i e a d f, Entrance R p i (W 0) e g ∧
      Film (m-4) p W C F e atTop (a : ℕ → ℕ) d f ∧
      (∀ j, Visit n (f j)) ∧ (∀ j, Tip n p C w (f j)) ∧
      (C = W 1 → F = W 1 → ∀ j, Warm (f j)) := by
  have := core_big
  obtain ⟨ψ, hψ⟩ := shield
  let P f := Visit n f ∧ Tip n p C w f ∧ (C = W 1 → F = W 1 → Warm f)
  have meet : Meets H p W C F ψ w.val (m+20) (m-4) P := by
    intro η j d g h
    obtain ⟨f, hf, hv, ht⟩ := h.solve hm hk hn hH ha hs hr hψ
    have hw : C = W 1 → F = W 1 → Ev (Warm f) := by
      rintro rfl rfl
      have hf' := h.film.perturb (hf.trans (Budget.bound_base.mpr h.tiny.bound)) (by omega)
      exact hf'.warm (by omega) (fun t => (ha.good t).good) ha.tempered
    have hw' : Ev (C = W 1 → F = W 1 → Warm f) := by
      by_cases hc : C = W 1 ∧ F = W 1
      · exact (hw hc.1 hc.2).mono fun h _ _ => h
      · exact .of_forall (fun e₁ e₂ => (hc ⟨e₁, e₂⟩).elim)
    exact ⟨f, hf, hv.and (ht.and hw')⟩
  obtain ⟨_, hε, hsel⟩ := hs.select hψ hr.one (by omega) (by omega) meet
  obtain ⟨R, hR, e, i, hb, ho, he⟩ := enter ha.ribbon.pos (by omega) (ha.good 0).echo
    ((hs.path.cb 0).lower hl') (hs.route 0).1 (hs.route 0).2 hc.toClear ht hψ hε
  obtain ⟨_, _, _, hf, hp⟩ := hsel e (hb.lower (by omega)) ho
  exact ⟨R, hR, i, e, _, _, _, he, hf, fun j => (hp j).1, fun j => (hp j).2.1,
    fun hc hf j => (hp j).2.2 hc hf⟩

theorem Arc.stops (ha : Arc H p W) : Stops loss H p W := by
  intro l hl hH T g hc ht
  have : coreLevel + 100 ≤ loss := by unfold loss; have := core_big; omega
  have hb := ha.ribbon.cb 1
  have he := (ha.good 1).echo
  have hz (s) : Fades s (W 1 - W 1) := by rw [sub_self]; exact fade_zero _
  have hs : Shape H p W (W 1) (W 1) :=
    ⟨ha.ribbon, ⟨hb, hb, he, hz _, hz _⟩, ha.route, ha.route _, ha.route _⟩
  have hr := station_roof ((ha.good 1).mono (Nat.sub_le H 30) (by omega))
  obtain ⟨R, hR, _, _, _, _, _, h, hf, hv, hp, hw⟩ := ha.swap
    (m := l-30) (n := H-loss) hs hr (by omega) hH
    (by omega) (by omega) (by omega) (by omega) hc ht
  exact ⟨R, hR, h.stop hf (by omega) (hb.lower (by omega)) hv (hw rfl rfl)
    (fun j => (hp j).stop he)⟩

theorem Arc.fills (ha : Arc H p W) (hdock : Dock H H (W 1)) :
    Fills loss H (W 0) := by
  intro l hl hH T g hc ht
  obtain ⟨_, _, C, F, hd⟩ := hdock
  have : coreLevel + 100 ≤ loss := by unfold loss; have := core_big; omega
  have hs : Shape H p W C F :=
    ⟨ha.ribbon, tenant_join hd p, ha.route, ⟨hd.good, hd.vac⟩, ⟨hd.left, hd.flat.vac⟩⟩
  have hk := Nat.sub_le H 30
  have hr := tenant_roof hd ((ha.good 1).mono hk (by omega)) hk (by omega)
  obtain ⟨R, hR, _, _, _, _, _, h, hf, hv, hp, -⟩ := ha.swap
    (m := l-30) (n := H-loss) hs hr (by omega) hH
    (by omega) (by omega) (by omega) (by omega) hc ht
  exact ⟨R, hR, h.fill hf (by omega) (fun t => (ha.good t).good) hd.good hd.left hv
    (fun j => (hp j).fill hd (by omega))⟩

end

/-! ## The core upgrade

Crucially, ordinary smoothing is used in the *weighted* unknown relative
to the constant flat limit. Split off the station contribution; near the
right end this uses that the weight has switched to one. We can then swap
the station at will as long as we are close in low norms.

The solver needs estimates on the weighted residual at the new, still
inexact, metric. We compare with the old core to get smallness; but at
high regularity that comparison is unavailable and we compare instead
with the flat limit. After correction the upgraded core is near the old one
in low norms, so has the same gallery. This lets us retain the density test.
-/

section
variable {σ : ℝ} {M N : ℕ} {B : Hy Tensor}

theorem seed [DilationAPI] (h : Tenant M N A w σ C F)
    (ha : Cb N A) (hb : Tiny n (B-A))
    (hc : Ev (Cb H B)) (hn : n+4 ≤ N) :
    ∃ g : Hy Tensor, Tiny n (w.val⁻¹ • (g-C)) ∧
      Ev (Cb H (w.val⁻¹ • (g-F))) ∧ Ev (g =ᶠ[End.high.tail] B) := by
  let u := w.val⁻¹ • (C-F) - (A-F)
  have hu : Cb (n+4) u := (Cb.sub h.join (ha.sub (h.flat.mem _))).lower hn
  have he : Fades .high u := by
    apply (tenant_join h 1).right.congr
    filter_upwards [(final_one h.final).1] with x hx
    simp only [u, Pi.sub_apply, Pi.smul_apply', Pi.inv_apply, hx, Pi.one_apply,
      inv_one, one_smul, sub_sub_sub_cancel_right]
  obtain ⟨_, ht, hp⟩ := exists_tiny
  obtain ⟨v, hv⟩ := ev_exists.mp (filter_all _ => regularize he hu H ¡hp)
  have ht' : Tiny n (v-u) := ⟨_, hv.right.right, Budget.little_base.mpr ht⟩
  let g : Hy Tensor := F + w.val • (v + (B-F))
  have eq [UIdx] : w.val⁻¹ • (g-F) = v + (B-F) := by
    unfold g; rw [add_sub_cancel_left, Weight.inv_val_smul]
  refine ⟨g, (ht'.add hb).congr ?_, ?_, ?_⟩
  · refine .of_forall ?_
    intro _
    rw [show g - C = (g-F)-(C-F) by abel, smul_sub, eq]
    unfold u; abel
  · simp only [eq]
    exact filter_all _ => (¡hv.left).add ((¡hc).sub (h.flat.mem _))
  · filter_upwards [hv.right.left] with _ hv
    filter_upwards [hv, (final_one h.final).1] with x hv hw
    simp only [g, Pi.add_apply, Pi.smul_apply', hv, Pi.zero_apply, zero_add, hw,
      Pi.one_apply, one_smul, Pi.sub_apply, add_sub_cancel]

theorem rel_cb (h : w.Final σ) {g : Tensor}
    (hf : Cb n F) (hr : Cb n (w.val⁻¹ • (g-F))) : Cb n g := by
  simpa only [Weight.val_inv_smul, add_sub_cancel] using hf.add (h.smul hr)

theorem near_bounded {g : Hy Tensor}
    (hc : Cb n C) (ht : Tiny n (g-C)) : Bounded n g := by
  simpa only [add_sub_cancel] using hc.bounded.add ht.bounded

variable [DilationAPI] [Micro.TorBoxAPI] [Micro.MoserAPI]
  [Gravity.API] [SpaceHAPI] [MeterAPI]

/-- Nonlinear solver on a core. No annulus. -/
theorem close_core {g : Hy Tensor}
    (hm : coreLevel ≤ m) (hk : m ≤ k)
    (hb : Bounded (m+21) g) (hc : Ev (Cb (k+21) g))
    (hl : Light w) (wire : Wired k p g w 0)
    (hr : Tiny (m+20) (w.val⁻¹ • grav g)) (hv : Ev (Cb (k+20) (w.val⁻¹ • grav g)))
    (he : Ev (grav g =ᶠ[End.high.tail] 0)) :
    ∃ v : Hy Tensor, Tiny (m-4) v ∧ Ev (Cb (k-4) v) ∧
      Ev (Fades .high v) ∧ Ev (grav (g + w.val • v) = 0) := by
  let D : Hy Draft := ⟨clean w g, 0, 0⟩
  have r [UIdx] : D.R = w.val⁻¹ • grav g := by rw [Draft.R, show D.S = 0 from rfl, sub_zero]; rfl
  have q [UIdx] : D.q = 0 := (divert_linear g).zero
  have ready : Ready Pump.empty .high m k D 1 :=
    { low := hm
      high := hk
      target := .refl _
      positive := .of_forall one_pos
      pump := Pump.empty_law
      alignment := by
        filter_upwards [he] with _ he
        refine ⟨fun _ => rfl, fun x hx => (notMem_empty x hx).elim,
          fun x hx => (notMem_empty x hx).elim, ?_⟩
        rw [r]
        filter_upwards [he] with x hx
        rw [Pi.smul_apply', hx, Pi.zero_apply, smul_zero]
      zone := .of_forall (fun [_] => Pump.Here.zero)
      safe := wire.safe
      light := hl
      stock := ⟨_, _, wire.stock⟩
      test := wire.test
      body := wire.bound _ hb
      body_high := wire.high _ hc
      stress := Tiny.zero
      stress_high := .of_forall Cb.zero
      offset := Tiny.zero
      offset_high := .of_forall Cb.zero
      defect := by simp only [r]; exact hr
      defect_high := by simp only [r]; exact hv
      div := by simp only [q]; exact Tiny.zero
      div_high := by simp only [q]; exact .of_forall Cb.zero }
  obtain ⟨v, hv, hc, hf, he⟩ := ready.solve
  exact ⟨v, hv, hc, hf, he.mono fun h => funext fun x => Pump.here_iff.mp h x (notMem_empty _)⟩

variable [SlantAPI] [WDZ.API] [StationAPI] [BridgeAPI] [MemoryAPI]

theorem upgrade
    (hm : coreLevel+4 ≤ m) (hk : m ≤ k) (hn : m+30 ≤ N)
    (hM : k+26 ≤ M) (hH : H+4 ≤ k)
    (ha : VacGood M N p A) (h : Tenant M N A w σ C F)
    (ht : Tiny N (B-A)) (hb : Ev (Cb M B)) (hv : Ev (grav B = 0)) :
    Ev (Dock H H B) := by
  have := core_big
  obtain ⟨g, hu, hc, he⟩ := seed h ha.mem (ht.lower (by omega : m+20+6 ≤ N)) hb hn
  have ha' : VacGood k coreLevel p A := ha.mono (by omega) (by omega)
  have hr := tenant_roof h ha' (by omega) (by omega)
  have hl := hr.light
  have hgall := hr.gallery ((tenant_join h p).lower (by omega)) ha'
  -- Core gallery survives infinitesimal changes; in particular for the seed.
  have service (f : Hy Tensor) (ht : Tiny coreLevel (f-C)) : Wired k p f w 0 :=
    wiring (by omega) (hgall.perturb ht) hl (near_bounded hr.portrait.cb ht)
  have ht : Tiny (m+20+6) (g-C) := by
    simpa only [Weight.val_inv_smul] using hl.put hu
  have lowC : Cb (m+20+6) C := Cb.lower h.mem (by omega)
  have wire := service g (ht.lower (by omega))
  have low := near_bounded lowC ht
  have high := hc.mono fun hc => rel_cb h.final (h.flat.mem _) hc
  have end_vac : Ev (grav g =ᶠ[End.high.tail] 0) := by
    filter_upwards [he, hv] with _ he hv
    filter_upwards [End.locally he] with x hx
    rw [grav_congr hx, hv]

  -- Weighted defects: low via the old core, high via the flat limit.
  have defect : Tiny (m+20) (w.val⁻¹ • grav g) := by
    have wireC := wiring (by omega) hgall hl hr.portrait.cb.bounded
    simpa only [h.vac, sub_zero] using
      hl.grav_tiny low lowC.bounded hu wire.safe wireC.safe
  have defect_high : Ev (Cb (k+20) (w.val⁻¹ • grav g)) := by
    have hlow : Bounded (m+20+6) (w.val⁻¹ • (g-F)) := by
      simpa only [← smul_add, sub_add_sub_cancel] using
        hu.bounded.add ((Cb.lower h.join (by omega)).bounded)
    have sf := safe_echo ha.pos (h.flat.echo p) (h.flat.mem _) h.left
    simpa only [h.flat.vac, sub_zero] using hl.grav_cb (k := k+20)
      (low.lower (by omega)) (Cb.bounded (h.flat.mem _)) (hlow.lower (by omega)) wire.safe sf
      (high.mono fun h => h.lower hM) (.of_forall (h.flat.mem _)) (hc.mono fun h => h.lower hM)
  obtain ⟨v, vt, vc, vf, ve⟩ := close_core (by omega) hk (low.lower (by omega))
    (high.mono fun h => h.lower (by omega)) hl wire defect defect_high end_vac

  -- Preserve the gallery for the corrected core, so also preserve density.
  have td : Tiny coreLevel (g + w.val • v - C) := by
    simp only [add_sub_right_comm]
    exact (ht.lower (by omega)).add (hl.put (vt.lower (by omega)))
  have wire' := service _ td
  have mem := MemoryAPI.remember wire'.stock wire'.robust (.of_forall (fun _ => rfl))
  filter_upwards [high, hc, vc, he, vf, wire'.safe.good, ve, mem]
    with _ high hc vc he vf hg ve mem
  refine ⟨w, σ, g + w.val • v, F, h.final, (Nat.cast_le.mpr (by omega : H ≤ M)).trans_lt h.tariff,
    h.flat, h.left, h.slant.of_le (by omega), h.twist,
    (high.lower (by omega)).add (h.final.smul (vc.lower (by omega))), ?_, ?_, hg, ve, mem⟩
  · rw [add_sub_right_comm, smul_add, Weight.inv_val_smul]
    exact (hc.lower (by omega)).add (vc.lower (by omega))
  · rw [← high_tail]
    apply vf.congr
    filter_upwards [he, hr.one] with x hx hw
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply', hw, Pi.one_apply, one_smul, hx,
      add_sub_cancel_left]

end

/-- Operating the dial. -/
public theorem provide
    [DilationAPI] [Micro.TorBoxAPI] [Micro.MoserAPI]
    [Gravity.API] [SpaceHAPI] [MeterAPI]
    [SlantAPI] [WDZ.API] [StationAPI] [BridgeAPI] [MemoryAPI] [Bog.API] [EAlg.GeometryAPI] :
    API where
  stops := Arc.stops
  fills := Arc.fills
  persists := by
    intro H p A hH ha hdock
    obtain ⟨_, _, _, _, h⟩ := hdock
    have : coreLevel + 100 ≤ loss := by unfold loss; have := core_big; omega
    obtain ⟨ε, hε, he⟩ := threshold (A := A) (k := loss)
      (P := fun B => Cb (H+loss) B → grav B = 0 → Dock H H B)
      (fun _ ht => ev_imp.mpr fun hc => ev_imp.mpr fun hv =>
        upgrade (m := coreLevel+4) (k := H+4) le_rfl (by omega) (by omega) (by omega) le_rfl
          ha h ht hc hv)
    exact ⟨ε, hε, fun _ _ hb ht => he _ ht hb.mem hb.vac⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Cone.Dial.provide

end Solve

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Dial

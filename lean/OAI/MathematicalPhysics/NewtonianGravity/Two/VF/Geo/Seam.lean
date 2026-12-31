module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo.Crease
public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo.Reconstruction
import OAI.MathematicalPhysics.NewtonianGravity.Orthogonal
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.Superpose
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# The verified crease on an inner section
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo
open Euler Filter
open scoped Topology ContDiff

@[expose] public section

section
variable (q : Model ℝ)

def zs (u : ℝ) := 1 + q.s * (u * u)
def zr (u : ℝ) := 1 + q.r * (u * u)
def rt (u : ℝ) := √(zs q u)
def zet (u : ℝ) := q.k * u * (zs q u)⁻¹
def pot (u : ℝ) := 2 * q.c * (n q + q.m / zr q u)

variable (x : State ℝ)

/-- B -/
def radial := rt q (x 0) * (x 4 + zet q (x 0) * x 2)
/-- J -/
def ang := rt q (x 0) * (x 5 + zet q (x 0) * x 3)

/-- Darboux coordinates (for a normalized form). -/
def dar : Quad :=
  ((x 0, q.k * 2 * x 2 / (zs q (x 0) * (rt q (x 0) * ang q x))),
   (ang q x, -2 * radial q x / ang q x ^ 2))

-- Constraints simplified on the section
def ks := x 2 ^ 2 + x 3 ^ 2 - 2 * q.d - x 0 ^ 2 * x 6
def es := q.k * x 6 + x 4 ^ 2 + x 5 ^ 2 - pot q (x 0)

/-- On-section state, positive angular datum. -/
structure On : Prop extends Clean q x where
  flat : x 1 = 0
  ang_pos : 0 < ang q x

/-- G -/
def third :=
  zs q (x 0) * x 6 -
    2 * q.cμ * x 0 ^ 4 / zr q (x 0) -
    x 0 * (2 * (x 2 * x 4 + x 3 * x 5) + zet q (x 0) * (x 2 ^ 2 + x 3 ^ 2))

lemma data_eq : seamData q x = ![radial q x, ang q x, third q x] := by
  change ![radial q x, ang q x,
    zs q (x 0) * x 6 - dbl (q.cμ * sqr (sqr (x 0)) * (zr q (x 0))⁻¹) -
    x 0 * (dbl (x 2 * x 4 + x 3 * x 5) + zet q (x 0) * (sqr (x 2) + sqr (x 3)))] = _
  unfold third dbl sqr
  congr 3
  vector

lemma w_flat (hf : x 1 = 0) : w x = ↑(x 0 ^ 2) := by
  rw [w, ξ_def, hf]; vector

lemma Z_flat (hf : x 1 = 0) : Z q x = ↑(zs q (x 0)) := by
  rw [Z, w_flat x hf, zs]; vector

lemma C_flat (hf : x 1 = 0) : C q x = ↑(zr q (x 0)) := by
  rw [C, w_flat x hf, zr]; vector

lemma ks_eq (hf : x 1 = 0) : K q x = ks q x := by
  rw [K_eq, ks, p_def, l, ξ_def, hf, ← Complex.normSq_eq_norm_sq]
  vector

end

lemma cd_zs (q : Model ℝ) : ContDiff ℝ ω (zs q) := by unfold zs; cd
lemma cd_zr (q : Model ℝ) : ContDiff ℝ ω (zr q) := by unfold zr; cd

namespace Fit
variable {a : Wedge} {q : Model ℝ} {x : State ℝ} (h : Fit a q)
include h

lemma zs_pos (u) : 0 < zs q u :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg h.s_pos.le (mul_self_nonneg u))
lemma zr_pos (u) : 0 < zr q u :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg h.r_pos.le (mul_self_nonneg u))

lemma rt_pos (u) : 0 < rt q u := Real.sqrt_pos_of_pos (h.zs_pos u)

lemma rt_sq (u) : rt q u ^ 2 = zs q u := Real.sq_sqrt (h.zs_pos u).le

lemma zet_mul (u) : zet q u * zs q u = q.k * u := by
  unfold zet
  rw [mul_assoc, inv_mul_cancel₀ (h.zs_pos u).ne', mul_one]

lemma ang_mul (x : State ℝ) :
    rt q (x 0) * ang q x = zs q (x 0) * x 5 + q.k * (x 0 * x 3) := by
  rw [ang]
  vector [h.rt_sq (x 0), h.zet_mul (x 0)]

lemma radial_mul (x : State ℝ) :
    rt q (x 0) * radial q x = zs q (x 0) * x 4 + q.k * (x 0 * x 2) := by
  rw [radial]
  vector [h.rt_sq (x 0), h.zet_mul (x 0)]

lemma cd_rt : ContDiff ℝ ω (rt q) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  unfold rt
  cd [cd_zs q]
  exact (h.zs_pos u).ne'

lemma cd_zet : ContDiff ℝ ω (zet q) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  unfold zet
  cd [cd_zs q]
  exact (h.zs_pos u).ne'

lemma cd_pot : ContDiff ℝ ω (pot q) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  unfold pot
  cd [cd_zr q]
  exact (h.zr_pos u).ne'

lemma cd_ang : ContDiff ℝ ω (ang q) := by unfold ang; cd [h.cd_rt, h.cd_zet]

lemma cd_radial : ContDiff ℝ ω (radial q) := by unfold radial; cd [h.cd_rt, h.cd_zet]

lemma cd_dar (hj : 0 < ang q x) : ContDiffAt ℝ ω (dar q) x := by
  unfold dar
  cd [cd_zs q, h.cd_rt, h.cd_ang, h.cd_radial]
  · exact (mul_pos (h.zs_pos _) (mul_pos (h.rt_pos _) hj)).ne'
  · exact (pow_pos hj _).ne'

lemma es_eq (hu : 0 < x 0) (hf : x 1 = 0) : E q x = es q x := by
  rw [h.E_eq hu, C_flat q x hf, Complex.norm_of_nonneg (h.zr_pos _).le,
    W_def, ← Complex.normSq_eq_norm_sq, es, pot]
  vector

private lemma pot_balance (u) :
    zs q u * pot q u - q.k * (2 * q.cμ * u ^ 4 / zr q u) = 2 * q.c := by
  rw [zs, pot, h.cμ]
  vector [h.zr_pos u, show zr q u = 1 + q.r * (u * u) from rfl,
    h.k_mul, h.s, show n q = 1 - q.m from rfl]

lemma third_eq (hx : On q x) :
    q.k * third q x + radial q x ^ 2 + ang q x ^ 2 = 2 * q.c := by
  have e := hx.E
  rw [h.es_eq hx.u hx.flat, es] at e
  rw [third, radial, ang, mul_pow, mul_pow, h.rt_sq]
  vector [e, h.zet_mul (x 0), h.pot_balance (x 0)]

/-- Reading verification controls. -/
lemma seam_dar {u H : ℝ} (hu : 0 < x 0) (hs : seam q u H x = 0)
    (hj : 0 < seamData q x 1) :
    On q x ∧ (dar q x).1 = (u, q.k * H) := by
  change 0 < ang q x at hj
  have hH : x 2 + x 2 - H * (zs q (x 0) * (rt q (x 0) * ang q x)) = 0 := by
    rw [h.ang_mul]
    exact congrFun hs 2
  refine ⟨⟨⟨hu, congrFun hs 3, congrFun hs 4⟩, congrFun hs 1, hj⟩,
    Prod.ext ?_ ?_⟩
  · exact sub_eq_zero.mp (congrFun hs 0)
  · dsimp [dar]
    vector [hH, hj, h.zs_pos (x 0), h.rt_pos (x 0)]

/-! ### Inverting the chart -/

omit h in
lemma transverse (hf : x 1 = 0) :
    zs q (x 0) * x 3 - x 0 ^ 3 * x 5 = 2 * rhs q x 1 := by
  change _ = 2 * (ξ (rhs q x)).im
  rw [ξ_rhs, A_eq, U_eq, W_def, p_def, l, ξ_def, hf, zs]
  vector

private def error (q : Model ℝ) (x : State ℝ) : ℝ × Pair :=
  (x 1, ks q x, es q x)

private def charts (q : Model ℝ) (x : State ℝ) :=
  (dar q x, error q x)

private lemma cd_charts (hj : 0 < ang q x) : ContDiffAt ℝ ω (charts q) x := by
  unfold charts error ks es
  cd [h.cd_dar hj, h.cd_pot]

-- Kernel: first positions are fixed, so also p.re (from the first
-- momentum), then W.re. Finally dK=dE=dJ=0 give a nonsingular
-- system in the remaining three variables by transversality.
private lemma chart_inj (hx : On q x) (hp : 0 < rhs q x 1) :
    Function.Injective (fderiv ℝ (charts q) x) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro v null
  have hj := hx.ang_pos
  have hz := h.zs_pos (x 0)
  have hr := h.rt_pos (x 0)
  unfold charts dar error ks es at null
  fd [cd_zs q, h.cd_rt, h.cd_ang, h.cd_radial, h.cd_pot] at null
  rotate_left
  · exact (mul_pos hz (mul_pos hr hj)).ne'
  · exact (pow_pos hj _).ne'
  simp only [Prod.mk_eq_zero] at null
  obtain ⟨⟨⟨hu, dQ⟩, dJ, dP⟩, hv, dK, dE⟩ := null
  have dB : fderiv ℝ (radial q) x v = 0 := by vector [dP, dJ, hj]
  have hpR : v 2 = 0 := by vector [dQ, hu, dJ, hz, hr, hj, h.k_pos]
  unfold radial at dB
  unfold ang at dJ
  fd [h.cd_rt, h.cd_zet] at dB
  fd [h.cd_rt, h.cd_zet] at dJ
  have hr' : v 4 = 0 := by vector [dB, hu, hpR, hr]
  have inner : v 3 = 0 := by
    vector [dK, dE, dJ, hu, hpR, hr', transverse (q := q) hx.flat, hp, h.zet_mul (x 0), hr, h.k_pos]
  have hv' : v 5 = 0 := by vector [dJ, hu, inner, hr]
  have dh : v 6 = 0 := by vector [dK, hpR, inner, hu, hx.u]
  funext i
  fin_cases i <;> assumption

private lemma chart_val (hx : On q x) : charts q x = (dar q x, 0) := by
  rw [charts, error, ← ks_eq q x hx.flat, ← h.es_eq hx.u hx.flat, hx.flat, hx.K, hx.E]; rfl

private lemma on_of_error (hu : 0 < x 0) (hj : 0 < ang q x) (he : error q x = 0) : On q x := by
  simp only [error, Prod.mk_eq_zero] at he
  obtain ⟨hf, hk, he⟩ := he
  rw [← ks_eq q x hf] at hk
  rw [← h.es_eq hu hf] at he
  exact ⟨⟨hu, hk, he⟩, hf, hj⟩

end Fit

/-- Analytic parametrization of the seam in `dar`. -/
structure Chart (q : Model ℝ) (g : Quad → State ℝ) (c : Quad) : Prop where
  analytic : AnalyticAt ℝ g c
  seam : ∀ᶠ d in 𝓝 c, On q (g d) ∧ dar q (g d) = d

namespace Fit
variable {a : Wedge} {q : Model ℝ} {x : State ℝ}

lemma chart (h : Fit a q) (hx : On q x) (hp : 0 < rhs q x 1) :
    ∃ g, Chart q g (dar q x) ∧ ∀ᶠ y in 𝓝 x, On q y → g (dar q y) = y := by
  have inv : (fderiv ℝ (charts q) x).IsInvertible :=
    Symp.isInvertible_of_injective (h.chart_inj hx hp) (by simp [Quad, Pair, State])
  obtain ⟨f, fx, cf, ri, li⟩ :=
    (ContDiffAt.cAt (h.cd_charts hx.ang_pos) (by decide)).exists_inverse (by decide) inv
  rw [h.chart_val hx] at fx cf ri
  refine ⟨fun d => f (d, 0), ⟨by cd [cf.contDiffAt], ?_⟩, ?_⟩
  · have td : Tendsto (fun d => (d, (0 : ℝ × Pair))) (𝓝 (dar q x)) (𝓝 (dar q x, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have tf := cf.contDiffAt.continuousAt.tendsto.comp td
    rw [fx] at tf
    have tj := (h.cd_ang.continuous.tendsto x).comp tf
    filter_upwards [td.eventually ri, tf.eventually (eventually_pos hx.u),
      tj.eventually (lt_mem_nhds hx.ang_pos)] with d he hu hj
    exact ⟨h.on_of_error hu hj (congrArg Prod.snd he), congrArg Prod.fst he⟩
  · filter_upwards [li] with y he hy
    rwa [h.chart_val hy] at he

end Fit

end

open Set

@[expose] public section

/-- Family of outgoing shape solutions. -/
def Emits (q : Model ℝ) {P : Type*} [TopologicalSpace P] (x : P → State ℝ) (p : P) : Prop :=
  ∃ y : P → ℝ → State ℝ, (∀ᶠ z in 𝓝 p, Outgoing q (x z) (y z)) ∧
    Tendsto (Function.uncurry y) (𝓝 p ×ˢ atTop) (𝓝 (equilibrium q))

/-- Section data at an area zero. -/
structure Arc (q : Model ℝ) (g : Quad → State ℝ) (c : Pair × Quad → Quad) (t : ℝ) : Prop where
  chart : Chart q g (c ((t, 0), 0))
  analytic : AnalyticAt ℝ c ((t, 0), 0)
  incoming : Emits q (fun z => reflect (g (c z))) ((t, 0), 0)
  outgoing : Emits q (fun z => g (c z + z.2)) ((t, 0), 0)
  crease : Crease (fun z => c (z, 0)) t

end

section
variable {a : Wedge} {q : Model ℝ} (h : Fit a q) (s : SweepSolution q)
variable {t : ℝ} (ht : t ∈ arcDomain)

def dens := density q s.du s.dH s.x
def data (z : Pair) := seamData q (s.x (z, 0))
def raw (z : Sweep ℝ) := dar q (s.x z)
def surface (z : Pair) := raw s (z, 0)

lemma density_zero : ∃ t ∈ Ioo (-1 / 2) (1 / 2), dens s t = 0 := by
  have c : ContinuousOn (dens s) arcDomain := fun t ht =>
    (differentiableAt_of_deriv_ne_zero (s.signs.slope t ht).ne).continuousAt.continuousWithinAt
  exact intermediate_value_Ioo' (by norm_num) c ⟨s.signs.right, s.signs.left⟩

include h ht

lemma valid : ∀ᶠ z in 𝓝 ((t, 0), 0), On q (s.x z) ∧
    (raw s z).1 = (s.u + s.du * z.1.1, q.k * (s.H + s.dH * z.1.2)) := by
  obtain ⟨y, hy, _⟩ := s.incoming _ ht
  filter_upwards [hy, s.seam_ok _ ht] with z hy he
  have hp : 0 < s.x z 0 := by
    have := (hy.2 0 self_mem_Ici).1
    rwa [hy.1] at this
  exact h.seam_dar hp he.1 he.2.1

lemma angle : 0 < data s (t, 0) 1 := (valid h s ht).self_of_nhds.1.ang_pos

omit h in
lemma cd_data : ContDiffAt ℝ ω (data s) (t, 0) :=
  (s.analytic_data t ht).curry_left.contDiffAt

lemma cd_raw : ContDiffAt ℝ ω (raw s) ((t, 0), 0) := by
  have hj := (valid h s ht).self_of_nhds.1.ang_pos
  unfold raw
  cd [h.cd_dar hj, s.analytic _ ht]

lemma first (v : Pair) :
    (fderiv ℝ (surface s) (t, 0) v).1 = (s.du * v.1, q.k * (s.dH * v.2)) := by
  have e : (fun z => (surface s z).1) =ᶠ[𝓝 (t, 0)]
      (fun z => (s.u + s.du * z.1, q.k * (s.H + s.dH * z.2))) :=
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (valid h s ht)).mono
      fun z hz => hz.2
  have d := AutoDiff.diffEq ℝ e v
  have cs : ContDiffAt ℝ ω (surface s) (t, 0) := by unfold surface; cd [cd_raw h s ht]
  fd [cs] at d
  exact d

lemma immersion : Function.Injective (fderiv ℝ (surface s) (t, 0)) := by
  refine (injective_iff_map_eq_zero _).mpr (fun v e => ?_)
  have d := first h s ht v
  rw [e] at d
  vector [d, h.k_pos, s.du_pos, s.dH_pos]

-- dJ ∧ d(-2B/J²) = k dG ∧ dB / J³.
lemma area_eq : area (surface s) (t, 0) = q.k * dens s t / data s (t, 0) 1 ^ 3 := by
  have hj := angle h s ht
  have cs : ContDiffAt ℝ ω (surface s) (t, 0) := by unfold surface; cd [cd_raw h s ht]
  have cn := cd_data s ht
  have e : (fun z => q.k * data s z 2 + data s z 0 ^ 2 + data s z 1 ^ 2) =ᶠ[𝓝 (t, 0)]
      (fun _ => 2 * q.c) := by
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (valid h s ht)]
      with z hz
    dsimp only [data]
    rw [data_eq]
    exact h.third_eq hz.1
  have ep : (fun z => (surface s z).2) =ᶠ[𝓝 (t, 0)]
      (fun z => (data s z 1, -2 * data s z 0 / data s z 1 ^ 2)) := .rfl
  have d := AutoDiff.diffEq ℝ e (1, 0)
  have d' := AutoDiff.diffEq ℝ e (0, 1)
  fd [cn] at d
  fd [cn] at d'
  have p := AutoDiff.diffEq ℝ ep (1, 0)
  have p' := AutoDiff.diffEq ℝ ep (0, 1)
  fd [cn, cs] at p
  swap; · exact (pow_pos hj _).ne'
  fd [cn, cs] at p'
  swap; · exact (pow_pos hj _).ne'
  rw [area, form4_apply, first h s ht, first h s ht, p, p',
    Symp.canon_real_apply, Symp.canon_real_apply]
  have de : dens s t =
      let ds := deriv (fun u => data s (u, 0)) t
      let dh := deriv (fun v => data s (t, v)) 0
      ds 2 * dh 0 - ds 0 * dh 2 + s.du * s.dH * data s (t, 0) 1 ^ 3 := rfl
  rw [de]
  dsimp only
  fd rhs [cn]
  vector [d, d', hj]

omit ht in
lemma simple : ∃ t ∈ arcDomain, Crease (surface s) t := by
  obtain ⟨t, ht, dz⟩ := density_zero s
  have hn := Icc_mem_nhds ht.1 ht.2
  have ht := Ioo_subset_Icc_self ht
  have he : (fun u => area (surface s) (u, 0)) =ᶠ[𝓝 t]
      (fun u => q.k * dens s u / data s (u, 0) 1 ^ 3) :=
    mem_of_superset hn (fun u hu => area_eq h s hu)
  refine ⟨t, ht, immersion h s ht, by rw [area_eq h s ht, dz, mul_zero, zero_div], ?_⟩
  rw [he.deriv_eq]
  have dne : deriv (dens s) t ≠ 0 := (s.signs.slope t ht).ne
  have hj := angle h s ht
  fd [(differentiableAt_of_deriv_ne_zero dne).hasDerivAt, cd_data s ht]
  · simp only [one_smul, dz, mul_zero, zero_mul, sub_zero]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h.k_pos.ne' dne) (pow_ne_zero _ hj.ne'))
      (pow_ne_zero _ (pow_ne_zero _ hj.ne'))
  · exact pow_ne_zero _ hj.ne'

end

/-- Convert mismatch of states to mismatch in chart coordinates. -/
lemma shift {p : Pair} {r : Sweep ℝ → Quad} {g : Quad → State ℝ}
    (cr : ContDiffAt ℝ ω r (p, 0)) (cg : AnalyticAt ℝ g (r (p, 0))) :
    ∃ δ : Pair × Quad → State ℝ, ContDiffAt ℝ ω δ (p, 0) ∧
      (∀ᶠ z in 𝓝 p, δ (z, 0) = 0) ∧
      ∀ᶠ z in 𝓝 (p, 0), g (r (z.1, δ z)) + δ z = g (r (z.1, δ z) + z.2) := by
  let f : (Pair × Quad) × State ℝ → State ℝ := fun u =>
    u.2 + (g (r (u.1.1, u.2)) - g (r (u.1.1, u.2) + u.1.2))
  have cf : ContDiffAt ℝ ω f ((p, 0), 0) := by
    unfold f
    cd [cg, cr]
    exact add_zero _
  have zero (z d) : f ((z, 0), d) = d := by
    simp only [f, add_zero, sub_self]
  have inv : (fderiv ℝ (fun d => f ((p, 0), d)) 0).IsInvertible := by
    rw [show (fun d => f ((p, 0), d)) = id from funext (zero p), fderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  obtain ⟨δ, _, cdδ, eq, uniq⟩ := exists_implicit cf (by decide) (zero _ _) inv
  refine ⟨δ, cdδ, ?_, ?_⟩
  · filter_upwards [((tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds
      tendsto_const_nhds).eventually uniq] with z hz
    exact hz.mp (zero _ _)
  · filter_upwards [eq] with z hz
    dsimp only [f] at hz
    rw [← add_sub_assoc, sub_eq_zero, add_comm] at hz
    exact hz

lemma emits {q : Model ℝ} {P : Type*} [TopologicalSpace P] {p : P} {z : Sweep ℝ}
    {x : Sweep ℝ → State ℝ} {f : P → Sweep ℝ} {g : P → State ℝ}
    (hx : OutgoingAt q x z) (tf : Tendsto f (𝓝 p) (𝓝 z))
    (eq : g =ᶠ[𝓝 p] x ∘ f) : Emits q g p := by
  obtain ⟨y, oe, ty⟩ := hx
  refine ⟨y ∘ f, ?_, ?_⟩
  · filter_upwards [eq, tf.eventually oe] with u he ho
    rw [he]
    exact ho
  · exact ty.self_of_nhds.comp (tf.prodMap tendsto_id)

public lemma Fit.arc {a : Wedge} {q : Model ℝ} (h : Fit a q)
    (s : SweepSolution q) : ∃ g c t, Arc q g c t := by
  obtain ⟨t, ht, crease⟩ := simple h s
  have good := valid h s ht
  have trans := (s.seam_ok _ ht).self_of_nhds.2.2
  obtain ⟨g, cg, li⟩ := h.chart good.self_of_nhds.1 trans
  change Chart q g (raw s ((t, 0), 0)) at cg
  have cr := cd_raw h s ht
  obtain ⟨δ, cdδ, dz, de⟩ := shift cr cg.analytic
  let f : Pair × Quad → Sweep ℝ := fun z => (z.1, δ z)
  have cf : ContDiffAt ℝ ω f ((t, 0), 0) := by unfold f; cd [cdδ]
  have fz : f ((t, 0), 0) = ((t, 0), 0) := Prod.ext rfl dz.self_of_nhds
  have tf := cf.continuousAt.tendsto
  rw [fz] at tf
  let c := raw s ∘ f
  have start : ∀ᶠ z in 𝓝 ((t, 0), 0), g (c z) = s.x (f z) := by
    have tx := (s.analytic t ht).continuousAt.tendsto
    filter_upwards [tf.eventually good, tf.eventually (tx.eventually li)] with z hz inv
    exact inv hz.1
  refine ⟨g, c, t, ?_, ?_, emits (s.incoming t ht) tf ?_, emits (s.outgoing t ht) tf ?_, ?_⟩
  · rwa [show c ((t, 0), 0) = _ from congrArg (raw s) fz]
  · unfold c
    cd [cr, cf]
    exact fz
  · exact start.mono fun _ e => congrArg reflect e
  · filter_upwards [de, start] with z he hs
    exact he.symm.trans (congrArg (· + δ z) hs)
  · apply crease.congr
    filter_upwards [dz] with z hz
    change raw s (z, δ (z, 0)) = raw s (z, 0)
    rw [hz]

open Triple Symp

variable (a : Wedge) (q : Model ℝ) (ℓ : ℝ)

@[expose] public section

def seamScale (c : Quad) :=
  ℓ / (ax a ^ 2 * speed a q * rt q c.1.1 * c.2.1)

/-- Phase point on the verification seam. -/
def seamPoint (g : Quad → State ℝ) (c : Quad) : RPt 2 :=
  (sys a 2).ofOrd (recPt a q (g c) (seamScale a q ℓ c) 1)

end

def sqfac (j : ℝ) := ℓ ^ 2 / (ax a ^ 2 * speed a q * j) ^ 2

def ratio (u : ℝ) := u ^ 2 / zs q u

def config (c : Quad) : Q 2 :=
  ((ax a * sqfac a q ℓ c.2.1) • axis 2 0,
   (ay a q * sqfac a q ℓ c.2.1 * ratio q c.1.1) • axis 2 0)

/-- Coefficient ∂Y/∂u. -/
def slopeY (c : Quad) :=
  ay a q * sqfac a q ℓ c.2.1 * (2 * c.1.1 / (zs q c.1.1) ^ 2)

variable {a q} {c : Quad}

lemma plane_real (u : ℝ) : plane u = u • axis 2 0 := by
  rw [← sum_axis_two (plane _), plane_zero, plane_one, Complex.ofReal_re, Complex.ofReal_im,
    zero_smul, add_zero]

namespace Fit
variable (h : Fit a q)
include h

lemma asp : 0 < ax a ^ 2 * speed a q := mul_pos (pow_pos h.ax_pos _) h.speed_pos

lemma den_pos (hj : 0 < c.2.1) : 0 < ax a ^ 2 * speed a q * rt q c.1.1 * c.2.1 :=
  mul_pos (mul_pos h.asp (h.rt_pos _)) hj

public lemma seamScale_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (hj : 0 < c.2.1) : 0 < seamScale a q ℓ c :=
  div_pos hℓ (h.den_pos hj)

public lemma seamScale_analytic (hj : 0 < c.2.1) : AnalyticAt ℝ (seamScale a q ℓ) c := by
  unfold seamScale
  cd [h.cd_rt]
  exact (h.den_pos hj).ne'

lemma scale_spin (hj : 0 < c.2.1) :
    ax a ^ 2 * speed a q * rt q c.1.1 * c.2.1 * seamScale a q ℓ c = ℓ := by
  rw [seamScale]; vector [h.den_pos hj]

lemma sqfac_eq (hj : 0 < c.2.1) :
    sqfac a q ℓ c.2.1 = seamScale a q ℓ c ^ 2 * zs q c.1.1 := by
  rw [sqfac, ← h.rt_sq]
  vector [h.scale_spin ℓ hj, mul_pos h.asp hj]

lemma deriv_ratio (u) :
    HasDerivAt (ratio q) (2 * u / (zs q u) ^ 2) u := by
  unfold ratio zs
  cd
  · exact (h.zs_pos u).ne'
  · vector

lemma deriv_sqfac {j} (hj : 0 < j) :
    HasDerivAt (sqfac a q ℓ) (-2 / j * sqfac a q ℓ j) j := by
  unfold sqfac
  cd
  · exact (pow_pos (mul_pos h.asp hj) _).ne'
  · vector [h.asp, hj]

lemma config_fderiv (hj : 0 < c.2.1) (v : Quad) :
    fderiv ℝ (config a q ℓ) c v =
      (-2 / c.2.1 * v.2.1) • config a q ℓ c +
      (slopeY a q ℓ c * v.1.1) • ((0, axis 2 0) : Q 2) := by
  unfold config
  fd [h.deriv_ratio c.1.1, h.deriv_sqfac ℓ hj]
  unfold slopeY
  vector

end Fit

def rawPt (a : Wedge) (q : Model ℝ) (ℓ : ℝ) (x : State ℝ) :=
  recPt a q x (seamScale a q ℓ (dar q x)) 1

def rawConfig (a : Wedge) (q : Model ℝ) (ℓ : ℝ) (x : State ℝ) : Q 2 :=
  seamScale a q ℓ (dar q x) ^ 2 •
    ((ax a * zs q (x 0)) • axis 2 0, (ay a q * x 0 ^ 2) • axis 2 0)

namespace Fit
variable (h : Fit a q) {x : State ℝ} (hx : On q x)
include hx

lemma raw_config : (rawPt a q ℓ x).1 = rawConfig a q ℓ x := by
  dsimp only [rawPt, recPt, send, rawConfig]
  rw [paint_apply, paint_apply, one_mul, one_mul, Z_flat q x hx.flat, w_flat x hx.flat,
    plane_real, plane_real, smul_smul, smul_smul]

include h

lemma config_eq : config a q ℓ (dar q x) = (rawPt a q ℓ x).1 := by
  rw [config, h.sqfac_eq ℓ hx.ang_pos, raw_config ℓ hx, rawConfig, ratio]
  dsimp only [dar]
  vector [h.zs_pos (x 0)]

omit h in
lemma vel_eq :
    (rawPt a q ℓ x).2 = (speed a q / seamScale a q ℓ (dar q x)) •
      (ax a • plane ⟨x 4, x 5⟩, (ay a q / x 0) • plane ⟨x 2, x 3⟩) := by
  dsimp only [rawPt, recPt, send]
  rw [paint_apply, paint_apply, one_mul, one_mul, W_def, Vin, p_def, ξ_def, hx.flat]
  vector

omit h hx in
lemma axis_plane (z) : inner ℝ (axis 2 0) (plane z) = z.re :=
  (inner_axis_left zero_lt_two _).trans (plane_zero z)

lemma scale_ang :
    ax a ^ 2 * speed a q * rt q (x 0) * ang q x * seamScale a q ℓ (dar q x) = ℓ :=
  h.scale_spin ℓ (c := dar q x) hx.ang_pos

lemma pairing_position :
    pairing 2 (rawPt a q ℓ x).1 (rawPt a q ℓ x).2 = ℓ * radial q x / ang q x := by
  rw [raw_config ℓ hx, vel_eq ℓ hx, pairing_apply]
  simp only [rawConfig, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
    real_inner_smul_right, axis_plane]
  vector [hx.u, hx.ang_pos, h.radial_mul x, h.scale_ang ℓ hx, h.ay_sq]

lemma raw_J : J (rawPt a q ℓ x) = ℓ • north 2 := by
  ext i
  fin_cases i
  change J (rawPt a q ℓ x) 0 = ℓ • north 2 0
  rw [J, north_two_apply, PiLp.add_apply, wedge_two, wedge_two, raw_config ℓ hx, vel_eq ℓ hx]
  simp only [rawConfig, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply,
    plane_zero, plane_one]
  rw [axis_apply, axis_apply, ite_eq_left (by decide), ite_eq_right (by decide)]
  vector [hx.u, h.ang_mul x, h.scale_ang ℓ hx, h.ay_sq]

lemma pairing_y :
    slopeY a q ℓ (dar q x) * pairing 2 (0, axis 2 0) (rawPt a q ℓ x).2 =
      ℓ * (dar q x).1.2 := by
  rw [slopeY, h.sqfac_eq ℓ (c := dar q x) hx.ang_pos, vel_eq ℓ hx, pairing_apply]
  simp only [Prod.smul_snd, inner_zero_left, real_inner_smul_right, axis_plane]
  have hs := h.scale_ang ℓ hx
  dsimp only [dar] at hs ⊢
  vector [hs, h.ay_sq, h.zs_pos (x 0), h.rt_pos (x 0), hx.u, hx.ang_pos]

lemma pairing_config (v : Quad) :
    pairing 2 (fderiv ℝ (config a q ℓ) (dar q x) v) (rawPt a q ℓ x).2 =
      ℓ * ((dar q x).1.2 * v.1.1 + (dar q x).2.2 * v.2.1) := by
  rw [h.config_fderiv ℓ (c := dar q x) hx.ang_pos, h.config_eq ℓ hx]
  have py := h.pairing_y ℓ hx
  dsimp only [dar] at py ⊢
  vector [py, h.pairing_position ℓ hx]

end Fit

/-! ### Primitives and their differentials -/

def theta (z : Pt 2) : Pt 2 →L[ℝ] ℝ := form 2 (0, z.2)

def theta4 (c : Quad) : Quad →L[ℝ] ℝ := form4 ((0, ℓ * c.1.2), (0, ℓ * c.2.2))

lemma d_theta (z) : d1 theta z = form 2 := by
  apply bil_ext
  intro u v
  rw [d1_apply]
  unfold theta
  fd
  rw [form_apply, form_apply, form_apply]
  vector

lemma d_theta4 (c) : d1 (theta4 ℓ) c = ℓ • form4 := by
  apply bil_ext
  intro u v
  rw [d1_apply]
  unfold theta4
  fd
  simp only [smul_apply, form4_apply, Symp.canon_real_apply]
  vector

lemma theta_apply (z v) : theta z v = -pairing 2 v.1 z.2 := by
  rw [theta, form_apply]
  vector

lemma theta4_apply (c v) :
    theta4 ℓ c v = -(ℓ * (c.1.2 * v.1.1 + c.2.2 * v.2.1)) := by
  rw [theta4, form4_apply, Symp.canon_real_apply, Symp.canon_real_apply]
  vector

/-! ### Pullback -/

def phi (a : Wedge) (q : Model ℝ) (ℓ : ℝ) (g : Quad → State ℝ) (c : Quad) :=
  recPt a q (g c) (seamScale a q ℓ c) 1

namespace Chart
variable {g : Quad → State ℝ} (hc : Chart q g c)
include hc

public lemma eventually : ∀ᶠ d in 𝓝 c, Chart q g d := by
  filter_upwards [hc.analytic.eventually_analyticAt, hc.seam.eventually_nhds] with d hd he
  exact ⟨hd, he⟩

public lemma on : On q (g c) := hc.seam.self_of_nhds.1
public lemma dar_eq : dar q (g c) = c := hc.seam.self_of_nhds.2
public lemma ang_pos : 0 < c.2.1 := by rw [← hc.dar_eq]; exact hc.on.ang_pos

lemma phi_raw (a) : phi a q ℓ g c = rawPt a q ℓ (g c) := by rw [rawPt, hc.dar_eq, phi]

variable (h : Fit a q) {ℓ} (hℓ : 0 < ℓ)
include h hℓ

lemma cd_phi : AnalyticAt ℝ (phi a q ℓ g) c := by
  unfold phi
  cd [hc.analytic, h.seamScale_analytic ℓ hc.ang_pos,
    Fit.cd_rec (a := a) (q := q) (g c, seamScale a q ℓ c, 1)
      hc.on.u (h.seamScale_pos hℓ hc.ang_pos)]

lemma dom : phi a q ℓ g c ∈ Split.A.dom a :=
  h.rec_dom hc.on.u (h.seamScale_pos hℓ hc.ang_pos) (norm_one (α := ℂ))

omit hℓ in
lemma energy : Split.A.H a (phi a q ℓ g c) = 0 := by
  rw [phi, h.rec_energy hc.on.u hc.on.K norm_one, hc.on.E, mul_zero]

omit hℓ in
lemma phi_position : (phi a q ℓ g c).1 = config a q ℓ c := by
  rw [hc.phi_raw, ← h.config_eq ℓ hc.on, hc.dar_eq]

lemma pull1_phi : pull1 theta (phi a q ℓ g) c = theta4 ℓ c := by
  apply ContinuousLinearMap.ext
  intro v
  rw [pull1_apply, theta_apply, theta4_apply]
  have e : (fun d => (phi a q ℓ g d).1) =ᶠ[𝓝 c] config a q ℓ :=
    hc.eventually.mono fun _ hd => hd.phi_position h
  have d := AutoDiff.diffEq ℝ e v
  -- differentials of positions agree
  have cdφ := hc.cd_phi h hℓ
  fd lhs [cdφ] at d
  change (fderiv ℝ (phi a q ℓ g) c v).1 = _ at d
  have p := h.pairing_config ℓ hc.on v
  rw [hc.dar_eq] at p
  rw [d, hc.phi_raw, p]

omit hc hℓ in
lemma seamPoint_eq : seamPoint a q ℓ g = Split.A.ord a ∘ phi a q ℓ g := by
  funext d
  rw [Function.comp_apply, Split.ord_A h.pos]
  rfl

public lemma good : (sys a 2).Good 0 (seamPoint a q ℓ g c) := by
  rw [seamPoint_eq h, Function.comp_apply, Split.good_ord _ h.pos]
  exact ⟨hc.dom h hℓ, hc.energy h⟩

public lemma spin : regJ (seamPoint a q ℓ g c) = ℓ • north 2 := by
  rw [seamPoint_eq h, Function.comp_apply, Split.regJ_ord _ h.pos (hc.dom h hℓ),
    hc.phi_raw, h.raw_J ℓ hc.on]

public lemma analytic_seam : AnalyticAt ℝ (seamPoint a q ℓ g) c := by
  rw [seamPoint_eq h]
  exact (Split.A.analyticAt_ord h.pos (hc.dom h hℓ)).comp (hc.cd_phi h hℓ)

public lemma pull_seam : pull2 (regForm 2) (seamPoint a q ℓ g) c = ℓ • form4 := by
  have he : pull1 theta (phi a q ℓ g) =ᶠ[𝓝 c] theta4 ℓ :=
    hc.eventually.mono fun _ hd => hd.pull1_phi h hℓ
  rw [seamPoint_eq h, pull2_comp _
    (Split.A.analyticAt_ord h.pos (hc.dom h hℓ)).differentiableAt
    (hc.cd_phi h hℓ).differentiableAt]
  calc
    _ = pull2 (d1 theta) (phi a q ℓ g) c := by
      rw [pull2, Split.A.pull2_ord h.pos (hc.dom h hℓ), pull2, d_theta]
    _ = _ := by
      rw [← d1_pull1 (by unfold theta; cd) (hc.cd_phi h hℓ).contDiffAt, d1_congr he, d_theta4]

end Chart
end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo

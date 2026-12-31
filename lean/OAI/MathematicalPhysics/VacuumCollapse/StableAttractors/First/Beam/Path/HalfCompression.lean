module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path.HalfFrame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Coord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff

/-!
# Transport calculation for the half-wave symbols

All at the level
of the beam symbols on cylinder phase space, for ordinary smooth data.

The specific spin correction in the full label space lets us propagate
unitarily, encoding the true transport in the physical polarizations.

Roadmap:
* Root geometry: symmetry of `tilt`; normalized velocity `glide`;
  Hamilton vector field in terms of `drift`.
* Frame: normalized crossing rule `cross`; `proj` indeed a projection.
* Subprincipal algebra: `low_pair`. And `R₁_form`, how it enters
  the first-order residual.
* `drift_pair`: combining with divergence formula and differentiated
  crossing rule to get the drift of the polarization space.
* `wave_transport`: compressed first-order residual with spin chosen
  using that drift.
* Conclusion: `lead_ok`, `first_ok`, `second_ok` prove cancellation
  through order two up to transport errors.
* Lastly, all the amplitude-bearing terms vanish if the inputs
  vanish locally, **even off the smooth region**.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path

set_option autoImplicit false

open scoped Est PD TensRing

open Roll Root Filter Topology Tay Tay.Component
open scoped Accelerate
set_option synthInstance.maxSize 512 -- products of normed spaces

-- Protect definitional equality from expanding the coordinate map (hyperbolic functions).

attribute [local irreducible] pun

local macro "components" : tactic => `(tactic|
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply,
    Pi.zero_apply, smul_eq_mul, mul_zero, zero_mul])

/-! ### Frequency-polynomial algebra -/

section
variable {e : Mat 4}
attribute [local instance] Root.matAxes

lemma pd_d_e_lsym (he : (met (base e)).det ≠ 0) (ξ : X 4) (f m : Mat 4) (a : D) :
    pd a (fun y => fderiv ℝ (fun x => lsym x y f) e m) ξ =
      fun k l => ∑ b, ∑ i, ∑ j, ξ b * fderiv ℝ pr e m a b i j k l * f i j := by
  have hl : CAt 2 (fun z => lsym z.1 z.2 f) (e, ξ) :=
    ((lsym_smooth he ξ f).chain (x := (e, ξ))
      (f := fun z => (z.1, z.2, f)) (by est)).lower le_top
  have eq : (fun x => pd a (fun y => lsym x y f) ξ) =ᶠ[𝓝 e] (fun x => send x ξ a f) :=
    ((base_reg e).continuousAt.eventually (det_open he)).mono fun _ h => pd_lsym h ξ f a
  rw [pd, ← fderiv_interchange (fun x y => lsym x y f) hl]
  change fderiv ℝ (fun x => pd a (fun y => lsym x y f) ξ) e m = _
  rw [eq.fderiv_eq]
  have reg := pr_reg he
  unfold send sl
  simp only [fderiv_eq_sum]
  pdiff
  funext k l
  components
  tens_ring

end

/-! ### Cylinder geometry -/

variable [Trial]

/-- Smooth region for the algebra. -/
structure Good (g : Met) (p : Phase) : Prop where
  temporal : ∀ᶠ x in 𝓝 p, Temporal (center g x)
  reg : CAt 2 g (pun p.1)
  pu : u p.1 ≠ 0
  ne : p.2 ≠ 0

namespace Good

variable {g : Met} {p : Phase} (G : Good g p)

include G

lemma temp : Temporal (center g p) := G.temporal.self_of_nhds
lemma nd : (met (base (center g p))).det ≠ 0 := det_base G.temp.isMetric
lemma venue : Venue (center g p) p.2 := ⟨G.temp, G.ne⟩
lemma char : Root.Char (center g p) (rootP g p) := G.venue.null

lemma center_c : CAt 2 (center g) p :=
  G.reg.chain (x := p) (f := fun x => pun x.1)
    (((show CAt ⊤ pun p.1 from pun_contDiff.contDiffAt).lower le_top).chain
      (x := p) (f := Prod.fst) (by est))

lemma F_c : CAt 2 (F g) p :=
  (G.venue.frame_smooth.lower le_top).chain (x := p)
    (f := fun x => (center g x, x.2)) (by have := G.center_c; est)

lemma root_c : CAt 2 (rootP g) p :=
  ((Ray.cov_reg G.temp G.venue.rad).lower le_top).chain (x := p)
    (f := fun x => (center g x, 0, x.2)) (by have := G.center_c; est)

lemma localize : ∀ᶠ x in 𝓝 p, Good g x := by
  have hc : Continuous (fun x : Phase => pun x.1) :=
    pun_contDiff.continuous.comp continuous_fst
  have hu : Continuous (fun x : Phase => u x.1) :=
    (continuous_len.comp hc).div (by unfold S; fun_prop) fun _ => (S_pos _).ne'
  filter_upwards [G.temporal.eventually_nhds, hc.continuousAt.eventually (G.reg.eventually (by decide)),
    hu.continuousAt.eventually_ne G.pu, continuous_snd.continuousAt.eventually_ne G.ne]
    with x h i j k using ⟨h, i, j, k⟩

omit G in
lemma C_c (t : ℝ) : CAt ⊤ C t := by
  unfold C
  simp only [Real.tanh_eq_sinh_div_cosh]
  apply ContDiff.contDiffAt
  fun_prop (disch := exact fun _ => (Real.cosh_pos _).ne')

end Good

lemma root_s (g : Met) (p : Phase) (i : Fin 3) : rootP g p i.succ = p.2 i := by
  simp [rootP, Ray.cov]

lemma h_root (g : Met) (p : Phase) :
    Roll.h g p = -c * rootP g p 0 - C (p.1 0) * (p.1.tail ⬝ᵥ p.2) := by
  simp [Roll.h, rootP, Ray.cov]

lemma dir_s (z : X 4) (i : Fin 3) : dir i.succ z = axis (X 4) i.succ := by
  simp [dir]

lemma dir_t (z : X 4) (a : D) :
    dir a z 0 = c⁻¹ * (if a = 0 then 1 else 0) := by
  cases a using Fin.cases with
  | zero => simp [dir]
  | succ i => simp [dir_s, ne_comm (a := (0 : D))]

lemma rootDir (g : Met) (p : Phase) (a : D) :
    rootP g p a = ((dir a p.1).tail ⬝ᵥ p.2) - dir a p.1 0 * Roll.h g p := by
  rw [h_root, dir_t]
  cases a using Fin.cases with
  | zero =>
    simp [dir, dotProduct]
    tens_ring [inv_mul_cancel₀ c_pos.ne']
  | succ i =>
    simp [dir_s, root_s, dotProduct, X.tail]

lemma drift_s (g : Met) (p : Phase) (i : Fin 3) :
    drift g p i.succ = axis Phase (.inl i.succ) := by
  ext <;> simp [drift, dir_s, (Fin.succ_ne_zero i).symm]

/-- Root-frequency derivative matrix, including differentiation of scale. -/
def tilt (g : Met) (p : Phase) (a b : D) : ℝ :=
  fderiv ℝ (rootP g) p (drift g p a) b -
    dir a p.1 0 * C (p.1 0) * rootP g p b

def glide (g : Met) (p : Phase) : X 4 :=
  X.cons 1 fun i => (pv i (Roll.h g) p + C (p.1 0) * p.1 i.succ) / c

lemma glide_zero (g : Met) (p : Phase) : glide g p 0 = 1 := by simp [glide]

namespace Good

variable {g : Met} {p : Phase} (G : Good g p)
include G
attribute [local est] C_c

lemma h_c : CAt 2 (Roll.h g) p := by
  rw [show Roll.h g = _ from funext (h_root g)]
  have := G.root_c
  est

lemma glide_c : CAt 1 (glide g) p := by
  have := G.h_c
  unfold glide pv
  est

lemma px_h (i : Fin 3) :
    px i (Roll.h g) p = -c * px i (rootP g) p 0 - C (p.1 0) * p.2 i := by
  have := G.root_c
  rw [show Roll.h g = _ from funext (h_root g)]
  unfold px
  pdiff
  simp [dotProduct, X.tail, (Fin.succ_ne_zero i).symm]

lemma droot_s (y : Phase) (i : Fin 3) :
    fderiv ℝ (rootP g) p y i.succ = y.2 i := by
  calc
    _ = fderiv ℝ (fun x => rootP g x i.succ) p y := by
      rw [fderiv_apply (G.root_c.diff (by decide))]
      rfl
    _ = y.2 i := by
      simp only [root_s]
      rw [fderiv_apply differentiableAt_snd, fderiv_snd]
      rfl

lemma tilt_swap (a b : D) : tilt g p a b = tilt g p b a := by
  have h (i : Fin 3) : tilt g p 0 i.succ = tilt g p i.succ 0 := by
    unfold tilt
    rw [G.droot_s, root_s, drift_s]
    simp only [drift, G.px_h]
    simp [dir_t, px, pd]
    tens_ring [inv_mul_cancel₀ c_pos.ne']
  cases a using Fin.cases <;> cases b using Fin.cases
  · rfl
  · exact h _
  · exact (h _).symm
  · simp [tilt, G.droot_s, drift_s, dir_t]

lemma velocity (a : D) :
    Ray.vel (center g p) 0 p.2 a =
      glide g p a * Ray.vel (center g p) 0 p.2 0 := by
  cases a using Fin.cases with
  | zero => rw [glide_zero, one_mul]
  | succ i =>
    have hp : pv i (Roll.h g) p =
        pd i (fun v => c * Ray.ham (center g p) 0 v - C (p.1 0) * (p.1.tail ⬝ᵥ v)) p.2 :=
      (pd_side (x := p) (f := fun z v => Roll.h g (z, v)) (G.h_c.lower (by decide)) i).symm
    have hh : CAt ⊤ (Ray.ham (center g p) 0) p.2 :=
      (Ray.ham_reg G.temp G.venue.rad).chain (x := p.2) (f := fun y => (_, 0, y)) (by est)
    unfold glide
    rw [X.cons_succ, hp]
    pdiff
    rw [pd, Ray.speed_is_gradient G.temp G.venue.rad, Ray.speed, Ray.clock_eq G.temp]
    simp [dotProduct, X.tail]
    tens_ring [inv_mul_cancel₀ c_pos.ne', inv_mul_cancel₀ G.venue.vp.ne']

/-- c div_V glide = 2 shift + 3C. -/
lemma divergence :
    c * (∑ a, fderiv ℝ (glide g) p (drift g p a) a) =
      2 * shift g p + 3 * C (p.1 0) := by
  rw [Fin.sum_univ_succ]
  have hd (v : Phase) (i : D) :
      fderiv ℝ (glide g) p v i = fderiv ℝ (fun x => glide g x i) p v := by
    rw [fderiv_apply G.glide_c.diff1]
    rfl
  have ht : fderiv ℝ (glide g) p (drift g p 0) 0 = 0 := by
    rw [hd]
    simp [glide_zero]
  have hs (i : Fin 3) :
      fderiv ℝ (glide g) p (drift g p i.succ) i.succ =
        (px i (pv i (Roll.h g)) p + C (p.1 0)) / c := by
    rw [hd, drift_s, ← pd]
    simp only [glide, X.cons_succ, div_eq_mul_inv, px, pv]
    have := G.h_c
    pdiff
    simp [(Fin.succ_ne_zero i).symm]
  simp only [ht, hs, shift]
  tens_ring [mul_inv_cancel₀ c_pos.ne']

end Good

lemma ham_drift (g : Met) (p : Phase) :
    ham g p = ∑ a, (c * glide g p a) • drift g p a := by
  rw [Fin.sum_univ_succ, glide_zero]
  simp only [drift_s]
  unfold ham vh drift
  apply Prod.ext
  · funext i
    cases i using Fin.cases <;>
      simp [glide, dir, px, pv, X.tail, Finset.sum_apply, Prod.fst_sum,
        fun i => (Fin.succ_ne_zero i).symm] <;>
      tens_ring [mul_inv_cancel₀ c_pos.ne']
  · funext i
    simp [dir, px, Prod.snd_sum]
    tens_ring [mul_inv_cancel₀ c_pos.ne']

lemma punDir (z : X 4) (a : D) :
    fderiv ℝ pun z (dir a z) = S (z 0) • axis (X 4) a := by
  rw [fderiv_pun]
  congr 1
  funext i
  cases i using Fin.cases <;> cases a using Fin.cases <;>
    simp [dir, X.tail, fun i => (Fin.succ_ne_zero i).symm] <;>
    tens_ring [mul_inv_cancel₀ c_pos.ne']

namespace Good

variable {g : Met} {p : Phase} (G : Good g p)
include G

lemma firstJet (a : D) : mat (atx g (pun p.1)) (.one a) =
    u p.1 • fderiv ℝ (center g) p (drift g p a) := by
  have hp : DifferentiableAt ℝ pun p.1 := pun_contDiff.differentiable (by simp) _
  have hd : fderiv ℝ (fun x => pun x.1) p (drift g p a) =
      S (p.1 0) • axis (X 4) a := by
    rw [fderiv_chain (a := Prod.fst) (z := p) hp differentiableAt_fst, fderiv_fst]
    exact punDir _ _
  have hf : DifferentiableAt ℝ (fun x => pun x.1) p := hp.comp p differentiableAt_fst
  unfold center
  rw [fderiv_chain (z := p) (a := fun x => pun x.1) (G.reg.diff (by decide)) hf, hd,
    map_smul, smul_smul, u, div_mul_cancel₀ _ (S_pos _).ne']
  change len (pun p.1) ^ 1 • pd a g (pun p.1) = _
  rw [pow_one]
  rfl

lemma atmet : met (atx g (pun p.1)) = center g p :=
  atx_met G.temp.isMetric.symm

lemma atnd : (met (atx g (pun p.1))).det ≠ 0 :=
  atx_nondeg G.temp.isMetric

/-! ### Frame -/

lemma kernel (i : Polar) :
    lsym (center g p) (rootP g p) (F g p i) = 0 := G.venue.kernel i

lemma cross (a : D) (i j : Polar) :
    dot (F g p i) (send (center g p) (rootP g p) a (F g p j)) =
      glide g p a * proj g p i j := by
  have hb : (center g p).inv.bil (rootP g p) (axis (X 4) a) =
      Ray.vel (center g p) 0 p.2 a := G.venue.bil_axis a
  rw [← pd_lsym G.nd, pd, G.char.cross (G.kernel i) (G.kernel j), hb, G.velocity]
  unfold proj fluxwt
  ring

lemma psymm (i j : Polar) : proj g p i j = proj g p j i := by
  unfold proj dw Mat.pair
  tens_ring [G.temp.isMetric.inv.symm]

lemma pf (i : Polar) (a b : D) :
    ∑ j, proj g p i j * F g p j a b = F g p i a b := by
  have h := congrFun (congrFun (polar_spec.parseval G.char (G.kernel i)) a) b
  have eq (j) : pol (center g p) (rootP g p) j =
      Real.sqrt (fluxwt (center g p) p.2) • F g p j := G.venue.unframe j
  simp only [eq, dw, Mat.pair, Mat.trace, Finset.sum_apply, Pi.smul_apply] at h
  simp only [proj, dw, Mat.pair, Mat.trace]
  tens_ring [← h, Real.sq_sqrt G.venue.fw.le, G.temp.isMetric.inv.symm]

lemma proj_rep (i j : Polar) :
    proj g p i j = dot (F g p i) (send (center g p) (rootP g p) 0 (F g p j)) := by
  rw [G.cross, glide_zero, one_mul]

lemma psq (i j : Polar) : ∑ k, proj g p i k * proj g p k j = proj g p i j := by
  conv_lhs => arg 2; ext k; rw [G.proj_rep k j]
  rw [G.proj_rep i j]
  unfold dot
  tens_ring [G.pf]

lemma pc (f : Profile) (i j : Polar) :
    ∑ k, compress g p f i k * proj g p k j = compress g p f i j := by
  unfold compress dot
  tens_ring [G.pf, G.psymm]

end Good

/-- Principal tensor at phase points. -/
def prin (g : Met) (p : Phase) := pr (center g p)

/-- Slope tensor at phase points. -/
def slope (g : Met) (p : Phase) := sl (center g p) (rootP g p)

namespace Good

variable {g : Met} {p : Phase} (G : Good g p)
include G

lemma prin_c : CAt 2 (prin g) p :=
  ((pr_reg G.nd).lower le_top).chain G.center_c

lemma slope_c : CAt 2 (slope g) p := by
  have hr := G.root_c
  have hp := G.prin_c
  change CAt _ (fun x a i j k l => ∑ b, rootP g x b * prin g x a b i j k l) _
  est

lemma cross' (a : D) (i j : Polar) :
    ∑ b, ∑ c, ∑ k, ∑ l, F g p i k l * slope g p a b c k l * F g p j b c =
      glide g p a * proj g p i j := by
  rw [← G.cross]
  unfold slope dot send
  tens_ring

lemma slope_mirror (a i j k l : D) : slope g p a i j k l = slope g p a k l i j :=
  sl_mirror G.temp ..

lemma proj_c : CAt 2 (proj g) p := by
  have eq : proj g =ᶠ[𝓝 p] fun x i j =>
      ∑ b, ∑ c, ∑ k, ∑ l, F g x i k l * slope g x 0 b c k l * F g x j b c := by
    filter_upwards [G.localize] with x G
    funext i j
    rw [G.cross', glide_zero, one_mul]
  have hf := G.F_c
  have hs := G.slope_c
  refine ContDiffAt.congr_of_eventuallyEq (show CAt 2 _ p from ?_) eq
  est

lemma dslope (y : Phase) (a i j k l : D) :
    fderiv ℝ (slope g) p y a i j k l =
    ∑ b, (fderiv ℝ (rootP g) p y b * prin g p a b i j k l +
      rootP g p b * fderiv ℝ (prin g) p y a b i j k l) := by
  have hp := G.prin_c
  have hr := G.root_c
  change fderiv ℝ
    (fun x a i j k l => ∑ b, rootP g x b * prin g x a b i j k l) p y a i j k l = _
  simp only [fderiv_eq_sum]
  pdiff
  components
  tens_ring

lemma dcross (a : D) (i j : Polar) (y : Phase) :
    ∑ b, ∑ c, ∑ k, ∑ l, (
      F g p i k l * slope g p a b c k l * fderiv ℝ (F g) p y j b c +
      F g p j k l * slope g p a b c k l * fderiv ℝ (F g) p y i b c +
      F g p i k l * fderiv ℝ (slope g) p y a b c k l * F g p j b c
    ) =
    glide g p a * fderiv ℝ (proj g) p y i j +
    fderiv ℝ (glide g) p y a * proj g p i j := by
  have hs := G.slope_c
  have hf := G.F_c
  have hp := G.proj_c
  have hv := G.glide_c
  have H : (fun x => ∑ b, ∑ c, ∑ k, ∑ l, F g x i k l * slope g x a b c k l * F g x j b c)
      =ᶠ[𝓝 p] (fun x => glide g x a * proj g x i j) :=
    G.localize.mono fun _ h => h.cross' a i j
  have hh := DFunLike.congr_fun (H.fderiv_eq (𝕜 := ℝ)) y
  simp only [fderiv_eq_sum] at hh ⊢
  pdiff at hh
  components
  tens_ring [G.slope_mirror, hh]

lemma dproj_sq (i j : Polar) (y : Phase) :
    ∑ k, (proj g p i k * fderiv ℝ (proj g) p y k j +
      fderiv ℝ (proj g) p y i k * proj g p k j) = fderiv ℝ (proj g) p y i j := by
  have H : (fun x => ∑ k, proj g x i k * proj g x k j) =ᶠ[𝓝 p] fun x => proj g x i j :=
    G.localize.mono fun _ h => h.psq i j
  have hp := G.proj_c
  have hh := DFunLike.congr_fun (H.fderiv_eq (𝕜 := ℝ)) y
  simp only [fderiv_eq_sum] at hh ⊢
  pdiff at hh
  components
  tens_ring [hh]

end Good

/-! ### Subprincipal compression

After separating first transport derivatives, the remaining algebraic
term is `low`. It consists of tilt/principal contraction (phase curvature)
and the linearized first-order coefficient. -/

def lower (bg g : Met) (p : Phase) (i j k l : D) : ℝ :=
  -(u p.1)⁻¹ * ∑ a, rootP g p a * coeff bg g p (.one a, i, j) k l

def low (bg g : Met) (p : Phase) (i j k l : D) : ℝ :=
  lower bg g p i j k l +
    ∑ a, ∑ b, tilt g p a b * prin g p a b i j k l / 2

namespace Good
variable {g : Met} {p : Phase} (G : Good g p)
include G

private lemma dE_vel_lower (bg : Met) (i : Polar) (k l : D) :
    dE (atx g (pun p.1)) (vel (rootP g p) (F g p i)) k l =
      -u p.1 * ∑ b, ∑ d, lower bg g p b d k l * F g p i b d := by
  rw [← G.char.lin_vel (G.kernel i) (atx bg (pun p.1)), lin, sum_slot, sum_dr]
  components
  simp only [vel, cx_real]
  unfold lower coeff
  tens_ring [mul_inv_cancel₀ G.pu]

lemma dprin (a : D) :
    fderiv ℝ pr (center g p) (mat (atx g (pun p.1)) (.one a)) =
      u p.1 • fderiv ℝ (prin g) p (drift g p a) := by
  unfold prin
  rw [G.firstJet, map_smul,
    fderiv_chain (z := p) (a := center g) ((pr_reg G.nd).diff le_top) (G.center_c.diff (by decide))]

lemma lower_pair (bg : Met) (i j : Polar) :
    ∑ b, ∑ d, ∑ k, ∑ l,
      (F g p i k l * lower bg g p b d k l * F g p j b d +
       F g p j k l * lower bg g p b d k l * F g p i b d) =
    ∑ b, ∑ d, ∑ k, ∑ l,
      F g p i k l *
        (∑ a, ∑ t, rootP g p t * fderiv ℝ (prin g) p (drift g p a) a t b d k l)
        * F g p j b d := by
  have h := subprincipal G.atnd (rootP g p) (F g p i) (F g p j)
  rw [G.atmet] at h
  simp only [pd_d_e_lsym G.nd, G.dprin, dot, Finset.sum_apply, Pi.smul_apply, G.dE_vel_lower bg] at h
  apply mul_left_cancel₀ G.pu
  tens_ring [h]

lemma prin_mirror (a b i j k l : D) :
    prin g p a b i j k l = prin g p a b k l i j :=
  pr_mirror G.temp ..

omit G in
lemma slope_repr (g : Met) (p : Phase) (a i j k l : D) :
    slope g p a i j k l = ∑ b, rootP g p b * prin g p a b i j k l := rfl

lemma low_pair (bg : Met) (i j : Polar) :
    ∑ b, ∑ d, ∑ k, ∑ l,
      (F g p i k l * low bg g p b d k l * F g p j b d +
       F g p j k l * low bg g p b d k l * F g p i b d) =
    ∑ b, ∑ d, ∑ k, ∑ l,
      F g p i k l *
        (∑ a, (fderiv ℝ (slope g) p (drift g p a) a b d k l -
          dir a p.1 0 * C (p.1 0) * slope g p a b d k l))
        * F g p j b d := by
  simp only [low, tilt, G.dslope, slope_repr]
  tens_ring [G.lower_pair bg i j, G.prin_mirror]

lemma tcoeff (bg : Met) (a b i j : D) :
    coeff bg g p (.two a b, i, j) =
      Tay.l 0 (base (center g p)) (.two a b, i, j) := by
  unfold coeff
  rw [l_top G.atnd _ rfl, G.atmet]

lemma prin_coeff (bg : Met) (a b i j k l : D) :
    prin g p a b i j k l =
      -(coeff bg g p (.two a b, i, j) k l + coeff bg g p (.two b a, i, j) k l) := by
  rw [G.tcoeff, G.tcoeff]; rfl

lemma lap (bg : Met) (f : Field) (i : Polar) :
    R₀ bg g f p i = lsym (center g p) (rootP g p) (f p i) := by
  funext k l
  rw [lsym_pr G.nd]
  unfold R₀ two block
  components
  simp only [Dr.word, A₀, D₀, Pi.smul_apply, G.tcoeff]
  unfold pr
  tens_ring

variable {f : Field}

lemma d_step (hf : CAt 1 f p) (b : D) (y : Phase) :
    fderiv ℝ (D₀ g b f) p y =
      rootP g p b • fderiv ℝ f p y + fderiv ℝ (rootP g) p y b • f p := by
  have hr := G.root_c.diff (by decide)
  have hd : DifferentiableAt ℝ (fun x => rootP g x b) p :=
    (CAt.Rules.apply G.root_c).diff (by decide)
  unfold D₀
  rw [fderiv_fun_smul hd hf.diff1, fderiv_apply hr]
  rfl

lemma A₁_two (K : Spinning) (hf : CAt 1 f p) (a b : D) :
    A₁ g K f [a, b] p =
      rootP g p a • D₁ g K b 0 f p + rootP g p b • D₁ g K a 0 f p +
        tilt g p a b • f p := by
  simp only [A₁, A₀, List.length_cons, List.length_nil, Pi.add_apply]
  unfold D₁
  rw [G.d_step hf]
  unfold D₀ load tilt
  funext i k l
  components
  norm_num
  tens_ring

lemma R₁_form (bg : Met) (K : Spinning) (hf : CAt 1 f p) (i : Polar) (k l : D) :
    R₁ bg g K f p i k l =
      ∑ b, ∑ d,
        ((∑ a, slope g p a b d k l * D₁ g K a 0 f p i b d)
         + low bg g p b d k l * f p i b d) := by
  unfold R₁ two one block
  components
  simp only [Dr.word, G.A₁_two K hf, A₀, D₀, low, lower, slope_repr, G.prin_coeff bg]
  components
  tens_ring [G.tilt_swap]

/-! ### Drift -/

omit G in
lemma D₁_zero (a : D) (i : Polar) (k l : D) :
    D₁ g 0 a 0 (F g) p i k l =
      fderiv ℝ (F g) p (drift g p a) i k l -
        dir a p.1 0 * shift g p * F g p i k l := by
  simp [D₁, load]
  ring

/-- `M+Mᵀ=−dΠ` in ray direction. -/
lemma drift_pair (bg : Met) (i j : Polar) :
    driftM bg g p i j + driftM bg g p j i =
      -fderiv ℝ (proj g) p (ham g p) i j := by
  simp only [driftM, compress, Pi.sub_apply, Pi.smul_apply, dot,
    G.R₁_form bg 0 (G.F_c.lower (by decide)), D₁_zero]
  rw [ham_drift, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply]
  tens_ring [G.low_pair bg i j, G.dcross, G.slope_mirror, G.psymm, G.cross',
    dir_t p.1, glide_zero g p, G.divergence, mul_inv_cancel₀ c_pos.ne']

lemma drift_proj (bg : Met) (i j : Polar) :
    ∑ k, driftM bg g p i k * proj g p k j = driftM bg g p i j := by
  unfold driftM
  components
  tens_ring [G.psq, G.pc (R₁ bg g 0 (F g) p)]

/-- In column convention, `Π K = M`. -/
lemma kr (bg : Met) (i j : Polar) :
    ∑ k, axle bg g p i k * proj g p k j = driftM bg g p i j := by
  have hs (i j : Polar) :
      ∑ k, (proj g p i k * driftM bg g p k j + proj g p j k * driftM bg g p k i) = 0 := by
    -- Column convention: M+Mᵀ=−dΠ; differentiate Π² to get MΠ+(MΠ)ᵀ=0
    have h := G.dproj_sq i j (ham g p)
    have h' (i j : Polar) :
        fderiv ℝ (proj g) p (ham g p) i j =
        -(driftM bg g p i j + driftM bg g p j i) := by
      rw [G.drift_pair, neg_neg]
    simp only [h'] at h
    tens_ring [h, G.psymm, G.drift_proj bg]
  dsimp only [axle, skewPart]
  components
  unfold mm
  tens_ring [G.drift_proj bg, hs, G.psymm, G.psq]

lemma fixW (bg : Met) (i j : Polar) :
    compress g p (R₁ bg g 0 (F g) p) i j =
      C (p.1 0) * proj g p i j - ∑ k, axle bg g p i k * proj g p k j := by
  rw [G.kr]
  simp [driftM]

end Good

lemma axle_skew (bg g : Met) (p : Phase) (i j : Polar) :
    axle bg g p i j = -axle bg g p j i := by
  unfold axle skewPart
  ring

/-! ### Kernel profile transport -/

def waveF (g : Met) (r : Spinning) : Field :=
  fun x => load (r x) (F g x)

namespace Good
variable {g : Met} {p : Phase} (G : Good g p)
include G

variable {r : Spinning}

lemma wave_c (hr : CAt 1 r p) : CAt 1 (waveF g r) p := by
  unfold waveF load
  have := G.F_c
  est

lemma dwave (hr : CAt 1 r p) (y : Phase) :
    fderiv ℝ (waveF g r) p y =
      load (r p) (fderiv ℝ (F g) p y) + load (fderiv ℝ r p y) (F g p) := by
  have hf := G.F_c
  unfold waveF load
  simp only [fderiv_eq_sum]
  pdiff
  funext i k l
  components
  tens_ring

lemma D₁_wave (hr : CAt 1 r p) (K : Spinning) (a : D) :
    D₁ g K a 0 (waveF g r) p =
    load (r p) (D₁ g 0 a 0 (F g) p) +
    load (fderiv ℝ r p (drift g p a) + dir a p.1 0 • mm (K p) (r p)) (F g p) := by
  unfold D₁
  rw [G.dwave hr]
  funext i k l
  unfold waveF load mm
  components
  tens_ring

/-- Compression onto the kernel of the order-one residual on `F r`.
This is a transport operator on `r`, with damping and spin. -/
lemma wave_transport (hr : CAt 1 r p) (bg : Met) (i j : Polar) :
    compress g p (R₁ bg g (axle bg g) (waveF g r) p) i j =
    mm (transport g r p + commutator (axle bg g p) (r p)) (proj g p) i j := by
  have h := G.fixW bg
  simp only [compress, dot, G.R₁_form bg 0 (G.F_c.lower (by decide))] at h
  simp only [compress, dot, G.R₁_form bg _ (G.wave_c hr), G.D₁_wave hr]
  rw [transport, ham_drift, map_sum]
  unfold waveF load
  simp only [map_smul, mm, Roll.commutator, Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
  tens_ring [h, G.psymm, G.cross', dir_t p.1, glide_zero g p, mul_inv_cancel₀ c_pos.ne']

lemma wave_lap (r : Spinning) (bg : Met) :
    R₀ bg g (waveF g r) p = 0 := by
  funext i
  simp only [G.lap, waveF, load, (lsym_linear _ _).map_sum, (lsym_linear _ _).map_smul,
    G.kernel, smul_zero, Finset.sum_const_zero, Pi.zero_apply]

end Good

def solo (a : Phase → ℝ) (p : Phase) : Spin :=
  fun i j => a p * (if i = j then 1 else 0)

lemma wave_solo (g : Met) (a : Phase → ℝ) :
    front g a = waveF g (solo a) := by
  funext p i k l
  unfold front waveF load solo F center
  components
  tens_ring

omit [Trial] in
lemma dsolo {a : Phase → ℝ} {p : Phase} (ha : CAt 1 a p) (y : Phase) (i j : Polar) :
    fderiv ℝ (solo a) p y i j =
      fderiv ℝ a p y * (if i = j then 1 else 0) := by
  unfold solo
  simp only [fderiv_eq_sum]
  pdiff
  components
  simp only [Pi.mul_apply]
  tens_ring

namespace Good

variable {g : Met} {p : Phase} (G : Good g p)
include G

lemma solo_transport {a : Phase → ℝ} (ha : CAt 1 a p) (bg : Met) :
    compress g p (R₁ bg g (axle bg g) (front g a) p) =
      transport g a p • proj g p := by
  have hr : CAt 1 (solo a) p := by unfold solo; est
  funext i j
  rw [wave_solo, G.wave_transport hr]
  simp only [transport, mm, Roll.commutator, Pi.smul_apply, Pi.add_apply, dsolo ha]
  unfold solo
  tens_ring

end Good

/-- Propagate a compressed-profile defect. -/
def relay (g : Met) (p : Phase) (r : Spin) : Profile :=
  c⁻¹ • load r (fun i => send (center g p) (rootP g p) 0 (F g p i))

lemma Good.cas {g : Met} {p : Phase} (G : Good g p)
    (bg : Met) {b : Field} (f : Profile) (hb : b p = cascade g p f) :
    f + R₀ bg g b p = relay g p (compress g p f) := by
  funext i k l
  rw [Pi.add_apply, G.lap, hb]
  have h (a b) :
      unit (a, b) k l -
        lsym (center g p) (rootP g p) (rescue (center g p) p.2 a b) k l =
      send (center g p) (rootP g p) 0 (∑ j, F g p j a b • F g p j) k l :=
    congrFun (congrFun (G.venue.rescue_spec a b) k) l
  unfold relay compress load cascade dot
  simp only [unit_apply, send, (lsym_linear _ _).map_neg, (lsym_linear _ _).map_sum,
    (lsym_linear _ _).map_smul, Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, Pi.add_apply] at h ⊢
  tens_ring [h, mul_inv_cancel₀ c_pos.ne']

/-! ### Residual cancellation -/

namespace Deck

variable {d : Deck} {p : Phase}

lemma lead_ok (G : Good d.g p) : R₀ d.bg d.g d.B p = 0 := by
  rw [B, wave_solo]
  exact G.wave_lap _ _

lemma first_ok (G : Good d.g p) (ha : CAt 1 d.a p) :
    d.err1 p = relay d.g p (transport d.g d.a p • proj d.g p) := by
  have hj : R₀ d.bg d.g d.j p = 0 := G.wave_lap _ _
  rw [err1, hj, add_zero, G.cas _ _ rfl, B, K, G.solo_transport ha]

lemma second_ok (G : Good d.g p) (hr : CAt 1 d.r p) :
    d.err2 p = relay d.g p (mm (d.bad2 p) (proj d.g p)) := by
  rw [err2, G.cas _ _ rfl]
  apply congrArg
  have add (U V : Profile) :
      compress d.g p (U + V) = compress d.g p U + compress d.g p V := by
    funext i k
    unfold compress dot
    components
    tens_ring
  funext i k
  rw [add, Pi.add_apply, Pi.add_apply]
  rw [show d.j = waveF d.g d.r from rfl, K, G.wave_transport hr, bad2, K]
  unfold mm source
  components
  tens_ring [G.pc (d.drive p)]

end Deck

/-! ### Locality (even off the smooth region) -/

/-- Local vanishing. -/
def Muted (p : Phase) {E : Type} [Zero E] (f : Phase → E) : Prop :=
  ∀ᶠ x in 𝓝 p, f x = 0

namespace Muted

variable {p : Phase}

section
omit [Trial]

lemma val {E : Type} [Zero E] {f : Phase → E} (h : Muted p f) :
    f p = 0 := by unfold Muted at h; exact h.self_of_nhds

lemma near {E : Type} [Zero E] {f : Phase → E} (h : Muted p f) :
    ∀ᶠ x in 𝓝 p, Muted x f := Filter.Eventually.eventually_nhds h

lemma plus {E : Type} [AddZeroClass E] {f g : Phase → E} (hf : Muted p f) (hg : Muted p g) :
    Muted p (f + g) := by
  filter_upwards [hf, hg] with _ h₁ h₂
  rw [Pi.add_apply, h₁, h₂, add_zero]

lemma fd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Phase → E} (hf : Muted p f) :
    fderiv ℝ f p = 0 := by
  have eq : f =ᶠ[𝓝 p] fun _ => 0 := hf
  rw [eq.fderiv_eq, fderiv_fun_const]
  rfl

lemma pv' {f : Phase → Mat 4} (hf : Muted p f) (i : Fin 3) :
    Muted p (pv i f) := by
  filter_upwards [hf.near] with x hx
  rw [pv, pd, hx.fd]
  rfl

end

variable {f : Field} (bg g : Met) (K : Spinning)

lemma d0 (hf : Muted p f) (a : D) : Muted p (D₀ g a f) := by
  filter_upwards [hf] with x hx
  rw [D₀, hx, smul_zero]

lemma d1 (hf : Muted p f) (a : D) (n : ℕ) : Muted p (D₁ g K a n f) := by
  filter_upwards [hf.near] with x hx
  funext i
  simp [D₁, hx.val, hx.fd, load]

lemma d2 (hf : Muted p f) (a : D) : Muted p (D₂ g K a f) := by
  filter_upwards [hf.near] with x hx
  have hz (i : Polar) : Muted x (fun y => f y i) := by
    filter_upwards [hx] with _ h using congrFun h i
  have h1 (i j) := ((hz i).pv' j).val
  have h2 (i j k) := (((hz i).pv' j).pv' k).val
  funext i
  simp [D₂, m₁, m₂, h1, h2, hx.val]

lemma a0 (hf : Muted p f) (w : List D) : Muted p (A₀ g f w) := by
  induction w with
  | nil => exact hf
  | cons a _ ih => exact ih.d0 g a

lemma a1 (hf : Muted p f) (w : List D) : Muted p (A₁ g K f w) := by
  induction w with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons a w ih => exact (ih.d0 g a).plus ((hf.a0 g w).d1 g K a w.length)

lemma a2 (hf : Muted p f) (w : List D) : Muted p (A₂ g K f w) := by
  induction w with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons a w ih =>
    exact ((ih.d0 g a).plus ((hf.a1 g K w).d1 g K a w.length)).plus ((hf.a0 g w).d2 g K a)

lemma block_zero {b : List D → Field} (hb : ∀ w, Muted p (b w)) (d : Dr) :
    block bg g b d p = 0 := by
  funext i
  simp [block, (hb d.word).val]

lemma r0 (hf : Muted p f) : Muted p (R₀ bg g f) := by
  filter_upwards [hf.near] with _ h
  simp [R₀, two, block_zero bg g (h.a0 g)]

lemma r1 (hf : Muted p f) : Muted p (R₁ bg g K f) := by
  filter_upwards [hf.near] with _ h
  simp [R₁, two, one, block_zero bg g (h.a1 g K), block_zero bg g (h.a0 g)]

lemma r2 (hf : Muted p f) : Muted p (R₂ bg g K f) := by
  filter_upwards [hf.near] with _ h
  simp [R₂, two, one, Path.zero, block_zero bg g (h.a1 g K),
    block_zero bg g (h.a0 g), block_zero bg g (h.a2 g K)]

lemma cas (hf : Muted p f) : Muted p (fun x => cascade g x (f x)) := by
  filter_upwards [hf] with _ h
  funext i
  simp [cascade, h]

end Muted

namespace Deck

/-- No input locally. -/
structure Quiet (d : Deck) (p : Phase) : Prop where
  a : Muted p d.a
  m : Muted p d.m
  r : Muted p d.r

namespace Quiet

variable {d : Deck} {p : Phase} (h : d.Quiet p)
include h

lemma front0 : Muted p d.B := by
  filter_upwards [h.a] with _ hx
  rw [B, front, hx, zero_smul]

lemma b0 : Muted p d.b := (h.front0.r1 d.bg d.g d.K).cas d.g

lemma j0 : Muted p d.j := by
  filter_upwards [h.r] with _ hx
  funext i
  simp [j, load, hx]

lemma drive0 : Muted p d.drive := by
  filter_upwards [h.front0.r2 d.bg d.g d.K, h.b0.r1 d.bg d.g d.K, h.m] with _ h1 h2 h3
  simp [drive, h1, h2, h3]

lemma src : Muted p d.source := by
  filter_upwards [h.drive0] with _ hx
  funext i j
  simp [source, compress, hx, dot]

lemma end0 : Muted p d.last := (h.drive0.plus (h.j0.r1 d.bg d.g d.K)).cas d.g

lemma e1 : Muted p d.err1 :=
  ((h.front0.r1 d.bg d.g d.K).plus (h.b0.r0 d.bg d.g)).plus (h.j0.r0 d.bg d.g)

lemma e2 : Muted p d.err2 :=
  (h.drive0.plus (h.j0.r1 d.bg d.g d.K)).plus (h.end0.r0 d.bg d.g)

lemma song0 (ε : ℝ) : Muted p (d.song ε) := by
  have h0 : toCX 0 = 0 := by
    funext i j k; simp [toCX, cx]
  filter_upwards [h.front0, h.b0, h.j0, h.end0] with _ h1 h2 h3 h4
  simp [song, h1, h2, h3, h4, h0]

end Quiet
end Deck

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path

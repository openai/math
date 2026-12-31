module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Solve.Mellin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.SolveInnerAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic

/-!
# Compactification by spherical waves

In K3.3 we treat spatial infinity by Kelvin inversion of the independent
variable, factoring out a signed spherical wave (e^{ikr}/r). Here we
derive the exact transformed operator in polar calculus and apply the
formal solver.

All operators on `Fn` apply on punctured space; in particular we suppress
the delta function at zero in the equation for the spherical wave.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Solve

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set Asymptotics
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X} {s : ℝ} {n m : ℤ}

  {i j : Fin 3} {k : ℤ}

def di (i : Fin 3) : Op E E := D (ei i)
def rot (i j : Fin 3) : Op E E :=
  (times (coord i)).comp (di j) - (times (coord j)).comp (di i)

lemma rot_eq (i j : Fin 3) (f : Fn E) :
    rot i j f = times (coord i) (di j f) - times (coord j) (di i f) := rfl

lemma rot_swap (i j : Fin 3) (f : Fn E) :
    rot i j f = -rot j i f := by rw [rot_eq, rot_eq, neg_sub]

def angular : Op E E :=
  (2⁻¹ : ℝ) • ∑ j, ∑ i, (rot i j).comp (rot i j)

lemma angular_eq (f : Fn E) :
    angular f = (2⁻¹ : ℝ) • ∑ j, ∑ i, rot i j (rot i j f) := by
  simp [angular, LinearMap.sum_apply]

lemma di_coord (i j : Fin 3) (f : Fn E) :
    di j (times (coord i) f) = times (coord i) (di j f) + (if i = j then f else 0) := by
  rw [di, D_times]
  congr 1
  refine Fn.ext fun x hx ↦ ?_
  let v := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ T (V 3))
  have he : (coord i).run =ᶠ[𝓝 x] v := hx.ev.mono fun _ hy ↦ coord_apply i hy
  rw [times_apply, D_apply _ _ hx, he.fderiv_eq, v.fderiv]
  change (Pi.single j 1 : V 3) i • f x = _
  rw [Pi.single_apply]
  split <;> simp

lemma eu_sum (f : Fn E) :
    ∑ i, times (coord i) (di i f) = eu f := (eu_eq f).symm

lemma times_swap (a b : Fn ℝ) (f : Fn E) :
    times a (times b f) = times b (times a f) :=
  Fn.ext fun _ _ ↦ smul_comm _ _ _

lemma coord_sq (f : Fn E) :
    ∑ i, times (coord i) (times (coord i) f) = times (rp 2) f :=
  Fn.ext fun x hx ↦ by
    simp only [Fn.sum_apply, times_apply, smul_smul, coord_apply _ hx, rp_apply hx,
      ← Finset.sum_smul]
    rw [zpow_ofNat, r, rad_sq, dotProduct]

private lemma cross (j : Fin 3) (f : Fn E) :
    ∑ i, times (coord i) (di j (di i f)) = di j (eu f) - di j f := by
  rw [← eu_sum, map_sum]
  simp only [di_coord, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, add_sub_cancel_right]

private lemma angular_j (j : Fin 3) (f : Fn E) :
    ∑ i, times (coord i) (di j (rot i j f)) =
      times (rp 2) (di j (di j f)) + times (coord j) (di j f) -
        (times (coord j) (di j (eu f) - di j f) + eu f) := by
  simp only [rot_eq, map_sub, di_coord, map_add, ite_true,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, coord_sq, eu_sum]
  simp only [apply_ite (times _), map_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← map_sub, ← cross, map_sum]
  simp only [times_swap _ (coord j)]

lemma angular_once (f : Fn E) :
    angular f = ∑ j, ∑ i, times (coord i) (di j (rot i j f)) := by
  have h (i j) : rot i j (rot i j f) =
      times (coord i) (di j (rot i j f)) + times (coord j) (di i (rot j i f)) := by
    rw [rot_eq i j (rot i j f), rot_swap j i, map_neg, map_neg, sub_eq_add_neg]
  simp only [angular_eq, h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j i ↦ times (coord j) (di i (rot j i f))),
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

lemma polar_lap (f : Fn E) :
    times (rp 2) (lap f) = eu (eu f) + eu f + angular f := by
  have h : ∑ j, di j (di j f) = lap f := (lap_eq f).symm
  rw [angular_once]
  simp only [angular_j, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    eu_sum, ← map_sum (times (rp 2)), h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  abel

/-! ## Inversion -/

def flip (x : X) : X := sc ((r x ^ 2)⁻¹) x

lemma Off.flip (hx : Off x) : Off (flip x) := hx.sc (inv_pos.mpr (sq_pos_of_pos hx.pos))

lemma r_flip (hx : Off x) : r (flip x) = (r x)⁻¹ := by
  rw [flip, r_sc (inv_pos.mpr (sq_pos_of_pos hx.pos))]
  field_simp [hx.pos.ne']

lemma flip_flip (hx : Off x) : flip (flip x) = x := by
  rw [flip, r_flip hx, inv_pow, inv_inv, flip, sc_sc,
    mul_inv_cancel₀ (pow_ne_zero _ hx.pos.ne'), sc_one]

lemma flip_sc (hs : 0 < s) (y : X) : flip (sc s y) = sc s⁻¹ (flip y) := by
  rw [flip, flip, sc_sc, sc_sc, r_sc hs, mul_pow, mul_inv, mul_right_comm, sq s,
    mul_inv, mul_assoc _ _ s, inv_mul_cancel₀ hs.ne', mul_one]

lemma Off.cdflip (hx : Off x) : ContDiffAt ℝ ∞ Solve.flip x :=
  cd_sc.contDiffAt.comp x (((hx.cdr.pow 2).inv (pow_ne_zero _ hx.pos.ne')).prodMk
    contDiffAt_id)

def pull : Op E E where
  toFun f := ⟨fun x ↦ f (flip x),
    fun x hx ↦ f.axis (by simp [flip, sc, Off, not_not.mp hx]),
    fun x hx ↦ (f.cd hx.flip).comp x hx.cdflip⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma pull_apply (f : Fn E) (x : X) : pull f x = f (flip x) := rfl

@[simp] lemma pull_pull (f : Fn E) : pull (pull f) = f :=
  Fn.ext fun _ hx ↦ by rw [pull_apply, pull_apply, flip_flip hx]

def vec (i j : Fin 3) (y : V 3) : X := y i • ei j - y j • ei i

lemma rot_apply (f : Fn E) (hx : Off x) :
    rot i j f x = fderiv ℝ f x (vec i j x.2) := by
  simp only [rot_eq, Fn.sub_apply, times_apply, coord_apply _ hx, di, D_apply _ _ hx,
    vec, map_sub, map_smul]

lemma rot_r (hx : Off x) : fderiv ℝ r x (vec i j x.2) = 0 := by
  let B := ContinuousLinearMap.snd ℝ T (V 3)
  change fderiv ℝ (rad ∘ B) x _ = 0
  rw [fderiv_comp (f := B) x (differentiableAt_rad hx) B.differentiableAt, B.fderiv]
  change fderiv ℝ rad x.2 (vec i j x.2).2 = 0
  rw [fderiv_rad hx]
  simp [vec, ei, dotProduct_sub, dotProduct_smul, dir]
  ring

lemma rot_radial (hx : Off x) {a : ℝ → E} (ha : DifferentiableAt ℝ a (r x)) :
    fderiv ℝ (a ∘ r) x (vec i j x.2) = 0 := by
  rw [fderiv_comp x ha (hx.cdr.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, rot_r hx, map_zero]

lemma rot_flip (hx : Off x) :
    fderiv ℝ flip x (vec i j x.2) = vec i j (flip x).2 := by
  let a := fun s : ℝ ↦ (s^2)⁻¹
  have ha : DifferentiableAt ℝ a (r x) :=
    (differentiableAt_id.pow _).inv (pow_ne_zero _ hx.pos.ne')
  have hb := ha.comp x (hx.cdr.differentiableAt (by simp))
  change fderiv ℝ (fun y : X ↦ (y.1, ((a ∘ r) • (Prod.snd : X → V 3)) y)) x _ = _
  rw [((hasFDerivAt_fst (p := x)).prodMk
    (hb.hasFDerivAt.smul hasFDerivAt_snd)).fderiv]
  change ((vec i j x.2).1, (a ∘ r) x • (vec i j x.2).2 +
    fderiv ℝ (a ∘ r) x (vec i j x.2) • x.2) = _
  rw [rot_radial hx ha, zero_smul, add_zero]
  apply Prod.ext
  · simp [vec, ei]
  · simp [vec, flip, sc, a, smul_sub, smul_smul]

lemma rot_pull (f : Fn E) : rot i j (pull f) = pull (rot i j f) := by
  refine Fn.ext fun x hx ↦ ?_
  rw [rot_apply _ hx, pull_apply, rot_apply _ hx.flip]
  change fderiv ℝ (f.run ∘ flip) x _ = _
  rw [fderiv_comp x (f.diff hx.flip) (hx.cdflip.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, rot_flip hx]

lemma eu_der (f : Fn E) (hx : Off x) :
    HasDerivAt (fun s ↦ f (sc s x)) (eu f x) 1 := by
  have d : HasDerivAt (fun s ↦ sc s x) (0,x.2) 1 := by
    rw [show (fun s ↦ sc s x) = (fun s : ℝ ↦ (x.1,0) + s • (0,x.2)) by
      funext s; simp [sc]]
    simpa using ((hasDerivAt_id' (1 : ℝ)).smul_const ((0,x.2) : X)).const_add (x.1,0)
  rw [eu_apply _ hx]
  exact HasFDerivAt.comp_hasDerivAt_of_eq _ (f.diff hx).hasFDerivAt d (sc_one _).symm

lemma eu_pull (f : Fn E) : eu (pull f) = -pull (eu f) := by
  refine Fn.ext fun x hx ↦ (eu_der _ hx).unique ?_
  rw [Fn.neg_apply, pull_apply]
  have h : HasDerivAt (fun s ↦ f (sc s (flip x))) (eu f (flip x)) (1 : ℝ)⁻¹ :=
    by rw [inv_one]; exact eu_der f hx.flip
  have d := h.scomp _ (hasDerivAt_inv one_ne_zero)
  simp only [one_pow, inv_one, neg_one_smul] at d
  exact d.congr_of_eventuallyEq (mem_of_superset (lt_mem_nhds zero_lt_one)
    fun s hs ↦ by simp [flip_sc hs])

/-! ## Spherical wave -/

def radial (a : ℝ → ℂ) (ca : ∀ t, 0 < t → ContDiffAt ℝ ∞ a t) : Op ℂ ℂ where
  toFun f := ⟨fun x ↦ a (r x) * f x, fun _ hx ↦ by dsimp; rw [f.axis hx, mul_zero],
    fun x hx ↦ ((ca _ hx.pos).comp x hx.cdr).mul (f.cd hx)⟩
  map_add' _ _ := Fn.ext fun _ _ ↦ mul_add _ _ _
  map_smul' c _ := Fn.ext fun _ _ ↦ mul_smul_comm c _ _

variable {a : ℝ → ℂ} {ca : ∀ t, 0 < t → ContDiffAt ℝ ∞ a t}

lemma radial_apply (f : Fn ℂ) (x : X) : radial a ca f x = a (r x) * f x := rfl

lemma rot_mul (f : Fn ℂ) :
    rot i j (radial a ca f) = radial a ca (rot i j f) := by
  refine Fn.ext fun x hx ↦ ?_
  rw [rot_apply _ hx, radial_apply, rot_apply _ hx]
  change fderiv ℝ ((a ∘ r) * f.run) x _ = _
  have ha := (ca _ hx.pos).differentiableAt (by simp)
  rw [fderiv_mul (ha.comp x (hx.cdr.differentiableAt (by simp))) (f.diff hx)]
  simp [rot_radial hx ha]

lemma eu_mul (f : Fn ℂ) (hx : Off x) {c : ℂ}
    (ha : HasDerivAt (fun s ↦ a (s * r x)) c 1) :
    eu (radial a ca f) x = c * f x + a (r x) * eu f x := by
  apply (eu_der _ hx).unique
  have h := ha.mul (eu_der f hx)
  rw [one_mul, sc_one] at h
  exact h.congr_of_eventuallyEq (mem_of_superset (lt_mem_nhds zero_lt_one)
    fun _ hs ↦ by simp [radial_apply, r_sc hs])

def sph (k : ℤ) (t : ℝ) := t⁻¹ • oscK k t

lemma cd_sph (t : ℝ) (ht : 0 < t) : ContDiffAt ℝ ∞ (sph k) t :=
  (contDiffAt_id.inv ht.ne').smul (contDiff_oscK _).contDiffAt

def wave (k : ℤ) : Op ℂ ℂ := (radial (sph k) cd_sph).comp pull

def ikr (k : ℤ) (t : ℝ) := Complex.I * k * t

def ik (k : ℤ) : Op ℂ ℂ :=
  radial (ikr k) (fun _ _ ↦ contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt)

lemma wave_apply (k : ℤ) (f : Fn ℂ) (x : X) :
    wave k f x = sph k (r x) * f (flip x) := rfl

lemma ik_apply (k : ℤ) (f : Fn ℂ) (x : X) : ik k f x = ikr k (r x) * f x := rfl

lemma derive_mul (t : ℝ) : HasDerivAt (fun s ↦ s * t) t 1 := by
  simpa using (hasDerivAt_id' (1 : ℝ)).mul_const t

lemma derive_ikr (t : ℝ) : HasDerivAt (fun s ↦ ikr k (s*t)) (ikr k t) 1 :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ (derive_mul t)).const_mul _

lemma derive_sph {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ sph k (s*t)) ((ikr k t-1) * sph k t) 1 := by
  have h := ((derive_mul t).inv (by simp [ht.ne'])).smul
    ((hasDerivAt_oscK k _).scomp _ (derive_mul t))
  convert! h using 1
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp [sph, ikr, Complex.real_smul]
  field_simp
  ring

lemma eu_ik (f : Fn ℂ) : eu (ik k f) = ik k f + ik k (eu f) :=
  Fn.ext fun _ hx ↦ eu_mul f hx (derive_ikr _)

lemma eu_wave (f : Fn ℂ) :
    eu (wave k f) = ik k (wave k f) - wave k f - wave k (eu f) := by
  refine Fn.ext fun x hx ↦ ?_
  rw [Fn.sub_apply, Fn.sub_apply, ik_apply, wave_apply, wave_apply,
    wave, LinearMap.comp_apply, eu_mul _ hx (derive_sph hx.pos), eu_pull,
    Fn.neg_apply, pull_apply, pull_apply]
  ring

lemma rot_wave (f : Fn ℂ) : rot i j (wave k f) = wave k (rot i j f) := by
  simp only [wave, LinearMap.comp_apply, rot_mul, rot_pull]

lemma angular_wave (f : Fn ℂ) : angular (wave k f) = wave k (angular f) := by
  simp only [angular_eq, rot_wave, map_smul, map_sum]

lemma lap_wave (f : Fn ℂ) :
    times (rp 2) (lap (wave k f)) =
      ik k (ik k (wave k f)) + wave k (times (rp 2) (lap f)) -
        (ik k (wave k (eu f)) + ik k (wave k (eu f))) := by
  rw [polar_lap, polar_lap f, eu_wave, map_sub, map_sub, eu_ik]
  simp only [eu_wave, map_sub, map_add, angular_wave]
  abel

def H (k : ℤ) : Op ℂ ℂ := lap + cmul (k^2)

lemma H_apply (k : ℤ) (f : Fn ℂ) (x : X) :
    H k f x = lap f x + k ^ 2 * f x := rfl

def coefK (k : ℤ) := -(2 : ℂ) * Complex.I * k

lemma ikr_sq (t : ℝ) : ikr k t * ikr k t = (t : ℂ)^2 * (-(k : ℂ)^2) := by
  rw [← sq, ikr, mul_pow, mul_pow, Complex.I_sq]
  ring

lemma H_wave_aux (f : Fn ℂ) (hx : Off x) :
    (r x : ℂ)^2 * H k (wave k f) x =
      wave k (times (rp 2) (lap f)) x - (2 * ikr k (r x)) * wave k (eu f) x := by
  have h := congrArg (fun g : Fn ℂ ↦ g x) (lap_wave (k := k) f)
  simp only [times_apply, Fn.sub_apply, Fn.add_apply, ik_apply, rp_apply hx,
    zpow_ofNat, Complex.real_smul, Complex.ofReal_pow] at h
  rw [← mul_assoc, ikr_sq] at h
  rw [H_apply, mul_add, h]
  ring

/-- Kelvin-wave identity, evaluated on the compactified side. -/
theorem H_wave (k : ℤ) (f : Fn ℂ) (hx : Off x) :
    H k (wave k f) (flip x) =
      oscK k (r x)⁻¹ * (r x ^ 2 • drift (coefK k) f x) := by
  have h := H_wave_aux (k := k) f hx.flip
  rw [wave_apply, wave_apply, r_flip hx, flip_flip hx, times_apply, rp_apply hx,
    sph, inv_inv, Complex.ofReal_inv, inv_pow, inv_mul_eq_iff_eq_mul₀] at h
  · rw [h, drift, LinearMap.add_apply, Fn.add_apply, lower, LinearMap.comp_apply,
      LinearMap.comp_apply, cmul_apply, times_apply, rp_apply hx]
    simp only [ikr, coefK, zpow_ofNat, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv]
    have hr : (r x : ℂ) ≠ 0 := by exact_mod_cast hx.pos.ne'
    field_simp
    ring
  · exact pow_ne_zero _ (by exact_mod_cast hx.pos.ne')

lemma H_wave_zero (f : Fn ℂ) (hx : Off x) :
    H 0 (wave 0 f) (flip x) = r x ^ 5 • lap f x := by
  rw [H_wave _ _ hx]
  simp only [drift, lower, coefK, Int.cast_zero, mul_zero, LinearMap.add_apply,
    LinearMap.comp_apply, Fn.add_apply, cmul_apply, zero_mul, add_zero, times_apply,
    rp_apply hx, zpow_ofNat, smul_smul, oscK_zero, one_mul]
  rw [← pow_add]

/-! ## Oscillatory multipliers -/

def osc (k : ℤ) (a : Fn ℝ) : Op ℂ ℂ where
  toFun f := ⟨fun x ↦ oscK k (a x) * f x, fun _ hx ↦ by dsimp; rw [f.axis hx, mul_zero],
    fun x hx ↦ ((contDiff_oscK _).contDiffAt.comp x (a.cd hx)).mul (f.cd hx)⟩
  map_add' _ _ := Fn.ext fun _ _ ↦ mul_add _ _ _
  map_smul' c _ := Fn.ext fun _ _ ↦ mul_smul_comm c _ _

lemma osc_apply (k : ℤ) (a : Fn ℝ) (f : Fn ℂ) (x : X) :
    osc k a f x = oscK k (a x) * f x := rfl

lemma osc_zero (a : Fn ℝ) (f : Fn ℂ) : osc 0 a f = f :=
  Fn.ext fun _ _ ↦ by rw [osc_apply, oscK_zero, one_mul]

lemma D_osc (v : X) (k : ℤ) (a : Fn ℝ) (f : Fn ℂ) :
    D v (osc k a f) = osc k a (D v f + times (D v a) (cmul (Complex.I * k) f)) := by
  refine Fn.ext fun x hx ↦ ?_
  rw [D_apply _ _ hx, osc_apply, Fn.add_apply, D_apply _ _ hx,
    times_apply, D_apply _ _ hx, cmul_apply]
  change fderiv ℝ ((oscK k ∘ a.run) * f.run) x v = _
  rw [(((hasDerivAt_oscK _ _).hasFDerivAt.comp x
    (a.diff hx).hasFDerivAt).mul (f.diff hx).hasFDerivAt).fderiv]
  change oscK k (a x) * fderiv ℝ f.run x v +
    f x * (fderiv ℝ a.run x v • (Complex.I * k * oscK k (a x))) = _
  simp only [Complex.real_smul]
  ring

theorem Rapid.osc {p : Fn ℝ} {f : Fn ℂ} (hf : Rapid f) (hp : Bl n p) (k : ℤ) :
    Rapid (osc k p f) := by
  refine decay_rapid (P := fun u ↦ ∃ v, Rapid v ∧ u = Solve.osc k p v)
    ?_ ?_ ⟨f,hf,rfl⟩
  · rintro _ ⟨v,hv,rfl⟩ x hx m
    refine (isBigO_of_le _ ?_).trans (hv.decay x hx m)
    intro y
    rw [osc_apply, norm_mul, norm_oscK, one_mul]
  · rintro _ ⟨v,hv,rfl⟩ w
    have hr : Rapid (cmul (Complex.I * k) v) := fun m ↦ (hv m).push _
    exact ⟨_, (hv.der w).add (hr.times (hp.der_any w)), D_osc ..⟩

lemma Rapid.of_local [CompleteSpace E] {f g : Fn E} (hf : Rapid f) (hs : 0 < s)
    (h : ∀ x, Off x → r x < s → g x = f x) : Rapid g := by
  rw [← sub_add_cancel g f]
  exact (Rapid.cut hs (fun x hx hr ↦ by rw [Fn.sub_apply, h x hx hr, sub_self])).add hf

/-! ## Localization -/

def Short (s : ℝ) (f : Fn E) : Prop :=
  ∀ x, Off x → s ≤ r x → f x = 0

variable {f g : Fn E} {d : ℕ} {Z : Set X}

lemma Short.add (hf : Short s f) (hg : Short s g) : Short s (f+g) :=
  fun x hx hr ↦ by rw [Fn.add_apply, hf x hx hr, hg x hx hr, add_zero]

lemma Short.times (hf : Short s f) (b : Fn ℝ) : Short s (times b f) :=
  fun x hx hr ↦ by rw [times_apply, hf x hx hr, smul_zero]

lemma Short.pull (hf : Short s f) (hs : 0 < s) :
    ContDiff ℝ ∞ (pull f) :=
  cart_cut (inv_pos.mpr hs) fun x hx hr ↦ hf _ hx.flip (by
    rw [r_flip hx]
    exact (lt_inv_comm₀ hs hx.pos |>.mpr hr).le)

def trim (s : ℝ) : Fn ℝ :=
  field (fun x ↦ 1 - mask (r x / s)) fun x hx ↦
    contDiffAt_const.sub (cd_mask.contDiffAt.comp x (hx.cdr.div_const s))

lemma bl_trim : Bl 0 (trim s) :=
  ⟨fun z ↦ 1 - mask (z.1 * r z.2 / s), fun z hz ↦ contDiffAt_const.sub
    (cd_mask.contDiffAt.comp z ((contDiffAt_fst.mul (hz.cdr.comp z contDiffAt_snd)).div_const s)),
    fun _ ht _ hx ↦ by rw [trim, field_apply (hx.sc ht), r_sc ht, zpow_zero, one_smul]⟩

lemma Invert.short [CompleteSpace E] [CompleteSpace F] {P : Op E F}
    (hi : Invert Z n m P) (hp : Good Z m P) {b} (hb : Series Z (n+m) d b) (hs : 0 < s) :
    ∃ u, Series Z n (d+1) u ∧ Rapid (b - P u) ∧ Short s u := by
  obtain ⟨u,hu,hr⟩ := hi.solve hp hb
  have ht : Series Z n (d+1) (times (trim s) u) := by
    simpa only [add_zero] using (good_times (bl_trim (s := s))).series hu
  refine ⟨_, ht, ?_, fun x hx hx' ↦ ?_⟩
  · have h : Rapid (u - times (trim s) u) :=
      .cut (half_pos hs) fun x hx hx' ↦ by
        rw [Fn.sub_apply, times_apply, trim, field_apply hx, mask_small, sub_zero, one_smul,
          sub_self]
        rw [div_le_iff₀ hs, one_div_mul_eq_div]
        exact hx'.le
    have hp' : Rapid (P (u - times (trim s) u)) := fun j ↦
      (hp.map ⟨h (j-m), hu.zeroOn.sub ht.zeroOn⟩).bl.mono (by omega)
    rw [map_sub] at hp'
    simpa using hr.add hp'
  · rw [times_apply, trim, field_apply hx, mask_large ((one_le_div hs).mpr hx'),
      sub_self, zero_smul]

/-! ## Solving on a cap

We work in the flipped variable throughout: physical fields recovered by
`pull`. `osc k p` supplies the carrier; thus `p` here is a phase function of the
flipped variable too. -/

def HP (k : ℤ) : Op ℂ ℂ := pull.comp ((H k).comp pull)

/-- Inhomogeneous Helmholtz equation modulo rapid decay at infinity. -/
def Matches (k : ℤ) (p : Fn ℝ) (f u : Fn ℂ) : Prop :=
  Rapid (osc k p f - HP k (osc k p u))

section

variable {p : Fn ℝ} {f g u v : Fn ℂ} {l : ℤ}

lemma Matches.add (h : Matches k p f u) (h' : Matches k p g v) :
    Matches k p (f+g) (u+v) := by
  unfold Matches at *
  rw [map_add, map_add, map_add, add_sub_add_comm]
  exact h.add h'

lemma Matches.of_rapid (h : Matches k p f u) (hp : Bl n p) (hg : Rapid (g-f)) :
    Matches k p g u := by
  unfold Matches at *
  rw [← sub_add_cancel g f, map_add, add_sub_assoc]
  exact (hg.osc hp k).add h

/-- On a cap where the load lives, the carrier agrees with a pure
spherical phase of signed frequency `l` for small enough flipped radius. -/
structure Agrees (k l : ℤ) (p : Fn ℝ) (Z : Set X) (s : ℝ) : Prop where
  sign : k = l ∨ k = -l
  eq (x : X) : Off x → r x < s → x ∉ Z → oscK k (p x) = oscK l (r x)⁻¹

lemma Agrees.osc_eq (h : Agrees k l p Z s) (hf : Vanish Z f) (hx : Off x)
    (hs : r x < s ∨ f x = 0) :
    osc k p f x = oscK l (r x)⁻¹ * f x := by
  rw [osc_apply]
  by_cases hz : f x = 0
  · simp [hz]
  · rw [h.eq x hx (hs.resolve_right hz) (fun h ↦ hz (hf x h))]

lemma Agrees.hp (h : Agrees k l p Z s) (hv : Vanish Z v) (hs : Short s v) :
    HP k (osc k p (times (rp 1) v)) = pull (H l (wave l v)) := by
  have he : osc k p (times (rp 1) v) = pull (wave l v) := Fn.ext fun x hx ↦ by
    rw [h.osc_eq (hv.times _) hx, pull_apply, wave_apply, times_apply, rp_apply hx,
      zpow_one, r_flip hx, flip_flip hx, sph, inv_inv, mul_smul_comm, smul_mul_assoc]
    exact (lt_or_ge _ s).imp_right ((hs.times _) x hx)
  have hh : H k = H l := by rcases h.sign with h|h <;> simp [H, h]
  rw [he]
  change pull (H k (pull (pull (wave l v)))) = _
  rw [pull_pull, hh]

lemma rp_cancel (j : ℤ) (f : Fn E) :
    times (rp j) (times (rp (-j)) f) = f :=
  Fn.ext fun x hx ↦ by rw [times_apply, times_apply, rp_apply hx, rp_apply hx, zpow_neg,
    smul_inv_smul₀ (zpow_ne_zero _ hx.pos.ne')]

lemma series_rp (hf : Series Z n d f) (j : ℤ) :
    Series Z (n+j) d (times (rp j) f) :=
  (good_times hom_rp.bl).series hf

/-- Mean mode: inverted by a polar Poisson solve. -/
theorem cap_mean [HelmKernel] (hz : Tube Z) (hs : 0 < s) (hf : Series Z 3 d f)
    (p : Fn ℝ) :
    ∃ u, Series Z 1 (d+1) u ∧ Matches 0 p f u ∧ Short s u := by
  have hi : Invert Z 0 (-2) (lap (E := ℂ)) :=
    invert_poisson hz le_rfl (by rw [sub_self]; exact .zero)
  have hf' := series_rp hf (-5)
  rw [show (3 : ℤ) + -5 = 0 + -2 by decide] at hf'
  obtain ⟨v,hv,hr,hvs⟩ := hi.short (good_lap hz.spatial) hf' hs
  refine ⟨_, series_rp hv 1, ?_, hvs.times _⟩
  have h : Agrees 0 0 p Z s := ⟨.inl rfl, fun _ _ _ _ ↦ by simp⟩
  rw [Matches, h.hp hv.zeroOn hvs, osc_zero]
  have e : pull (H 0 (wave 0 v)) = times (rp 5) (lap v) := Fn.ext fun x hx ↦ by
    rw [pull_apply, H_wave_zero _ hx, times_apply, rp_apply hx, zpow_ofNat]
  have ht := hr.times (hom_rp (n := 5)).bl
  rw [map_sub, rp_cancel] at ht
  rw [e]
  exact ht

/-- Nonzero mode: invert on a cap by the Euler-leading solve. -/
theorem cap_solve (hc : Cone Z) (ht : ∀ v, Tangent Z (0,v)) (hs : 0 < s)
    (hf : Series Z 3 d f) (hk : k ≠ 0) (h : Agrees k l p Z s) :
    ∃ u, Series Z 2 (d+1) u ∧ Matches k p f u ∧ Short s u := by
  have hl : l ≠ 0 := by have := h.sign; omega
  have hne : coefK l ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (by exact_mod_cast hl)
  have hi := invert_drift hc ht zero_lt_one hne
  have hf' := series_rp hf (-2)
  rw [show (3 : ℤ) + -2 = 1 + 0 by decide] at hf'
  obtain ⟨v,hv,hr,hvs⟩ := hi.short (good_drift ht _) hf' hs
  refine ⟨_, series_rp hv 1, ?_, hvs.times _⟩
  rw [Matches, h.hp hv.zeroOn hvs]
  have hr' := (hr.times (hom_rp (n := 2)).bl).osc (hom_rp (n := -1)).bl l
  rw [map_sub, rp_cancel] at hr'
  refine hr'.of_local hs fun x hx hx' ↦ ?_
  rw [Fn.sub_apply, h.osc_eq hf.zeroOn hx (.inl hx'), pull_apply, H_wave _ _ hx,
    osc_apply, rp_apply hx, zpow_neg, zpow_one, Fn.sub_apply, times_apply, rp_apply hx,
    zpow_ofNat, mul_sub]

end

/-! ## Exact solve via the outgoing kernel -/

private lemma positive_power (j : ℕ) :
    ContDiff ℝ j (fun t : ℝ ↦ (max t 0) ^ (j+1)) := by
  induction j with
  | zero =>
    simpa using (continuous_id' (X := ℝ)).max (continuous_const (y := 0))
  | succ j ih =>
    have hd (t : ℝ) : HasDerivAt (fun u ↦ (max u 0) ^ (j+1+1))
        (((j+1+1 : ℕ) : ℝ) * (max t 0) ^ (j+1)) t := by
      rcases lt_trichotomy 0 t with ht|ht|ht
      · rw [max_eq_left ht.le]
        apply (hasDerivAt_pow (j+1+1) t).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds ht] with u (hu : 0 < u)
        rw [max_eq_left hu.le]
      · subst t
        rw [max_self, zero_pow (by omega), mul_zero]
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have h := tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ) (ih.continuous.tendsto 0)
        rw [max_self, zero_pow (by omega)] at h
        refine h.congr' (Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [zero_add, max_self, zero_pow (by omega), sub_zero, smul_eq_mul]
        rcases lt_or_ge 0 u with hu|hu
        · rw [max_eq_left hu.le, pow_succ' u (j+1), inv_mul_cancel_left₀ hu.ne']
        · simp [max_eq_right hu]
      · rw [max_eq_right ht.le, zero_pow (by omega), mul_zero]
        apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds ht] with u (hu : u < 0)
        simp [max_eq_right hu.le]
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    exact ⟨fun t ↦ (hd t).differentiableAt, by simp, by
      rw [funext (fun t ↦ (hd t).deriv)]
      exact contDiff_const.mul ih⟩

lemma rapidFamily_of_rapid {u : X → ℂ} (cu : ContDiff ℝ ∞ u)
    {v : Fn ℂ} (hu : ∀ x, Off x → u (flip x) = v x) (hv : Rapid v) :
    RapidFamily u := by
  refine ⟨cu, fun t {y} hy ↦ contDiffAt_infty.mpr fun j ↦ ?_⟩
  obtain ⟨a,ca,ha⟩ := hv (j+1 : ℕ)
  have hx : Off (t,y) := hy
  have hc := (ca (0,flip (t,y)) hx.flip).comp
    (f := fun z : Cyl ↦ (z.1, flip z.2)) (0,t,y)
    (contDiffAt_fst.prodMk (hx.cdflip.comp (0,t,y) contDiffAt_snd))
  refine (((positive_power j).comp contDiff_fst).contDiffAt.smul
    (hc.of_le (by exact_mod_cast (ENat.natCast_lt_top j).le))).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.eventually hx.ev] with z hz
  change _ = (max z.1 0) ^ (j+1) • a (z.1, flip z.2)
  split
  next h =>
    rw [max_eq_left h.le, ← zpow_natCast, ← ha _ h _ hz.flip,
      ← hu _ (hz.flip.sc h), flip_sc h, flip_flip hz]
    rfl
  next h => simp [max_eq_right (le_of_not_gt h)]

section
open SmoothBranching.Extensions

variable {f g : V 3 → E}

lemma lap_push_eq (hf : ContDiff ℝ ∞ f) (B : E →L[ℝ] F) :
    lap3 (fun y ↦ B (f y)) = fun y ↦ B (lap3 f y) := by
  funext y
  rw [lap3, lap3, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have e : pd i (fun y ↦ B (f y)) = fun y ↦ B (pd i f y) :=
    funext fun _ ↦ pd_clm_comp B (hf.differentiable (by simp) _)
  rw [e]
  exact pd_clm_comp B ((hf.pd i (by simp : ∞ + 1 ≤ ∞)).differentiable (by simp) y)

lemma lap_add_eq (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    lap3 (f+g) = lap3 f + lap3 g := by
  funext y
  rw [Pi.add_apply, lap3, lap3, lap3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have e : pd i (f+g) = pd i f + pd i g := funext fun _ ↦
    pd_add (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)
  rw [e]
  exact pd_add ((hf.pd i (by simp : ∞ + 1 ≤ ∞)).differentiable (by simp) y)
    ((hg.pd i (by simp : ∞ + 1 ≤ ∞)).differentiable (by simp) y)

lemma lap_smul_eq (c : ℝ) : lap3 (c • f) = c • lap3 f := by
  funext y
  rw [Pi.smul_apply, lap3, lap3, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have e : pd i (c • f) = c • pd i f := funext fun _ ↦ pd_const_smul c
  rw [e, pd_const_smul]

end

section

variable {f g : V 3 → ℂ} {φ : V 3 → ℝ}

lemma helm_add_eq (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    helm k (f+g) = helm k f + helm k g := by
  funext y
  simp only [Pi.add_apply, helm, lap_add_eq hf hg, mul_add]
  abel

lemma helm_smul_eq (c : ℝ) : helm k (c • f) = c • helm k f := by
  funext y
  rw [Pi.smul_apply, helm, helm, lap_smul_eq, Pi.smul_apply, Pi.smul_apply,
    mul_smul_comm, smul_add]

lemma helm_zero_eq : helm k 0 = 0 := by simpa using helm_smul_eq (f := 0) (k := k) 0

lemma helm_mean : helm 0 f = lap3 f := by funext y; simp [helm]

lemma ph_smul (c : ℝ) : ph φ k (c • f) = c • ph φ k f :=
  funext fun _ ↦ mul_smul_comm c _ _

lemma ph_add : ph φ k (f+g) = ph φ k f + ph φ k g :=
  funext fun _ ↦ mul_add _ _ _

lemma ph_zero : ph φ k 0 = 0 := funext fun _ ↦ mul_zero _

lemma ph_cancel : ph φ k (ph φ (-k) f) = f := funext fun _ ↦ by
  rw [ph, ph, ← mul_assoc, oscK_mul, add_neg_cancel, oscK_zero, one_mul]

lemma ph_mean : ph φ 0 f = f := funext fun _ ↦ by rw [ph, oscK_zero, one_mul]

end

abbrev slice (u : X → E) (t : T) := fun y : V 3 ↦ u (t,y)

lemma cd_slice {u : X → E} (cu : ContDiff ℝ ∞ u) (t : T) : ContDiff ℝ ∞ (slice u t) :=
  cu.comp (contDiff_const.prodMk contDiff_id)

def modulate (φ : V 3 → ℝ) (k : ℤ) (u : X → ℂ) (x : X) :=
  oscK k (φ x.2) * u x

def Hfam (k : ℤ) (u : X → ℂ) (x : X) :=
  helm k (slice u x.1) x.2

lemma cd_pd_slice {u : X → E} (cu : ContDiff ℝ ∞ u) (i : Fin 3) :
    ContDiff ℝ ∞ (fun x : X ↦ pd i (slice u x.1) x.2) := by
  unfold pd
  refine (ContDiff.fderiv ?_ contDiff_snd (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiff_const
  exact cu.comp (contDiff_fst.fst.prodMk contDiff_snd)

lemma cd_Hfam {u : X → ℂ} (cu : ContDiff ℝ ∞ u) (k : ℤ) :
    ContDiff ℝ ∞ (Hfam k u) := by
  unfold Hfam helm lap3
  refine (ContDiff.sum fun i _ ↦ ?_).add (contDiff_const.mul cu)
  exact cd_pd_slice (cd_pd_slice cu i) i

structure FlipRep (u : X → E) (f : Fn E) : Prop where
  smooth : ContDiff ℝ ∞ u
  eq (x : X) : Off x → u (flip x) = f x

lemma Short.rep (hf : Short s f) (hs : 0 < s) : FlipRep (Solve.pull f) f :=
  ⟨hf.pull hs, fun _ hx ↦ by rw [pull_apply, flip_flip hx]⟩

variable {u v : X → E} {φ : V 3 → ℝ} {p : Fn ℝ}

lemma rep_of_smooth (cu : ContDiff ℝ ∞ u) : ∃ f, FlipRep u f :=
  ⟨field (fun x ↦ u (flip x)) (fun x hx ↦ cu.contDiffAt.comp x hx.cdflip),
    cu, fun _ hx ↦ by rw [field_apply hx]⟩

namespace FlipRep

lemma add (hu : FlipRep u f) (hv : FlipRep v g) : FlipRep (u+v) (f+g) :=
  ⟨hu.smooth.add hv.smooth, fun x hx ↦ congrArg₂ _ (hu.eq x hx) (hv.eq x hx)⟩

lemma sub (hu : FlipRep u f) (hv : FlipRep v g) : FlipRep (u-v) (f-g) :=
  ⟨hu.smooth.sub hv.smooth, fun x hx ↦ congrArg₂ _ (hu.eq x hx) (hv.eq x hx)⟩

lemma push (hu : FlipRep u f) (B : E →L[ℝ] F) :
    FlipRep (fun x ↦ B (u x)) (push B f) :=
  ⟨B.contDiff.comp hu.smooth, fun x hx ↦ congrArg B (hu.eq x hx)⟩

lemma physical (hu : FlipRep u f) (hx : Off x) : pull f x = u x := by
  rw [pull_apply, ← hu.eq _ hx.flip, flip_flip hx]

lemma ray (hu : FlipRep u f) (hx : r x = 1) (hs : 0 < s) :
    u (sc s⁻¹ x) = f (sc s x) := by
  rw [← hu.eq _ ((Off.of_unit hx).sc hs), flip_sc hs, flip, hx, one_pow, inv_one, sc_one]

lemma zero_slice (hu : FlipRep u f) (t : T) (hz : ∀ y : V 3, y ≠ 0 → f (t,y) = 0) :
    slice u t = 0 := by
  funext y
  refine axis_induction (P := fun y ↦ slice u t y = 0)
    (isClosed_eq (cd_slice hu.smooth t).continuous continuous_const) (fun z h ↦ ?_) y
  have hx : Off (t,z) := h
  rw [slice, ← hu.physical hx, pull_apply]
  exact hz _ hx.flip

variable {f : Fn ℂ} {u : X → ℂ}

lemma osc (hu : FlipRep u f) (hp : FlipRep (fun x ↦ φ x.2) p) (k : ℤ) :
    FlipRep (modulate φ k u) (osc k p f) :=
  ⟨((contDiff_oscK _).comp hp.smooth).mul hu.smooth, fun x hx ↦
    congrArg₂ (fun s c ↦ oscK k s * c) (hp.eq x hx) (hu.eq x hx)⟩

lemma helm (hu : FlipRep u f) (k : ℤ) : FlipRep (Hfam k u) (HP k f) := by
  refine ⟨cd_Hfam hu.smooth k, fun x hx ↦ ?_⟩
  let y := flip x
  have hy : Off y := hx.flip
  have he : slice (pull f) y.1 =ᶠ[𝓝 y.2] slice u y.1 :=
    (eventually_ne_nhds hy).mono fun z hz ↦ hu.physical (x := (y.1,z)) hz
  change _ = H k (pull f) y
  rw [H_apply, lap_eq_pd hy he, hu.physical hy]
  rfl

end FlipRep

structure TailWave (k : ℤ) (l : X → ℂ) (B : Cyl → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ l
  chart : ContDiff ℝ ∞ B
  eq (x : X) : r x = 1 → ∀ s : ℝ, 0 < s →
    l (sc s x) = s⁻¹ • (oscK (-k) s * B (s⁻¹,x))

lemma TailWave.outgoing {l B} (hl : TailWave k l B) (t : T) :
    Outgoing k (slice l t) :=
  ⟨cd_slice hl.smooth _, _,
    hl.chart.comp (contDiff_fst.prodMk ((contDiff_const (c := t)).prodMk contDiff_snd)),
    fun s hs y hy ↦ hl.eq (t,y) hy s hs⟩

theorem Matches.finish [HelmKernel] {f g : Fn ℂ} {u v : X → ℂ}
    (h : Matches k p f g) (hp : FlipRep (fun x ↦ φ x.2) p)
    (hu : FlipRep u f) (hv : FlipRep v g) :
    ∃ l B, TailWave k l B ∧
      (∀ t, helm k (ph φ k (slice v t) + slice l t) = ph φ k (slice u t)) ∧
      (∀ t, slice u t = 0 → slice v t = 0 → slice l t = 0) := by
  have hr := (hu.osc hp k).sub ((hv.osc hp k).helm k)
  obtain ⟨l,B,cl,cB,el,zl,tl⟩ :=
    HelmKernel.solve k (rapidFamily_of_rapid hr.smooth hr.eq h)
  refine ⟨l,B,⟨cl,cB,fun x hx s hs ↦ tl _ _ hs _ hx⟩, fun t ↦ ?_, fun t zu zv ↦ ?_⟩
  · have c : ContDiff ℝ ∞ (ph φ k (slice v t)) := cd_slice (hv.osc hp k).smooth _
    have e : helm k (slice l t) = ph φ k (slice u t) - helm k (ph φ k (slice v t)) :=
      funext (el t)
    rw [helm_add_eq c (cd_slice cl _), e, add_sub_cancel]
  · refine funext (zl t fun y ↦ ?_)
    change ph φ k (slice u t) y - helm k (ph φ k (slice v t)) y = 0
    rw [zu, zv, ph_zero, helm_zero_eq, sub_self]

/-! ## Rapid decay on rays -/

def RayFlat (f : Fn E) (x : X) := ∀ j, Rate j (fun s ↦ f (sc s x))

lemma rayFlat_sc (hs : 0 < s) (h : RayFlat f x) : RayFlat f (sc s x) :=
  fun j ↦ ((h j).comp_mul hs).congr fun _ _ ↦ by rw [sc_sc]

lemma rayFlat_unit (hx : Off x) (h : RayFlat f (ang x)) : RayFlat f x := by
  simpa using rayFlat_sc hx.pos h

lemma Cone.ang (hc : Cone Z) (hx : Off x) (hz : x ∈ Z) : ang x ∈ Z :=
  hc x hz _ (inv_pos.mpr hx.pos)

omit [NormedSpace ℝ E] in
lemma right_rate {a : ℝ → E} (ha : RightFlat a) (j : ℤ) : Rate j a := by
  refine Rate.mono (n := (j.toNat : ℤ)) ?_ (by omega)
  simpa only [Rate, zpow_natCast] using ha j.toNat

lemma FlipRep.rayFlat (hu : FlipRep u f) (hx : r x = 1) :
    RayFlat f x ↔ RightFlat (fun t ↦ u (sc t⁻¹ x)) := by
  constructor
  · intro h j
    have h' : Rate j (fun t ↦ u (sc t⁻¹ x)) := (h j).congr fun _ hs ↦ (hu.ray hx hs).symm
    simpa only [Rate, zpow_natCast] using h'
  · exact fun h j ↦ (right_rate h j).congr fun _ hs ↦ hu.ray hx hs

/-! ## Rephasing an outgoing tail -/

namespace TailWave

variable {l : X → ℂ} {B : Cyl → ℂ}

/-- After pulling back, a tail is a single outgoing wave times a field
smooth in the polar chart. -/
lemma represent (hl : TailWave k l B) :
    ∃ f, FlipRep l (osc (-k) (rp (-1)) f) ∧ Bl 1 f ∧
      ∀ x, r x = 1 → ∀ t, 0 < t → f (sc t x) = t • B (t,x) := by
  obtain ⟨f,hf,ef⟩ := mk_radial 1 (a := B) fun _ _ ↦ hl.chart.contDiffAt
  refine ⟨f, ⟨hl.smooth, fun x hx ↦ ?_⟩,hf, fun x hx t ht ↦ ?_⟩
  · have e := hl.eq (ang x) hx.unit _ (inv_pos.mpr hx.pos)
    rw [inv_inv] at e
    have e' : flip x = sc (r x)⁻¹ (ang x) := by
      rw [flip, ang, sc_sc, sq, mul_inv]
    rw [e', e, osc_apply, rp_apply hx, zpow_neg, zpow_one,
      ef x hx, zpow_one, mul_smul_comm]
  · rw [ef _ ((Off.of_unit hx).sc ht), ang_sc ht, r_sc ht, ang, hx, mul_one,
      zpow_one, inv_one, sc_one]

lemma mean {l B} (hl : TailWave 0 l B) : ∃ f, FlipRep l f ∧ Bl 1 f := by
  obtain ⟨f,hr,hf,_⟩ := hl.represent
  rw [neg_zero, osc_zero] at hr
  exact ⟨f,hr,hf⟩

lemma rapid_compare {f : Fn ℂ} (hc : Cone Z) (hs : 0 < s) (h : Agrees k (-k) p Z s)
    (hp : Bl n p) (hf : Bl 1 f)
    (hz : ∀ x ∈ Z, r x = 1 → RayFlat (osc (-k) (rp (-1)) f) x) :
    Rapid (osc (-k) p (osc (-k) (rp (-1)) f) - f) := by
  obtain ⟨g,hg,hr⟩ := hf.strip (Z := Z) (fun x hx ho j ↦ by
    have hf' : RayFlat f (ang x) := fun m ↦
      (isBigO_of_le _ (fun _ ↦ by rw [osc_apply, norm_mul, norm_oscK, one_mul])).trans
        (hz _ (hc.ang ho hx) ho.unit m)
    exact rayFlat_unit ho hf' j)
  have h₁ := (hr.osc (hom_rp (n := -1)).bl (-k)).osc hp (-k)
  refine (h₁.sub hr).of_local hs fun x hx hx' ↦ ?_
  rw [map_sub, map_sub]
  have e : osc (-k) p (osc (-k) (rp (-1)) g) x = g x := by
    rw [osc_apply, osc_apply, rp_apply hx, zpow_neg, zpow_one,
      ← h.osc_eq hg.zeroOn hx (.inl hx'), osc_apply, ← mul_assoc,
      oscK_mul, neg_add_cancel, oscK_zero, one_mul]
  rw [Fn.sub_apply, Fn.sub_apply, Fn.sub_apply, Fn.sub_apply, e,
    sub_sub_sub_cancel_right]

/-- Suppose tails are rapid on rays away from the outgoing cap.
Then they have a representation of order one in the blended phase. -/
theorem rephase (hl : TailWave k l B)
    (hc : Cone Z) (hs : 0 < s) (h : Agrees k (-k) p Z s)
    (hp : Bl n p) (hr : FlipRep (fun x ↦ φ x.2) p)
    (hz : ∀ x ∈ Z, r x = 1 → RightFlat (fun t ↦ l (sc t⁻¹ x))) :
    ∃ g, FlipRep (modulate φ (-k) l) g ∧ Bl 1 g ∧
      ∀ x, r x = 1 →
        Tendsto (fun t : ℝ ↦ t⁻¹ • modulate φ (-k) l (sc t⁻¹ x))
          (𝓝[>] 0) (𝓝 (B (0,x))) := by
  obtain ⟨f,rf,hf,ef⟩ := hl.represent
  let g := osc (-k) p (osc (-k) (rp (-1)) f)
  have rg : FlipRep (modulate φ (-k) l) g := rf.osc hr _
  have hd : Rapid (g-f) := rapid_compare hc hs h hp hf
    (fun x hx h1 ↦ (rf.rayFlat h1).mpr (hz x hx h1))
  refine ⟨g,rg, by simpa using (hd 1).add hf, fun x hx ↦ ?_⟩
  have hb : Tendsto (fun t ↦ B (t,x)) (𝓝[>] 0) (𝓝 (B (0,x))) :=
    (hl.chart.continuous.tendsto (0,x)).comp (rt.prodMk_nhds tendsto_const_nhds)
  have hlim := ((((hd 2).rate (.of_unit hx)).shift (-1)).limit (by decide)).add hb
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [rg.ray hx ht, zpow_neg, zpow_one, Fn.sub_apply, ef x hx t ht,
    smul_sub, inv_smul_smul₀ ht.ne', sub_add_cancel]

end TailWave

/-! ## Loads with asymptotics -/

lemma log_limit (d : ℕ) : Tendsto (fun s ↦ Real.log s ^ d * s) (𝓝[>] 0) (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)).const_mul ((-1)^d)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  dsimp
  rw [neg_neg, Real.exp_log hs, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul]

lemma Series.limit (hf : Series Z 2 d f) (hx : r x = 1) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • f (sc t x)) (𝓝[>] 0) (𝓝 0) := by
  induction d generalizing f with
  | zero =>
    simp only [series_zero.mp hf, Fn.zero_apply, smul_zero]
    exact tendsto_const_nhds
  | succ d ih =>
    obtain ⟨a,ha,h⟩ := series_succ.mp hf
    obtain ⟨b,cb,hb⟩ := ha.bl
    have ho := Off.of_unit hx
    have ht := (ih h).add ((log_limit d).smul
      ((cb (0,x) ho).continuousAt.tendsto.comp (rt.prodMk_nhds tendsto_const_nhds)))
    rw [zero_smul, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [Function.comp_apply]
    rw [Fn.sub_apply, lp_apply, logR_apply, r_sc ht, hx, mul_one, hb _ ht x ho,
      smul_sub, smul_comm t⁻¹, zpow_ofNat, sq, mul_smul, inv_smul_smul₀ ht.ne',
      smul_smul, sub_add_cancel]

/-- Input with an expansion. Rather than specify particular coefficients,
we give the ability to form log-polynomial representatives (modulo rapid
errors) retaining directional support. -/
def Asym (n : ℤ) (d : ℕ) (f : Fn E) : Prop :=
  ∀ Z : Set X, Cone Z → (∀ x ∈ Z, r x = 1 → RayFlat f x) →
    ∃ g, Series Z n (d+1) g ∧ Rapid (f-g)

def Expand (n : ℤ) (d : ℕ) (f : Fn E) : Prop :=
  Series ∅ n (d+1) f

lemma Series.mono {Y} (hf : Series Z n d f) (hle : m ≤ n) (hy : Y ⊆ Z) :
    Series Y m d f := by
  induction d generalizing f with
  | zero => rw [series_zero.mp hf]; exact .zero
  | succ d ih =>
    obtain ⟨a,ha,h⟩ := series_succ.mp hf
    exact series_succ.mpr ⟨a,⟨ha.bl.mono hle,fun x hx ↦ ha.zeroOn x (hy hx)⟩,ih h⟩

lemma Series.expand (hf : Series Z n (d+1) f) : Expand n d f :=
  hf.mono le_rfl (empty_subset _)

lemma Bl.expand (hf : Bl n f) (d : ℕ) : Expand n d f := by
  have hf' : BlZ ∅ n f := ⟨hf,fun _ hx ↦ hx.elim⟩
  exact (Series.monomial hf' 0).longer (by omega)

lemma Expand.add (hf : Expand n d f) (hg : Expand n d g) :
    Expand n d (f+g) := Series.add hf hg

/-- Solver used at the outer face. -/
theorem Asym.solve [FiniteDimensional ℝ E] [HelmKernel] {A : Op E E}
    (hf : Asym (-2) d f) (hz : Tube Z) (h : Regular Z (-1) (A - lap))
    (hr : ∀ x ∈ Z, r x = 1 → RayFlat f x) :
    ∃ g, Expand 0 (d+1) g ∧ Rapid (A g - f) ∧ Vanish Z g := by
  obtain ⟨a,ha,ra⟩ := hf Z hz.cone hr
  have ha' : Series Z (0 + -2) (d+1) a := by rw [zero_add]; exact ha
  obtain ⟨g,hg,rg⟩ := (invert_poisson hz (n := 0) le_rfl h).solve
    (regular_poisson hz h).good ha'
  refine ⟨g,hg.expand,?_,hg.zeroOn⟩
  simpa using (ra.add rg).neg

def Input (d : ℕ) (u : X → E) := ∃ f, FlipRep u f ∧ Asym 3 d f
def Output (d : ℕ) (u : X → E) := ∃ f, FlipRep u f ∧ Expand 1 d f

lemma Output.push (hu : Output d u) (B : E →L[ℝ] F) :
    Output d (fun x ↦ B (u x)) := by
  obtain ⟨f,hr,hf⟩ := hu
  have h := (good_push B).series hf
  rw [add_zero] at h
  exact ⟨_,hr.push B,h⟩

def Silent (u : X → E) : Set X := {x | slice u x.1 = 0}

omit [NormedSpace ℝ E] in
lemma tube_silent : Tube (Silent u) := fun _ hx _ ↦ hx

lemma FlipRep.flat_silent (hu : FlipRep u f) (hz : x ∈ Silent u) (hx : r x = 1) :
    RayFlat f x := by
  refine (hu.rayFlat hx).mpr fun j ↦ IsBigO.of_bound 0 (Eventually.of_forall fun t ↦ ?_)
  change ‖slice u x.1 (t⁻¹ • x.2)‖ ≤ _
  rw [show slice u x.1 = 0 from hz, Pi.zero_apply, norm_zero, zero_mul]

/-- Parametric Poisson solve with sharp polar order at infinity. -/
theorem mean [HelmKernel] {u : X → ℂ} (hu : Input d u) :
    ∃ v, Output (d+1) v ∧ (∀ t, lap3 (slice v t) = slice u t) ∧
      (∀ t, slice u t = 0 → slice v t = 0) := by
  obtain ⟨f,rf,hf⟩ := hu
  obtain ⟨a,ha,hra⟩ := hf (Silent u) tube_silent.cone (fun _ ↦ rf.flat_silent)
  obtain ⟨g,hg,h,hs⟩ := cap_mean tube_silent zero_lt_one ha 0
  have hp : FlipRep (fun x ↦ (0 : V 3 → ℝ) x.2) 0 :=
    ⟨contDiff_const, fun _ _ ↦ rfl⟩
  have rg := hs.rep zero_lt_one
  obtain ⟨l,B,hl,he,hz⟩ := (h.of_rapid (n := 0) .zero hra).finish (φ := 0) hp rf rg
  obtain ⟨b,rb,hb⟩ := hl.mean
  refine ⟨_, ⟨_,rg.add rb,hg.expand.add (hb.expand _)⟩, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · specialize he t
    rw [helm_mean, ph_mean, ph_mean] at he
    exact he
  · have ez := rg.zero_slice t fun _ _ ↦ hg.zeroOn _ ht
    change slice (pull g) t + slice l t = 0
    rw [hz t ht ez, ez, add_zero]

/-- Real version, using complexification of the input. -/
theorem mean_real [HelmKernel] {u : X → ℝ} (hu : Input d (fun x ↦ (u x : ℂ))) :
    ∃ v, Output (d+1) v ∧ (∀ t, lap3 (slice v t) = slice u t) ∧
      (∀ t, slice u t = 0 → slice v t = 0) := by
  obtain ⟨v,hv,he,hz⟩ := mean hu
  refine ⟨_, hv.push Complex.reCLM, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨_,rg,_⟩ := hv
    change lap3 (fun y ↦ Complex.reCLM (slice v t y)) = _
    rw [lap_push_eq (cd_slice rg.smooth t), he]
    rfl
  · have h : slice v t = 0 := hz t (funext fun y ↦ by
      change ((slice u t y : ℝ) : ℂ) = 0
      rw [ht, Pi.zero_apply, Complex.ofReal_zero])
    funext y
    change Complex.reCLM (slice v t y) = 0
    rw [h, Pi.zero_apply, map_zero]

/-! ## Two caps, one phase -/

def height (x : X) : ℝ := (ang x).2 2

lemma cd_height (hx : Off x) : ContDiffAt ℝ ∞ height x :=
  contDiffAt_pi.mp hx.cdang.snd _

lemma height_sc (hs : 0 < s) (x : X) : height (sc s x) = height x := by
  rw [height, ang_sc hs]; rfl

lemma height_unit (hx : r x = 1) : height x = x.2 2 := by
  rw [height, ang, hx, inv_one, sc_one]

structure Zone (Z : Set X) : Prop where
  cone : Cone Z
  tangent : ∀ v, Tangent Z (0,v)

lemma Tube.zone (hz : Tube Z) : Zone Z := ⟨hz.cone, hz.spatial⟩

lemma Zone.union {Y} (hz : Zone Z) (hy : Zone Y) : Zone (Z ∪ Y) := by
  constructor
  · intro x hx t ht
    rcases hx with hx|hx
    · exact .inl (hz.cone x hx t ht)
    · exact .inr (hy.cone x hx t ht)
  · intro v x hx ho
    rcases hx with hx|hx
    · exact (hz.tangent v x hx ho).mono fun _ ↦ Or.inl
    · exact (hy.tangent v x hx ho).mono fun _ ↦ Or.inr

lemma Zone.belt (P : T → ℝ → Prop) (ho : ∀ t z, P t z → ∀ᶠ w in 𝓝 z, P t w) :
    Zone {x | P x.1 (height x)} := by
  constructor
  · intro x hx t ht
    change P x.1 (height _)
    rw [height_sc ht]
    exact hx
  · intro v x hx hx'
    have h : Tendsto (fun s : ℝ ↦ x + s • (0,v)) (𝓝 0) (𝓝 x) := by
      have c : Continuous (fun s : ℝ ↦ x + s • (0,v)) :=
        continuous_const.add (continuous_id'.smul continuous_const)
      simpa only [zero_smul, add_zero] using c.tendsto 0
    filter_upwards [((cd_height hx').continuousAt.tendsto.comp h).eventually (ho _ _ hx)]
      with s hs
    simpa using hs

def offNorth (δ : ℝ) := {x | height x < 1 - δ}
def offSouth (δ : ℝ) := {x | -(1 - δ) < height x}

variable {δ : ℝ}

lemma zoneNorth : Zone (offNorth δ) :=
  Zone.belt (fun _ z ↦ z < 1 - δ) fun _ _ hz ↦ gt_mem_nhds hz

lemma zoneSouth : Zone (offSouth δ) :=
  Zone.belt (fun _ z ↦ -(1 - δ) < z) fun _ _ hz ↦ lt_mem_nhds hz

structure Caps (k : ℤ) (φ : V 3 → ℝ) (p : Fn ℝ) (δ s : ℝ) : Prop where
  rep : FlipRep (fun x ↦ φ x.2) p
  bl : Bl (-1) p
  pos : 0 < δ
  small : δ ≤ 1/2
  radius : 0 < s
  north : Agrees k (-k) p (offNorth δ) s
  south : Agrees k k p (offSouth δ) s

lemma caps (k : ℤ) (hφ : BlendPhase φ) : ∃ p δ s, Caps k φ p δ s := by
  obtain ⟨p,hp⟩ := rep_of_smooth (u := fun x ↦ φ x.2) (hφ.smooth.comp contDiff_snd)
  obtain ⟨R,hR,he,ε,hε,h⟩ := hφ.far
  let δ := min (ε/2) (1/2)
  have hs := inv_pos.mpr hR
  have hd : δ < ε := (min_le_left ..).trans_lt (half_lt_self hε)
  have e : ∀ x, Off x → r x < R⁻¹ →
      p x = (r x)⁻¹ * (R⁻¹ * φ (R • (ang x).2)) := by
    intro x hx hr
    have e' : flip x = sc (r x)⁻¹ (ang x) := by
      rw [flip, ang, sc_sc, sq, mul_inv]
    rw [← hp.eq _ hx, e']
    exact (he _ hx.unit _ ((lt_inv_comm₀ hR hx.pos).mpr hr).le).trans
      (by rw [div_eq_mul_inv, mul_assoc])
  refine ⟨p,δ,_,hp,?_,lt_min (half_pos hε) (by norm_num), min_le_right .., hs,
    ⟨.inr (by simp),?_⟩, ⟨.inl rfl,?_⟩⟩
  · obtain ⟨g,hg,eg⟩ := mk_radial (-1) (a := fun z ↦ R⁻¹ * φ (R • z.2.2)) fun _ _ ↦
      contDiffAt_const.mul ((hφ.smooth.comp (f := fun z : Cyl ↦ R • z.2.2)
        (contDiff_snd.snd.const_smul R)).contDiffAt)
    have hr : Rapid (p-g) := .cut hs fun x hx hx' ↦ by
      rw [Fn.sub_apply, e x hx hx', eg x hx, zpow_neg, zpow_one, smul_eq_mul, sub_self]
    simpa using (hr _).add hg
  · intro x hx hr hz
    have hn : 1 - ε < height x := (sub_lt_sub_left hd 1).trans_le (le_of_not_gt hz)
    rw [e x hx hr, (h _ hx.unit).1 hn, mul_neg, inv_mul_cancel₀ hR.ne', mul_neg_one, oscK_neg]
  · intro x hx hr hz
    have hn : height x < -1 + ε :=
      (show height x ≤ -(1 - δ) from le_of_not_gt hz).trans_lt (by linarith only [hd])
    rw [e x hx hr, (h _ hx.unit).2 hn, inv_mul_cancel₀ hR.ne', mul_one]

lemma Series.window (hf : Series Z n d f) {w : Fn ℝ} (hw : Bl 0 w) {Y : Set X}
    (hz : ∀ x ∈ Y, Off x → x ∉ Z → w x = 0) :
    Series (Z ∪ Y) n d (times w f) := by
  induction d generalizing f with
  | zero => rw [series_zero.mp hf, map_zero]; exact .zero
  | succ d ih =>
    obtain ⟨a,ha,h⟩ := series_succ.mp hf
    have hb : BlZ (Z ∪ Y) n (times w a) := by
      refine ⟨(hw.times ha.bl).mono (by omega), fun x hx ↦ ?_⟩
      by_cases hx' : x ∈ Z
      · exact (ha.times hw).zeroOn _ hx'
      by_cases ho : Off x
      · rw [times_apply, hz x (hx.resolve_left hx') ho hx', zero_smul]
      · exact Fn.axis _ ho
    have e : times w (lp d a) = lp d (times w a) := Fn.ext fun _ _ ↦ by
      rw [times_apply, lp_apply, lp_apply, times_apply, smul_comm]
    exact series_succ.mpr ⟨_, hb, by rw [← e, ← map_sub]; exact ih h⟩

private lemma split_caps (hf : Series Z n d f) (hd : δ ≤ 1/2)
    (hz : offNorth δ ∩ offSouth δ ⊆ Z) :
    ∃ a b, Series (Z ∪ offNorth δ) n d a ∧ Series (Z ∪ offSouth δ) n d b ∧ f = a + b := by
  let w := field (fun x ↦ mask (height x + 1/2)) fun x hx ↦
    cd_mask.contDiffAt.comp x ((cd_height hx).add contDiffAt_const)
  have ew : ∀ x, Off x → w x = mask (height x + 1/2) := fun _ hx ↦ field_apply hx
  have hw : Hom 0 w := fun _ ht _ hx ↦ by
    rw [ew _ (hx.sc ht), ew _ hx, zpow_zero, one_smul, height_sc ht]
  refine ⟨_,_,hf.window hw.bl ?_,hf.window ((hom_rp (n := 0)).bl.sub hw.bl) ?_,?_⟩
  · intro x hx ho hx'
    have he : height x ≤ -(1 - δ) := le_of_not_gt (fun h ↦ hx' (hz ⟨hx,h⟩))
    rw [ew x ho, mask_small (by linarith only [he,hd])]
  · intro x hx ho hx'
    have he : 1 - δ ≤ height x := le_of_not_gt (fun h ↦ hx' (hz ⟨h,hx⟩))
    rw [Fn.sub_apply, rp_apply ho, zpow_zero, ew x ho,
      mask_large (by linarith only [he,hd]), sub_self]
  · exact Fn.ext fun _ hx ↦ by
      rw [Fn.add_apply, times_apply, times_apply, Fn.sub_apply, ← add_smul, add_sub_cancel,
        rp_apply hx, zpow_zero, one_smul]

lemma Agrees.union_left {l : ℤ} (h : Agrees k l p Z s) (Y) :
    Agrees k l p (Y ∪ Z) s :=
  ⟨h.sign, fun x hx hr hz ↦ h.eq x hx hr (fun h ↦ hz (.inr h))⟩

lemma Caps.solve (hc : Caps k φ p δ s) {f : Fn ℂ}
    (hf : Asym 3 d f) (hk : k ≠ 0) (hz : Zone Z) (hz' : offNorth δ ∩ offSouth δ ⊆ Z)
    (hr : ∀ x ∈ Z, r x = 1 → RayFlat f x) :
    ∃ u, Series Z 2 (d+1+1) u ∧ Matches k p f u ∧ Short s u := by
  obtain ⟨a,ha,ra⟩ := hf _ hz.cone hr
  obtain ⟨b,c,hb,hc',rfl⟩ := split_caps ha hc.small hz'
  have hn := hz.union (zoneNorth (δ := δ))
  have hs := hz.union (zoneSouth (δ := δ))
  obtain ⟨v,hv,mv,sv⟩ := cap_solve hn.cone hn.tangent hc.radius hb hk (hc.north.union_left Z)
  obtain ⟨w,hw,mw,sw⟩ := cap_solve hs.cone hs.tangent hc.radius hc' hk (hc.south.union_left Z)
  exact ⟨v+w, (hv.mono le_rfl subset_union_left).add (hw.mono le_rfl subset_union_left),
    (mv.add mw).of_rapid hc.bl ra, sv.add sw⟩

def dark (u : X → ℂ) : Set X :=
  Silent u ∪ {x | ∃ ε, RapidOff ε (slice u x.1) ∧ |height x| < 1 - ε}

lemma zone_dark {u : X → ℂ} : Zone (dark u) := by
  refine tube_silent.zone.union (Zone.belt (fun t z ↦
    ∃ ε, RapidOff ε (slice u t) ∧ |z| < 1 - ε) ?_)
  rintro t z ⟨ε,h,hz⟩
  exact (continuous_abs.continuousAt.eventually (gt_mem_nhds hz)).mono
    fun _ hy ↦ ⟨ε,h,hy⟩

lemma FlipRep.flat_dark {u : X → ℂ} {f : Fn ℂ} (hu : FlipRep u f)
    (hz : x ∈ dark u) (hx : r x = 1) : RayFlat f x := by
  rcases hz with h|⟨_,h,h'⟩
  · exact hu.flat_silent h hx
  · exact (hu.rayFlat hx).mpr (h x.2 hx (by rwa [← height_unit hx]))

/-- A far-field parametrix plus an outgoing contribution. Only the
former is represented in the blended phase at this stage. -/
structure Tentative (k : ℤ) (φ : V 3 → ℝ) (d : ℕ) (u v l : X → ℂ)
    (B : Cyl → ℂ) : Prop where
  parametrix : ∃ g, FlipRep v g ∧ Expand 2 (d+1) g
  tail : TailWave k l B
  eq (t : T) : helm k (ph φ k (slice v t) + slice l t) = ph φ k (slice u t)
  silent (t : T) : slice u t = 0 → slice v t = 0 ∧ slice l t = 0
  rapid (t : T) (ε : ℝ) : RapidOff ε (slice u t) → RapidOff ε (slice v t)

theorem Caps.tentative [HelmKernel] (hc : Caps k φ p δ s) (hk : k ≠ 0)
    {u : X → ℂ} (hu : Input d u) (hr : ∀ t, RapidOff δ (slice u t)) :
    ∃ v l B, Tentative k φ d u v l B := by
  obtain ⟨f,rf,hf⟩ := hu
  have hz : offNorth δ ∩ offSouth δ ⊆ dark u :=
    fun x hx ↦ .inr ⟨_,hr x.1,abs_lt.mpr ⟨hx.2,hx.1⟩⟩
  obtain ⟨g,hg,mg,sg⟩ := hc.solve hf hk zone_dark hz (fun _ ↦ rf.flat_dark)
  have rg := sg.rep hc.radius
  obtain ⟨l,B,hl,he,h0⟩ := mg.finish hc.rep rf rg
  refine ⟨_,l,B,⟨_,rg,hg.expand⟩,hl,he,fun t ht ↦ ?_,fun t ε hr y hy hy' ↦ ?_⟩
  · have h := rg.zero_slice t (fun _ _ ↦ hg.zeroOn _ (.inl ht))
    exact ⟨h,h0 t ht h⟩
  · have hx : r (t,y) = 1 := hy
    have hz : (t,y) ∈ dark u := .inr ⟨ε,hr,by rw [height_unit hx]; exact hy'⟩
    exact (rg.rayFlat hx).mp (hg.zeroOn.rate zone_dark.cone hz)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Solve

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer.Point
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.LightTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.SolverBelt

/-!
# Compact solver meridian estimate

ADS `ttorus` §6, “The mean equation”; also `tglide`, “Linear response
to an interior source”. This completes the implementation of
`Mer.Theory`. Using conjugation tailored to remove first-order
terms, we may approximate a response (even a change of response)
to a concentrated source by solving a Poisson equation in two
dimensions with appropriately modified source.

We use stability of the nonlinear solver. The approximation
is cut off and fed in as a compact edit of the metric. This is
a genuine solve for modified inputs, and the cancellations in this
module give the necessary residual bound.

We implement the `Socket` coefficients using the frozen first-order term and calculate the effect of the resulting
conjugation on the reduced equations. To ensure automatic preservation
of symmetry and reversal in approximation schemes, we project the
coefficients. Rather than explicitly identify the first-order term at
the origin we average in a way that preserves the estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer

set_option autoImplicit false

noncomputable section

open scoped KArith

open scoped Matrix
open ZoomCalc hiding thin
open AxK T Filter
open Cal (D)
open T.Atlas.Geometry

variable [Request] [Design] [Block]

@[expose] public section

namespace Conjugation
open Point PatchCalc

abbrev M := Point.M

/-! ## Reversal -/

def signs : I → K := vec4 (-1) (-1) 1 (-1)
def sign : Fin 2 → K := vec2 1 (-1)

lemma switch_entry (v : M) (i j) :
    switch v i j = signs i * v i j * signs j := by
  rw [switch, flipMat, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

lemma sign_mul (i) : sign i * sign i = 1 := by
  fin_cases i <;> simp [sign]

lemma signs_mul (i) : signs i * signs i = 1 := by
  fin_cases i <;> simp [signs]

lemma sign_price (i) : Price 0 (sign i) := by
  fin_cases i
  · exact .one
  · exact Price.one.neg

lemma swap_entry (x : KV 2) (i) : swap x i = sign i * x i := by
  fin_cases i <;> simp [swap, sign]

lemma switch_twice (v : M) : switch (switch v) = v := by
  unfold switch
  rw [← mul_assoc, ← mul_assoc, flips, one_mul, mul_assoc, flips, mul_one]

lemma switch_add (u v : M) : switch (u+v) = switch u + switch v := by
  simp only [switch, mul_add, add_mul]

lemma switch_sub (u v : M) : switch (u-v) = switch u - switch v := by
  simp only [switch, mul_sub, sub_mul]

lemma switch_smul (s : K) (v : M) : switch (s • v) = s • switch v := by
  simp only [switch, mul_smul_comm, smul_mul_assoc]

lemma switch_mul (u v : M) : switch (u*v) = switch u * switch v := by
  symm
  unfold switch
  rw [← mul_assoc, ← mul_assoc, mul_assoc (flipMat * u) flipMat, flips,
    mul_one, mul_assoc flipMat u v]

lemma switch_inv (v : M) : (switch v)⁻¹ = switch v⁻¹ := by
  rw [switch, Matrix.mul_inv_rev, Matrix.mul_inv_rev, flip_inv, ← mul_assoc, switch]

lemma switch_det (v : M) : (switch v).det = v.det := by
  rw [switch, Matrix.det_mul, Matrix.det_mul, flip_det]; simp

lemma switch_transpose (v : M) : (switch v)ᵀ = switch vᵀ := by
  rw [switch, Matrix.transpose_mul, Matrix.transpose_mul, flip_t, ← mul_assoc, switch]

variable {p q : ℝ} {x : KV 2}

lemma switch_price {v : M} (h : Price p v) : Price p (switch v) := by
  have hs (i) : Price 0 (signs i) := by
    fin_cases i <;> first | exact .one | exact Price.one.neg
  intro i j
  rw [switch_entry]
  exact (((hs i).mul (h.entry i j)).mul (hs j)).mono (by karith)

lemma switch_pair (u v : M) : EE.pair (switch u) (switch v) = EE.pair u v := by
  unfold EE.pair
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [switch_entry, switch_entry, mul_mul_mul_comm, signs_mul, mul_one, mul_mul_mul_comm,
    signs_mul, one_mul]

def revMap : M →ₗ[K] M where
  toFun := switch
  map_add' := switch_add
  map_smul' := switch_smul

section
variable [Atlas.Geometry] [KerrK.Theory]

lemma rhs_symm (hx : x ∈ thin) {v : M} (h : v.IsSymm) : (toRhs x v).IsSymm := by
  have m := (base_metric hx).isSymm
  rw [rhs_recipe, EE.rev]
  exact ((EE.raise_isSymm m h).sub (m.smul _)).smul _

variable [AxK.Theory]

lemma base_swap (hx : x ∈ thin) : (base (swap x)).1 = switch (base x).1 := by
  change Atlas.metric _ = switch (Atlas.metric _)
  rw [← pull_ref hx, ← pull_ref (swap_thin hx)]
  have h := G.get_flip (g := refG) (fun _ hy =>
    (KerrK.rev_bl (outer (tube_rad hy))).trans (equiv_G.rev_act _).symm) hx
  exact h.trans (equiv_G.flip_act _)

lemma rhs_rev (hx : x ∈ thin) (v : M) : toRhs (swap x) (switch v) = switch (toRhs x v) := by
  have e : Atlas.factor (swap x) = Atlas.factor x := by
    rw [← factor_entry, ← factor_entry, base_swap hx, switch_entry]
    simp [signs]
  simp only [rhs_recipe, base_swap hx, switch_det, switch_inv, e, EE.rev, EE.raise,
    switch_smul, switch_sub, ← switch_mul, switch_pair]

end

def mean (u v : M) : M := (EE.half : K) • (u + v)
def sym (u : M) : M := mean u uᵀ

lemma mean_price {u v} (h : Price p u) (g : Price p v) : Price p (mean u v) :=
  (half_price.smul (h.add g)).mono (by karith)

lemma mean_add (a b c d) : mean (a+c) (b+d) = mean a b + mean c d := by
  rw [mean, add_add_add_comm, smul_add]; rfl

lemma mean_smul (s : K) (a b) : mean (s • a) (s • b) = s • mean a b := by
  rw [mean, ← smul_add, smul_comm]; rfl

lemma mean_self (a) : mean a a = a := by
  rw [mean, ← two_smul K, smul_smul, half_eq, inv_mul_cancel₀ two_ne_zero, one_smul]

lemma sym_symm (u) : (sym u).IsSymm := by
  simp [Matrix.IsSymm, sym, mean, add_comm]

lemma sym_switch (u) : sym (switch u) = switch (sym u) := by
  rw [sym, switch_transpose, mean, ← switch_add, ← switch_smul, sym, mean]

/-- Reversal action on the meridian gradient data. -/
def twirl (d : Grad₂) : Grad₂ := fun i => sign i • switch (d i)

lemma twirl_twice (d) : twirl (twirl d) = d := by
  funext i
  simp only [twirl, switch_smul, switch_twice, smul_smul, sign_mul, one_smul]

/-- The operator B applied to the meridian gradient data. -/
def drift (d : Grad₂) : M :=
  sym (mean (first (pad d)) (switch (first (pad (twirl d)))))

lemma drift_twirl (d) : drift (twirl d) = switch (drift d) := by
  rw [drift, drift, twirl_twice, ← sym_switch, mean, mean, switch_smul, switch_add,
    switch_twice, add_comm]

lemma pad_add (d e) : pad (d+e) = pad d + pad e :=
  ext4 (zero_add _).symm (zero_add _).symm rfl rfl

lemma pad_smul (s : K) (d) : pad (s • d) = s • pad d :=
  ext4 (smul_zero s : s • (0:M) = _).symm (smul_zero s : s • (0:M) = _).symm rfl rfl

lemma pad_price {d} (h : Price p d) : Price p (pad d) := by
  intro i; fin_cases i
  · exact Price.zero
  · exact Price.zero
  · exact h.apply 0
  · exact h.apply 1

section
variable [Atlas.Geometry] [KerrK.Theory] [ArcTheory]

lemma drift_add (d e) : drift (d+e) = drift d + drift e := by
  have h : twirl (d+e) = twirl d + twirl e := by
    funext i
    simp only [twirl, Pi.add_apply, switch_add, smul_add]
  simp only [drift, h, pad_add, first_add, switch_add, mean_add, sym, Matrix.transpose_add]

lemma drift_smul (s : K) (d) : drift (s • d) = s • drift d := by
  have h : twirl (s • d) = s • twirl d := by
    funext i
    simp only [twirl, Pi.smul_apply, switch_smul]
    exact smul_comm _ _ _
  simp only [drift, h, pad_smul, first_smul, switch_smul, mean_smul, sym, Matrix.transpose_smul]

def driftMap : Grad₂ →ₗ[K] M where
  toFun := drift
  map_add' := drift_add
  map_smul' := drift_smul

lemma drift_price {d} (h : Price p d) : Price p (drift d) := by
  have s : Price p (twirl d) :=
    fun i => ((sign_price i).smul (switch_price (h.apply i))).mono (by karith)
  have r := mean_price (first_price (pad_price h)) (switch_price (first_price (pad_price s)))
  exact mean_price r r.transposeZ

end

/-! ## Coefficients -/

def basis (i : Fin 2) (j k : Fin 4) : Grad₂ :=
  Pi.single i (Matrix.single j k 1)

@[instance_reducible]
def socket : Socket where
  coeff := fun i j k => drift (basis i j k)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Mer.Conjugation.socket

attribute [local instance] socket

lemma single_price (i : Fin 2) {v : M} (h : Price p v) : Price p (Pi.single i v : Grad₂) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact h
  · exact Price.zero

lemma single_basis (i : Fin 2) (v : M) :
    Pi.single i v = ∑ j, ∑ k, (v j k) • basis i j k := by
  funext l
  simp only [basis, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  split
  · ext j k
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply]
    simp [ite_and, Finset.sum_ite_irrel]
  · simp

section
variable [Atlas.Geometry] [KerrK.Theory] [ArcTheory]

lemma coeff_price : Price 0 coeff := by
  intro i j k
  refine drift_price (single_price i ?_)
  intro a b
  rw [Matrix.single_apply]
  split
  · exact .one
  · exact .zero

def beam (i : Fin 2) : M →ₗ[K] M :=
  driftMap.comp (LinearMap.single K (fun _ => M) i)

lemma beam_price (i) {v} (h : Price p v) : Price p (beam i v) :=
  drift_price (single_price i h)

lemma beam_coeff (i) (v) : beam i v = ∑ j, ∑ k, (v j k) • coeff i j k := by
  change driftMap (Pi.single i v) = _
  rw [single_basis]
  simp only [map_sum, map_smul]
  rfl

lemma drift_beams (d) : drift d = beam 0 (d 0) + beam 1 (d 1) := by
  have e : Pi.single 0 (d 0) + Pi.single 1 (d 1) = d := by
    apply ext2 <;> simp
  exact (congrArg drift e.symm).trans (drift_add ..)

lemma shear_formula (x) (v) :
    shear x v = x 0 • beam 0 v + x 1 • beam 1 v := by
  rw [shear, Fin.sum_univ_two, beam_coeff, beam_coeff]

lemma shear_eq (x) (v) : shear x v = drift (fun i => x i • v) := by
  rw [shear_formula, drift_beams, map_smul, map_smul]

lemma shear_symm (x) (v) : (shear x v).IsSymm := by
  rw [shear_eq]; exact sym_symm _

lemma shear_rev (x v) : shear (swap x) (switch v) = switch (shear x v) := by
  rw [shear_eq, shear_eq, ← drift_twirl]
  refine congrArg drift (funext fun i => ?_)
  rw [twirl, swap_entry, switch_smul, smul_smul]

lemma shear_add (x u v) : shear x (u+v) = shear x u + shear x v := by
  simp only [shear_formula, map_add, smul_add]
  exact add_add_add_comm ..

lemma shear_sub (x u v) : shear x (u-v) = shear x u - shear x v := by
  simp only [shear_formula, map_sub, smul_sub]
  rw [sub_add_sub_comm]

lemma shear_price (hx : Price p x) {v} (h : Price q v) : Price (p+q) (shear x v) := by
  rw [shear_eq]
  exact drift_price (fun i => (hx.apply i).smul h)

lemma unsqueeze (hx : High 0 x) {v} (h : Price p (v + shear x v)) : Price p v := by
  by_cases hv : v = 0
  · exact hv ▸ Price.zero
  obtain ⟨q,hq⟩ := exists_exact hv
  obtain ⟨r,r0,rp⟩ := hx
  apply hq.price.mono
  by_contra! he
  apply hq.low
  simpa using (h.high he).sub ((shear_price rp hq.price).high (by karith [r0]))

end

/-! ## Projecting the expansion -/

def swapMap : KV 2 →ₗ[K] KV 2 where
  toFun := swap
  map_add' x y := by funext i; simp only [swap_entry, Pi.add_apply, mul_add]
  map_smul' c x := by
    funext i
    simp only [swap_entry, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact mul_left_comm ..

lemma swap_hol (x) : HolAt swap x := HolAt.id.linear swapMap

lemma swap_dif (x) (i : Fin 2) : difZ swap x (Pi.single i 1) = sign i • Pi.single i 1 := by
  refine (HasDifZ.id.linear swapMap).difZ.trans ?_
  funext j
  change swap _ _ = _
  rw [swap_entry, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split
  · subst_vars; rfl
  · simp

section
variable [Atlas.Geometry] [ArcTheory]

omit [ArcTheory] in
lemma ev_thin (hx : x ∈ thin) : ∀ᶠ z in nhdsZ x, z ∈ thin :=
  (eventually_high_nhdsZ 0).mono fun _ hz => thin_open hx hz

lemma D_swap {k : ProfileM} (hk : ∀ x ∈ thin, HolAt k x) (L : M →ₗ[K] M)
    (h : ∀ x ∈ thin, k (swap x) = L (k x)) (hx : x ∈ thin) (i) :
    D i k (swap x) = sign i • L (D i k x) := by
  have s := hk _ (swap_thin hx)
  rw [← D_linear (hk _ hx), ← D_congr ((ev_thin hx).mono fun _ hz => h _ hz),
    Cal.D_zoom, Cal.D_zoom, s.difZ_comp (swap_hol _), swap_dif,
    s.difZ_dir_smul, smul_smul, sign_mul, one_smul]

lemma D_symm {k : ProfileM} (hk : ∀ x ∈ thin, HolAt k x) (hs : ∀ x ∈ thin, (k x).IsSymm)
    (i) : ∀ x ∈ thin, (D i k x).IsSymm := by
  let L := (Matrix.transposeLinearEquiv I I K K).toLinearMap
  intro x hx
  change L (D i k x) = _
  rw [← D_linear (hk _ hx)]
  exact D_congr ((ev_thin hx).mono fun _ hz => hs _ hz) _

variable {w : ℝ} {k : ProfileM}

omit [Atlas.Geometry] [ArcTheory] in
lemma patch_hol (hk : Patch w k) : ∀ x ∈ thin, HolAt k x :=
  fun _ hx => ⟨_, hk.hol _ hx⟩

lemma grad_swap (hk : Patch w k) (hx : x ∈ thin) :
    grad k (swap x) = twirl (grad k x) :=
  funext fun i => D_swap (patch_hol hk) revMap hk.rev hx i

lemma lap_swap (hk : Patch w k) (hx : x ∈ thin) :
    lap k (swap x) = switch (lap k x) := by
  have z (i) : D i (D i k) (swap x) = switch (D i (D i k) x) := by
    rw [D_swap (fun _ hy => holAt_D (patch_hol hk _ hy) i) (sign i • revMap)
      (fun _ hy => D_swap (patch_hol hk) revMap hk.rev hy i) hx i]
    rw [LinearMap.smul_apply, smul_smul, sign_mul, one_smul]; rfl
  rw [lap, lap, z, z, switch_add]

lemma lap_symm (hk : Patch w k) (hx : x ∈ thin) : (lap k x).IsSymm := by
  have h (i) : (D i (D i k) x).IsSymm :=
    D_symm (fun _ hy => holAt_D (patch_hol hk _ hy) i)
      (D_symm (patch_hol hk) hk.symm i) i _ hx
  exact (h 0).add (h 1)

end

lemma mean_error {t u v} (h : Price p (t - (2 : K) • u)) (g : Price p (t - (2 : K) • v)) :
    Price p (t - (2 : K) • mean u v) := by
  have r := mean_price h g
  rw [mean, sub_add_sub_comm, smul_sub] at r
  rwa [← mean_smul, ← mean_self t]

lemma sym_error {t u} (ht : t.IsSymm) (h : Price p (t - (2 : K) • u)) :
    Price p (t - (2 : K) • sym u) := by
  have r := h.transposeZ
  rw [Matrix.transpose_sub, Matrix.transpose_smul, ht] at r
  exact mean_error h r

section
variable [PatchTheory] [Atlas.Geometry] [KerrK.Theory] [AxK.Theory]
  [Cal.ZoomTheory] [GaugeTheory] [ElemTheory] [ArcTheory]
  {w : ℝ} {f f' s s' : KFieldM} {Λ : K} {v : KFieldV} {k : ProfileM}

/-- Projected form of the `expansion`, using reversal symmetry of the
target on the two sides of the equatorial plane. The bracket is the
RHS one would expect were the drift term literally in the PDE. -/
lemma projected
    (hw : 0 ≤ w) (hx : x ∈ thin) (d : Depth x q) (hp : 1.9*hVal ≤ p) (hc : Price 0 Λ)
    (hv : KSourceV w v) (hs : KSourceM w s) (hs' : KSourceM w s')
    (hf : KSol w Atlas.spin Λ s v f) (hf' : KSol w Atlas.spin Λ s' v f')
    (h : Close (f - refG) v)
    (he : Set.EqOn (pullG (f' - f)) k thin) (hk : Patch w k)
    (hb : ∀ y ∈ thin, Depth y q → ProfilePrice p q k y) :
    Price (fee p q)
      (toRhs x (pullS (s'-s) x) - (lap k x + (2 : K) • drift (grad k x))) := by
  have m := PatchTheory.patchS hw hs
  have m' := PatchTheory.patchS hw hs'
  rw [← sub_sub, drift]
  apply sym_error
  · rw [pullS_sub]
    exact (rhs_symm hx ((m'.symm _ hx).sub (m.symm _ hx))).sub (lap_symm hk hx)
  apply mean_error
  · rw [sub_sub]
    exact expansion hx d hp hc hv hf hf' h he (hb _ hx d)
  · have ha := swap_thin hx
    have da := swap_depth d
    have r := expansion ha da hp hc hv hf hf' h he (hb _ ha da)
    rw [lap_swap hk hx, grad_swap hk hx, pullS_sub, Pi.sub_apply, m'.rev _ hx, m.rev _ hx,
      ← switch_sub, rhs_rev hx, ← sub_sub, ← switch_sub] at r
    have r' := switch_price r
    rw [switch_sub, switch_twice, switch_smul] at r'
    rw [pullS_sub]; exact r'

end

/-! ## Unsheared metric -/

section
variable [Atlas.Geometry] [KerrK.Theory] [ArcTheory]
  {u : ProfileM}

lemma unshear_formula (u : ProfileM) : unshear u = fun x =>
    u x - (x 0 • beam 0 (u x) + x 1 • beam 1 (u x)) := by
  funext x; rw [unshear, shear_formula]

lemma unshear_hol {s} (h : Hol u s) : Hol (unshear u) s := by
  rw [unshear_formula]
  exact h.sub (((Hol.id.apply 0).smul (h.linear _)).add ((Hol.id.apply 1).smul (h.linear _)))

lemma unshear_at (h : HolAt u x) : HolAt (unshear u) x :=
  let ⟨_,d⟩ := h
  ⟨_, unshear_hol d⟩

lemma unshear_patch {w} (h : Patch w u) : Patch w (unshear u) where
  lifts := by
    rw [unshear_formula]
    exact h.lifts.sub (((LiftsOn.id.apply 0).smul (h.lifts.linear _)).add
      ((LiftsOn.id.apply 1).smul (h.lifts.linear _)))
  hol x hx := unshear_hol (h.hol x hx)
  symm x hx := (h.symm x hx).sub (shear_symm ..)
  rev x hx := by rw [unshear, unshear, h.rev x hx, shear_rev, switch_sub]

omit [Atlas.Geometry] [KerrK.Theory] in
lemma D_sub {f g : ProfileM} (h : HolAt f x) (k : HolAt g x) (i) :
    D i (fun z => f z - g z) x = D i f x - D i g x := h.difZ_sub k _

lemma D_unshear (h : HolAt u x) (i) :
    D i (unshear u) x = unshear (D i u) x - beam i (u x) := by
  have ht (j : Fin 2) : HolAt (fun z => z j • beam j (u z)) x :=
    (HolAt.id.apply j).smul (h.linear _)
  have e (j : Fin 2) : D i (fun z : KV 2 => z j) x = (Pi.single i 1 : KV 2) j :=
    (HasDifZ.id.apply j).difZ
  rw [unshear_formula, unshear_formula, D_sub h ((ht 0).add (ht 1)), D_add (ht 0) (ht 1),
    D_smul (HolAt.id.apply _) (h.linear _), D_smul (HolAt.id.apply _) (h.linear _),
    e, e, D_linear h, D_linear h]
  fin_cases i <;> simp
  · rw [add_assoc, ← sub_sub, sub_right_comm]
  · rw [add_left_comm, ← sub_sub, sub_right_comm]

lemma DD_unshear (h : HolAt u x) (i j) :
    D i (D j (unshear u)) x = unshear (D i (D j u)) x -
      beam i (D j u x) - beam j (D i u x) := by
  have e : D j (unshear u) =ᶠ[nhdsZ x] fun z => unshear (D j u) z - beam j (u z) :=
    h.eventually.mono fun _ hz => D_unshear hz _
  have k := holAt_D h j
  rw [D_congr e, D_sub (unshear_at k) (h.linear _), D_unshear k, D_linear h]

lemma lap_unshear (h : HolAt u x) :
    lap (unshear u) x = lap u x - shear x (lap u x) - (2:K) • drift (grad u x) := by
  rw [lap, DD_unshear h, DD_unshear h, lap, shear_add, drift_beams, two_smul K]
  unfold unshear grad
  abel

lemma unshear_value {a} (hx : Price 0 x) (h : Price a (u x)) :
    Price a (unshear u x) := h.sub ((shear_price hx h).mono (by karith))

lemma unshear_price (hx : Price 0 x) (h : ProfilePrice p q u x) (hq : 0 ≤ q) :
    ProfilePrice p q (unshear u) x where
  hol := unshear_at h.hol
  bound := unshear_value hx h.bound
  der i := by
    rw [D_unshear h.hol]
    exact (unshear_value hx (h.der i)).sub ((beam_price _ h.bound).mono (by karith [hq]))
  der₂ i j := by
    rw [DD_unshear h.hol]
    exact ((unshear_value hx (h.der₂ i j)).sub
      ((beam_price _ (h.der _)).mono (by karith [hq]))).sub
      ((beam_price _ (h.der _)).mono (by karith [hq]))

lemma unshear_grad (hx : Price q x) (h : ProfilePrice p q u x) :
    Price (p - 0.12*q) (grad (unshear u) x - grad u x) := by
  intro i
  rw [Pi.sub_apply, grad, grad, D_unshear h.hol, unshear, sub_right_comm, sub_right_comm _ (shear _ _),
    sub_self, zero_sub]
  exact ((shear_price hx (h.der i)).mono (by karith)).neg.sub (beam_price _ h.bound)

omit [Atlas.Geometry] [KerrK.Theory] [ArcTheory] in
lemma lap_congr {k} (e : k =ᶠ[nhdsZ x] u) : lap k x = lap u x := by
  rw [lap, lap, D_congr (D_germ e 0), D_congr (D_germ e 1)]

omit [Atlas.Geometry] [KerrK.Theory] [ArcTheory] in
lemma lap_bound (h : ProfilePrice p q u x) : Price (p - 2.12*q) (lap u x) :=
  (h.der₂ 0 0).add (h.der₂ 1 1)

/-- On a positive-valuation disc, use the projected expansion to
compare the source of an unsheared edit to the source used in
constructing it. -/
lemma local_cancel {k t s} (hx : High 0 x) (d : Price q x) (r : Rates p q)
    (hu : ProfilePrice p q u x) (e : k =ᶠ[nhdsZ x] unshear u)
    (h : Price (fee p q) (t - (lap k x + (2:K) • drift (grad k x))))
    (g : Price (fee p q) (lap u x - (s + shear x s))) :
    Price (fee p q) (t - s) := by
  have lpc : Price (fee p q) (t - (lap u x - shear x (lap u x))) := by
    have eg : grad k x = grad (unshear u) x := funext (D_congr e)
    rw [lap_congr e, lap_unshear hu.hol, eg] at h
    refine h.sub_trans ?_
    rw [sub_add, sub_right_comm, sub_self, zero_sub, neg_sub, ← smul_sub]
    have z := drift_price (unshear_grad d hu)
    change Price _ (driftMap _) at z
    rw [map_sub] at z
    exact (two_unit.price.smul z).mono (by rates r)
  have h₂ : Price (fee p q) (shear x (shear x (lap u x))) :=
    (shear_price d (shear_price d (lap_bound hu))).mono (by rates r)
  apply unsqueeze hx
  rw [shear_sub, sub_add_sub_comm]
  refine Price.sub_trans ?_ g
  have m := lpc.add ((shear_price d lpc).mono (by rates r))
  rw [shear_sub, shear_sub, sub_add_sub_comm, ← add_sub_assoc, sub_add_cancel] at m
  exact m.sub_trans (by simpa only [sub_right_comm _ (shear _ _) (lap u x),
    sub_self, zero_sub] using h₂.neg)

end

/-! ## A cutoff for the edit -/

def cutoff (c : K) (x : KV 2) :=
  K.smoothTransition (1 - (x 0 * x 0 + x 1 * x 1) * c⁻¹)

lemma cutoff_swap (c : K) (x : KV 2) : cutoff c (swap x) = cutoff c x := by
  simp [cutoff, swap]

lemma cutoff_near {c} (hc : Low 0 c) (hx : High 0 x) : cutoff c x = 1 := by
  apply K.smoothTransition.one_of_small
  rw [sub_sub_cancel]
  have h (i) : High 0 (x i * x i) := ((hx.apply i).mul (hx.apply i)).mono (by karith)
  exact (((h 0).add (h 1)).mul_price hc.inv).mono (by karith)

lemma cutoff_edge {c} (hp : 0 < c) (h : cutoff c x ≠ 0) (i) : |x i| ≤ c.sqrt := by
  have hp' : x 0 * x 0 + x 1 * x 1 ≤ c := by
    by_contra! ha
    apply h
    apply K.smoothTransition.zero_of_nonpos
    rw [sub_nonpos, ← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
    exact ha.le
  rw [← sq_le_sq₀ (abs_nonneg _) (K.sqrt_nonneg _), K.sq_sqrt hp.le, sq_abs]
  rw [sq]
  fin_cases i
  · exact (le_add_of_nonneg_right (mul_self_nonneg (x 1))).trans hp'
  · exact (le_add_of_nonneg_left (mul_self_nonneg (x 0))).trans hp'

lemma cutoff_lifts (c : K) : LiftsOn (cutoff c) thin :=
  ((LiftsOn.const _).sub ((((LiftsOn.id.apply 0).mul (LiftsOn.id.apply 0)).add
    ((LiftsOn.id.apply 1).mul (LiftsOn.id.apply 1))).mul (.const _))).smoothTransition

lemma cutoff_calm [ArcTheory] [ElemTheory] {c} (hc : Low 0 c) (h : Price 0 x) :
    Calm (cutoff c) x := by
  have f (i) : FairZ 0 x (fun z => z i * z i) :=
    (((fair_id h).apply i).mul ((fair_id h).apply i)).mono (by karith)
  have s := ((f 0).add (f 1)).mul
    (FairZ.const₀ (hc.inv.mono (show 0 ≤ _ by karith)))
  have t : FairZ 0 x (cutoff c) :=
    (FairZ.one.sub (s.mono (by karith))).smoothTransition.mono (by karith)
  exact ⟨t.hol, fun _ hy => (t.bound _ hy).mono (by karith)⟩

def AtScale (p : ℝ) (k : ProfileM) : Prop :=
  ∀ x ∈ thin, ∀ q : ℝ, Depth x q → ProfilePrice p q k x

variable {w : ℝ} {u : ProfileM} {s : KFieldM}
  [Atlas.Geometry] [KerrK.Theory] [ArcTheory]

lemma unshear_bounds (h : Input w p s u) : AtScale p (unshear u) :=
  fun x hx q d => unshear_price (Shadows.price hx)
    ⟨h.bound x hx q d, patch_hol h.reg _ hx⟩ (depth_nonneg hx d)

lemma cutoff_exists [ElemTheory] (hw : 0 ≤ w) (h : Input w p s u) :
    ∃ k : ProfileM, Patch w k ∧ Interior k ∧ AtScale p k ∧
      ∀ x, High 0 x → k =ᶠ[nhdsZ x] unshear u := by
  obtain ⟨c, hp, hs, hc⟩ := slow
  have C {x} (hx : x ∈ thin) := cutoff_calm hc.low (Shadows.price hx)
  have m := unshear_patch h.reg
  refine ⟨fun x => cutoff c x • unshear u x, ?_, ?_, ?_, ?_⟩
  · exact {
      lifts := (cutoff_lifts c).smul m.lifts
      hol x hx := ((C hx).hol.mono (disc_anti hw)).smul (m.hol x hx)
      symm x hx := (m.symm x hx).smul _
      rev x hx := by rw [switch_smul, cutoff_swap, m.rev x hx] }
  · refine ⟨_, ?_, fun x _ hne => cutoff_edge hp (fun e => hne (by simp only [e, zero_smul]))⟩
    simpa only [Real.sqrt_zero] using hs.sqrt
  · intro x hx q d
    apply (C hx).tuned₂.smul (unshear_bounds h x hx q d) <;> karith [depth_nonneg hx d]
  · intro x hx
    filter_upwards [eventually_high_nhdsZ 0] with y hy
    have hi : High 0 y := by simpa using hy.add hx
    rw [cutoff_near hc.low hi, one_smul]

end Conjugation

end

namespace Reply

open PatchCalc Point Conjugation
attribute [local instance] socket

variable {w p q : ℝ} {x : KV 2} {y : KV 4}
  {k u : ProfileM}

lemma depth_zero (hx : x ∈ thin) (n : ¬ High 0 x) : Depth x 0 :=
  ⟨Shadows.price hx, PatchCalc.h_pos.le, .inl n⟩

lemma fee_zero : fee p 0 = p := by
  rw [fee, min_eq_left (by karith [PatchCalc.h_pos]), zero_div, sub_zero]

lemma fee_le (hx : x ∈ thin) (d : Depth x q) : fee p q ≤ p := by
  have h : 0 ≤ min q (0.9*hVal) :=
    le_min (depth_nonneg hx d) (by karith [PatchCalc.h_pos])
  unfold fee; karith [h]

lemma far_bound (h : AtScale p k) (hx : x ∈ thin) (n : ¬ High 0 x) :
    Tuned₂ p p p k x := by
  simpa only [ProfilePrice, mul_zero, sub_zero] using h _ hx _ (depth_zero hx n)

def cost : ℝ := 0.2 * hVal

lemma cost_pos : 0 < cost := by unfold cost; karith [PatchCalc.h_pos]

lemma meets (h : ProfilePrice p q k x) (r : Rates p q) :
    Two cost cost (fee cost q) k x := by
  have e : fee cost q = fee p q + (cost - p) := by unfold fee; karith
  rw [e]
  unfold cost
  exact {
    bound := h.bound.mono (by rates r)
    der i := (h.der i).mono (by rates r)
    der₂ i j := (h.der₂ i j).mono (by rates r) }

lemma belt_germ [AxK.Theory] (hy : y ∈ kBelt) : ∀ᶠ z in nhdsZ y, z ∈ kBelt :=
  (eventually_high_nhdsZ 0).mono fun _ h => kBelt_disc hy h

lemma inject_off [Atlas.Geometry] (hy : y ∉ tube) :
    injectG k =ᶠ[nhdsZ y] 0 :=
  (eventually_high_nhdsZ 0).mono fun _ h => Set.indicator_of_notMem (tube_disjoint hy h) _

lemma ten_unique {r} (h : ExactPrice (10*p) (r : K)) (g : ExactPrice (10*q) r) : p = q := by
  karith [h.price.le g.low, g.price.le h.low]

lemma kx {f : KFieldM}
    (h : ∀ y ∈ kBelt, ∃ q : ℝ, ExactPrice (10*q) (radius10 hZ y) ∧ Two p p (p-q/2) f y) :
    KX hZ p f where
  bound y hy := let ⟨_,_,t⟩ := h y hy; t.bound
  der i := {
    bound y hy := let ⟨_,_,t⟩ := h y hy; t.der i
    der j y hy _ r := let ⟨_,s,t⟩ := h y hy; ten_unique s r ▸ t.der₂ j i }

lemma two {f : KFieldM} (h : KX hZ p f) (hy : y ∈ kBelt)
    (r : ExactPrice (10*q) (radius10 hZ y)) :
    Two p p (p-q/2) f y where
  bound := h.bound _ hy
  der i := (h.der i).bound _ hy
  der₂ i j := (h.der j).der i _ hy _ r

/-! ## Budget of the edit -/

section
variable [PatchTheory] [Atlas.Geometry]

omit [Atlas.Geometry] in
lemma far_radius (hy : y ∈ kBelt) (n : y ∉ cone) :
    ExactPrice (10 * (0:ℝ)) (radius10 hZ y) := by
  simpa only [mul_zero] using PatchTheory.away hy n

lemma inject_two (h : KSourceM w (injectG k)) (hy : y ∈ tube) (hp : q ≤ p)
    (hq : Two p p q k (project y)) :
    Two p p q (injectG k) y := by
  apply (PatchTheory.codecG.two (fun y _ => h.toric y) (fun y _ => ⟨_, h.hol y⟩) hy le_rfl hp).mp
  exact hq.congr ((ev_thin (project_maps hy)).mono fun _ hx => (PatchTheory.codecG.round k hx).symm)

lemma budget (h : KSourceM w (injectG k)) (hp : 1.9*hVal ≤ p) (hb : AtScale p k) :
    KX hZ cost (injectG k) := by
  apply kx
  intro y hy
  by_cases t : y ∈ tube
  · have hx := project_maps t
    obtain ⟨q,n,d⟩ := PatchTheory.depth hx
    exact ⟨_, PatchTheory.project_depth t d, inject_two h t (fee_le hx d)
      (meets (hb _ hx _ d) ⟨n, d.2.1, hp⟩)⟩
  · exact ⟨0, far_radius hy (fun m => t (cone_tube m)),
      (Tuned₂.const Price.zero).toTwo.congr (inject_off t).symm⟩

lemma inject_far (h : KSourceM w (injectG k)) (hb : AtScale p k) (n : y ∉ cone) :
    Two p p p (injectG k) y := by
  by_cases t : y ∈ tube
  · exact inject_two h t le_rfl (far_bound hb (project_maps t)
      (fun m => n ((PatchTheory.project_cone t).mp m))).toTwo
  · exact (Tuned₂.const Price.zero).toTwo.congr (inject_off t).symm

end

/-! ## From a solver residual to final bounds -/

variable {m f f' : KFieldM}

lemma correction [ArcTheory] (hx : x ∈ thin) (d : Depth x q) (hk : AtScale p k)
    (hu : AtScale p (unshear u)) (e : ∀ z, High 0 z → k =ᶠ[nhdsZ z] unshear u) :
    Tuned₂ p p (fee p q) (k - unshear u) x := by
  by_cases s : High 0 x
  · exact (Tuned₂.const Price.zero).congr ((e _ s).mono fun _ hz => (sub_eq_zero.mpr hz).symm)
  · have hq := le_antisymm (d.1.le s) (depth_nonneg hx d)
    rw [hq, fee_zero]
    exact (far_bound hk hx s).sub (far_bound hu hx s)

section
variable [Atlas.Geometry]

lemma get_congr (e : Set.EqOn f f' kBelt) : Set.EqOn (pullG f) (pullG f') thin := by
  intro z hz
  rw [pullG, pullG, e (tube_belt (point_tube hz))]

lemma error_congr [AxK.Theory] (h : Error p f u) (e : Set.EqOn f f' kBelt) : Error p f' u where
  near x hx q d := (h.near x hx q d).congr
    ((ev_thin hx).mono fun _ hz => congrArg (· - _) (get_congr e hz))
  outer y hy n := (h.outer y hy n).congr ((belt_germ hy).mono fun _ hz => e hz)

variable [PatchTheory] [ArcTheory]

lemma readout (h : KX hZ p m) (t : ToricM m) (hol : ∀ y ∈ kBelt, HolAt m y)
    (s : KSourceM w (injectG k)) (hk : AtScale p k)
    (hu : AtScale p (unshear u)) (e : ∀ z, High 0 z → k =ᶠ[nhdsZ z] unshear u) :
    Error p (m + injectG k) u where
  near x hx q d := by
    have z := point_tube hx
    have g : Tuned₂ p p (fee p q) (pullG m) x := by
      refine ⟨?_, G.get_at hx (hol _ (tube_belt z))⟩
      rw [← project_point hx]
      exact (PatchTheory.codecG.two t (fun _ h => hol _ (tube_belt h)) z le_rfl (fee_le hx d)).mpr
        (two h (tube_belt z) (PatchTheory.project_depth z (by rwa [project_point hx])))
    refine (g.add (correction hx d hk hu e)).toTwo.congr ((ev_thin hx).mono fun a ha => ?_)
    dsimp only
    rw [Pi.sub_apply, Pi.sub_apply, ← add_sub_assoc, ← PatchTheory.codecG.round k ha]
    simp only [pullG, Pi.add_apply, mul_add, add_mul]
  outer y hy n := by
    have a : Tuned₂ p p p m y :=
      ⟨by simpa only [zero_div, sub_zero] using two h hy (far_radius hy n), hol y hy⟩
    exact (a.add ⟨inject_far s hk n, _, s.hol y⟩).toTwo

end

/-! ## Source residual -/

lemma toric_sub (h : ToricM f) (g : ToricM f') : ToricM (f-f') :=
  fun y hy => {
    time z := by rw [Pi.sub_apply, (h y hy).time z, (g y hy).time z]; rfl
    axial z := by rw [Pi.sub_apply, (h y hy).axial z, (g y hy).axial z,
      Pi.sub_apply, mul_sub, sub_mul] }

variable {Λ Λ' : K} {v v' : KFieldV} {s s' t : KFieldM}

section
variable [KerrK.Theory] [ArcTheory]

lemma source_off [GaugeTheory] [Cal.ZoomTheory] [AxK.Theory] [Atlas.Geometry]
    (hf : KSol w Atlas.spin Λ s v f) (hf' : KSol w Atlas.spin Λ s' v f')
    (hv : KSourceV w v)
    (e : Set.EqOn (f'-f) (injectG k) kBelt)
    (hy : y ∈ kBelt) (n : y ∉ tube) :
    s' y = s y := by
  have g : f' =ᶠ[nhdsZ y] f := by
    filter_upwards [belt_germ hy, inject_off (k := k) n] with z hz ez
    exact sub_eq_zero.mp ((e hz).trans ez)
  have b := KerrK.metric_bl (outer (le_trans (by norm_num) (kBelt_margin hy).1.le))
  have h : HolAt v y := ⟨_, hv.hol y⟩
  rw [← hf'.solves hy, ← hf.solves hy, density_formula (hf'.metric _ hy) b h,
    density_formula (hf.metric _ hy) b h, jet_congr g]

variable [Atlas.Geometry] [ElemTheory]

lemma source_near
    (hp : 1.9*hVal ≤ p) (hx : x ∈ thin) (d : Depth x q) (g : High 0 x)
    (b : Price (fee p q) (toRhs x (pullS t x) - (lap k x + (2:K) • drift (grad k x))))
    (h : Input w p s u)
    (e : k =ᶠ[nhdsZ x] unshear u) :
    Price (fee p q) (pullS (t-s) x) := by
  apply bound_of_rhs hx
  rw [pullS_sub, Pi.sub_apply, rhs_sub]
  exact local_cancel g d.1 ⟨depth_nonneg hx d, d.2.1, hp⟩
    ⟨h.bound _ hx _ d, patch_hol h.reg _ hx⟩ e b (h.solves _ hx _ d)

lemma source_far
    (hx : x ∈ thin) (n : ¬ High 0 x)
    (b : Price (fee p 0) (toRhs x (pullS t x) - (lap k x + (2:K) • drift (grad k x))))
    (h : AtScale p k) :
    Price p (pullS t x) := by
  have z := far_bound h hx n
  have m : Price p (lap k x + (2:K) • drift (grad k x)) :=
    ((z.der₂ 0 0).add (z.der₂ 1 1)).add
      ((two_unit.price.smul (drift_price z.der)).mono (by karith))
  apply bound_of_rhs hx
  rw [fee_zero] at b
  simpa only [sub_add_cancel] using b.add m

variable [PatchTheory] [GaugeTheory] [Cal.ZoomTheory] [AxK.Theory]

lemma residual
    (hw : 0 ≤ w) (hp : 1.9*hVal ≤ p)
    (h : Light w hZ Atlas.spin Λ s v)
    (hs' : KSourceM w s') (ht : KSourceM w t)
    (hf : KSol w Atlas.spin Λ s v f) (hf' : KSol w Atlas.spin Λ s' v f')
    (close : Close (f - refG) v)
    (i : Input w p (t-s) u)
    (reg : Patch w k) (a : AtScale p k)
    (e : ∀ z, High 0 z → k =ᶠ[nhdsZ z] unshear u)
    (edit : Set.EqOn (f'-f) (injectG k) kBelt) :
    KY hZ p (t-s') := by
  have eq := (get_congr edit).trans (PatchTheory.codecG.round k)
  have b {z} (hz : z ∈ thin) {q} (d : Depth z q) :=
    projected hw hz d hp h.cosmo.price h.sourceH h.sourceS hs' hf hf' close eq reg
      (fun _ hx => a _ hx _)
  have hs : ToricM s' := fun _ _ => hs'.toric _
  intro y hy q r
  by_cases n : y ∈ cone
  · have m := cone_tube n
    have hx := project_maps m
    have g := (PatchTheory.project_cone m).mpr n
    obtain ⟨_, _, d⟩ := PatchTheory.depth hx
    have c := source_near hp hx d g (b hx d) i (e _ g)
    rw [sub_sub_sub_cancel_right] at c
    have z := (PatchTheory.codecS.bound (toric_sub hs (fun _ _ => ht.toric _)) m).mp c
    rw [ten_unique r (PatchTheory.project_depth m d), ← neg_sub s' t]
    exact z.neg
  rw [ten_unique r (far_radius hy n), zero_div, sub_zero]
  by_cases m : y ∈ tube
  · have hx := project_maps m
    have g := mt (PatchTheory.project_cone m).mp n
    have c := source_far hx g (b hx (depth_zero hx g)) a
    have z := (PatchTheory.codecS.bound (toric_sub hs (fun _ _ => h.sourceS.toric _)) m).mp c
    rw [← sub_sub_sub_cancel_right t s' s]
    exact (i.outer _ hy n).sub z
  · rw [Pi.sub_apply, source_off hf hf' h.sourceH edit hy m]
    exact i.outer _ hy n

end

/-! ## Starting from zero inputs -/

lemma sourceM_zero : KSourceM w 0 where
  symm _ := rfl
  toric _ := ⟨fun _ => rfl, fun z => by simp⟩
  rev _ := by simp [ReversibleAt]
  lifts := .const _
  hol _ := .const _
  support := by simp

lemma sourceV_zero : KSourceV w 0 where
  time _ _ := rfl
  axial _ _ := by simp
  rev _ := by simp
  lifts := .const _
  hol _ := .const _
  support := by simp

lemma ky_one : KY1 hZ p (0:KFieldV) where
  bound _ _ := Price.zero
  der i _ _ _ _ := by rw [show (0:KFieldV) = fun _ => 0 from rfl, D_const]; exact Price.zero

lemma zero (h : LightCore w hZ Atlas.spin) : Light w hZ Atlas.spin 0 0 0 where
  toLightCore := h
  sourceS := sourceM_zero
  sourceH := sourceV_zero
  cosmo := High.zero
  highS := ⟨_, zero_lt_one, fun _ _ _ _ => Price.zero⟩
  highH := ⟨_, zero_lt_one, ky_one⟩

lemma close_zero [Atlas.Geometry] (h : Set.EqOn f refG kBelt) :
    Close (f - refG) 0 where
  metric _ hx _ _ := by
    rw [pullG_sub]
    exact (Tuned₂.const Price.zero).toTwo.congr ((ev_thin hx).mono fun _ hz =>
      (sub_eq_zero.mpr (get_congr h hz)).symm)
  gauge _ _ _ _ := by
    have e : pullH 0 = fun _ => 0 := by funext z; simp [pullH]
    rw [e]
    exact (Tuned₂.const (c := 0) Price.zero).toOne

/-! ## Conclusion -/

variable [PatchTheory] [Atlas.Geometry] [KerrK.Theory] [AxK.Theory]
  [GaugeTheory] [ArcTheory] [Cal.ZoomTheory] [ElemTheory]
  [KRespond] [LightTheory] [LightToolsTheory]

lemma approximate
    (hp : 1.9*hVal ≤ p)
    (h : Light w hZ Atlas.spin Λ s v)
    (g : Light w hZ Atlas.spin Λ' t v')
    (close : Close (kcr hZ Atlas.spin Λ s v - refG) v)
    (i : Input w p (t-s) u)
    (c : Price p (Λ'-Λ)) (b : KY1 hZ p (v'-v)) :
    Error p (kcr hZ Atlas.spin Λ' t v' - kcr hZ Atlas.spin Λ s v) u := by
  have hw := h.high.price.le h.width
  obtain ⟨k, reg, interior, a, e⟩ := cutoff_exists hw i
  have ksrc := PatchTheory.sourceG hw reg interior
  obtain ⟨s', h', _, _, eq⟩ := LightToolsTheory.update h cost_pos ksrc
    (budget ksrc hp a) h.sourceH (by rw [sub_self]; exact ky_one)
  have new := LightTheory.sol g
  have edit := LightTheory.sol h'
  have r := residual hw hp h h'.sourceS g.sourceS (LightTheory.sol h) edit close i reg a e
    (fun _ hy => by rw [Pi.sub_apply, eq hy, Pi.add_apply, add_sub_cancel_left])
  have err := readout (LightTheory.lip g h' c r b)
    (toric_sub (fun y hy => new.toric y (tube_belt hy)) (fun y hy => edit.toric y (tube_belt hy)))
    (fun y hy => ⟨_, (new.hol y hy).sub (edit.hol y hy)⟩)
    ksrc a (unshear_bounds i) e
  exact error_congr err (fun _ hy => by rw [Pi.add_apply, Pi.sub_apply, eq hy,
    Pi.add_apply, ← sub_sub, sub_add_cancel]; rfl)

public theorem approximation : Mer.Theory where
  coeff_price := coeff_price
  shear_symm x v _ := shear_symm x v
  shear_rev x v _ := shear_rev x v
  approx := approximate
  start hp h i c b := by
    have eq := LightTheory.zero h.toLightCore
    exact error_congr (approximate hp (zero h.toLightCore) h (close_zero eq)
      (by rw [sub_zero]; exact i) (by rwa [sub_zero]) (by rwa [sub_zero]))
      (fun _ hy => by rw [Pi.sub_apply, eq hy]; rfl)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Mer.Reply.approximation

end Reply

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Eikonal scheme in disk coordinates

ADS, return observation and radial echo. We construct the cone pairs as
graphs. The conormal ξ is given explicitly by radial and angular
derivatives. We peel the angular derivatives to extend it at zero,
but the equation is imposed only off zero.

We work with radial regularity through both endpoints. After
conormal estimates, we give the iteration scheme, contraction,
and convergence. This file works with one metric ("stamp"); ensuring
regularity of iterates is up to the construction with palettes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set ZoomCalc Wave
open Echo.Rays (Dir)
open Glass (band radius)
open scoped Matrix

variable [Request] [Design] [Block]

abbrev endpt := K.pi / 2
abbrev inside := Ioo (0 : K) endpt
abbrev fee : ℝ := c 159
def wide := kThick fee band

def scale (x : K) := 1 + K.cos x
def disk (x : K) (n : KS2) := radius x • n.val

/-- A single leg of a graph at fixed phase. -/
abbrev Face := K → KS2 → K

def bare (d : Dir) : Face := fun x _ => d.val * x
def loc (A : Face) (x : K) (n : KS2) := ktx (A x n) (disk x n)

def slope (A : Face) : Face := fun x n => difZ (fun y => A y n) x 1

open Classical in
def ang (A : Face) (i : Fin 3) : Face := fun x n =>
  if x = 0 then slope (fun t => kRderiv i (A t)) x n
  else (K.sin x)⁻¹ • kRderiv i (A x) n

def normal (A : Face) (x : K) (n : KS2) :=
  (scale x * slope A x n) • n.val + scale x • cross3 (fun i => ang A i x n) n.val

def ξ (A : Face) (x : K) (n : KS2) := ktx (-1) (normal A x n)

/-- Regularity through both ends. -/
def Smooth (A : Face) := RegularZ fee (Function.uncurry A) (band ×ˢ univ)

structure Round (A : Face) : Prop where
  smooth : Smooth A
  center (n m) : A 0 n = A 0 m

def Cost (p : ℝ) (A : Face) := ∀ x ∈ band, ∀ n, Price p (A x n)

variable {A B : Face} {d : Dir} {x : K} {n : KS2} {p : ℝ}

theorem sub_wide : band ⊆ wide := subset_kThick

theorem start : (0 : K) ∈ band := ⟨le_rfl, (half_pos K.pi_pos).le⟩

theorem finish : endpt ∈ band := ⟨start.2, le_rfl⟩

theorem open_closed : inside ⊆ band := Ioo_subset_Icc_self

omit [Block] in
theorem fee0 : 0 ≤ fee := by price []

/-! ## Disk factors -/

theorem price_x (hx : x ∈ band) : Price 0 x :=
  (show Price 0 endpt by zprice []).of_abs_le <| by
    rw [abs_of_nonneg hx.1]
    exact hx.2.trans (le_abs_self _)

theorem lt_pi (hx : x ∈ band) : x < K.pi := hx.2.trans_lt (half_lt_self K.pi_pos)

theorem ge_scale (hx : x ∈ band) : 1 ≤ scale x :=
  le_add_of_nonneg_right (by
    rw [← K.cos_pi_div_two]
    exact K.strictAntiOn_cos.antitoneOn ⟨hx.1, (lt_pi hx).le⟩ K.pi_div_two_mem_Icc hx.2)

theorem exact_scale (hx : x ∈ band) : ExactPrice 0 (scale x) := by
  have h := ge_scale hx
  unfold scale at *
  zprice +sign [h]

theorem radius_pos (hx : x ∈ band) (hne : x ≠ 0) : 0 < radius x :=
  div_pos (K.sin_pos_of_pos_of_lt_pi (hx.1.lt_of_ne hne.symm) (lt_pi hx))
    (zero_lt_one.trans_le (ge_scale hx))

@[simp] theorem radius_zero : radius 0 = 0 := by simp [radius]
@[simp] theorem radius_end : radius endpt = 1 := by simp [radius, endpt]

theorem radius_mem (hx : x ∈ band) : radius x ∈ Icc (0 : K) 1 := by
  constructor
  · by_cases h : x = 0
    · simp [h]
    · exact (radius_pos hx h).le
  · exact (div_le_one (zero_lt_one.trans_le (ge_scale hx))).mpr
      (((abs_le.mp (K.abs_sin_le_one x)).2).trans (ge_scale hx))

theorem disk_sq : disk x n ⬝ᵥ disk x n = radius x ^ 2 := by
  simp only [disk, smul_dotProduct, dotProduct_smul, n.property, smul_eq_mul, mul_one, sq]

theorem factor (hx : x ∈ band) (n : KS2) :
    KSph.factor (disk x n) = scale x := by
  unfold KSph.factor
  refine (div_eq_iff (KSph.one_add_dot_pos _).ne').mpr ?_
  rw [disk_sq]
  have := (zero_lt_one.trans_le (ge_scale hx)).ne'
  unfold radius
  unfold scale at *
  field_simp
  linear_combination - K.sin_sq_add_cos_sq x

theorem disk_mem (hx : x ∈ band) (n : KS2) : disk x n ∈ kDisk := by
  change _ ⬝ᵥ _ ≤ 1
  rw [disk_sq]
  exact pow_le_one₀ (radius_mem hx).1 (radius_mem hx).2

theorem space_loc : space (loc A x n) = disk x n := ksp_ktx ..

theorem loc_mem (A : Face) (hx : x ∈ band) (n : KS2) : loc A x n ∈ kTube :=
  (show space (loc A x n) ∈ kDisk from space_loc.symm ▸ disk_mem hx n)

/-! ## Conormal -/

def cross : KV 3 →ₗ[K] KV 3 →ₗ[K] KV 3 := by
  refine LinearMap.mk₂ K cross3 ?_ ?_ ?_ ?_
  all_goals intros; apply ext3 <;> simp [cross3] <;> ring

theorem as_cross (u v : KV 3) : cross3 u v = cross u v := rfl

theorem cross_dot (u v w : KV 3) : cross3 u v ⬝ᵥ w = u ⬝ᵥ cross3 v w := by
  simp only [dotProduct, Fin.sum_univ_three, cross3, arr3_0, arr3_1, arr3_2]
  ring

theorem cross_self (u : KV 3) : cross3 u u = 0 := by
  apply ext3 <;> simp [cross3, mul_comm]

theorem price_cross {u v : KV 3} {p q : ℝ} (h : Price p u) (g : Price q v) :
    Price (p+q) (cross3 u v) := by
  intro i
  unfold cross3 arr3
  split_ifs <;> exact ((h.apply _).mul (g.apply _)).sub ((h.apply _).mul (g.apply _))

theorem normal_eq (hne : x ≠ 0) (A : Face) (n : KS2) :
    normal A x n =
      (scale x * slope A x n) • n.val + (radius x)⁻¹ • KS2.grad (A x) n := by
  simp only [normal, ang, ite_eq_right hne, radius, inv_div]
  rw [as_cross, ← Pi.smul_def, map_smul, LinearMap.smul_apply, smul_smul, div_eq_mul_inv]
  rfl

theorem conormal (hne : x ≠ 0) : ξ A x n = Glass.conormal A x n := by
  rw [ξ, normal_eq hne]
  rfl

theorem normal_dot (A : Face) (x : K) (n : KS2) :
    normal A x n ⬝ᵥ n.val = scale x * slope A x n := by
  simp [normal, add_dotProduct, smul_dotProduct, cross_dot, cross_self, n.property]

/-! ## Regularity on the polar rectangle -/

theorem Smooth.reg (h : Smooth A) :
    RegularZ fee (Function.uncurry A) (band ×ˢ univ) := h

theorem Smooth.through (h : Smooth A) :
    RegularZ fee (Function.uncurry A) (wide ×ˢ univ) := by
  simpa only [wide, kThick_prod, kThick_univ] using h.reg.thick

theorem Smooth.radial (h : Smooth A) (n : KS2) :
    RegularZ fee (fun y => A y n) band :=
  h.reg.left fun _ h => ⟨h, trivial⟩

theorem Smooth.angular (h : Smooth A) (hx : x ∈ band) :
    RegularZ fee (A x) univ :=
  h.reg.right fun _ h => ⟨hx, h⟩

theorem Smooth.rad (h : Smooth A) (hx : x ∈ band) (n : KS2) :
    Hol (fun y => A y n) (disc fee x) :=
  (h.radial n).hol _ hx

theorem Smooth.pol (h : Smooth A) (hx : x ∈ band) (n : KS2) :
    Hol (A x) (kBall fee n) :=
  (h.angular hx).hol _ trivial

theorem Smooth.sub (h : Smooth A) (g : Smooth B) : Smooth (A - B) := h.reg.sub g

theorem Round.sub (h : Round A) (g : Round B) : Round (A - B) :=
  ⟨h.smooth.sub g.smooth, fun n m => congrArg₂ (· - ·) (h.center n m) (g.center n m)⟩

theorem round_bare (d : Dir) : Round (bare d) where
  smooth := (RegularZ.const d.val).mul RegularZ.id'.fst
  center _ _ := rfl

-- This implementation uses the full Arc and Kman toolbox throughout.

set_option linter.unusedSectionVars false
variable [ArcTheory] [KmanTheory]

theorem through_band : Seeley.ThroughSet (Seeley.inwardIcc 0 endpt) fee band :=
  throughSet_Icc start.2 (by zprice [])

theorem Cost.through (h : Cost p A) (s : Smooth A) (hx : x ∈ wide) (n : KS2) :
    Price p (A x n) :=
  let ⟨_, hy, hm⟩ := hx
  (through_band.through _ hy).price_of (s.rad hy n) (fun _ h' => h _ h'.2 _) x hm

theorem Smooth.rd (s : Smooth A) (i : Fin 3) :
    Smooth (fun x => kRderiv i (A x)) :=
  s.reg.op_snd (kRderiv i) fee0

theorem Cost.rd (h : Cost p A) (s : Smooth A) (i : Fin 3) :
    Cost (p-fee) (fun x => kRderiv i (A x)) := by
  intro x hx n
  simpa only [Nat.cast_one, one_mul] using
    (WidthOp.get (kRderiv i)).price fee0 (s.pol hx n) (fun _ _ => h _ hx _) _ mem_kBall

theorem Cost.der (h : Cost p A) (s : Smooth A) :
    Cost (p-fee) (slope A) := by
  intro x hx n
  simpa only [slope, add_zero] using
    (s.rad hx n).price_difZ_disc (fun _ hy => h.through s ⟨_, hx, hy⟩ n) mem_kBall .one

theorem rd_const (a : K) (i : Fin 3) (n : KS2) : kRderiv i (fun _ => a) n = 0 :=
  (HasDifZ.const a).difZ

theorem Round.rd (r : Round A) (i : Fin 3) (n : KS2) : kRderiv i (A 0) n = 0 := by
  rw [show A 0 = fun _ => A 0 n from funext fun _ => r.center ..]
  exact rd_const ..

theorem Cost.ang (h : Cost p A) (r : Round A) (i : Fin 3) :
    Cost (p-2*fee) (ang A i) := by
  have s := r.smooth.rd i
  have g := h.rd r.smooth i
  intro x hx n
  unfold Optic.ang
  split
  · exact (g.der s x hx n).mono (by price [])
  rename_i hx0
  have hs := (K.sin_pos_of_pos_of_lt_pi (hx.1.lt_of_ne (Ne.symm hx0)) (lt_pi hx)).ne'
  obtain ⟨q, hq⟩ := exists_exact hs
  rcases le_or_gt q fee with lo|hi
  · exact (hq.low.inv.smul (g x hx n)).mono (by price [lo])
  have hp : Price q (x - 0) := by
    rw [sub_zero]
    exact hq.price.of_sin (by rw [abs_of_nonneg hx.1]; exact hx.2)
  have v := (s.rad start n).price_sub_disc (fun _ hy => g.through s ⟨_, start, hy⟩ _)
    (hp.high hi) mem_kBall hp
  rw [r.rd, sub_zero] at v
  exact (hq.low.inv.smul v).mono (by price [])

theorem Cost.normal (h : Cost p A) (r : Round A) (hx : x ∈ band) (n : KS2) :
    Price (p-2*fee) (normal A x n) := by
  have s := (exact_scale hx).price
  have v := n.exactPrice_val.price
  exact (((s.mul (h.der r.smooth x hx n)).smul v).mono (by price [])).add
    ((s.smul (price_cross (p := p-2*fee) (fun i => h.ang r i x hx n) v)).mono (by price []))

theorem Smooth.has (s : Smooth A) (hx : x ∈ band) (n : KS2) :
    HasDifZ (fun y => A y n) x 1 (slope A x n) :=
  ((s.rad hx n).at_disc mem_kBall).hasDifZ _

theorem Smooth.slope_sub (s : Smooth A) (t : Smooth B) (hx : x ∈ band) (n : KS2) :
    slope (A-B) x n = slope A x n - slope B x n :=
  ((s.has hx n).sub (t.has hx n)).difZ

theorem Smooth.pol_wide (s : Smooth A) (hx : x ∈ wide) (n : KS2) :
    Hol (A x) (kBall fee n) :=
  (s.through.right (t := univ) fun _ h => ⟨hx, h⟩).hol _ trivial

theorem Smooth.ang_sub (s : Smooth A) (t : Smooth B) (hx : x ∈ band) (i : Fin 3)
    (n : KS2) : ang (A-B) i x n = ang A i x n - ang B i x n := by
  have e {y} (hy : y ∈ wide) : kRderiv i ((A-B) y) n =
      kRderiv i (A y) n - kRderiv i (B y) n :=
    (((s.pol_wide hy n).has_kRderiv i).sub ((t.pol_wide hy n).has_kRderiv i)).difZ
  unfold ang
  split
  · rw [← (s.rd i).slope_sub (t.rd i) hx n]
    exact difZ_congr (Filter.eventually_of_mem (disc_mem_nhdsZ fee)
      (fun y hy => e ⟨_, hx, hy⟩)) _
  · rw [e (sub_wide hx), smul_sub]

theorem Smooth.normal_sub (s : Smooth A) (t : Smooth B) (hx : x ∈ band) (n : KS2) :
    normal (A-B) x n = normal A x n - normal B x n := by
  simp only [normal, s.slope_sub t hx, mul_sub, sub_smul, as_cross, s.ang_sub t hx]
  rw [← Pi.sub_def, map_sub, LinearMap.sub_apply, smul_sub, sub_add_sub_comm]

theorem Cost.diff (h : Cost p (A-B)) (a : Round A) (b : Round B) (hx : x ∈ band) (n : KS2) :
    Price (p-2*fee) (ξ A x n - ξ B x n) := by
  rw [ξ, ξ, ← ktx_sub, sub_self, ← a.smooth.normal_sub b.smooth hx n]
  exact Price.zero.ktx (h.normal (a.sub b) hx n)

theorem slope_bare (d : Dir) (x : K) (n : KS2) : slope (bare d) x n = d.val := by
  simp [slope, bare, ((HasDifZ.const d.val).mul HasDifZ.id).difZ]

theorem ang_bare (d : Dir) (i : Fin 3) (x : K) (n : KS2) : ang (bare d) i x n = 0 := by
  unfold ang slope bare
  simp [rd_const, (HasDifZ.const (0 : K)).difZ]

theorem normal_bare (d : Dir) (x : K) (n : KS2) :
    normal (bare d) x n = (scale x * d.val) • n.val := by
  simp [normal, slope_bare, as_cross, ang_bare, ← Pi.zero_def]

/-! ## Recovering prices by integration -/

def mean (A : Face) := integralZ kProb2 (A endpt)

theorem mean_sub (A B : Face) : mean (A - B) = mean A - mean B :=
  integralZ_sub ..

theorem Smooth.span [IntegrationTheory] (s : Smooth A)
    (h : ∀ x ∈ inside, ∀ n, Price p (slope A x n))
    (hx : x ∈ band) (n : KS2) : Price p (A x n - A 0 n) := by
  rcases hx.1.eq_or_lt with rfl|l
  · rw [sub_self]; exact .zero
  have m : Ioo 0 x ⊆ inside := Ioo_subset_Ioo_right hx.2
  obtain ⟨y, hy, e⟩ := mean_valueZ (f' := fun x => slope A x n) l
    ((s.radial n).liftsOn.mono (Icc_subset_Icc_right hx.2))
    (fun _ b => s.has (open_closed (m b)) n)
  rw [e, sub_zero]
  exact ((h y (m hy) n).mul (price_x hx)).mono (add_zero p).ge

section
variable [GenericTheory] [KBridgeTheory]

theorem prob_const (v : K) : integralZ kProb2 (fun _ => v) = v := by
  rw [integralZ_const, kProb_mass, one_smul]

theorem pair_cost [IntegrationTheory] {F : Dir → Face} {v : K}
    (s : ∀ d, Smooth (F d)) (c : ∀ d n, F d 0 n = v)
    (m : Price p v ∨ Price p (mean (F .plus)))
    (h : ∀ d, ∀ x ∈ inside, ∀ n, Price p (slope (F d) x n)) (d : Dir) :
    Cost p (F d) := by
  have b (i) {x} (hx : x ∈ band) (n) : Price p (F i x n - v) :=
    c i n ▸ (s i).span (h i) hx n
  have vp : Price p v := by
    rcases m with m|m
    · exact m
    have l : LiftsOn (fun n => F .plus endpt n - v) kProb2.set :=
      ((((s .plus).angular finish).liftsOn.mono (subset_univ _))).sub (.const _)
    have u := price_integralZ_finite (show Price 0 kProb2.mass by rw [kProb_mass]; exact .one)
      l (fun n _ => b .plus finish n)
    rw [integralZ_sub, prob_const, zero_add] at u
    exact (sub_sub_cancel (mean (F .plus)) v) ▸ m.sub u
  exact fun x hx n => sub_add_cancel (F d x n) v ▸ (b d hx n).add vp

end

/-! ## Conditioning and polarization -/

open Matrix

abbrev Mat := KMat 4 4

structure Safe (g : Mat) : Prop where
  reflect : ∀ {p : ℝ} {v : KV 4}, Price p (g *ᵥ v) → Price p v

def raised (g : Mat) (v : KV 4) := g⁻¹ *ᵥ v

def quad (g : Mat) (v : KV 4) := v ⬝ᵥ raised g v

section
variable {g h : Mat} {v : KV 4}

theorem Safe.det (s : Safe g) : g.det ≠ 0 := by
  intro e
  obtain ⟨v, hv, f⟩ := exists_mulVec_eq_zero_iff.mpr e
  exact hv (zero_of_price fun _ => s.reflect (by rw [f]; exact .zero))

theorem Safe.lower (s : Safe g) (v : KV 4) : g *ᵥ raised g v = v := by
  rw [raised, mulVec_mulVec, mul_nonsing_inv _ s.det.isUnit, one_mulVec]

theorem Safe.raised (s : Safe g) (w : Price p v) : Price p (raised g v) :=
  s.reflect (by rw [s.lower]; exact w)

theorem Safe.sub (s : Safe h) (a : High 0 (g - h)) : Safe g := by
  constructor
  intro p v w
  by_cases hv : v = 0
  · rw [hv]; exact .zero
  obtain ⟨q, hq⟩ := exists_exact hv
  rcases le_or_gt p q with l|l
  · exact hq.price.mono l
  obtain ⟨r, hr, ar⟩ := a
  exfalso
  apply hq.low
  refine ⟨min p (r+q), lt_min l (by price [hr]), s.reflect ?_⟩
  simpa only [sub_mulVec, sub_sub_cancel] using
    (w.mono (min_le_left ..)).sub ((ar.mulVec hq.price).mono (min_le_right ..))

theorem quad_diff (hg : Safe g) (hh : Safe h) (a : g.IsSymm) (u v : KV 4) :
    quad g u - quad h v =
      (u-v) ⬝ᵥ (raised g u + raised h v) - raised g u ⬝ᵥ (g-h) *ᵥ raised h v := by
  rw [quad, quad, sub_mulVec, hh.lower, dotProduct_sub, dotProduct_mulVec,
    ← mulVec_transpose, a.eq, hg.lower, dotProduct_comm _ v]
  simp only [dotProduct_add, sub_dotProduct]
  abel

end

/-! ## Empty quantities -/

def vacuum (x : K) : Mat := diagonal fun i => if i = 0 then -1 else scale x ^ 2

def ray (d : Dir) (x : K) (n : KS2) :=
  ktx 1 ((d.val / scale x) • n.val)

theorem bg (A : Face) (hx : x ∈ band) (n : KS2) :
    kBg (loc A x n) = vacuum x := by
  rw [kBg, space_loc, factor hx, vacuum]

theorem safe_vac (s : ExactPrice 0 (scale x)) : Safe (vacuum x) := by
  constructor
  intro p v w i
  have a := w.apply i
  rw [vacuum, mulVec_diagonal] at a
  split at a
  · zprice [a]
  · zprice [a, s]

theorem d_sq (d : Dir) : d.val ^ 2 = 1 := by cases d <;> norm_num [Dir.val]

theorem d_price (d : Dir) : Price 0 d.val := by
  cases d
  · exact .one
  · exact Price.one.neg

theorem ray_price (d : Dir) (hx : x ∈ band) (n : KS2) : Price 0 (ray d x n) :=
  Price.one.ktx (by zprice [d_price d, exact_scale hx, n.exactPrice_val])

theorem ray_lower (d : Dir) (hx : x ∈ band) (n : KS2) :
    vacuum x *ᵥ ray d x n = ξ (bare d) x n := by
  have := (exact_scale hx).ne_zero
  funext i
  rw [vacuum, mulVec_diagonal, ray, ξ, normal_bare]
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp; field_simp

theorem ray_raised (d : Dir) (hx : x ∈ band) (n : KS2) :
    raised (vacuum x) (ξ (bare d) x n) = ray d x n := by
  rw [raised, ← ray_lower d hx, mulVec_mulVec,
    nonsing_inv_mul _ (safe_vac (exact_scale hx)).det.isUnit, one_mulVec]

theorem ξ_ray (A : Face) (d : Dir) (hx : x ∈ band) (n : KS2) :
    ξ A x n ⬝ᵥ ray d x n = -1 + d.val * slope A x n := by
  have := (exact_scale hx).ne_zero
  rw [ξ, ray, ktx_dotProduct, mul_one, dotProduct_smul, normal_dot, smul_eq_mul]
  field_simp

theorem ξ_price (d : Dir) (hx : x ∈ band) (n : KS2) :
    Price 0 (ξ (bare d) x n) := by
  rw [ξ, normal_bare]
  exact Price.one.neg.ktx (by zprice [d_price d, exact_scale hx, n.exactPrice_val])

/-! ## Contraction

For a near-empty metric `g`, a face `A` near `bare d`, and σ=d.val,
the equation is

  A' = F(A) := A' − σ/2 g⁻¹(ξ(A), ξ(A)).

F is extremely contracting: subtract the F's for two graphs,
polarize the quadratic, and use that pairing ξ with the empty-null
ray gives precisely σA' − 1. The principal loss in A' drops out.
-/

abbrev threshold : ℝ := 10 * fee

abbrev Form := KV 4 → Mat

structure Light (b : ℝ) (g : Form) : Prop where
  high : threshold ≤ b
  hol (q) : q ∈ kTube → Hol g (disc fee q)
  small (q) : q ∈ kTube → Price b (g q - kBg q)
  sym (q) : q ∈ kTube → (g q).IsSymm

structure Fresh (b : ℝ) (d : Dir) (A : Face) : Prop extends Round A where
  cost : Cost b (A - bare d)

def rhs (d : Dir) (g : Form) (A : Face) : Face := fun x n =>
  slope A x n - d.val / 2 * quad (g (loc A x n)) (ξ A x n)

def nullOn (g : Form) (A : Face) :=
  ∀ x ∈ band, x ≠ 0 → ∀ n, quad (g (loc A x n)) (ξ A x n) = 0

variable {b : ℝ} {g h : Form}

theorem defect (hx : x ≠ 0) :
    Glass.defect g A x n = quad (g (loc A x n)) (ξ A x n) := by
  rw [conormal hx]
  rfl

theorem fresh_bare (b : ℝ) (d : Dir) : Fresh b d (bare d) :=
  ⟨round_bare _, fun _ _ _ => by rw [sub_self]; exact Price.zero⟩

theorem Light.small_at (l : Light b g) (A : Face) (hx : x ∈ band) (n : KS2) :
    Price b (g (loc A x n) - vacuum x) :=
  bg A hx n ▸ l.small _ (loc_mem A hx n)

theorem Light.safe (l : Light b g) (A : Face) (hx : x ∈ band) (n : KS2) :
    Safe (g (loc A x n)) :=
  (safe_vac (exact_scale hx)).sub ((l.small_at A hx n).high (by price [l.high]))

theorem Light.column (l : Light b g) (hx : x ∈ band) (n : KS2) (t : K) :
    Hol (fun s => g (ktx s (disk x n)) - vacuum x) (disc fee t) := by
  have h : ktx t (disk x n) ∈ kTube := loc_mem (fun _ _ => t) hx n
  refine ((l.hol _ h).comp (f := fun s => ktx s (disk x n)) (fun _ a _ => a.ktx (.const _)) ?_).sub (.const _)
  intro s hs
  rw [mem_disc, ← ktx_sub, sub_self]
  exact High.ktx hs High.zero

theorem Light.time_diff (l : Light b g) (hx : x ∈ band) (δ : Price p (A x n - B x n)) :
    Price (b+p-fee) (g (loc A x n) - g (loc B x n)) := by
  rcases le_or_gt p fee with lo|hi
  · rw [← sub_sub_sub_cancel_right _ _ (vacuum x)]
    exact ((l.small_at A hx n).sub (l.small_at B hx n)).mono (by price [lo])
  · have h := (l.column hx n (B x n)).price_sub_disc
      (fun s _ => l.small_at (fun _ _ => s) hx n) (δ.high hi) mem_kBall δ
    rw [sub_sub_sub_cancel_right] at h
    exact h

def velocity (g : Form) (A : Face) (x : K) (n : KS2) :=
  raised (g (loc A x n)) (ξ A x n)

theorem Light.velocity_diff (l : Light b g) (a : Fresh b d A) (hx : x ∈ band) (n : KS2) :
    Price (b-2*fee) (velocity g A x n - ray d x n) := by
  have s := l.safe A hx n
  apply s.reflect
  rw [mulVec_sub, velocity, s.lower,
    ← sub_sub_sub_cancel_right _ _ (ξ (bare d) x n)]
  refine (a.cost.diff a.toRound (round_bare d) hx n).sub ?_
  rw [← ray_lower d hx n, ← sub_mulVec]
  exact ((l.small_at A hx n).mulVec (ray_price d hx n)).mono (by price [])

theorem Light.velocity_cost (l : Light b g) (a : Fresh b d A) (hx : x ∈ band) (n : KS2) :
    Price 0 (velocity g A x n) := by
  rw [← sub_add_cancel (velocity g A x n) (ray d x n)]
  exact ((l.velocity_diff a hx n).mono (by price [l.high])).add (ray_price d hx n)

theorem rhs_diff (l : Light b g) (m : Light b h) (hx : x ∈ band) (d : Dir) (n : KS2) :
    rhs d g A x n - rhs d h B x n =
      d.val/2 * (
        velocity g A x n ⬝ᵥ (g (loc A x n) - h (loc B x n)) *ᵥ velocity h B x n
        - (ξ A x n - ξ B x n) ⬝ᵥ
          ((velocity g A x n - ray d x n) + (velocity h B x n - ray d x n))) := by
  rw [sub_add_sub_comm, dotProduct_sub, dotProduct_add _ (ray d x n),
    sub_dotProduct _ _ (ray d x n), ξ_ray _ d hx, ξ_ray _ d hx]
  unfold rhs velocity
  rw [sub_sub_sub_comm, ← mul_sub,
    quad_diff (l.safe A hx n) (m.safe B hx n) (l.sym _ (loc_mem A hx n))]
  linear_combination (slope B x n - slope A x n) * d_sq d

theorem half_d (d : Dir) : Price 0 (d.val/2) := by zprice [d_price d]

theorem contraction (l : Light b g) (m : Light b h)
    (a : Fresh b d A) (a' : Fresh b d B) {q : ℝ} (gain : q ≤ p+1)
    (δ : Cost p (A - B))
    (dg : ∀ x ∈ band, ∀ n, Price q (g (loc B x n) - h (loc B x n))) :
    Cost q (rhs d g A - rhs d h B) := by
  intro x hx n
  change Price q (rhs d g A x n - _)
  have e : Price q (g (loc A x n) - h (loc B x n)) := by
    rw [← sub_add_sub_cancel _ (g (loc B x n))]
    exact ((l.time_diff (A := A) (B := B) hx (δ x hx n)).mono
      (by price [l.high, gain])).add (dg x hx n)
  rw [rhs_diff l m hx]
  have h := (l.velocity_cost a hx n).kdot (e.mulVec (m.velocity_cost a' hx n))
  have h' := (δ.diff a.toRound a'.toRound hx n).kdot
    ((l.velocity_diff a hx n).add (m.velocity_diff a' hx n))
  exact ((half_d d).mul (h.sub (h'.mono (by price [l.high, gain])))).mono (by price [])

theorem Light.contract (l : Light b g)
    (a : Fresh b d A) (a' : Fresh b d B) (δ : Cost p (A - B)) :
    Cost (p+1) (rhs d g A - rhs d g B) :=
  contraction l l a a' le_rfl δ fun _ _ _ => by rw [sub_self]; exact .zero

theorem vacuum_zero (hx : x ∈ band) (d : Dir) (n : KS2) :
    quad (vacuum x) (ξ (bare d) x n) = 0 := by
  rw [quad, ray_raised d hx, ξ_ray _ d hx n, slope_bare, ← sq, d_sq, neg_add_cancel]

theorem Light.bare_cost (l : Light b g) (d : Dir) (hx : x ∈ band) (n : KS2) :
    Price b (rhs d g (bare d) x n - d.val) := by
  rw [rhs, slope_bare, sub_sub_cancel_left]
  rw [← sub_zero (quad _ _), ← vacuum_zero hx d n,
    quad_diff (l.safe _ hx n) (safe_vac (exact_scale hx)) (l.sym _ (loc_mem _ hx n)),
    ray_raised _ hx, sub_self, zero_dotProduct, zero_sub, mul_neg, neg_neg]
  have h := (l.velocity_cost (fresh_bare b d) hx n).kdot
    ((l.small_at (bare d) hx n).mulVec (ray_price d hx n))
  exact ((half_d d).mul h).mono (by price [])

theorem Light.rhs_cost (l : Light b g) (a : Fresh b d A) (hx : x ∈ band) (n : KS2) :
    Price b (rhs d g A x n - d.val) := by
  rw [← sub_add_sub_cancel _ (rhs d g (bare d) x n)]
  exact ((l.contract a (fresh_bare b d) a.cost x hx n).mono
    (by price [])).add (l.bare_cost d hx n)

theorem Fresh.value (a : Fresh b d A) (hb : 0 ≤ b) (hx : x ∈ band) (n : KS2) :
    Price 0 (A x n) := by
  have u : Price b (A x n - d.val * x) := a.cost _ hx n
  rw [← sub_add_cancel (A x n) (d.val * x)]
  exact (u.mono hb).add (((d_price d).mul (price_x hx)).mono (by price []))

theorem Fresh.distance (a : Fresh b d A) (a' : Fresh b d B) : Cost b (A-B) := by
  rw [← sub_sub_sub_cancel_right A B (bare d)]
  exact fun _ hx n => (a.cost _ hx n).sub (a'.cost _ hx n)

theorem nullOn.fixed (f : nullOn g A) (d : Dir) (hx : x ∈ inside) (n : KS2) :
    slope A x n = rhs d g A x n := by
  rw [rhs, f _ (open_closed hx) hx.1.ne', mul_zero, sub_zero]

theorem d_ne (d : Dir) : d.val ≠ 0 :=
  by cases d <;> norm_num [Dir.val]

theorem null_fixed (d : Dir) (e : ∀ x ∈ band, ∀ n, slope A x n = rhs d g A x n) :
    nullOn g A := by
  intro x hx _ n
  have w := (e x hx n).symm
  rw [rhs, sub_eq_self, mul_eq_zero] at w
  exact w.resolve_left (div_ne_zero (d_ne d) (by norm_num))

/-! ## Uniqueness -/

structure Solves (b : ℝ) (g : Form) (F : Dir → Face) (v : K) : Prop where
  fresh (d : Dir) : Fresh b d (F d)
  start (d : Dir) (n : KS2) : F d 0 n = v
  eqn (d : Dir) : nullOn g (F d)

variable [GenericTheory] [IntegrationTheory] [KBridgeTheory]
variable {F H : Dir → Face} {v w : K}

theorem stability (l : Light b g) (m : Light b h)
    (f : Solves b g F v) (k : Solves b h H w)
    (e : v = w ∨ mean (F .plus) = mean (H .plus))
    (δ : ∀ q ∈ kTube, Price 0 (q 0) → Price p (g q - h q)) :
    ∀ d, Cost p (F d - H d) := by
  have i (j : ℕ) : ∀ d, Cost (min p (b+j)) (F d - H d) := by
    induction j with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact fun d _ hx n => ((f.fresh d).distance (k.fresh d) _ hx n).mono (min_le_right ..)
    | succ j ih =>
      rw [Nat.cast_succ, ← add_assoc]
      refine pair_cost (v := v-w)
        (fun d => (f.fresh d).smooth.sub (k.fresh d).smooth)
        (fun d n => congrArg₂ (·-·) (f.start d n) (k.start d n)) ?_ ?_
      · rw [mean_sub]
        exact e.imp (by rintro rfl; rw [sub_self]; exact .zero)
          (fun h => by rw [h, sub_self]; exact .zero)
      intro d x hx n
      rw [(f.fresh d).smooth.slope_sub (k.fresh d).smooth (open_closed hx),
        (f.eqn d).fixed d hx, (k.eqn d).fixed d hx]
      exact contraction l m (f.fresh d) (k.fresh d) (by price []) (ih d)
        (fun y hy n => (δ _ (loc_mem _ hy n) ((k.fresh d).value (by price [l.high]) hy n)).mono
          (min_le_left ..)) x (open_closed hx) n
  obtain ⟨j, h⟩ := exists_nat_gt (p-b)
  simpa only [min_eq_left (show p ≤ b+j by price [h])] using i j

theorem uniqueness (l : Light b g) (m : Light b h)
    (f : Solves b g F v) (k : Solves b h H w)
    (e : v = w ∨ mean (F .plus) = mean (H .plus))
    (δ : EqOn g h kTube) (d : Dir) (hx : x ∈ wide) (n : KS2) :
    F d x n = H d x n := by
  refine sub_eq_zero.mp (zero_of_price fun p => ?_)
  exact (stability l m f k e (p := p)
    (fun _ hy _ => by rw [δ hy, sub_self]; exact .zero) d).through
    ((f.fresh d).smooth.sub (k.fresh d).smooth) hx n

/-! ## Picard iteration

Here we give formulas and convergence, subject to regularity of
each iterate (provided in the construction by color). Everything,
including the choice of vertex, is computed on one stamp. -/

abbrev Pair := Dir → Face

def prim (f : Face) : Face := fun x n => ∫ᶻ y in 0..x, f y n

def launch (center : Option K) (P : Pair) :=
  center.getD (endpt - mean (P .plus))

def advance (center : Option K) (g : Form) (F : Pair) : Pair :=
  let P d := prim (rhs d g (F d))
  fun d x n => launch center P + P d x n

def iter (center : Option K) (g : Form) : ℕ → Pair
  | 0 => bare
  | i+1 => advance center g (iter center g i)

def final (center : Option K) (g : Form) : Pair :=
  fun d x n => Classical.epsilon fun a => Convs (fun i => iter center g i d x n) a

def Allow (b : ℝ) (center : Option K) := Price b (center.getD 0)

theorem span_wide (hx : x ∈ band) : uIcc 0 x ⊆ wide := by
  rw [uIcc_of_le hx.1]
  exact (Icc_subset_Icc_right hx.2).trans sub_wide

variable {c₀ : Option K}

theorem prim_zero (s : Smooth A) (n : KS2) :
    prim A 0 n = 0 := by
  have e := boxZ_add_k (a := (0 : K)) (b := 0) (c := 0)
    ((s.radial n).lifts.mono ((union_self _).subset.trans (span_wide start)))
  exact (add_eq_left.mp e)

structure Ready (c₀ : Option K) (g : Form) (F : Pair) : Prop where
  input (d : Dir) : Smooth (rhs d g (F d))
  next (d : Dir) : Smooth (advance c₀ g F d)

def vertex (c₀ : Option K) (g : Form) (F : Pair) :=
  launch c₀ (fun d => prim (rhs d g (F d)))

theorem Ready.start (r : Ready c₀ g F) (d : Dir) (n : KS2) :
    advance c₀ g F d 0 n = vertex c₀ g F := by
  dsimp only [advance]
  rw [prim_zero (r.input d), add_zero]
  rfl

theorem mean_advance (g : Form) (F : Pair) :
    mean (advance none g F .plus) = endpt := by
  change integralZ kProb2 (fun n => _ + _) = _
  rw [integralZ_add, prob_const]
  exact sub_add_cancel endpt _

theorem Ready.slope_eq (r : Ready c₀ g F) (d : Dir) (hx : x ∈ band) (n : KS2) :
    slope (advance c₀ g F d) x n = rhs d g (F d) x n := by
  have h := (HasDifZ.const (vertex c₀ g F)).add
    (hasDifZ_primitive ((r.input d).radial n).lifts (span_wide hx) ⟨fee, fun _ hy => ⟨_, hx, hy⟩⟩)
  rw [zero_add] at h
  exact h.difZ

def New (b : ℝ) (F : Pair) := ∀ d, Fresh b d (F d)

theorem Ready.fresh (r : Ready c₀ g F) (f : New b F) (a : Allow b c₀)
    (l : Light b g) : New b (advance c₀ g F) := by
  intro d
  refine ⟨⟨r.next d, fun n m => (r.start d n).trans (r.start d m).symm⟩,
    pair_cost (v := vertex c₀ g F) (fun d => (r.next d).sub (round_bare d).smooth)
      ?_ ?_ ?_ d⟩
  · intro d n
    simp [r.start, bare]
  · cases c₀ with
    | some v => exact .inl a
    | none =>
      right
      have e : mean (bare .plus) = endpt := by
        change integralZ kProb2 (fun _ => (1 : K) * endpt) = _
        rw [prob_const, one_mul]
      rw [mean_sub, mean_advance, e, sub_self]
      exact .zero
  · intro d y hy n
    rw [(r.next d).slope_sub (round_bare d).smooth (open_closed hy),
      r.slope_eq d (open_closed hy), slope_bare]
    exact l.rhs_cost (f d) (open_closed hy) n

theorem gain (l : Light b g)
    (r : Ready c₀ g F) (s : Ready c₀ g H)
    (f : New b F) (k : New b H) (δ : ∀ d, Cost p (F d - H d)) :
    ∀ d, Cost (p+1) (advance c₀ g F d - advance c₀ g H d) := by
  refine pair_cost (fun d => (r.next d).sub (s.next d))
    (fun d n => congrArg₂ (·-·) (r.start d n) (s.start d n)) ?_ ?_
  · cases c₀ with
    | some v =>
      left; change Price _ (v - v); rw [sub_self]; exact .zero
    | none =>
      right
      rw [mean_sub, mean_advance, mean_advance, sub_self]
      exact .zero
  · intro d y hy n
    rw [(r.next d).slope_sub (s.next d) (open_closed hy),
      r.slope_eq d (open_closed hy), s.slope_eq d (open_closed hy)]
    exact l.contract (f d) (k d) (δ d) y (open_closed hy) n

structure Picard (b : ℝ) (c₀ : Option K) (g : Form) : Prop where
  light : Light b g
  center : Allow b c₀
  step (i : ℕ) : Ready c₀ g (iter c₀ g i)

namespace Picard

variable (pc : Picard b c₀ g)
include pc

theorem new (i : ℕ) : New b (iter c₀ g i) := by
  induction i with
  | zero => exact fun _ => fresh_bare b _
  | succ i ih => exact (pc.step i).fresh ih pc.center pc.light

theorem late (k : ℕ) {i j : ℕ} (hi : k ≤ i) (hj : k ≤ j) :
    ∀ d, Cost (b+k) (iter c₀ g i d - iter c₀ g j d) := by
  induction k generalizing i j with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact fun d => (pc.new i d).distance (pc.new j d)
  | succ k ih =>
    obtain _|i := i; · cases hi
    obtain _|j := j; · cases hj
    rw [Nat.cast_succ, ← add_assoc]
    exact gain pc.light (pc.step i) (pc.step j) (pc.new i) (pc.new j)
      (ih (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj))

theorem conv (d : Dir) (hx : x ∈ wide) (n : KS2) :
    Convs (fun i => iter c₀ g i d x n) (final c₀ g d x n) := by
  have h : PriceCauchy (fun i => iter c₀ g i d x n) := fun p => by
    obtain ⟨k, s⟩ := exists_nat_gt (p-b)
    exact ⟨k, fun i hi j hj => ((pc.late k hi hj d).through
      ((pc.new i d).smooth.sub (pc.new j d).smooth) hx n).mono (by price [s])⟩
  exact Classical.epsilon_spec h.complete

theorem approx (i : ℕ) (d : Dir) (hx : x ∈ wide) (n : KS2) :
    Price (b+i) (final c₀ g d x n - iter c₀ g i d x n) :=
  (pc.conv d hx n).sub_price (Filter.eventually_atTop.mpr
    ⟨i, fun j hj => (pc.late i hj le_rfl d).through
      ((pc.new j d).smooth.sub (pc.new i d).smooth) hx n⟩)

theorem fresh_final (s : ∀ d, Smooth (final c₀ g d)) : New b (final c₀ g) := by
  intro d
  refine ⟨⟨s d, fun n m => ?_⟩, fun x hx n =>
    (pc.approx 0 d (sub_wide hx) n).mono (by price [])⟩
  have e := pc.conv d (sub_wide start) n
  simp_rw [show ∀ i, iter c₀ g i d 0 n = iter c₀ g i d 0 m from
    fun i => (pc.new i d).center n m] at e
  exact e.uniq (pc.conv d (sub_wide start) m)

theorem fixed (f : New b (final c₀ g)) (r : Ready c₀ g (final c₀ g))
    (d : Dir) (hx : x ∈ wide) (n : KS2) :
    advance c₀ g (final c₀ g) d x n = final c₀ g d x n := by
  refine eq_of_price fun p => ?_
  obtain ⟨i, hi⟩ := exists_nat_gt (p-b)
  have h := (gain pc.light r (pc.step i) f (pc.new i)
    (p := b+i) (fun d x hx n => pc.approx i d (sub_wide hx) n) d).through
      ((r.next d).sub ((pc.step i).next d)) hx n

  exact (Price.sub_trans (h.mono (by price [hi]))
    ((pc.approx (i+1) d hx n).sub_symm.mono (by price [hi])))

theorem solves (f : New b (final c₀ g)) (r : Ready c₀ g (final c₀ g)) :
    Solves b g (final c₀ g) (vertex c₀ g (final c₀ g)) where
  fresh := f
  start d n := (pc.fixed f r d (sub_wide start) n).symm.trans (r.start d n)
  eqn d := null_fixed d fun x hx n => by
    rw [← r.slope_eq d hx]
    exact difZ_congr (Filter.eventually_of_mem (disc_mem_nhdsZ fee)
      (fun y hy => (pc.fixed f r d ⟨_, hx, hy⟩ n).symm)) _

theorem normalized (f : New b (final c₀ g)) (r : Ready c₀ g (final c₀ g)) (h : c₀ = none) :
    mean (final c₀ g .plus) = endpt := by
  subst c₀
  rw [← mean_advance g (final none g)]
  exact congrArg (integralZ kProb2)
    (funext fun n => (pc.fixed f r .plus (sub_wide finish) n).symm)

end Picard

/-! ## Inversion symmetry -/

open Wave.Lab (mirDisk)

def reflect (A : Face) : Face := fun x n => A x (-n)

theorem smooth_reflect (s : Smooth A) : Smooth (reflect A) := by
  have h := tightZ_ksph_neg 2
  exact s.reg.comp (RegularZ.id'.fst.pair (RegularZ.id'.snd.post_tight h))
    (fun _ hp => ⟨hp.1, trivial⟩) fun _ _ _ hp =>
    mem_kBall_prod.mpr ⟨(mem_kBall_prod.mp hp).1, h.mapsTo fee0 _ trivial
      (mem_kBall_prod.mp hp).2⟩

theorem rd_reflect (A : Face) (i : Fin 3) (x : K) (n : KS2) :
    kRderiv i (reflect A x) n = kRderiv i (A x) (-n) := by
  have u : kRframe i (-n) = -kRframe i n := by
    rw [kRframe, kRframe, as_cross, as_cross, show (-n).1 = -n.1 from rfl, map_neg]
  unfold kRderiv reflect
  refine difZ_congr_line (.of_forall fun t => ?_)
  rw [u, show (-n).1 = -n.1 from rfl, smul_neg, ← neg_add]
  congr 1
  have h : n.1 + t • kRframe i n ≠ 0 := by
    intro e
    have p := congrArg (· ⬝ᵥ n.1) e
    rw [add_dotProduct, n.property, smul_dotProduct, kRframe, cross_dot,
      cross_self, dotProduct_zero, smul_zero, add_zero, zero_dotProduct] at p
    exact one_ne_zero p
  apply Subtype.ext
  rw [show ∀ y : KS2, (-y).1 = -y.1 from fun _ => rfl, KSph.val_toSph h,
    KSph.val_toSph (neg_ne_zero.mpr h), krad_neg, smul_neg]

theorem normal_reflect (A : Face) (x : K) (n : KS2) :
    normal (reflect A) x n = -normal A x (-n) := by
  have e (i) : ang (reflect A) i x n = ang A i x (-n) := by
    simp only [ang, slope, rd_reflect]
  have d : slope (reflect A) x n = slope A x (-n) := rfl
  simp only [normal, d, e, as_cross, show (-n).1 = -n.1 from rfl, map_neg, smul_neg,
    ← neg_add, neg_neg]

theorem mir_vec (t : K) (v : KV 3) :
    mirDisk *ᵥ ktx t v = ktx t (-v) := by
  funext i
  rw [mirDisk, mulVec_diagonal]
  cases i using Fin.cases <;> simp

theorem mir_mul : mirDisk * mirDisk = 1 := by
  rw [mirDisk, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  cases i using Fin.cases <;> simp

theorem quad_mir (G : Mat) (v : KV 4) :
    quad (mirDisk * G * mirDisk) (mirDisk *ᵥ v) = quad G v := by
  have t : mirDiskᵀ = mirDisk := by simp [mirDisk]
  unfold quad raised
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv mir_mul,
    ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec v, mir_mul, one_mulVec,
    dotProduct_mulVec, ← mulVec_transpose, t, mulVec_mulVec, mir_mul, one_mulVec]

theorem even (l : Light b g) (f : Solves b g F v)
    (e : ∀ t y, ktx t y ∈ kTube → g (ktx t (-y)) = mirDisk * g (ktx t y) * mirDisk)
    (d : Dir) (hx : x ∈ wide) (n : KS2) :
    F d x (-n) = F d x n := by
  have h : Solves b g (fun d => reflect (F d)) v := by
    refine ⟨fun d => ⟨⟨smooth_reflect (f.fresh d).smooth, fun _ _ => (f.fresh d).center _ _⟩,
      fun _ hx _ => (f.fresh d).cost _ hx _⟩, fun d _ => f.start d _, fun d x hx hne n => ?_⟩
    have a := e _ _ (loc_mem (F d) hx (-n))
    have dn : -(disk x (-n)) = disk x n := by
      rw [disk, show (-n).1 = -n.1 from rfl, smul_neg, neg_neg, disk]
    rw [dn] at a
    rw [loc, reflect, a, ξ, normal_reflect, ← mir_vec, quad_mir]
    exact f.eqn d x hx hne (-n)
  exact uniqueness l l h f (.inl rfl) (fun _ _ => rfl) d hx n

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic

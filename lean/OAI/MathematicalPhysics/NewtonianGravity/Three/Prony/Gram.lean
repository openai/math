module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Prony.Algebra
import OAI.MathematicalPhysics.NewtonianGravity.Orthogonal
import OAI.MathematicalPhysics.NewtonianGravity.Coordinates

/-!
# Distance recovery and exact reconstruction

We implement the Gram argument of §2. Only scalar formulas are needed. This
also gives the finish chart for the stable decoder; it will be important
that it is regular even in limits of normalized data as ordinary transverse
velocity goes to zero.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Prony
open Harmonic
open scoped RealInnerProductSpace ComplexConjugate
variable {d p : ℕ}

/-! ## Horizontal projection and vertical reflection -/

@[expose] public def join (d : ℕ) (b : ℂ) (z : ℝ) : V d :=
  plane d (conj b) + z • axis d 2

public theorem join_apply (d : ℕ) (b : ℂ) (z : ℝ) :
    join d b z = b.re • axis d 0 + (-b.im) • axis d 1 + z • axis d 2 := by
  rw [join, plane_apply, Complex.conj_re, Complex.conj_im]

theorem minus_re (x : V d) : (minus x).re = ⟪axis d 0, x⟫ := by simp [minus_apply]
theorem minus_im (x : V d) : (minus x).im = -⟪axis d 1, x⟫ := by simp [minus_apply]

theorem height_plane (hd : d = 2) (x : V d) : height x = 0 := by
  rw [height_apply, axis_of_ge hd.le, inner_zero_left]

theorem join_minus (hd : d = 2 ∨ d = 3) (x : V d) :
    join d (minus x) (height x) = x := by
  rw [join_apply, minus_re, minus_im, neg_neg, height_apply]
  rcases hd with rfl | rfl
  · rw [axis_of_ge (le_refl 2), smul_zero, add_zero]
    simpa only [Fin.sum_univ_two] using! sum_axis_inner x
  · simpa only [Fin.sum_univ_three] using! sum_axis_inner x

theorem inner_minus (hd : d = 2 ∨ d = 3) (x y : V d) :
    ⟪minus x, minus y⟫ = ⟪x, y⟫ - height x * height y := by
  have h := congrArg (fun z => ⟪z, y⟫) (join_minus hd x)
  rw [← h, join_apply, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, minus_re, minus_im, height_apply]
  ring

theorem minus_flip (x : V d) : minus (flipAxis d 2 x) = minus x := by
  rw [flipAxis_apply, map_sub, map_smul]
  have h : minus (axis d 2) = 0 := by simp [minus_apply]
  rw [h, smul_zero, sub_zero]

/-! ## Finish chart -/

@[expose] public section

/-- Intermediate variables `((b, w, a), c, k)`. In raw outputs, `k` stores
`d_* - a²` in space (one in the plane), `c` stores projection of transverse
velocity divided by squared distance. In the shape data used by the finish
chart, `k` has been replaced by its square root and `c` divided by this square root.
-/
abbrev Pack := (ℂ × ℝ × ℝ) × ℂ × ℝ

def Features.raw (d : ℕ) (x : Features) : Pack :=
  ((x.b, x.w.re, x.a.re), x.b * (x.z + x.a),
    if d = 3 then x.dStar.re - x.a.re ^ 2 else 1)

namespace Pack

variable (x : Pack)

abbrev b := x.1.1
abbrev w := x.1.2.1
abbrev a := x.1.2.2
abbrev c := x.2.1
abbrev k := x.2.2

def normalize : Pack := (x.1, (√x.k)⁻¹ • x.c, √x.k)

def g₁ := ⟪x.b, x.b⟫
def g₂ := ⟪x.c, x.c⟫
def cross := ⟪x.b, x.c⟫

def disc := (x.g₁ - x.g₂) ^ 2 + 4 * x.cross ^ 2

/-- Larger Gram eigenvalue. -/
def top := (x.g₁ + x.g₂ + √x.disc) / 2

def radius (d : ℕ) := (√(if d = 3 then x.top else x.g₁))⁻¹

def u₁ := 1 - x.g₁ / x.top
def u₂ := 1 - x.g₂ / x.top
def u₁₂ := -x.cross / x.top

def heights (d : ℕ) (s : ℝ) : ℝ × ℝ :=
  if d = 3 then
    (s * (x.u₁₂ / √x.u₂), s * √x.u₂)
  else (0, 0)

def render (d : ℕ) (u : ℝ × ℝ) : Site d :=
  let R := x.radius d
  let X := R • join d (R • x.b) u.1
  let U := (R * x.k) • join d (R • x.c) u.2
  (R * x.w, X, U + x.a • X)

def finish (d : ℕ) (s : ℝ) := x.render d (x.heights d s)

def Good (d : ℕ) : Prop :=
  if d = 3 then 0 < x.disc ∧ 0 < x.top ∧ 0 < x.u₂ else 0 < x.g₁

/-- `b, c` encode projections with the same scale. -/
structure Frame (R : ℝ) (e f : V d) : Prop where
  pos : 0 < R
  e_norm : ‖e‖ = 1
  f_norm : d = 3 → ‖f‖ = 1
  orth : d = 3 → ⟪e, f⟫ = 0
  b : x.b = R⁻¹ • minus e
  c : x.c = R⁻¹ • minus f

end Pack

end

namespace Pack.Frame

variable {x : Pack} {R : ℝ} {e f : V d}

theorem g₁ (h : x.Frame R e f) (hd : d = 2 ∨ d = 3) :
    x.g₁ = R⁻¹ ^ 2 * (1 - height e ^ 2) := by
  rw [Pack.g₁, h.b, real_inner_smul_left, real_inner_smul_right, inner_minus hd,
    real_inner_self_eq_norm_sq, h.e_norm, one_pow, ← mul_assoc, ← sq, ← sq]

theorem g₂ (h : x.Frame R e f) (hd : d = 3) :
    x.g₂ = R⁻¹ ^ 2 * (1 - height f ^ 2) := by
  rw [Pack.g₂, h.c, real_inner_smul_left, real_inner_smul_right, inner_minus (.inr hd),
    real_inner_self_eq_norm_sq, h.f_norm hd, one_pow, ← mul_assoc, ← sq, ← sq]

theorem cross (h : x.Frame R e f) (hd : d = 3) :
    x.cross = R⁻¹ ^ 2 * -(height e * height f) := by
  rw [Pack.cross, h.b, h.c, real_inner_smul_left, real_inner_smul_right,
    inner_minus (.inr hd), h.orth hd, zero_sub, ← mul_assoc, ← sq]

theorem disc (h : x.Frame R e f) (hd : d = 3) :
    x.disc = (R⁻¹ ^ 2 * (height e ^ 2 + height f ^ 2)) ^ 2 := by
  rw [Pack.disc, h.g₁ (.inr hd), h.g₂ hd, h.cross hd]
  ring

theorem top (h : x.Frame R e f) (hd : d = 3) : x.top = R⁻¹ ^ 2 := by
  rw [Pack.top, h.g₁ (.inr hd), h.g₂ hd, h.disc hd, Real.sqrt_sq (by positivity)]
  ring

theorem g₁_plane (h : x.Frame R e f) (hd : d = 2) : x.g₁ = R⁻¹ ^ 2 := by
  rw [h.g₁ (.inl hd), height_plane hd]
  ring

theorem radius (h : x.Frame R e f) (hd : d = 2 ∨ d = 3) : x.radius d = R := by
  unfold Pack.radius
  rcases hd with hd | hd
  · rw [ite_eq_right (by omega), h.g₁_plane hd, Real.sqrt_sq (inv_pos.mpr h.pos).le, inv_inv]
  · rw [ite_eq_left hd, h.top hd, Real.sqrt_sq (inv_pos.mpr h.pos).le, inv_inv]

theorem gram (h : x.Frame R e f) (hd : d = 3) :
    x.u₁ = height e ^ 2 ∧ x.u₂ = height f ^ 2 ∧ x.u₁₂ = height e * height f := by
  have hn : R⁻¹ ^ 2 ≠ 0 := pow_ne_zero _ (inv_ne_zero h.pos.ne')
  rw [Pack.u₁, Pack.u₂, Pack.u₁₂, h.top hd, h.g₁ (.inr hd), h.g₂ hd, h.cross hd]
  simp only [mul_neg, neg_neg, mul_div_cancel_left₀ _ hn, sub_sub_cancel]
  exact ⟨trivial, trivial, trivial⟩

public theorem good (h : x.Frame R e f) (hd : d = 2 ∨ d = 3)
    (hn : d = 3 → height f ≠ 0) : x.Good d := by
  have := h.pos
  rcases hd with hd | hd
  · rw [Pack.Good, ite_eq_right (by omega), h.g₁_plane hd]
    positivity
  · rw [Pack.Good, ite_eq_left hd, h.disc hd, h.top hd, (h.gram hd).2.1]
    have := sq_pos_of_ne_zero (hn hd)
    exact ⟨by positivity, by positivity, this⟩

theorem heights (h : x.Frame R e f) (hd : d = 2 ∨ d = 3)
    {s : ℝ} (hs : s ^ 2 = 1) (hf : d = 3 → 0 < s * height f) :
    x.heights d s = (height e, height f) := by
  rcases hd with hd | hd
  · rw [Pack.heights, ite_eq_right (by omega), height_plane hd, height_plane hd]
  have hn := hf hd
  have hu₂ : x.u₂ = (s * height f) ^ 2 := by rw [mul_pow, hs, one_mul, (h.gram hd).2.1]
  rw [Pack.heights, ite_eq_left hd, hu₂, (h.gram hd).2.2, Real.sqrt_sq hn.le]
  rw [← mul_div_assoc, mul_left_comm, mul_div_cancel_right₀ _ hn.ne',
    ← mul_assoc, ← sq, hs, one_mul]

theorem sign_aux {a b c d : ℝ} (ha : a ^ 2 = c ^ 2) (hb : b ^ 2 = d ^ 2) (hab : a * b = c * d) :
    (a, b) = (c, d) ∨ (a, b) = -(c, d) := by
  by_cases hc : c = 0
  · subst c
    have : a = 0 := by simpa using ha
    subst a
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with rfl | rfl
    · left; rfl
    · right; exact Prod.ext (neg_zero.symm) rfl
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with h | h
  · rw [h] at hab
    exact .inl (Prod.ext h (mul_left_cancel₀ hc hab))
  · rw [h, neg_mul, neg_eq_iff_eq_neg, ← mul_neg] at hab
    exact .inr (Prod.ext h (mul_left_cancel₀ hc hab))

theorem unique (h : x.Frame R e f) (hd : d = 2 ∨ d = 3)
    {S : ℝ} {g k : V d} (h' : x.Frame S g k) :
    (height e, height f) = (height g, height k) ∨
      d = 3 ∧ (height e, height f) = -(height g, height k) := by
  rcases hd with hd | hd
  · simp only [height_plane hd, true_or]
  obtain ⟨ha, hb, hab⟩ := h.gram hd
  obtain ⟨ha', hb', hab'⟩ := h'.gram hd
  rw [ha] at ha'
  rw [hb] at hb'
  rw [hab] at hab'
  exact (sign_aux ha' hb' hab').imp_right (And.intro hd)

end Pack.Frame

theorem flip_join (b : ℂ) (u : ℝ) :
    flipAxis d 2 (join d b u) = join d b (-u) := by
  simp [join_apply]

theorem Pack.render_neg (x : Pack) (u : ℝ × ℝ) :
    x.render d (-u) = (x.render d u).reflect := by
  simp only [Site.reflect, render, Site.X, Site.T, Site.β, map_add, map_smul, flip_join]
  rfl

/-! ## Shapes from physical features -/

namespace Site

@[expose] public section

def k (s : Site d) : ℝ := if d = 3 then ‖s.transverse‖ / ‖s.X‖ else 1

theorem k_nonneg (s : Site d) : 0 ≤ s.k := by unfold k; split <;> positivity

def e (s : Site d) : V d := ‖s.X‖⁻¹ • s.X
def f (s : Site d) : V d := (‖s.X‖ * s.k)⁻¹ • s.transverse

def raw (s : Site d) : Pack := s.features.raw d

def shape (s : Site d) : Pack := s.raw.normalize

end

variable {s : Site d}

public theorem norm_pos (h : s.node ≠ 0) : 0 < ‖s.X‖ :=
  lt_of_le_of_ne (norm_nonneg _) (norm_ne h).symm

public theorem k_pos (h : s.node ≠ 0) (ht : d = 3 → s.transverse ≠ 0) : 0 < s.k := by
  unfold k
  split
  · exact div_pos (norm_pos_iff.mpr (ht ‹_›)) (norm_pos h)
  · exact zero_lt_one

theorem orth (h : s.node ≠ 0) : ⟪s.X, s.transverse⟫ = 0 := by
  rw [transverse, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    a, div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne h)), sub_self]

theorem norm_transverse (h : s.node ≠ 0) :
    ‖s.transverse‖ ^ 2 = ‖s.T‖ ^ 2 - s.a ^ 2 * ‖s.X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have ip : ⟪s.T, s.X⟫ = s.a * ‖s.X‖ ^ 2 := by
    rw [a, div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne h)), real_inner_comm]
  nth_rw 1 [transverse]
  rw [inner_sub_left, real_inner_smul_left, orth h, mul_zero, sub_zero,
    transverse, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
    ip, ← mul_assoc, ← sq]

public theorem raw_k (h : s.node ≠ 0) : s.raw.k = s.k ^ 2 := by
  simp only [Pack.k, raw, Features.raw, features, Features.dStar, Features.a, k]
  split
  · rw [Complex.ofReal_re, Complex.ofReal_re, dStar, div_pow, norm_transverse h, sub_div,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne h))]
  · rw [one_pow]

theorem raw_c (h : s.node ≠ 0) :
    s.raw.c = (‖s.X‖⁻¹) ^ 2 • minus s.transverse := by
  change s.node * (s.z + s.a) = _
  rw [node, z, transverse, map_sub, map_smul, Complex.real_smul, Complex.real_smul]
  simp only [Complex.ofReal_pow, Complex.ofReal_inv]
  have hx := Complex.ofReal_ne_zero.mpr (norm_ne h)
  have hh := minus_ne h
  field_simp
  ring

public theorem shape_k (h : s.node ≠ 0) : s.shape.k = s.k := by
  change √s.raw.k = _
  rw [raw_k h, Real.sqrt_sq s.k_nonneg]

public theorem node_eq : s.node = ‖s.X‖⁻¹ • minus s.e := by
  rw [node, e, map_smul, smul_smul, ← sq, inv_pow, Complex.real_smul,
    Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

public theorem e_norm (h : s.node ≠ 0) : ‖s.e‖ = 1 := by
  rw [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne h)]

public theorem radius_k (h : s.node ≠ 0) (hd : d = 3) :
    ‖s.X‖ * s.k = ‖s.transverse‖ := by
  rw [k, ite_eq_left hd, mul_div_cancel₀ _ (norm_ne h)]

public theorem frame (h : s.node ≠ 0) (hk : 0 < s.k) :
    s.shape.Frame ‖s.X‖ s.e s.f where
  pos := norm_pos h
  e_norm := e_norm h
  f_norm hd := by
    have hpos := mul_pos (norm_pos h) hk
    rw [f, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), ← radius_k h hd,
      inv_mul_cancel₀ hpos.ne']
  orth _ := by
    rw [e, f, real_inner_smul_left, real_inner_smul_right, orth h, mul_zero, mul_zero]
  b := node_eq
  c := by
    change (√s.raw.k)⁻¹ • s.raw.c = _
    rw [raw_k h, Real.sqrt_sq s.k_nonneg, raw_c h, f, map_smul,
      smul_smul, smul_smul, mul_inv, sq, mul_comm s.k⁻¹, mul_assoc]

def heights (s : Site d) := (height s.e, height s.f)

theorem render (hd : d = 2 ∨ d = 3) (h : s.node ≠ 0) (hk : 0 < s.k) :
    s.shape.render d s.heights = s := by
  have hf := frame h hk
  dsimp only [Pack.render, heights]
  rw [hf.radius hd, hf.b, hf.c, smul_inv_smul₀ (norm_ne h), smul_inv_smul₀ (norm_ne h),
    join_minus hd, join_minus hd, e, smul_inv_smul₀ (norm_ne h), shape_k h, f,
    smul_inv_smul₀ (mul_ne_zero (norm_ne h) hk.ne'), transverse]
  change (‖s.X‖ * (s.β / ‖s.X‖), s.X, s.T - s.a • s.X + s.a • s.X) = _
  rw [mul_div_cancel₀ _ (norm_ne h), sub_add_cancel]

public theorem finish (hd : d = 2 ∨ d = 3) (h : s.node ≠ 0) (hk : 0 < s.k)
    {sg : ℝ} (hsg : sg ^ 2 = 1)
    (ht : d = 3 → 0 < sg * height s.transverse) :
    s.shape.finish d sg = s := by
  have hgt (hd : d = 3) : 0 < sg * height s.f := by
    rw [f, map_smul, smul_eq_mul, mul_left_comm]
    exact mul_pos (inv_pos.mpr (mul_pos (norm_pos h) hk)) (ht hd)
  rw [Pack.finish, (frame h hk).heights hd hsg hgt]
  exact render hd h hk

theorem unique (hd : d = 2 ∨ d = 3) (h : s.node ≠ 0) (hk : 0 < s.k)
    {t : Site d} (he : t.features = s.features) :
    t = s ∨ d = 3 ∧ t = s.reflect := by
  have ht : t.node ≠ 0 := by
    have e : t.node = s.node := congrArg Features.b he
    rwa [e]
  have e : t.shape = s.shape := by unfold shape raw; rw [he]
  have hkt : 0 < t.k := by rwa [← shape_k ht, e, shape_k h]
  have rt := render hd ht hkt
  have rs := render hd h hk
  have hf := frame ht hkt
  rw [e] at rt hf
  have hes : t.heights = s.heights ∨ d = 3 ∧ t.heights = -s.heights :=
    hf.unique hd (frame h hk)
  rcases hes with hh | ⟨hd, hh⟩
  · left
    rw [hh, rs] at rt
    exact rt.symm
  · right
    rw [hh, Pack.render_neg, rs] at rt
    exact ⟨hd, rt.symm⟩

end Site

/-! ## Exact reconstruction -/

namespace Scene

def perm (y : Scene p d) (σ : Equiv.Perm (Fin p)) : Scene p d :=
  (y.1 ∘ σ, y.2.1 ∘ σ, y.2.2 ∘ σ)

abbrev path (t : ℝ) (s : Site d) := s.move t

theorem path_reflect (s : Site d) (t : ℝ) (m : ℕ) :
    (path t s.reflect).contribution m = (path t s).contribution m := by
  have he : (path t s.reflect).X = flipAxis d 2 (path t s).X := by
    simp only [Site.X, Site.T, path, Site.move, Site.reflect, map_add, map_smul]
  unfold Site.contribution Site.weight Site.node
  rw [he, minus_flip, (isOrth_flipAxis d _).norm_map]
  rfl

theorem symmetry {x y : Scene p d} (σ : Equiv.Perm (Fin p))
    (h : ∀ i, y.site (σ i) = x.site i ∨ d = 3 ∧ y.site (σ i) = (x.site i).reflect) :
    y.data = x.data := by
  have hm (m) : (fun t => (y.move t).moment m) = (fun t => (x.move t).moment m) := by
    funext t
    rw [moment, moment, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (path t (y.site (σ i))).contribution m = (path t (x.site i)).contribution m
    rcases h i with he | ⟨_, he⟩
    · rw [he]
    · rw [he, path_reflect]
  unfold data readout
  simp only [hm]

public theorem Positive.weight_ne {x : Scene p d} (h : x.Positive) (i : Fin p) :
    x.features.w i ≠ 0 :=
  Complex.ofReal_ne_zero.mpr
    (div_ne_zero (h.beta i).ne' (norm_ne_zero_iff.mpr (h.nz i)))

end Scene

/-- Applying the reconstruction hypothesis under linear independence. -/
public theorem Site.transverse_ne {s : Site d} (h : LinearIndependent ℝ ![s.T, s.X]) :
    s.transverse ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm ((linearIndependent_fin2.mp h).2 s.a))

/-- Even if some paths are radial, each nonradial path is determined in space. -/
public theorem reconstruction_sitewise (hd : d = 2 ∨ d = 3)
    {x y : Scene p d} (hx : x.Positive) (hinj : Function.Injective x.node)
    (hn : ∀ i, x.node i ≠ 0) (h : y.data = x.data) :
    ∃ σ : Equiv.Perm (Fin p), ∀ i, y.features (σ i) = x.features i ∧
      ((d = 3 → (x.site i).transverse ≠ 0) →
        y.site (σ i) = x.site i ∨ d = 3 ∧ y.site (σ i) = (x.site i).reflect) := by
  have hg : x.features.Good := ⟨hinj, hn, hx.weight_ne⟩

  -- Prony separation puts the two lists of nodes in correspondence.
  have h0 (j : Fin (2 * p)) : x.features.s0 (2 + j) = y.features.s0 (2 + j) := by
    rw [← Scene.readout_zero, ← Scene.readout_zero]
    exact congrArg (fun g => g.1 j) h.symm
  obtain ⟨σ, hσ⟩ := nodes_perm (b' := y.features.b) (w' := y.features.w) hg.inj hg.b hg.w h0

  -- Align sites of the second scene. All features agree by confluent separation.
  let z := y.perm σ
  have hb : x.features.b = z.features.b := funext fun i => (hσ i).1
  have hw : x.features.w = z.features.w := funext fun i => (hσ i).2
  have hn' : ∀ i, z.node i ≠ 0 := show ∀ i, z.features.b i ≠ 0 from hb ▸ hg.b
  have hz : y.data = z.data := Scene.symmetry σ (fun _ => .inl rfl)
  have he : z.features = x.features := by
    symm
    apply Atoms.sample_inj_labeled (d := d) hg hb hw
    rw [← Scene.data_eq_sample hn, ← Scene.data_eq_sample hn', ← hz, h]
  exact ⟨σ, fun i => ⟨congrFun he i, fun ht =>
    Site.unique hd (hn i) (Site.k_pos (hn i) ht) (congrFun he i)⟩⟩

/-- Exact reconstruction theorem of §2. Nonzero transverse velocity is
the spatial hypothesis of linear independence. -/
public theorem reconstruction (hd : d = 2 ∨ d = 3)
    {x : Scene p d} (hx : x.Positive)
    (hinj : Function.Injective x.node) (hn : ∀ i, x.node i ≠ 0)
    (ht : d = 3 → ∀ i, x.transverse i ≠ 0)
    (y : Scene p d) :
    y.data = x.data ↔ ∃ σ : Equiv.Perm (Fin p), ∀ i,
      y.site (σ i) = x.site i ∨ d = 3 ∧ y.site (σ i) = (x.site i).reflect := by
  refine ⟨fun h => ?_, fun ⟨σ, hσ⟩ => Scene.symmetry σ hσ⟩
  obtain ⟨σ, hσ⟩ := reconstruction_sitewise hd hx hinj hn h
  exact ⟨σ, fun i => (hσ i).2 (fun hd => ht hd i)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.Prony

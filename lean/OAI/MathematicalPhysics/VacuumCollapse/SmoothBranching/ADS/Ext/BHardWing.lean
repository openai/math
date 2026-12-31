module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Rosen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# The Rosen profile of a stave wing

Using the Rosen identities for a posed on-rail profile. Some exact
identities for boosted volume and screen data. Also conversions
between `K` and `KC` notation. At the end are small price, arc
and lift rules for the Rosen formulas: use `open scoped Armor.Coin`
to load zmove rules.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

section

open ZoomCalc Filter
open scoped Matrix

variable [Zoom]

namespace SW.Rosen

/-! ## Casting -/

open ZoomCalc.KC

theorem c_half : ofK EE.half = EE.half := by simp [EE.half]

theorem c_vec (x : K) (y : Vec2 K) (z : K) :
    cvec (vec x y z) = vec (ofK x) (cvec y) (ofK z) := by
  funext i
  fin_cases i <;> rfl

theorem c_metric (Γ : Mat2 K) :
    cmat (metric Γ) = metric (cmat Γ) := by
  change (show Fin 4 → Vec KC from _) = _
  funext i
  change cvec _ = _
  fin_cases i
  · simpa using! c_vec 0 0 (-1)
  · simpa using! c_vec 0 (Γ 0) 0
  · simpa using! c_vec 0 (Γ 1) 0
  · simpa using! c_vec (-1) 0 0

theorem c_evolve (G Γ' pol : Mat2 K) :
    cmat (evolve G Γ' pol) = evolve (cmat G) (cmat Γ') (cmat pol) := by
  simp [evolve, c_half]

theorem c_mom (G : Mat2 K) (v : Vec2 K) (l : K) :
    cvec (mom G v l) = mom (cmat G) (cvec v) (ofK l) := by
  rw [mom, mom, cvec_smul, c_vec, ofK_one, omega, omega, ofK_mul, c_half,
    c_dotProduct, cvec_mulVec]

theorem c_co (Γ pol : Mat2 K) (v : Vec2 K) (i) :
    cvec (co Γ pol v i) = co (cmat Γ) (cmat pol) (cvec v) i := by
  simp only [co, c_vec, cvec_mulVec, ofK_zero, c_dotProduct]
  rfl

theorem c_gauge (il : K) : cvec (gauge il) = gauge (ofK il) := by simp [gauge, c_vec]

theorem c_sym (v w : Vec K) :
    cmat (EE.sym v w) = EE.sym (cvec v) (cvec w) := by
  ext i j : 1
  simp [EE.sym]

theorem c_pols (c : Fin 2 → Vec K) (j) :
    cmat (pols c j) = pols (fun i => cvec (c i)) j := by
  unfold pols
  split
  · rw [cmat_sub, cmat_vecMulVec, cmat_vecMulVec]
  · rw [c_sym]

theorem c_sq (u : Mat K) (p : Vec K) :
    ofK (SW.sq u p) = SW.sq (cmat u) (cvec p) := by
  rw [SW.sq, SW.sq, c_dotProduct, cvec_mulVec]

end SW.Rosen

namespace Wing
open ZoomCalc.KC SW.Rosen DSL Stave

/-- Fixed wing offset and launch. -/
def profile (f : Wing K) (g : K4 → M4) (z : K) (l : Launch K) : Profile where
  Γ s := cmat (f.screen g 0 z (l, s))
  G s := cmat ((f.screen g 0 z (l, s))⁻¹)
  pol s := cmat (f.pol z (l, s))
  amp s := ofK ((f.area g 0 z (l, s))⁻¹)

variable {f : Wing K} {g : K4 → M4} {r : Gear} {z : K} {l : Launch K} {s : K}

theorem Posed.profile_norm (h : f.Posed r g z (l, s)) :
    (f.profile g z l).amp s ^ 4 * ((f.profile g z l).Γ s).det = 1 := by
  simp only [profile]
  rw [← c_det, ← ofK_pow, inv_pow, h.area_pow, ← ofK_mul, inv_mul_cancel₀ h.det_screen_pos.ne',
    ofK_one]

theorem Posed.profile_good (h : f.Posed r g z (l, s)) :
    (f.profile g z l).Good s := by
  constructor <;> simp only [profile]
  · rw [Matrix.IsSymm, ← cmat_transpose, h.screen_symm]
  · rw [← cmat_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_screen_pos.ne'),
      cmat_one]
  · rw [← cmat_transpose, ← cmat_mul, ← cmat_mul, h.orthonormal, cmat_one]
  · intro e
    change (f.profile g z l).amp s = 0 at e
    simpa [e] using h.profile_norm

private theorem band (hz : z ∈ r.window) : z ∈ r.band (-1) 1 := by
  unfold Gear.window Gear.band at *
  split_ifs at * <;> try assumption
  obtain ⟨k, hk, h₁, h₂⟩ := hz
  exact ⟨k, hk, by linarith, by linarith⟩

private theorem slice {A : Type} [Arcs A] {p q : ℝ} {f : K × Coord K → A}
    (hf : Hol f (disc p z ×ˢ disc q (l, s))) :
    HolAt (fun a => f (z, a)) (l, s) :=
  ⟨q, hf.comp ((Hol.const z).pair Hol.id) (fun _ h => ⟨by simp, h⟩)⟩

theorem Rich.profile_at [ArcTheory] (h : f.Rich r g) (hz : z ∈ r.window) (hl : f.Lit (l, s)) :
    (f.profile g z l).At s := by
  have hp := h.posed (band hz) hl
  have hh := h.posed_hol hz hl
  have d : HasDifZ (fun s => (l, s)) s 1 (0, 1) :=
    (HasDifZ.const l).pair .id
  have dΓ := (d.comp (slice hh.screen)).cmat
  have hv : ∀ᶠ s' in nhdsZ s, f.Posed r g z (l, s') := by
    filter_upwards [disc_mem_nhdsZ r.b] with s' hs'
    exact h.posed (band hz) (h.lit_disc hl (by rw [disc_prod]; exact ⟨by simp, hs'⟩))
  apply Profile.At.of_norm (hv.mono fun _ h => h.profile_good) (hv.mono fun _ h => h.profile_norm)
  · exact dΓ.congr_value dΓ.difZ.symm
  · have dG := (d.comp (slice hh.screen_inv)).cmat
    exact dG.congr_value dG.difZ.symm
  · have dA := (d.comp (slice hh.area_inv)).linear (Algebra.linearMap K KC)
    exact dA.congr_value dA.difZ.symm
  · refine ((d.comp (slice (h.smooth.pol.hol z (l, s)))).cmat).congr_value ?_
    simp only [Function.uncurry, profile] at dΓ ⊢
    rw [dΓ.difZ, hp.dif_pol, ← c_evolve]
    congr 1
    simp [evolve, EE.half, neg_div]

private theorem det_eq (M : M4) (hs : M.IsSymm) (hr : ∀ i, M 3 i = if i = 0 then -1 else 0) :
    M.det = -(M.submatrix ys ys).det := by
  rw [M.det_succ_row 3, Finset.sum_eq_single 0 (fun i _ hi => by simp [hr, hi]) (by simp), hr]
  norm_num
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  have t (i) : M i 3 = if i = 0 then -1 else 0 := (hs.apply 3 i).trans (hr i)
  simp +decide [t, Fin.succAbove, ys, show Fin.succ (2 : Fin 3) = 3 from rfl]
  rw [sub_eq_add_neg, add_comm]

theorem Posed.abs_det_frame_mul_volume {a : Coord K} (h : f.Posed r g z a)
    (hg : Nominal r g) :
    |(f.frame 0 z a).det| * volume (g (f.hit z a)) =
      f.area g 0 z a ^ 2 := by
  rw [volume]
  apply (sq_eq_sq₀ (mul_nonneg (_root_.abs_nonneg _) (K.sqrt_nonneg _)) (sq_nonneg _)).mp
  have hs : (f.metric g 0 z a).IsSymm := by
    simp only [metric, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hg.symm, mul_assoc]
  rw [mul_pow, _root_.sq_abs, K.sq_sqrt (neg_nonneg.mpr (hg.det_neg _).le), ← pow_mul]
  change _ = _ ^ 4
  rw [h.area_pow, screen, ← neg_eq_iff_eq_neg.mpr (det_eq _ hs h.rosen)]
  simp only [metric, Matrix.det_mul, Matrix.det_transpose]
  ring

end Wing

namespace Pen.Armor.R

open SW SW.Rosen EE

/-! ## Algebra with Rosen blocks -/

omit [Zoom] in section
variable {A : Type} [CommRing A]

theorem metric_symm {Γ : Mat2 A} (h : Γ.IsSymm) : (metric Γ).IsSymm := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> first | rfl | exact h.apply _ _

theorem vec_dot (a c d f : A) (b e : Vec2 A) :
    vec a b c ⬝ᵥ vec d e f = a * d + b ⬝ᵥ e + c * f := by
  simp [dotProduct, vec, Fin.sum_univ_four, add_assoc]

theorem metric_mulVec (G : Mat2 A) (a c : A) (b : Vec2 A) :
    metric G *ᵥ vec a b c = vec (-c) (G *ᵥ b) (-a) := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, metric, vec, dotProduct, Fin.sum_univ_four]

theorem vec_smul (a c : A) (b : Vec2 A) (t : A) :
    t • vec a b c = vec (t * a) (t • b) (t * c) := by
  funext i
  fin_cases i <;> rfl

theorem gauge_dot (a c : A) (b : Vec2 A) (il : A) :
    vec a b c ⬝ᵥ gauge il = a * il := by simp [gauge, vec_dot]

theorem metric_inv {Γ G : Mat2 A} (h : Γ * G = 1) :
    metric Γ * metric G = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨a, b, c, e⟩ : ∃ a b c, (Pi.single i 1 : Vec A) = vec a b c := by
    generalize (Pi.single i 1 : Vec A) = v
    exact ⟨v 0, ![v 1, v 2], v 3, by funext j; fin_cases j <;> rfl⟩
  rw [e, ← Matrix.mulVec_mulVec, metric_mulVec, metric_mulVec, Matrix.mulVec_mulVec, h]
  simp

theorem pair_vecMulVec (G : Mat2 A) (u v : Vec2 A) :
    EE.pair G (Matrix.vecMulVec u v) = u ⬝ᵥ (G *ᵥ v) := by
  simp only [EE.pair, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_left_comm]

theorem pair_sub (G M N : Mat2 A) :
    EE.pair G (M - N) = EE.pair G M - EE.pair G N := by
  simp [EE.pair, mul_sub, Finset.sum_sub_distrib]

theorem pair_smul (G M : Mat2 A) (a : A) : EE.pair G (a • M) = a * EE.pair G M := by
  simp only [EE.pair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

end

/-- Momentum formed with three moments. -/
def press (G : Mat2 K) (a : K) (t : Vec2 K) (l : Mat2 K) : Vec K :=
  vec a t (half * EE.pair G l)

theorem press_sq (G : Mat2 K) (a : K) (t : Vec2 K) (l : Mat2 K) :
    SW.sq (metric G) (press G a t l) = -EE.pair G (a • l - Matrix.vecMulVec t t) := by
  rw [SW.sq, press, metric_mulVec, vec_dot, pair_sub, pair_smul, pair_vecMulVec,
    show (half : K) = 2⁻¹ by simp [half]]
  ring

theorem press_mom (G : Mat2 K) (a : K) (v : Vec2 K) :
    press G a (a • v) (a • Matrix.vecMulVec v v) = mom G v a := by
  rw [press, pair_smul, pair_vecMulVec, mom, vec_smul, mul_one, omega, mul_left_comm half]

end Pen.Armor.R
end

namespace Pen.Armor

open ZoomCalc SW SW.Rosen
open scoped Matrix

variable [Zoom]

variable {p q : ℝ}

/-! ## Prices -/

theorem price_vec {x z : K} {y} (hx : Price p x) (hy : Price p y) (hz : Price p z) :
    Price p (vec x y z) := by
  refine price_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact hx
  · exact hy.apply 0
  · exact hy.apply 1
  · exact hz

theorem price_gauge {x : K} (h : Price p x) : Price p (gauge x) :=
  price_vec h Price.zero Price.zero

theorem price_metric {Γ : Mat2 K} (hp : p ≤ 0) (h : Price p Γ) : Price p (metric Γ) := by
  have row (i) : Price p (Γ i) := price_pi_iff.mpr fun j => h.entry i j
  have one : Price p (-1 : K) := Price.one.neg.mono hp
  refine price_matrix_iff.mpr fun i j => ?_
  fin_cases i
  · exact (price_vec Price.zero Price.zero one).apply j
  · exact (price_vec Price.zero (row 0) Price.zero).apply j
  · exact (price_vec Price.zero (row 1) Price.zero).apply j
  · exact (price_vec one Price.zero Price.zero).apply j

theorem price_co {Γ pol : Mat2 K} {v} (h : Price p Γ) (g : Price q pol) (hv : Price p v) :
    Price (p + q) (co Γ pol v) := by
  refine price_pi_iff.mpr fun i => ?_
  have col : Price q (polᵀ i) := price_pi_iff.mpr fun j => g.entry j i
  refine price_vec Price.zero (h.mulVec col) ?_
  rw [dotProduct_comm]
  exact Price.sum fun j _ => (hv.apply j).mul (col.apply j)

theorem price_vecMulVec {ι κ : Type} {v : ι → K} {w : κ → K}
    (h : Price p v) (g : Price q w) : Price (p + q) (Matrix.vecMulVec v w) :=
  price_matrix_iff.mpr fun i j => (h.apply i).mul (g.apply j)

theorem price_pols {c : Fin 2 → Vec K} (h : Price p c) :
    Price (p + p) (pols c) := by
  have pair (i j) := price_vecMulVec (h.apply i) (h.apply j)
  refine price_pi_iff.mpr fun j => ?_
  rw [pols]
  split
  · exact (pair _ _).sub (pair _ _)
  · exact (pair _ _).add (pair _ _)

/-! ## Regularity -/

namespace Coin
open scoped ZoomCalc.ZMove

@[scoped zmove]
theorem arc_mulVec {ι κ : Type} [Fintype κ] {A : K → Matrix ι κ K} {v}
    (h : Arc A) (g : Arc v) : Arc (fun t => A t *ᵥ v t) := by
  unfold Matrix.mulVec
  zmove [h, g]

section

variable {ι κ : Type} {v : K → ι → K} {w : K → κ → K} {A : K → Matrix ι κ K}
variable {x z : K → K} {y : K → Vec2 K} {Γ G : K → Mat2 K}
variable {c : K → Fin 2 → Vec K}

@[scoped zmove]
theorem arc_cvec (hv : Arc v) :
    Arc (fun t => KC.cvec (v t)) := by
  unfold KC.cvec
  zmove [hv]

@[scoped zmove]
theorem arc_cmat (hA : Arc A) :
    Arc (fun t => KC.cmat (A t)) := by
  unfold KC.cmat Matrix.map
  zmove [hA]

@[scoped zmove]
theorem arc_vec (hx : Arc x) (hy : Arc y) (hz : Arc z) :
    Arc (fun t => vec (x t) (y t) (z t)) := by
  unfold vec
  zmove [hx, hy, hz]

@[scoped zmove]
theorem arc_gauge (hx : Arc x) :
    Arc (fun t => gauge (x t)) := by
  unfold gauge
  zmove [hx]

@[scoped zmove]
theorem arc_metric (hΓ : Arc Γ) :
    Arc (fun t => metric (Γ t)) := by
  unfold metric
  zmove [hΓ]

@[scoped zmove]
theorem arc_co (hΓ : Arc Γ) (hG : Arc G) (hy : Arc y) :
    Arc (fun t => co (Γ t) (G t) (y t)) := by
  unfold co
  zmove [hΓ, hG, hy]

@[scoped zmove]
theorem arc_vecMulVec (hv : Arc v) (hw : Arc w) :
    Arc (fun t => Matrix.vecMulVec (v t) (w t)) := by
  unfold Matrix.vecMulVec
  zmove [hv, hw]

@[scoped zmove]
theorem arc_pols (hc : Arc c) :
    Arc (fun t => pols (c t)) := by
  unfold pols EE.sym
  zmove [hc]

end

section

variable {X R : Type} [Reps X R] {D : Set X}
variable {ι κ : Type} {v : X → ι → K} {w : X → κ → K} {A : X → Matrix ι κ K}
variable {x z : X → K} {y : X → Vec2 K} {Γ G : X → Mat2 K}
variable {c : X → Fin 2 → Vec K}

@[scoped zmove]
theorem lifts_cvec (hv : LiftsOn v D) :
    LiftsOn (fun t => KC.cvec (v t)) D := by
  unfold KC.cvec
  zmove [hv]

@[scoped zmove]
theorem lifts_cmat (hA : LiftsOn A D) :
    LiftsOn (fun t => KC.cmat (A t)) D := by
  unfold KC.cmat Matrix.map
  zmove [hA]

@[scoped zmove]
theorem lifts_vec (hx : LiftsOn x D) (hy : LiftsOn y D) (hz : LiftsOn z D) :
    LiftsOn (fun t => vec (x t) (y t) (z t)) D := by
  unfold vec
  zmove [hx, hy, hz]

@[scoped zmove]
theorem lifts_gauge (hx : LiftsOn x D) :
    LiftsOn (fun t => gauge (x t)) D := by
  unfold gauge
  zmove [hx]

@[scoped zmove]
theorem lifts_metric (hΓ : LiftsOn Γ D) :
    LiftsOn (fun t => metric (Γ t)) D := by
  unfold metric
  zmove [hΓ]

@[scoped zmove]
theorem lifts_co (hΓ : LiftsOn Γ D) (hG : LiftsOn G D) (hy : LiftsOn y D) :
    LiftsOn (fun t => co (Γ t) (G t) (y t)) D := by
  unfold co
  zmove [hΓ, hG, hy]

@[scoped zmove]
theorem lifts_vecMulVec (hv : LiftsOn v D) (hw : LiftsOn w D) :
    LiftsOn (fun t => Matrix.vecMulVec (v t) (w t)) D := by
  unfold Matrix.vecMulVec
  zmove [hv, hw]

@[scoped zmove]
theorem lifts_pols (hc : LiftsOn c D) :
    LiftsOn (fun t => pols (c t)) D := by
  unfold pols EE.sym
  zmove [hc]

end

end Coin

end Pen.Armor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

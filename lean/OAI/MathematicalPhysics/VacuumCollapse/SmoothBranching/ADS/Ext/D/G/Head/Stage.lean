module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Phrase

/-!
# Meridian projections for transition phases

Oscillator frequencies can be transformed in each hue at pitch
scale. The meridian frame gives a common basis for adding
frequencies and doing transfers through other pitches.
We calculate the contributions of soft colors, the mask
harmonics, including the calibration of the counter speed
and drive in the secular case. Then we do hard colors,
including all mixture boosts. This finishes the pitch
certificate (`Heads`). Cf. ADS `dann`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open Classical

open Ultra ZoomCalc DSL D.Geo DSL.Geo T.Glide
open scoped Matrix BandPrice

variable [Zoom]
namespace Roll

/-! ## Projection estimate -/

/-- Normalized frame projection. -/
def proj (n : K) (N : Geo.Mat K) : K4 →ₗ[K] K4 :=
  n⁻¹ • Nᵀ.mulVecLin

theorem proj_eq (n N p) : proj n N p = n⁻¹ • (Nᵀ *ᵥ p) := rfl

theorem proj_mul (n N M p) : proj n (N*M) p = Mᵀ *ᵥ proj n N p := by
  rw [proj_eq, proj_eq, Matrix.mulVec_smul, Matrix.transpose_mul, Matrix.mulVec_mulVec]

theorem scale_proj {n} (e : n ≠ 0) (N p) : n • proj n N p = Nᵀ *ᵥ p :=
  smul_inv_smul₀ e _

theorem proj_mul_left (n k N p) : proj (k*n) N p = k⁻¹ • proj n N p := by
  rw [proj_eq, proj_eq, mul_inv, mul_smul]

theorem err_proj {n w v N p m q} (e : Ease w (proj n N p) m)
    (t : ExactPrice (-v) n) (h : q = n • m) :
    Price (w-v) (Nᵀ *ᵥ p - q) := by
  rw [h, ← scale_proj t.low.ne_zero, ← smul_sub, sub_eq_add_neg w, add_comm w]
  exact t.price.smul e.err

private theorem mer_low {a : K} (h : Price 0 a) {v : K4} {w}
    (p : Price w ((mer a)ᵀ *ᵥ v)) : Price w v := by
  let M := !![0, 1, 0, 0; 0, -a, 1, 0; 0, 0, 0, 1; 1, a^2/2, -a, 0]
  have e : M * (mer a)ᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, mer, Matrix.mul_apply, Fin.sum_univ_four]
    ring
  have t : Price 0 M := by unfold M; ezprice [h]
  simpa only [zero_add, Matrix.mulVec_mulVec, e, Matrix.one_mulVec] using t.mulVec p

theorem mer_ease {w} (pos : 0 < w) {a M} (pa : Price 0 a)
    (delta : Price w (M - mer a)) (x y : K4) :
    Ease w (Mᵀ *ᵥ x) ((mer a)ᵀ *ᵥ y) ↔ Ease w x y := by
  have h : Ease w Mᵀ (mer a)ᵀ :=
    .of_right (fun i j => mer_price pa j i) (fun i j => delta j i) pos.le
  refine ⟨fun e => ?_, h.mulVec⟩
  have p : Price 0 x := by
    by_cases z : x = 0
    · rw [z]; exact .zero
    obtain ⟨q, t⟩ := exists_exact z
    have d := h.err.mulVec t.price
    rw [Matrix.sub_mulVec] at d
    have m : Price (min 0 (w+q)) x := by
      apply mer_low pa
      rw [← sub_sub_self (Mᵀ *ᵥ x) ((mer a)ᵀ *ᵥ x)]
      exact (e.left.mono (min_le_left ..)).sub (d.mono (min_le_right ..))
    exact t.price.mono ((min_le_iff.mp (m.le t.low)).resolve_right
      (not_le.mpr (lt_add_of_pos_left _ pos)))
  refine ⟨p, mer_low pa e.right, mer_low pa ?_⟩
  rw [Matrix.mulVec_sub]
  exact ((h.mulVec (.refl p)).symm.trans e).err

variable [Request] [Design] [Forecast] {m : Menu}

/-- Normalized frame model with error at a specified price. -/
def Flash (b : Roll m K) (f w : ℝ) (x : K4) (n : K) (p y : K4) : Prop :=
  ∀ ⦃N⦄, b.Frame f x N → Ease w (proj n N p) y

variable {b : Roll m K} {f w : ℝ} {x : K4}

namespace Flash
variable {n : K} {p q y z : K4}

theorem mono (e : b.Flash f w x n p y) {v} (h : v ≤ w) : b.Flash f v x n p y :=
  fun _ k => (e k).mono h

theorem add (e : b.Flash f w x n p y) (d : b.Flash f w x n q z) :
    b.Flash f w x n (p+q) (y+z) := by
  intro _ k; rw [map_add]; exact (e k).add (d k)

theorem sum {ι : Type} {S : Finset ι} {p y : ι → K4}
    (e : ∀ i ∈ S, b.Flash f w x n (p i) (y i)) :
    b.Flash f w x n (∑ i ∈ S, p i) (∑ i ∈ S, y i) := by
  intro _ k; rw [map_sum]; exact .sum fun i h => e i h k

theorem scale (e : b.Flash f w x n p y) {u} (h : u ≠ 0) :
    b.Flash f w x (u*n) (u • p) y := by
  intro _ k; rw [proj_mul_left, map_smul, inv_smul_smul₀ h]; exact e k

theorem plus (e : b.Flash f w x n p y) (pos : 0 ≤ w) {v} (l : Low (-v) n)
    (h : ∀ N, b.Frame f x N → Price (w-v) (Nᵀ *ᵥ q)) :
    b.Flash f w x n (p+q) y := by
  rw [← add_zero y]
  refine e.add ?_
  intro N k
  refine .of_right .zero ?_ pos
  rw [sub_zero, proj_eq]
  ezprice [l, h N k]

theorem frame (e : b.Flash f w x n p y) {v} (t : ExactPrice (-v) n) (hz : z = n • y)
    {N} (k : b.Frame f x N) : Price (w-v) (Nᵀ *ᵥ p - z) :=
  err_proj (e k) t hz

theorem speed (e : b.Flash f (clarity m f) x n p y) (pos : 0 ≤ clarity m f)
    {v} (t : ExactPrice (-v) n) (hz : z = n • y)
    {c X} (i : b.Incoming f x c X) (pc : Price 0 c) :
    Price (clarity m f - v) (p ⬝ᵥ X - z ⬝ᵥ tangent c) := by
  rcases i with ⟨N, u, k, d, rfl⟩
  have h := ((e k).dot (.of_right (by unfold tangent; ezprice [pc]) d pos)).err
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hz,
    ← scale_proj t.low.ne_zero, smul_dotProduct, smul_dotProduct, ← smul_sub,
    sub_eq_add_neg (clarity m f), add_comm (clarity m f)]
  exact t.price.smul h

end Flash

variable {h : Hue m} {a : Coord K}

namespace Climate
open Temper
variable [Pen.Press] (r : b.Climate f)
include r

theorem clarity_pos : 0 < clarity m f := by eprice [r.pos]
theorem tol_le : tol m f ≤ clarity m f := by eprice [r.pos]

variable [ArcTheory]

/-- Transfer a normalized model back and forth between
the chart at pitch scale and the meridian frame. -/
theorem at_lit (pos : 0 < w) (wi : w ≤ clarity m f) (l : b.Lit h a)
    {p y z n} (hy : y = (mer (b.angle h))ᵀ *ᵥ z) :
    b.Flash f w ((b.chart h).pos a) n p y ↔ Ease w (proj n (b.columns h a) p) z := by
  subst y
  have e {N} (k : b.Frame f ((b.chart h).pos a) N) :
      Ease w (proj n N p) ((mer (b.angle h))ᵀ *ᵥ z) ↔
        Ease w (proj n (b.columns h a) p) z := by
    have inv : (b.columns h a)⁻¹ * b.columns h a = 1 :=
      scale_inverse ((r.port _).inverse l).1 r.pitchTag.low.ne_zero
    rw [← mer_ease pos (r.angle_price h) ((k h a l rfl).mono wi) _ z,
      ← proj_mul, ← mul_assoc, mul_eq_one_comm.mp inv, one_mul]
  obtain ⟨N, k⟩ := r.frame l
  exact ⟨fun p => (e k).mp (p k), fun q _ t => (e t).mpr q⟩

theorem lit (l : b.Lit h a) {p y z n} (hy : y = (mer (b.angle h))ᵀ *ᵥ z) :
    b.Flash f (clarity m f) ((b.chart h).pos a) n p y ↔
      Ease (clarity m f) (proj n (b.columns h a) p) z :=
  r.at_lit r.clarity_pos le_rfl l hy

omit r [ArcTheory] [Pen.Press] in
theorem home (h) : b.yawMask h (b.angle h) = ![1, 1, 0, 0] := by simp [yawMask, arc]

variable [ElemTheory]

theorem ping_flash (p : b.On h x) :
    b.Flash f (clarity m f) x (b.maskScale h) (b.pingHz h x) (perm (b.yawMask h 0)) := by
  obtain ⟨a, l, rfl⟩ := (r.port _).locate p
  apply (r.lit l (b.mer_yawMask h _).symm).mpr
  refine .of_right (r.yawMask_tag _ (r.angle_price _)) ?_ r.clarity_pos.le
  rw [proj_eq, columns, ← stretch, Matrix.transpose_mul, stretch_symm,
    ← Matrix.mulVec_mulVec, r.ping_chart l, home]
  have e : stretch b.pitch *ᵥ b.pingChart h a =
      b.maskScale h • ![1, 1, 0, 0] + b.turn •
        ![b.pitch^2 * b.fix h (ctr b h a) 0, b.pitch * b.fix h (ctr b h a) 1, 0, 0] := by
    ext i; fin_cases i <;>
      simp [pingChart, maskScale, stretch, Matrix.mulVec_diagonal, ctr] <;> ring
  rw [e, smul_add, inv_smul_smul₀ (r.maskScale_tag h).low.ne_zero,
    add_sub_cancel_left, r.turn]
  ezprice [r.maskScale_tag h, r.pitchTag, r.marks.fix h (ctr b h a), r.pos]

theorem clear_ping [TransferTheory] [FilterTheory] (h) : b.ClearPing f h where
  unwrap _ p := (r.ping_note p).wrap
  spin _ := r.ping_spin
  chart _ := r.ping_chart
  hol _ p := (r.ping_note p).holHz
  lifts := r.ping_lifts h
  price _ p := (r.ping_note p).price
  listen _ := r.listenMask_tag
  arc := b.mask_listen h
  cast := r.softCast_tag h
  frame _ _ p := (r.ping_flash p).frame (r.maskScale_tag h) rfl
  speed _ _ _ p i pc := by
    rw [← mask_listen]
    exact (r.ping_flash p).speed r.clarity_pos.le (r.maskScale_tag h) rfl i pc

end Climate

omit [Request] [Design] [Forecast] in
theorem face {n N p y} (e : Ease w (proj n N p) y) {d i}
    (eq : d = n * y i) (l : Low 0 (y i)) :
    Price 0 (proj d N p) ∧ Price w ((proj d N p) i - 1) := by
  rw [eq, mul_comm, proj_mul_left]
  have v : Price 0 (y i)⁻¹ := by zprice [l]
  refine ⟨by simpa using v.smul e.left, ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, ← inv_mul_cancel₀ l.ne_zero, ← mul_sub]
  simpa using v.mul (e.apply i).err

/-! ## Mask tails -/

/-- Soft contribution of a set of colors. -/
def whisper (b : Roll m K) (s : Score m K) (T : Finset (Hue m)) (x : K4) : K4 :=
  ∑ j ∈ T, s.mask j • b.pingHz j x

abbrev lag (f : ℝ) (h : Hue m) := f * (100000 * h.band.gap)

variable {s : Score m K}

theorem whisper_split {T} (hh : h ∈ T) :
    b.whisper s T x = s.mask h • b.pingHz h x + b.whisper s (T.erase h) x :=
  (Finset.add_sum_erase _ _ hh).symm

namespace Climate
open scoped ZoomCalc.KGrow
open Temper
variable [Pen.Press] (r : b.Climate f)
include r

theorem trail {j} (e : h < j) : lag f h - softFee f h ≤ -maskBank j f := by
  unfold lag maskBank softFee Band.cap
  have a := mul_le_mul_of_nonneg_left (Hue.mask_gap e) r.pos.le
  have b := mul_le_mul_of_nonneg_left (Hue.gap_antitone e.le) r.pos.le
  have p := mul_pos r.pos h.band.gap_pos
  linarith only [a, b, p]

theorem lag_tol (h : Hue m) : tol m f ≤ lag f h := by eprice [r.pos]

variable [ArcTheory] [ElemTheory] {N : Geo.Mat K} {T : Finset (Hue m)}
  (u : b.Range f s)
include u

theorem whisper_eq (l : b.Live s false x) : b.mom s false x = b.whisper s s.masks x :=
  r.masks u l

theorem whisper_price (l : b.Live s false x) (k : b.Frame f x N)
    (sub : T ⊆ s.masks) {v} (wi : ∀ j ∈ T, v ≤ -maskBank j f) :
    Price v (Nᵀ *ᵥ b.whisper s T x) := by
  rw [whisper, Matrix.mulVec_sum]
  refine Price.sum fun j hj => ?_
  rw [Matrix.mulVec_smul, ← scale_proj (r.maskScale_tag j).low.ne_zero]
  have p := (r.ping_flash (l j (sub hj)) k).left
  apply Price.mono _ (wi j hj)
  ezprice [(u.mask j).2, r.maskScale_tag j, p]

theorem whisper_flash (l : b.Live s false x) (sub : T ⊆ s.masks)
    (hh : h ∈ T) (g : ∀ j ∈ T, h ≤ j) :
    b.Flash f (tol m f) x (s.mask h * b.maskScale h) (b.whisper s T x)
      (perm (b.yawMask h 0)) := by
  rw [whisper_split hh]
  have i := sub hh
  refine (((r.ping_flash (l h i)).scale (Score.mem_masks.mp i)).mono r.tol_le).plus r.tol_pos.le
    (color_tag u i (r.maskScale_tag h)).1 (fun _ k => r.whisper_price u l k
      ((Finset.erase_subset ..).trans sub) ?_)
  intro j hj
  obtain ⟨n, e⟩ := Finset.mem_erase.mp hj
  exact (sub_le_sub (r.lag_tol h) le_rfl).trans (r.trail ((g j e).lt_of_ne n.symm))

theorem whisper_erase (l : b.Live s false x) (h) :
    b.mom s false x = s.mask h • b.pingHz h x + b.whisper s (s.masks.erase h) x := by
  rw [r.whisper_eq u l]
  by_cases k : h ∈ s.masks
  · exact whisper_split k
  · rw [Finset.erase_eq_of_notMem k,
      not_ne_iff.mp (mt Score.mem_masks.mpr k), zero_smul, zero_add]

theorem tail (e : s.pegs = ∅) (l : b.Live s false x) (k : b.Frame f x N) :
    Price (lag f s.anchor - softFee f s.anchor)
      (Nᵀ *ᵥ (b.total s x - s.mask s.anchor • b.pingHz s.anchor x)) := by
  rw [total, show b.mom s true x = 0 from rumble_zero e true x, zero_add,
    r.whisper_erase u l s.anchor, add_sub_cancel_left]
  refine r.whisper_price u l k (Finset.erase_subset ..) ?_
  intro j hj
  obtain ⟨n, v⟩ := Finset.mem_erase.mp hj
  exact r.trail ((Score.anchor_le_mask (Score.soft_iff.mpr e) v).lt_of_ne n.symm)

theorem rest (e : s.pegs = ∅) (l : b.Live s false x)
    {c X} (i : b.Incoming f x c X) (pc : Price 0 c) :
    Price (lag f s.anchor - softFee f s.anchor)
      (b.total s x ⬝ᵥ X - s.mask s.anchor * (b.pingHz s.anchor x ⬝ᵥ X)) := by
  obtain ⟨N, v, k, d, rfl⟩ := i
  have p : Price 0 v :=
    (Ease.of_right (by unfold tangent; ezprice [pc]) d r.clarity_pos.le).left
  rw [← smul_eq_mul, ← smul_dotProduct, ← sub_dotProduct,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simpa using dot_price (r.tail u e l k) p

theorem whisper_tail (l : b.Live s false x) (k : b.Frame f x N) :
    Price (clarity m f - hardFee f s) (Nᵀ *ᵥ b.mom s false x) := by
  rw [r.whisper_eq u l]
  refine r.whisper_price u l k (by rfl) ?_
  intro j _
  apply le_trans (b := -softTop m f)
  · have a : bank m f ≤ hardFee f s := by unfold hardFee; split <;> eprice [r.pos]
    exact (sub_le_sub le_rfl a).trans (by eprice [r.pos])
  · eprice [r.pos]

theorem soft_flash (e : s.pattern = .soft) (p : s.play) (l : b.Live s false x) :
    b.Flash f (tol m f) x (b.eye s) (b.mom s false x) (perm (b.yawMask s.anchor 0)) := by
  rw [r.whisper_eq u l, maskEye b (Score.soft_iff.mp e)]
  exact r.whisper_flash u l (by rfl) (Score.anchor_mask e p) (fun _ => Score.anchor_le_mask e)

theorem boost_soft (e : s.pattern = .soft) (p : s.play)
    (g : b.Lit s.anchor a) (l : b.Live s false ((b.chart s.anchor).pos a)) :
    Ease (tol m f) (b.boost s a) (b.model s (b.gInv s.anchor a)) := by
  have v := (r.at_lit r.tol_pos r.tol_le g (b.mer_yawMask s.anchor _).symm).mp
    (r.soft_flash u e p l)
  rw [home] at v
  have eq : b.freq s = b.eye s := by
    rw [freq, base, e, maskEye b (Score.soft_iff.mp e), ratio,
       ite_eq_right (by simp [Score.sec, e]), maskScale]
    ring
  rw [boost, model, eq, show s.leading = false by simp [Score.leading, e], beta, e]
  exact v

/-! ### Ruling frequency with masks -/

omit u r [Pen.Press] [ArcTheory] [ElemTheory] in
theorem col (p : K4) :
    p ⬝ᵥ (b.jac h a).col 3 = ((b.columns h a)ᵀ *ᵥ p) 3 := by
  rw [columns, Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal]
  simpa using! dotProduct_comm p ((b.jac h a).col 3)

omit u in
theorem ping_col (g : b.Lit h a) :
    b.pingHz h ((b.chart h).pos a) ⬝ᵥ (b.jac h a).col 3 = 0 := by
  rw [dotProduct_comm]
  change ((b.jac h a)ᵀ *ᵥ _) 3 = _
  rw [r.ping_chart g]; simp [pingChart]

variable (g : b.Lit s.anchor a)
include g

theorem mask_col (l : b.Live s false ((b.chart s.anchor).pos a)) :
    b.mom s false ((b.chart s.anchor).pos a) ⬝ᵥ (b.jac s.anchor a).col 3 =
    b.whisper s (s.masks.erase s.anchor) ((b.chart s.anchor).pos a) ⬝ᵥ
      (b.jac s.anchor a).col 3 := by
  rw [r.whisper_erase u l s.anchor, add_dotProduct, smul_dotProduct, r.ping_col g,
    smul_zero, zero_add]

theorem lull (q : s.driver = none) :
    b.mom s false ((b.chart s.anchor).pos a) ⬝ᵥ (b.jac s.anchor a).col 3 = 0 := by
  have e := Score.driver_none_iff.mp q
  rw [r.mask_col u g]
  · have z : s.masks.erase s.anchor = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun j h =>
        (Finset.mem_erase.mp h).1 (e j (Finset.mem_erase.mp h).2))
    simp [z, whisper]
  · intro j h
    rw [e j h]
    exact (r.port _).at_pos g

theorem drives (l : b.Live s false ((b.chart s.anchor).pos a)) (q : s.driver ≠ none) :
    Price (tol m f)
      ((b.mom s false ((b.chart s.anchor).pos a) ⬝ᵥ (b.jac s.anchor a).col 3)
       / b.driver s - 1) := by
  obtain ⟨j, e⟩ := Option.ne_none_iff_exists'.mp q
  obtain ⟨jj, n⟩ := Score.driver_mem e
  have v := (r.at_lit r.tol_pos r.tol_le g (b.mer_yawMask j _).symm).mp
    (r.whisper_flash u l (Finset.erase_subset s.anchor _)
      (Finset.mem_erase.mpr ⟨n, jj⟩)
      (fun _ k => Score.driver_le e (Finset.mem_erase.mp k).2 (Finset.mem_erase.mp k).1))
  have d : b.driver s =
      (s.mask j * b.maskScale j) * b.yawMask j (b.angle s.anchor) 3 := by
    rw [driver, e, mul_assoc]; rfl
  have h : Low 0 (b.yawMask j (b.angle s.anchor) 3) := by
    kgrow [r.through_mask (.inr ⟨_, n.symm, rfl⟩)]
  rw [r.mask_col u g l, col, div_eq_inv_mul]
  exact (face v d h).2

end Climate

/-! ## Hard colors

Work out each hard color at pitch scale, then combine.
The half-stencil colors are exceptional: longitudinal scaling
drops a factor q but the transverse numerator becomes significant.
The normal colors are also priced at a tighter scale for
the hinge boost.
-/

namespace Climate
open Temper
variable [Pen.Press] (r : b.Climate f)
include r

theorem q_split : b.pitch * b.q = b.alpha :=
  mul_div_cancel₀ _ r.pitchTag.low.ne_zero

theorem q_price : Price (clarity m f) b.q := r.qTag.price.mono (by eprice [r.pos])

theorem root_price : Price (clarity m f) b.root := by
  have t := r.qTag
  rw [← r.root] at t
  have a : Price (2 * clarity m f) (b.root ^ 2) := t.price.mono (by eprice [r.pos])
  zprice [a]

variable [ArcTheory] [ElemTheory]
  (u : b.Range f s) (l : b.Lit h a) (part : Bool)
include u l

/-- From boost scale α to α/z. -/
theorem stroke_zoom {d z} (e : d*z = b.alpha) :
    proj (b.n / z^2) (b.jac h a * stretch d) (b.stroke s part h ((b.chart h).pos a)) =
      b.tier h • (taper z *ᵥ b.bassGrad part h (s.hard h) a) := by
  have ne := right_ne_zero_of_mul (e.symm ▸ r.alpha_ne : d*z ≠ 0)
  rw [proj_eq, Matrix.transpose_mul, stretch_symm,
    show d = z⁻¹*b.alpha from by rw [← e, mul_comm d, inv_mul_cancel_left₀ ne],
    stretch_mul, mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    r.stroke_pos u.streamRange.keys l, Matrix.mulVec_smul,
    taper_eq ne, Matrix.smul_mulVec, ← mul_smul, ← mul_smul, hard,
    inv_div, ← mul_assoc, div_mul_cancel₀ _ r.nTag.low.ne_zero, mul_comm]

omit [ElemTheory] in
theorem plane_clarity :
    Ease (clarity m f) (b.bassGrad part h (s.hard h) a)
      (b.plane (s.hard h) (b.gInv h a)) :=
  (r.grad_plane l (u.hard h).1 (u.hard h).2 part).mono (by eprice [r.pos])

variable (peg : h ∈ s.pegs)
include peg

theorem stroke_normal (n : (s.hard h).exc = false)
    {d z} (e : d*z = b.alpha) (zp : Price (clarity m f) z) :
    Ease (clarity m f)
      (proj (b.n / z^2) (b.jac h a * stretch d) (b.stroke s part h ((b.chart h).pos a)))
      (b.yawHard h (s.hard h) (b.angle h)) := by
  rw [r.stroke_zoom u l part e, yaw_glyph]
  refine (Ease.refl (r.tierTag _).price).smul (.of_right
    (r.glyph_price (u.hard h).1 (Score.mem_pegs.mp peg) (r.angle_price _)) ?_
    r.clarity_pos.le)
  have p := r.plane_clarity u l part
  rw [glyph_home, long, veer, n, ← plane_zero _ _ (b.gInv h a)]
  exact taper_long _ zp r.clarity_pos.le p.left (p.apply 0).err

omit r u l peg [Pen.Press] [ArcTheory] [ElemTheory] [Request] [Design] [Forecast] in
private theorem taper_exc {q : K} {v y : K4}
    (ne : q ≠ 0) (p : Price w q) (e : Ease w v y)
    (d : Price w ((v 0 - y 0) / q)) :
    Price w (q⁻¹ • (taper q *ᵥ v) - ![y 0/q, y 1, y 2, 0]) := by
  intro i
  fin_cases i <;>
    simp [taper, Matrix.mulVec_diagonal, sq, mul_assoc, inv_mul_cancel_left₀ ne]
  · rw [sub_div, div_eq_inv_mul (v 0)] at d; exact d
  · exact (e.apply 1).err
  · exact (e.apply 2).err
  · simpa using p.mul (e.left 3)

theorem stroke_exc (n : (s.hard h).exc) :
    Ease (clarity m f)
      (proj (b.phys*b.q) (b.columns h a) (b.stroke s part h ((b.chart h).pos a)))
      (b.yawHard h (s.hard h) (b.angle h)) := by
  rw [mul_comm, proj_mul_left, columns, phys, ←stretch, r.stroke_zoom u l part r.q_split,
    smul_comm, yaw_glyph]
  refine (Ease.refl (r.tierTag _).price).smul (.of_right
    (r.glyph_price (u.hard h).1 (Score.mem_pegs.mp peg) (r.angle_price _)) ?_ r.clarity_pos.le)
  let G := b.gInv h a
  rw [glyph_home, long, veer, ite_eq_left n, ite_eq_left n,
    ← plane_zero _ _ G, ← plane_one _ _ G, ← plane_two _ _ G]

  apply taper_exc r.qTag.low.ne_zero r.q_price (r.plane_clarity u l part)
  rw [plane_zero]
  refine ((r.grad_exc l (u.hard h).1 (u.hard h).2 n part).div r.qTag.low).mono ?_
  eprice [r.pos]

end Climate

/-- Hard contribution of a set of colors. -/
def peal (b : Roll m K) (s : Score m K) (part : Bool) (T : Finset (Hue m)) (x : K4) : K4 :=
  ∑ h ∈ T, b.stroke s part h x

namespace Climate
open Temper
variable [ArcTheory] [ElemTheory] [Pen.Press] (r : b.Climate f) (u : b.Range f s)
  (l : b.Live s true x) (part : Bool)
include r u l

theorem rumble_eq :
    b.rumble s part x = b.peal s part s.horns x + b.peal s part s.halves x := by
  rw [r.rumble_sum u l, ← Score.halves_union_horns,
    Finset.sum_union Score.halves_horns_disjoint, add_comm]
  rfl

theorem exc_peal : b.Flash f (clarity m f) x (b.phys*b.q) (b.peal s part s.halves x)
    (perm (b.pitchExc s 0)) := by
  change b.Flash _ _ _ _ _ (perm (b.chime s s.halves 0))
  rw [chime, perm_sum]
  refine Flash.sum (fun h e => ?_)
  obtain ⟨peg, n⟩ := Finset.mem_filter.mp e
  obtain ⟨a, g, rfl⟩ := (r.port h).locate (l h peg)
  exact (r.lit g (b.mer_yawHard h _ _).symm).mpr (r.stroke_exc u g part peg n)

theorem normal_peal : b.Flash f (clarity m f) x b.phys (b.peal s part s.horns x)
    (perm (b.pitchNormal s 0)) := by
  rw [pitchNormal, perm_sum]
  refine Flash.sum (fun h e => ?_)
  obtain ⟨peg, n⟩ := Finset.mem_filter.mp e
  obtain ⟨a, g, rfl⟩ := (r.port h).locate (l h peg)
  exact (r.lit g (b.mer_yawHard h _ _).symm).mpr
    (r.stroke_normal u g part peg (Bool.eq_false_iff.mpr n) r.q_split r.q_price)

/-- Mixed hard model at pitch scale. -/
theorem red_peal : b.Flash f (clarity m f) x (b.redScale s) (b.rumble s part x)
    (perm (b.chime s (bell s) 0)) := by
  rw [r.rumble_eq u l part, redScale, bell]
  split
  · rw [← add_zero (perm _)]
    refine (r.normal_peal u l part).add ?_
    intro N k
    refine .of_right .zero ?_ r.clarity_pos.le
    have p := (r.exc_peal u l part k).left
    rw [mul_comm, proj_mul_left] at p
    rw [sub_zero, ← smul_inv_smul₀ r.qTag.low.ne_zero (proj _ _ _)]
    simpa using r.q_price.smul p
  · rw [Finset.not_nonempty_iff_eq_empty.mp ‹¬ s.horns.Nonempty›, peal, Finset.sum_empty, zero_add]
    exact r.exc_peal u l part

theorem both_peal (p : b.Live s false x) :
    b.Flash f (clarity m f) x (b.redScale s) (b.rumble s part x + b.mom s false x)
      (perm (b.chime s (bell s) 0)) :=
  (r.red_peal u l part).plus r.clarity_pos.le (r.red_tag s).low
    (fun _ => r.whisper_tail u p)

omit l in
theorem clear_hard (p : s.pegs.Nonempty) : b.ClearHard f s (b.rumble s part) where
  listen := r.listen_tag u p
  arc := b.red_arc p
  cast := r.redCast_tag u
  frame _ _ l := (r.red_peal u l part).frame (r.red_tag s) (b.redCast s)
  speed _ _ _ l := by
    rw [← b.red_arc p]
    exact (r.red_peal u l part).speed r.clarity_pos.le (r.red_tag s) (b.redCast s)
  both _ _ _ l q := by
    rw [← b.red_arc p]
    exact (r.both_peal u l part q).speed r.clarity_pos.le (r.red_tag s) (b.redCast s)

theorem sight (p : s.play) (q : b.Live s false x) {N} (k : b.Frame f x N) :
    let v := proj (b.eye s) N (b.rumble s part x + b.mom s false x)
    Price 0 v ∧ Price (tol m f) (v 1 - 1) := by
  rcases Finset.eq_empty_or_nonempty s.pegs with e|e
  · rw [rumble_zero e, zero_add]
    have t := r.soft_flash u (Score.soft_iff.mpr e) p q k
    exact ⟨t.left, (t.apply 1).err⟩
  · exact face ((r.both_peal u l part q k).mono r.tol_le) (b.redEye e)
      (r.low_zero u bell_sub (bell_nonempty e) .zero)

omit l in
theorem seen (p : s.play) : b.Seen f s where
  ne := by
    rcases Finset.eq_empty_or_nonempty s.pegs with e|e
    · exact (r.eye_soft u e p).1.ne_zero
    · exact (r.eye_red u e).low.ne_zero
  hard := r.eye_red u
  soft e := by
    rw [← neg_add']
    exact r.eye_soft u e p
  face _ _ l q k := r.sight u l true p q k
  additive _ _ l q k := r.sight u l false p q k

end Climate

/-! ### Hard mixture boosts

With multiple normal colors, use the whole normal frame model at its
scale. With none, use the whole exceptional frame model at the
exceptional scale.

If exactly one normal color, plus exceptions, work at the
geometric mean boost around the normal color (hinge). The latter
gives the longitude; do not transfer it through the meridian
frame. The exceptional frame model here gives just the ruling
component and the other components are negligible.
-/

theorem boost_mix (many : s.pattern ≠ .single) (hard : s.pattern ≠ .soft) :
    b.boost s a =
      proj (b.base s) (b.jac s.anchor a * stretch (b.beta s))
        (b.rumble s true ((b.chart s.anchor).pos a)) := by
  rw [boost, freq, ratio, ite_eq_right (by simp [Score.sec, many]),
    show s.leading = true by simp [Score.leading, hard], mul_one]
  rfl

section
omit [Request] [Design] [Forecast]

theorem hinge_add (p q : K) : ![p, 0, 0, q] = ![p, 0, 0, 0] + ![0, 0, 0, q] := by
  funext i
  fin_cases i <;> simp

theorem stretch_final {x y : K4} {z : K} (w0 : 0 ≤ w) (pz : Price w z) (e : Ease w x y) :
    Ease w (stretch z *ᵥ x) ![0, 0, 0, y 3] := by
  refine .of_right (by zprice [e.right]) ?_ w0
  intro i
  rw [Pi.sub_apply, stretch, Matrix.mulVec_diagonal]
  fin_cases i <;> simp
  · zprice [e.left, w0, pz]
  · simpa using pz.mul (e.left _)
  · simpa using pz.mul (e.left _)
  · exact (e.apply 3).err

end

namespace Climate
open Temper
variable [ArcTheory] [ElemTheory] [Pen.Press] (r : b.Climate f) (u : b.Range f s)
  (l : b.Lit s.anchor a)
include r u l

theorem hinge_top (e : s.horns = {s.anchor}) :
    Ease (clarity m f)
      (proj (b.phys * b.q) (b.jac s.anchor a * stretch (b.pitch*b.root))
        (b.peal s true s.horns ((b.chart s.anchor).pos a)))
      ![b.pitchNormal s (b.angle s.anchor) 0, 0, 0, 0] := by
  obtain ⟨peg, n⟩ := Finset.mem_filter.mp (show s.anchor ∈ s.horns by simp [e])
  have d : b.pitch*b.root*b.root = b.alpha := by
    rw [mul_assoc, ←sq, r.root, r.q_split]
  have j : b.phys*b.q = b.n/b.root^2 := by
    have z := r.qTag.low.ne_zero
    rw [r.root, phys]; field_simp
  have v : let y := b.yawHard s.anchor (s.hard s.anchor) (b.angle s.anchor)
           ![y 0, 0, 0, 0] = y := by
    rw [yaw_glyph, glyph_home, veer, ite_eq_right n]
    dsimp only; funext i; fin_cases i <;> simp
  rw [j, peal, pitchNormal, e, Finset.sum_singleton, Finset.sum_singleton, v]
  exact r.stroke_normal u l true peg (Bool.eq_false_iff.mpr n) d r.root_price

section
variable (p : b.Live s true ((b.chart s.anchor).pos a))
include p

theorem boost_hinge (e : s.pattern = .hinge) :
    Ease (clarity m f) (b.boost s a) (b.model s (b.gInv s.anchor a)) := by
  rw [boost_mix (by simp [e]) (by simp [e]), r.rumble_eq u p true,
    map_add, base, beta, model, e, hinge_add]
  apply (r.hinge_top u l (Score.hinge_iff.mp e).1).add
  change Ease _ (proj (b.phys*b.q) (_ * stretch (b.pitch*b.root)) _) _
  rw [stretch_mul, ← mul_assoc, proj_mul, stretch_symm]
  apply stretch_final r.clarity_pos.le r.root_price
  exact (r.lit l (b.mer_chime s s.halves _).symm).mp (r.exc_peal u p true)

theorem boost_many (e : s.pattern = .many) :
    Ease (clarity m f) (b.boost s a) (b.model s (b.gInv s.anchor a)) := by
  rw [boost_mix (by simp [e]) (by simp [e]), base, beta, model, e]
  have n := Finset.card_pos.mp (Nat.lt_trans Nat.zero_lt_one (Score.many_iff.mp e))
  apply (r.lit l (b.mer_chime s s.horns _).symm).mp
  simpa only [redScale, bell, ite_eq_left n] using! r.red_peal u p true

theorem boost_choir (e : s.pattern = .choir) :
    Ease (clarity m f) (b.boost s a) (b.model s (b.gInv s.anchor a)) := by
  rw [boost_mix (by simp [e]) (by simp [e]), base, beta, model, e]
  have n : ¬ s.horns.Nonempty := by simp [(Score.choir_iff.mp e).2]

  apply (r.lit l (b.mer_chime s s.halves _).symm).mp
  simpa only [redScale, bell, ite_eq_right n] using! r.red_peal u p true

end

theorem boosts (t : s.play) (p : b.Live s s.leading ((b.chart s.anchor).pos a)) :
    Price ((if s.sec then f * Spice.hard m else 0) + tol m f)
      (b.boost s a - b.model s (b.gInv s.anchor a)) := by
  by_cases e : s.pattern = .single
  · exact r.boost_single u e l
  rw [ite_eq_right (by simp [Score.sec, e]), zero_add]
  by_cases q : s.pattern = .soft
  · rw [show s.leading = false by simp [Score.leading, q]] at p
    exact (r.boost_soft u q t l p).err
  rw [show s.leading = true by simp [Score.leading, q]] at p
  apply Price.mono _ r.tol_le
  cases c : s.pattern with
  | single | soft => contradiction
  | many => exact (r.boost_many u l p c).err
  | hinge => exact (r.boost_hinge u l p c).err
  | choir => exact (r.boost_choir u l p c).err

/-! ## Certificate -/

omit l
theorem holds (p : s.play) : b.Holds f s where
  ratio_pos := r.ratio_pos u
  ratio := r.ratio_save u
  hard := r.base_red'
  soft e := r.base_soft u e p
  sec := r.base_vertex
  plus := r.base_tag u p
  follows := r.follows u
  boosts _ l := r.boosts u l p
  model _ := r.plays_model u
  lull _ := r.lull u
  driver := r.driver_limits u
  drives _ := r.drives u

omit u

theorem bite : b.Bite f where
  tone _ := r.plays
  masquerade _ u _ := r.masquerade u
  freq _ := r.holds

theorem radio [TransferTheory] [FilterTheory] : b.Radio f where
  ping := r.clear_ping
  unwrap _ u _ _ p := (r.tone_note u p).wrap
  hol _ u _ _ p := (r.tone_note u p).holHz
  lifts _ u red := liftHz (r.plays u red).lifts (fun _ p => r.tone_note u p)
  masks _ u _ := r.masks u
  mute _ e := rumble_zero e true
  hard _ u := r.clear_hard u true
  decode _ u := r.decodes u (r.clear_hard u false)
  tailFrame _ u e _ _ := r.tail u e
  rest _ u e _ _ _ l := r.rest u e l

end Climate
end Roll

variable [Request] [Design] [Forecast] [Pen.Press] [Camera]
  [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]

theorem Concert.Sound.receipt [Flute] {m} {p : Concert m} (s : p.Sound) : p.Receipt where
  copy := s.begun.copy
  spindle := s.begun.spindle
  period := s.begun.period
  well := {
    register := s.climate.toRegister
    whole := s.climate.whole
    time := s.climate.time
    P := s.climate.P
    Q := s.climate.Q
    ink := s.climate.ink
    marks := s.climate.marks
    script := s.climate.script
    deck := s.deck
    radio := s.climate.radio
    bite := s.climate.bite
    seen _ := s.climate.seen
    screen _ _ := s.climate.screen
    frame := s.frame
  }

attribute [local instance] Mark.makeFlute

omit [Zoom] in
theorem makeHeads [CameraLaw] [ChartTheory] [PocketTheory] [Return] :
    G.Heads where
  receipt r := r.sound.receipt

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.Head.makeHeads

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head

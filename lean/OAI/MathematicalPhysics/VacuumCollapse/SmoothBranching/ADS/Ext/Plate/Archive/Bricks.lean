module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive.Archive

/-!
# Bricks in the optical plate archive

Storage of background fields of the plate and markers. We can
impose exact field-level periods on the representatives we store,
while smoothing on read-back preserves those periods.
Only conification will still need to be done.
See in particular `Stock.file` and `Refining`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

/-!
## Time and rotation lattices over the reals

Some elementary math used for archiving and reconstruction. We
will form envelopes by the action of a group of spacetime symmetries;
we also regularize by a filter covariant for this action.

-/

section

theorem turnR_zero (m) : TurnR m 0 := ⟨0, by simp⟩

theorem TurnR.add {m x y} (h : TurnR m x) (h' : TurnR m y) : TurnR m (x+y) := by
  obtain ⟨i, h⟩ := h
  obtain ⟨j, h'⟩ := h'
  exact ⟨i+j, by rw [mul_add, add_div, Int.cast_add, h, h']⟩

theorem TurnR.neg {m x} (h : TurnR m x) : TurnR m (-x) := by
  obtain ⟨i, h⟩ := h
  exact ⟨-i, by rw [mul_neg, neg_div, Int.cast_neg, h]⟩

abbrev Integral (m : ℝ) : Prop := ∃ i : ℤ, m = i

theorem TurnR.reduce {m x} (h : TurnR m x) (hm : Integral m) :
    ∃ y, TurnR m y ∧ |y| ≤ 2*Real.pi ∧ rotR y = rotR x := by
  obtain ⟨i, rfl⟩ := hm
  obtain ⟨j, hj⟩ := (existsUnique_add_zsmul_mem_Ico Real.two_pi_pos x 0).exists
  rw [zsmul_eq_mul, zero_add] at hj
  refine ⟨_, h.add ⟨i*j, ?_⟩, (abs_of_nonneg hj.1).le.trans hj.2.le, ?_⟩
  · rw [← mul_assoc, Int.cast_mul, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
  · funext z
    simp only [rotR, Ax.rot, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem turnR_reduceTime {ν : ℝ} (h : 0 < ν) (x : ℝ) :
    ∃ t, TurnR ν t ∧ |x+t| ≤ (2*Real.pi)/ν := by
  obtain ⟨j, hj⟩ := (existsUnique_add_zsmul_mem_Ico (div_pos Real.two_pi_pos h) x 0).exists
  rw [zsmul_eq_mul, zero_add] at hj
  exact ⟨_, ⟨j, by field_simp⟩, (abs_of_nonneg hj.1).le.trans hj.2.le⟩

@[simp] theorem rotR_zero (z) : rotR 0 z = z := by
  simp [rotR]

theorem rotR_mul (x y z) : rotR (x+y) z = rotR x (rotR y z) := by
  unfold rotR
  simp only [Ax.rot_add]
  have e : (Fin.cons 0 (fun i => Ax.rot y (Fin.cons 0 z.2) i.succ) : V 4) =
      Ax.rot y (Fin.cons 0 z.2) := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [e]

theorem rotR_shift (x t z) : rotR x (shift t z) = shift t (rotR x z) := by
  refine Prod.ext ?_ rfl
  change Ax.rot x (z.1 + _) = _ + _
  have e (p : V 4) : p + Pi.single 0 t = Ax.shiftT t p := by
    funext i
    cases i using Fin.cases
    · simp [Ax.shiftT, tx]
    · simp [Ax.shiftT, tx, sp]
  rw [e, e]
  exact Ax.rot_shiftT x t z.1

def rotLinear (x : ℝ) : Pt ℝ ≃ₗ[ℝ] Pt ℝ where
  toFun := rotR x
  invFun := rotR (-x)
  left_inv _ := by rw [← rotR_mul, neg_add_cancel, rotR_zero]
  right_inv _ := by rw [← rotR_mul, add_neg_cancel, rotR_zero]
  map_add' u v := by
    have e : (Fin.cons 0 (u+v).2 : V 4) = Fin.cons 0 u.2 + Fin.cons 0 v.2 := by
      funext i; cases i using Fin.cases <;> simp
    simp only [rotR, ← Ax.rotM_mulVec, e, Prod.fst_add, Matrix.mulVec_add]
    rfl
  map_smul' t u := by
    have e : (Fin.cons 0 (t • u).2 : V 4) = t • Fin.cons 0 u.2 := by
      funext i; cases i using Fin.cases <;> simp
    simp only [rotR, ← Ax.rotM_mulVec, e, Prod.smul_fst, Matrix.mulVec_smul]
    rfl

private theorem orbit_squares (x : ℝ) (p : V 4) :
    (∑ i, Ax.rot x p i ^ 2) = ∑ i, p i ^ 2 := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  change p 0 ^ 2 + (Real.cos x * p 1 - Real.sin x * p 2)^2 +
      (Real.sin x * p 1 + Real.cos x * p 2)^2 + p 3 ^ 2 = _
  linear_combination (p 1 ^ 2 + p 2 ^ 2) * Real.sin_sq_add_cos_sq x

theorem rotR_squares (x : ℝ) (z : Pt ℝ) :
    (∑ i, fuse (rotR x z) i ^ 2) = ∑ i, fuse z i ^ 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  refine congrArg₂ (·+·) (orbit_squares x z.1) ?_
  have h := orbit_squares x (Fin.cons 0 z.2)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => (Fin.cons 0 z.2 : V 4) i ^ 2)] at h
  exact add_left_cancel h

private theorem fuse_bound {r : ℝ} (z : Pt ℝ) (hr : 0 ≤ r) :
    ‖z‖ ≤ r ↔ ∀ i, |fuse z i| ≤ r := by
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hr, pi_norm_le_iff_of_nonneg hr]
  exact ⟨fun h => Sum.rec h.1 h.2, fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩⟩

theorem rotR_bound (x : ℝ) (z : Pt ℝ) : ‖rotR x z‖ ≤ 3 * ‖z‖ := by
  have e := (fuse_bound z (norm_nonneg _)).mp le_rfl
  refine (fuse_bound _ (by positivity)).mpr fun i => ?_
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
  calc
    _ ≤ ∑ i, fuse (rotR x z) i ^ 2 := Finset.single_le_sum
      (f := fun i => fuse (rotR x z) i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    _ = _ := rotR_squares x z
    _ ≤ ∑ _ : Index, ‖z‖ ^ 2 := Finset.sum_le_sum fun j _ =>
      sq_le_sq.mpr ((e j).trans (le_abs_self _))
    _ ≤ (3 * ‖z‖)^2 := by
      rw [mul_pow]
      simp only [Finset.sum_const, Finset.card_univ, Index, Fintype.card_sum, Fintype.card_fin,
        nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

end

/-!
## Transfer across a symmetry

Fixed frequencies with their real representatives. Every real
shift or rotation respecting the frequency gives one at symbol
level (if of moderate growth), and conversely every such action
at symbol level can be represented by a real one.
-/

section

variable [Zoom]

theorem rot_read {z : Pt K} {x : Hy (Pt ℝ)} {t : K} {y : Hy ℝ}
    (ht : Reads t y) (hz : Reads z x) : Reads (rot t z) (rotR y x) := by
  have raw {p : Fin 4 → K} {r : Hy (Fin 4 → ℝ)} (h : Reads p r) :
      Reads (AxK.rot t p) (Ax.rot y r) := by
    intro i
    fin_cases i
    · exact h.apply 0
    · exact (ht.cos.mul (h.apply 1)).sub (ht.sin.mul (h.apply 2))
    · exact (ht.sin.mul (h.apply 1)).add (ht.cos.mul (h.apply 2))
    · exact h.apply 3
  have e : Reads (ktx 0 z.2) (Fin.cons 0 x.2) := by
    intro i
    cases i using Fin.cases
    · exact Reads.zero
    · simpa [ktx] using hz.snd.apply _
  exact (raw hz.fst).pair (fun i => (raw e).apply i.succ)

theorem shift_read {z : Pt K} {x : Hy (Pt ℝ)} {t : K} {y : Hy ℝ}
    (ht : Reads t y) (hz : Reads z x) : Reads (shift t z) (shift y x) := by
  refine (hz.fst.add ?_).pair hz.snd
  intro i
  by_cases h : i = 0
  · simpa [h] using ht
  · simpa [h] using (Reads.zero (A := K))

theorem rot_add (t s : K) (z : Pt K) : rot (t+s) z = rot t (rot s z) :=
  (rot_read ((Reads.rep t).add (.rep s)) (.rep z)).uniq
    ((rot_read (.rep t) (rot_read (.rep s) (.rep z))).congr (.of_forall (rotR_mul ..).symm))

theorem rot_zero (z : Pt K) : rot 0 z = z :=
  (rot_read Reads.zero (.rep z)).uniq ((Reads.rep z).congr (.of_forall (rotR_zero ..).symm))

theorem rot_price {z : Pt K} {p : ℝ} (hz : Price p z.2) (t : K) :
    Price p (rot t z).2 := by
  intro i
  have c := Price.cos t
  have s := Price.sin t
  fin_cases i
  · simpa only [zero_add] using! (c.mul (hz 0)).sub (s.mul (hz 1))
  · simpa only [zero_add] using! (s.mul (hz 0)).add (c.mul (hz 1))
  · exact hz 2

theorem rot_band {z : Pt K} (hz : z ∈ band) (t : K) : rot t z ∈ band := by
  rw [mem_band] at *
  refine ⟨rot_price hz.price t, ?_⟩
  rintro ⟨p, h, u⟩
  apply hz.low
  refine ⟨p, h, ?_⟩
  rw [← rot_zero z, ← neg_add_cancel t, rot_add]
  exact rot_price u (-t)

theorem turn_read {m t : K} {M x : Hy ℝ} (hm : Reads m M) (ht : Reads t x)
    (h : Ev (TurnR M x)) : Turn m t := by
  obtain ⟨i, e⟩ := ev_exists.mp h
  exact ⟨i, ((hm.mul ht).div ((Reads.ofNat 2).mul .pi_const)
    (mul_pos zero_lt_two K.pi_pos).ne').congr e⟩

/-- Compatibility of the raw and symbol frequencies, including zero
(no restriction). -/
structure Frequency (m : K) (M : Hy ℝ) : Prop where
  reads : Reads m M
  zero : m = 0 → Ev (M = 0)

theorem Frequency.repTurn {m t : K} {M : Hy ℝ} (h : Frequency m M) (ht : Turn m t) :
    ∃ x : Hy ℝ, Reads t x ∧ Ev (TurnR M x) := by
  by_cases h0 : m = 0
  · exact ⟨rep t, Reads.rep t, (h.zero h0).mono fun e => ⟨0, by simp [e]⟩⟩
  have hp := mul_pos zero_lt_two K.pi_pos
  obtain ⟨i, r⟩ := ht
  have d := (r.mul ((Reads.ofNat 2).mul .pi_const)).div h.reads h0
  rw [div_mul_cancel₀ _ hp.ne', mul_div_cancel_left₀ _ h0] at d
  refine ⟨_, d, (h.reads.abs.ev_pos (abs_pos.mpr h0)).mono fun b => ⟨i, ?_⟩⟩
  rw [mul_div_cancel₀ _ (abs_pos.mp b), mul_div_cancel_right₀ _ Real.two_pi_pos.ne']

end

/-!
## A symmetric envelope

We store the fields for background and markers as continuous
representatives, with bounds on values and exact real symmetries.
(We'll filter at read time.)

Here is a suitable realization procedure. Given *any* representatives,
clip the values and regularize by an envelope, using distance to the
orbit and a penalty. For the zoomed calculation later, the penalty
scale will be flat, and we take care only to use orbit representatives
that will be moderate.
-/

section

def swing (t x : ℝ) : Pt ℝ → Pt ℝ :=
  fun z => shift t (rotR x z)

theorem swing_add (t x s y z) : swing t x (swing s y z) = swing (s+t) (x+y) z := by
  unfold swing
  rw [rotR_shift, ← rotR_mul]
  refine Prod.ext ?_ rfl
  simp only [shift, add_assoc, Pi.single_add]

@[simp] theorem swing_time (t x z) : (swing t x z).1 0 = z.1 0 + t := by
  change z.1 0 + (Pi.single 0 t : Fin 4 → ℝ) 0 = _
  rw [Pi.single_eq_same]

theorem swing_dist (t x z z') : ‖swing t x z - swing t x z'‖ ≤ 3*‖z-z'‖ := by
  have e : swing t x z - swing t x z' = rotLinear x z - rotLinear x z' :=
    Prod.ext (add_sub_add_right_eq_sub ..) rfl
  rw [e, ← map_sub]
  exact rotR_bound ..

def clip (q x : ℝ) : ℝ := max (-q) (min q x)

theorem clip_bound {q} (h : 0 ≤ q) (x) : |clip q x| ≤ q :=
  abs_le.mpr ⟨le_max_left .., max_le (by linarith only [h]) (min_le_left ..)⟩

def bids (q ν m δ : ℝ) (f : Fn ℝ) (z : Pt ℝ) : Set ℝ :=
  {v | ∃ t, TurnR ν t ∧ ∃ x, TurnR m x ∧ ∃ p,
    |p.1 0| ≤ (2*Real.pi)/ν ∧
    v = clip q (f p) - ‖p - swing t x z‖ / δ}

def envelope (q ν m δ : ℝ) (f : Fn ℝ) : Fn ℝ :=
  fun z => sSup (bids q ν m δ f z)

section
variable {q ν m δ : ℝ} {f : Fn ℝ}

theorem bids_swing_subset {t x} (ht : TurnR ν t) (hx : TurnR m x) (z) :
    bids q ν m δ f (swing t x z) ⊆ bids q ν m δ f z := by
  rintro _ ⟨s, hs, y, hy, p, b, rfl⟩
  exact ⟨_, ht.add hs, _, hy.add hx, p, b, by rw [swing_add]⟩

theorem envelope_swing {t x} (ht : TurnR ν t) (hx : TurnR m x) (z) :
    envelope q ν m δ f (swing t x z) = envelope q ν m δ f z := by
  unfold envelope
  refine congrArg sSup (Set.Subset.antisymm (bids_swing_subset ht hx z) ?_)
  have e : swing (-t) (-x) (swing t x z) = z := by
    rw [swing_add]; simp [swing, shift]
  nth_rw 1 [← e]
  exact bids_swing_subset ht.neg hx.neg (swing t x z)

/-- Parameters of a working envelope. -/
structure Terms (q ν m δ : ℝ) : Prop where
  q0 : 0 ≤ q
  freq : 0 < ν
  integral : Integral m
  pos : 0 < δ

namespace Terms
variable (h : Terms q ν m δ) (f : Fn ℝ)
include h

theorem ceiling (z) : q ∈ upperBounds (bids q ν m δ f z) := by
  rintro _ ⟨t, -, x, -, p, -, rfl⟩
  exact (sub_le_self _ (div_nonneg (norm_nonneg _) h.pos.le)).trans
    (le_of_abs_le (clip_bound h.q0 _))

theorem basic (z) :
    ∃ t, TurnR ν t ∧ |z.1 0+t| ≤ (2*Real.pi)/ν ∧
      clip q (f (swing t 0 z)) ∈ bids q ν m δ f z := by
  obtain ⟨t, ht, b⟩ := turnR_reduceTime h.freq (z.1 0)
  refine ⟨t, ht, b, t, ht, 0, turnR_zero _, swing t 0 z, by rwa [swing_time], by simp⟩

theorem nonempty (z) : (bids q ν m δ f z).Nonempty := by
  obtain ⟨_, _, _, hy⟩ := h.basic f z
  exact ⟨_, hy⟩

theorem pay {z v} (hv : v ∈ bids q ν m δ f z) : v ≤ envelope q ν m δ f z :=
  le_csSup ⟨_, h.ceiling f z⟩ hv

theorem lower (z) :
    ∃ t, TurnR ν t ∧ |z.1 0+t| ≤ (2*Real.pi)/ν ∧
      clip q (f (swing t 0 z)) ≤ envelope q ν m δ f z := by
  obtain ⟨t, a, b, v⟩ := h.basic f z
  exact ⟨t, a, b, h.pay f v⟩

theorem bounded (z) : |envelope q ν m δ f z| ≤ q := by
  obtain ⟨t, -, -, v⟩ := h.lower f z
  exact abs_le.mpr ⟨(le_max_left ..).trans v, csSup_le (h.nonempty f z)
    (fun _ hz => h.ceiling f z hz)⟩

theorem upper (z) :
    ∃ t, TurnR ν t ∧ ∃ x, TurnR m x ∧ |x| ≤ 2*Real.pi ∧ ∃ p,
      |p.1 0| ≤ (2*Real.pi)/ν ∧
      ‖p - swing t x z‖ ≤ (q+q+δ) * δ ∧
      envelope q ν m δ f z ≤ clip q (f p) + δ := by
  have hd : envelope q ν m δ f z - δ < sSup (bids q ν m δ f z) :=
    sub_lt_self _ h.pos
  obtain ⟨_, ⟨t, a, x, b, p, c, rfl⟩, v⟩ := exists_lt_of_lt_csSup (h.nonempty f z) hd
  obtain ⟨y, b', ye, e⟩ := b.reduce h.integral
  refine ⟨t, a, y, b', ye, p, c, ?_, ?_⟩
  · rw [show swing t y z = swing t x z by simp [swing, e], ← div_le_iff₀ h.pos]
    linarith only [v, (abs_le.mp (h.bounded f z)).1, (abs_le.mp (clip_bound h.q0 (f p))).2]
  · exact sub_le_iff_le_add.mp (v.le.trans (sub_le_self _ (div_nonneg (norm_nonneg _) h.pos.le)))

theorem step (z z') :
    envelope q ν m δ f z ≤ envelope q ν m δ f z' + (3/δ)*‖z-z'‖ := by
  apply csSup_le (h.nonempty f z)
  rintro _ ⟨t, a, x, b, p, c, rfl⟩
  have v := h.pay f (z := z') ⟨t, a, x, b, p, c, rfl⟩
  have d : ‖p-swing t x z'‖/δ ≤ ‖p-swing t x z‖/δ + (3/δ)*‖z-z'‖ := by
    rw [div_mul_eq_mul_div, ← add_div]
    exact div_le_div_of_nonneg_right ((norm_sub_le_norm_sub_add_norm_sub _ (swing t x z) _).trans
      (add_le_add le_rfl (swing_dist t x z z'))) h.pos.le
  linarith only [v, d]

theorem brick : Brick q ν m (envelope q ν m δ f) where
  bounded := h.bounded f
  cont := by
    refine LipschitzWith.continuous (K := ⟨3/δ, div_nonneg (by norm_num) h.pos.le⟩)
      (LipschitzWith.of_dist_le_mul fun z z' => ?_)
    rw [Real.dist_eq, dist_eq_norm]
    change _ ≤ (3/δ)*_
    have a := h.step f z' z
    rw [norm_sub_rev] at a
    exact abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add'.mpr (h.step f z z'), sub_le_iff_le_add'.mpr a⟩
  time _ ht z := by
    rw [← envelope_swing ht (turnR_zero _) z]
    simp [swing]
  spin _ hx z := by
    rw [← envelope_swing (turnR_zero _) hx z]
    simp [swing, shift]

end Terms
end

end

/-!
## Symmetric envelope in the zoom

Given a background field, apply the real procedure: clipping,
then enveloping. The procedure reads back at the symbol level, on
the unit-scale band. We do not have to know that the raw input is
regular, only that it's a lift on the band; thus we can archive
even the results of very noncanonical constructions in the zoom.
-/

section

variable [Zoom]

/-- Parameters in the storage step. -/
structure Stock (q ν m : K) (Q N M : Hy ℝ) : Prop where
  pos : 0 < q
  freq : 0 < ν
  bound : Reads q Q
  time : Reads ν N
  angle : Frequency m M
  integral : Ev (Integral M)

/-- Fields that can be kept on file (with a bound and periods). -/
structure Item (q ν m : K) (f : Fn K) : Prop where
  value (z) : z ∈ band → |f z| ≤ q
  lifts : LiftsOn f band
  time : Time ν f
  spin : Spin m f

theorem read_bounded {b : K} {q x : Hy ℝ} (h : Reads b q)
    (hx : Ev (|x| ≤ q)) : ∃ a : K, Reads a x :=
  (h.moderate.of_bound (.of_abs_le (hx.mono fun h => h.trans (le_abs_self _)))).exists_value

namespace Stock
variable {q ν m : K} {Q N M δ : Hy ℝ} {f : Fn K} {g : Hy (Fn ℝ)} (h : Stock q ν m Q N M)
include h

theorem terms (hd : Ev (0 < δ)) : Ev (Terms Q N M δ) := by
  filter_upwards [h.bound.ev_pos h.pos, h.time.ev_pos h.freq, h.integral, hd] with _ a b c d
  exact ⟨a.le, b, c, d⟩

/-- A candidate in the envelope with moderate angles and times
and tiny distance to the orbit. -/
private theorem candidate (hf : Item q ν m f) (hg : ModelsOn f g band)
    {z : Pt K} (hz : z ∈ band) {x p : Hy (Pt ℝ)} (hx : Reads z x)
    {s t : K} {S T : Hy ℝ} (hs : Reads s S) (ht : Reads t T)
    (b : Ev (TurnR M S)) (a : Ev (TurnR N T)) (e : Flat ‖p-swing T S x‖) :
    Reads (f z) (clip Q (g p)) := by
  have hp : Reads (shift t (rot s z)) p := (shift_read ht (rot_read hs hx)).of_flat_norm e
  have v := hg (shift_mem_band (rot_band hz s) t) hp
  rw [hf.time _ (turn_read h.time ht a) _ (band_subset_slit (rot_band hz s)),
    hf.spin _ (turn_read h.angle.reads hs b) _ (band_subset_slit hz)] at v
  obtain ⟨l, r⟩ := abs_le.mp (hf.value _ hz)
  have v' := h.bound.neg.max (h.bound.min v)
  rwa [min_eq_right r, max_eq_right l] at v'

theorem models (hf : Item q ν m f) (hg : ModelsOn f g band) (hd : Ev (0 < δ))
    (tiny : Flat δ) : ModelsOn f (envelope Q N M δ g) band := by
  intro z hz x hx
  have w := h.terms hd
  obtain ⟨v, hv⟩ := read_bounded h.bound (w.mono fun a => a.bounded g x)
  have C := (Reads.ofNat (A := K) 2).mul Reads.pi_const
  have span := C.div h.time h.freq.ne'
  suffices f z = v by rwa [this]
  apply le_antisymm
  · obtain ⟨T, r⟩ := ev_exists.mp (w.mono fun a => a.lower g x)
    obtain ⟨t, b⟩ := read_bounded span (r.mono fun r => r.2.1)
    have ht : Reads (t-z.1 0) T := (b.sub (hx.fst.apply 0)).congr
      (.of_forall (by simp))
    exact (h.candidate hf hg hz hx Reads.zero ht (.of_forall (turnR_zero _)) (r.mono And.left)
      (p := swing T 0 x) (by simpa using Flat.zero)).le hv (r.mono fun r => r.2.2)
  · obtain ⟨T, a⟩ := ev_exists.mp (w.mono fun b => b.upper g x)
    obtain ⟨S, b⟩ := ev_exists.mp (a.mono And.right)
    obtain ⟨p, c⟩ := ev_exists.mp (b.mono fun r => r.2.2)
    have d := reads_zero_iff.mpr tiny
    have z0 := (((h.bound.add h.bound).add d).mul d).flat_iff.mpr (mul_zero _)
    have e : Flat ‖p - swing T S x‖ := by
      apply z0.of_bound
      refine .of_abs_le (c.mono fun r => ?_)
      rw [abs_norm]
      exact r.2.1.trans (le_abs_self _)
    have e' : Flat ((swing T S x).1 0 - p.1 0) := by
      refine e.of_bound (.of_abs_le (.of_forall ?_))
      intro i
      rw [abs_norm, abs_sub_comm]
      exact (norm_le_pi_norm (p-swing T S x).1 0).trans (le_max_left ..)
    obtain ⟨s, hs⟩ := read_bounded C (b.mono fun r => r.2.1)
    obtain ⟨t, ht⟩ := read_bounded span (c.mono And.left)
    have hT : Reads (t-z.1 0) T := ((ht.of_flat e').sub (hx.fst.apply 0)).congr
      (.of_forall (by simp))
    exact (hv.le ((h.candidate hf hg hz hx hs hT (b.mono And.left)
      (a.mono And.left) e).add d) (c.mono fun r => r.2.2)).trans_eq (add_zero _)

/-- Filing real data. -/
theorem file [FilterTheory] (hf : Item q ν m f) :
    ∃ raw : Hy (Fn ℝ), ModelsOn f raw band ∧ Ev (Brick Q N M raw) := by
  obtain ⟨g, hg⟩ := hf.lifts
  obtain ⟨hd, ht⟩ := RawRender.tiny_spec zero_lt_one
    (.of_forall (stepR_pos 1)) ⟨.rfl, .rfl⟩
  exact ⟨_, h.models hf hg hd ht, (h.terms hd).mono fun a => a.brick _⟩

end Stock

end

/-!
## The polishing filter

At decoding, the cost of width depends on the filter width,
which must be neither too small (for regularity) nor too large
(for recovery of fields). Here we do the filter part of decoding,
explicitly with exponents for the bounds in value and filter width.

The filter uses all the coordinates; the kernel respects rotations.
For the price guarantee we work in its array coordinates and pull
back.
-/

section

/-! ## Symmetry -/

variable {R : Type}

@[simp] theorem fuse_unroll (z : Row R) : fuse (unroll z) = z := by
  funext i
  cases i <;> rfl

@[simp] theorem unroll_fuse (z : Pt R) : unroll (fuse z) = z := rfl

def flatten : Pt ℝ ≃ₗ[ℝ] Row ℝ :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ _ _).symm

theorem unroll_continuous : Continuous (unroll (R := ℝ)) :=
  flatten.symm.toLinearMap.continuous_of_finiteDimensional

def wind (θ : ℝ) : Row ℝ ≃ₗ[ℝ] Row ℝ :=
  flatten.symm.trans ((rotLinear θ).trans flatten)

theorem wind_squares (θ) (z) :
    (∑ i, wind θ z i ^ 2) = ∑ i, z i ^ 2 := by
  change (∑ i, fuse (rotR θ (unroll z)) i ^ 2) = _
  rw [rotR_squares, fuse_unroll]

section
variable [FilterTheory] {f : Fn ℝ}

omit [FilterTheory] in
private theorem unroll_affine (z : Pt ℝ) (σ : ℝ) (u : Row ℝ) :
    unroll (fuse z + (fun _ => σ)*(u : Row ℝ)) = z + σ • unroll u := rfl

theorem polish_time (X σ : ℝ) {t : ℝ} (hc : Continuous f)
    (h : ∀ z, f (shift t z) = f z) (z) :
    polish X σ f (shift t z) = polish X σ f z := by
  have g := hc.comp unroll_continuous
  refine filterRaw_covariant X (.refl ..) LinearMap.id (fun _ => rfl) g g ?_
  intro u _
  rw [Function.comp_apply, Function.comp_apply, unroll_affine, unroll_affine]
  change f (shift t z + σ • unroll u) = _
  rw [show shift t z + σ • unroll u = shift t (z + σ • unroll u) from
    Prod.ext (add_right_comm ..) rfl, h]
  rfl

theorem polish_rot (X σ : ℝ) {θ : ℝ} (hc : Continuous f)
    (h : ∀ z, f (rotR θ z) = f z) (z) :
    polish X σ f (rotR θ z) = polish X σ f z := by
  have g := hc.comp unroll_continuous
  refine filterRaw_covariant X (wind θ) LinearMap.id (wind_squares θ) g g ?_
  intro u _
  rw [Function.comp_apply, Function.comp_apply, unroll_affine, unroll_affine]
  change f (rotLinear θ z + σ • rotLinear θ (unroll u)) = _
  rw [← map_smul, ← map_add]
  exact h _

end

variable [Zoom]

theorem fuse_read {z} {x : Hy (Pt ℝ)} (h : Reads (z : Pt K) x) :
    Reads (fuse z) (fuse x) := by
  rintro (i|i)
  · exact h.fst.apply i
  · exact h.snd.apply i

theorem unroll_read {z} {x : Hy (Row ℝ)} (h : Reads (z : Row K) x) :
    Reads (unroll z) (unroll x) :=
  Reads.pair (fun i => h.apply (.inl i)) (fun i => h.apply (.inr i))

theorem fuse_hol {U : Set (Pt K)} : Hol fuse U := by
  intro _ h _
  rintro (i|i)
  · exact h.fst.apply i
  · exact h.snd.apply i

theorem unroll_hol {U : Set (Row K)} : Hol unroll U := by
  intro _ h _
  exact Arc.pair (fun i => h.apply (.inl i)) (fun i => h.apply (.inr i))

theorem fuse_disc {w} {x : Pt K} : Set.MapsTo fuse (disc w x) (disc w (fuse x)) := by
  rintro z ⟨p, h, e⟩
  refine ⟨p, h, ?_⟩
  rintro (i|i)
  · exact e.1 i
  · exact e.2 i

theorem unroll_disc {w} {x : Row K} : Set.MapsTo unroll (disc w x) (disc w (unroll x)) := by
  rintro z ⟨p, h, e⟩
  exact ⟨p, h, (fun i => e (.inl i)), fun i => e (.inr i)⟩

/-! ## Ingress at a fixed width -/

structure Refining (w : ℝ) (q : K) (Q X σ : Hy ℝ) : Prop where
  price : Price (-w) q
  bound : Reads q Q
  moderate : Moderate X
  large (c : ℝ) : Ev (c < X)
  mesh : ∃ s : K, 0 < s ∧ Reads s σ ∧ ExactPrice w s

structure Result (ν m : K) (w : ℝ) (f : Fn K) : Prop where
  hol (z) : Hol f (disc w z)
  price (z) : Price (-w) (f z)
  time : ∀ t, Turn ν t → ∀ z, f (shift t z) = f z
  spin : ∀ t, Turn m t → ∀ z, f (rot t z) = f z

variable [FilterTheory] [TransferTheory]

namespace Refining
variable {w : ℝ} {q ν m : K} {Q X σ N M : Hy ℝ} {g : Hy (Fn ℝ)}
  (h : Refining w q Q X σ)
include h

theorem rate (b : Ev (Brick Q N M g)) :
    RateZ (filterRaw X (fun _ => σ) (g ∘ unroll)) (Set.univ : Set (Row K)) (-w) w := by
  obtain ⟨s, spos, r, e⟩ := h.mesh
  rw [← boxRateZ_const_iff]
  refine filterRaw_boxRate h.moderate ((r.ev_pos spos).mono fun h _ => h)
    (b.mono fun b => b.cont.comp unroll_continuous)
    (fun _ => r.low_iff.mp e.low) ?_
  intro _ _ _ _ _ _
  refine .trans (.of_abs_le (b.mono fun b => ?_)) (h.bound.price_iff.mp h.price)
  rw [abs_norm]
  exact (b.bounded _).trans (le_abs_self _)

theorem ingress (a : Stock q ν m Q N M) (b : Ev (Brick Q N M g)) :
    ∃ f : Fn K, ModelsOn f (polish X σ g) Set.univ ∧ Result ν m w f := by
  have r := h.rate b
  let f := (shadowZ (Row K) K (filterRaw X (fun _ => σ) (g ∘ unroll))) ∘ fuse
  have lnk : ModelsOn f (polish X σ g) Set.univ := fun _ _ _ hx =>
    r.tame.models_shadowZ (Set.mem_univ _) (fuse_read hx)
  refine ⟨_, lnk, ?_, ?_, ?_, ?_⟩
  · intro z
    exact ((r.mono (Set.subset_univ (disc w (fuse z)))).hol_shadowZ).comp fuse_hol fuse_disc
  · intro z
    exact r.price_shadowZ (Set.mem_univ _)
  · intro t ht z
    have n : Frequency ν N := ⟨a.time, fun e => (a.freq.ne' e).elim⟩
    obtain ⟨T, r, hT⟩ := n.repTurn ht
    have r1 := lnk (Set.mem_univ _) (shift_read r (.rep z))
    exact (r1.congr ((b.and hT).mono fun ⟨p, t⟩ => polish_time X σ p.cont (p.time _ t) _)).uniq
      (lnk (Set.mem_univ _) (.rep z))
  · intro t ht z
    obtain ⟨T, r, hT⟩ := a.angle.repTurn ht
    have r1 := lnk (Set.mem_univ _) (rot_read r (.rep z))
    exact (r1.congr ((b.and hT).mono fun ⟨p, t⟩ => polish_rot X σ p.cont (p.spin _ t) _)).uniq
      (lnk (Set.mem_univ _) (.rep z))

/-! ## Recovery -/

omit [TransferTheory] in
theorem recover (b : Ev (Brick Q N M g)) {f : Fn K} (r : ModelsOn f g band)
    {u : ℝ} (hu : 0 ≤ u) (hw : u < w) (hf : ∀ z ∈ band, Hol f (disc u z)) :
    ModelsOn f (polish X σ g) band := by
  intro z hz x hx
  obtain ⟨s, -, rσ, e⟩ := h.mesh
  let U := box (fun _ => u) (fuse z)
  have map : Set.MapsTo unroll U (disc u z) := by
    rw [show U = _ from box_const _]
    exact unroll_disc
  have lift : ModelsOn (f ∘ unroll) (g ∘ unroll) U := fun _ h' _ hx =>
    r (disc_subset_band hz hu (map h')) (unroll_read hx)
  have k := lift.filtered (σ := fun _ => σ) ((hf z hz).comp unroll_hol map)
    (b.mono fun b => b.cont.comp unroll_continuous) h.large
    (fun _ => rσ.high_iff.mp (e.price.high hw))
  have he : fuse z ∈ U := by rw [show U = _ from box_const _]; exact mem_disc_self
  exact k he (fuse_read hx)

end Refining

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive

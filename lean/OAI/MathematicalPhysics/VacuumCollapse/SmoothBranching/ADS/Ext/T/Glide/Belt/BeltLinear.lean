module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Belt.BeltPolar

/-!
# Finding the glider coordinates

We track the locating function from Cartesian spacetime to
normalized meridian coordinates. In particular we give a fairly
precise projection estimate in the patch of interest (near a point
in the glider belt), also for differences.

We finish with the Lipschitz estimate for the forward map and the
remaining verification of `Belt.Geometry`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Belt

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc ZoomCalc.Cart Ultra Stage
open scoped Matrix Matrix.Norms.Elementwise

section
open scoped KBnd KArith
variable [Zoom]

/-! ### Scalar inverse tangent -/

section
variable [TransferTheory] {a : K}

lemma atanReg (h : Limited a) :
    DrawsAt K.arctan Real.arctan a ∧ FairZ 0 a K.arctan := by
  obtain ⟨r,hr⟩ := h
  apply Smooth.regular_unary hr Real.contDiff_arctan.contDiffAt
  intro b hb v hv
  have g := hr.on_disc hb
  have he : K.arctan b = shadowZ K K Real.arctan b :=
    (g.reads_shadowZ Real.contDiff_arctan.contDiffAt (.rep b)).of_eq
  rw [he]
  exact g.reads_shadowZ Real.contDiff_arctan.contDiffAt hv

lemma atanDif (h : Limited a) (v : K) :
    difZ K.arctan a v = v / (1 + a ^ 2) := by
  have hx := Reads.rep a
  have hv := Reads.rep v
  have hf := (atanReg h).1.reads_difZ hx hv
  have he (x v : ℝ) : fderiv ℝ Real.arctan x v = v / (1 + x ^ 2) := by
    rw [(Real.hasDerivAt_arctan' x).hasFDerivAt.fderiv, div_eq_mul_inv]
    rfl
  simp only [he] at hf
  exact hf.uniq (hv.div (.add .one (hx.pow 2)) (add_pos_of_pos_of_nonneg zero_lt_one
    (sq_nonneg _)).ne')

variable [ArcTheory]

lemma Smooth.atan {n : ℕ} {p : KV n} {f : KV n → K} {g : Hy (V n → ℝ)}
    (h : Smooth p f g) (d : Limited (f p)) :
    Smooth p (fun q => K.arctan (f q)) (fun q => Real.arctan (g q)) :=
  ⟨(atanReg d).1.comp h.draw, by
    simpa only [mul_zero, add_zero] using (atanReg d).2.comp h.fair⟩

lemma atanChain {A : Type} [Add A] [SMul K A] {p u : A} {f : A → K} {v : K}
    (h : HasDifZ f p u v) (d : Limited (f p)) :
    HasDifZ (fun q => K.arctan (f q)) p u (v / (1 + f p ^ 2)) :=
  (h.comp (g := K.arctan) ⟨_, (atanReg d).2.hol⟩).congr_value (atanDif d _)

lemma atan_small (h : High 0 a) : High 0 a.arctan := by
  have r := atanReg (a := 0) Limited.zero
  have he : K.arctan 0 = 0 := by
    have hx := r.1.reads .zero
    simp only [Real.arctan_zero] at hx
    exact hx.uniq .zero
  have hd : High 0 (a - 0) := by rw [sub_zero]; exact h
  simpa only [mul_zero, sub_zero, he] using (r.2.high_sub hd hd)

end

/-! ### Regularity of finding -/

section

variable [AxK.Theory]

lemma sradK (X : KV 4) :
    AxK.srad X = (X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2).sqrt := by
  rw [← AxK.srad_sq, K.sqrt_sq (AxK.srad_nonneg _)]

omit [AxK.Theory] [Zoom] in
lemma sradR (X : V 4) :
    Ax.srad X = √(X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2) := by
  rw [← Ax.srad_sq, Real.sqrt_sq (Ax.srad_nonneg _)]

variable {X} (h : X ∈ room)
include h

lemma roomBound :
    |X 1| ≤ 4 ∧ |X 2| ≤ 4 ∧ |X 3| ≤ 4 := by
  have s : X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 ≤ 4 ^ 2 := by
    rw [← AxK.srad_sq]; kbnd [h.1]
  have m (x : K) (hx : x ^ 2 ≤ 4 ^ 2) : |x| ≤ 4 :=
    (sq_le_sq₀ (abs_nonneg _) (by kbnd [])).mp ((sq_abs _).le.trans hx)
  refine ⟨m _ ?_, m _ ?_, m _ ?_⟩
  · karith [s, sq_nonneg (X 2), sq_nonneg (X 3)]
  · karith [s, sq_nonneg (X 1), sq_nonneg (X 3)]
  · karith [s, sq_nonneg (X 1), sq_nonneg (X 2)]

lemma cylBound : AxK.cylrad X ∈ Set.Icc 2 4 :=
  ⟨h.2, (AxK.cylrad_le _).trans (by kbnd [h.1])⟩

lemma cylPos : 0.01 ≤ X 1 ^ 2 + X 2 ^ 2 := by
  rw [← AxK.cylrad_sq]; kbnd [cylBound h]

lemma sradPos : 0.01 ≤ X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 := by
  rw [← AxK.srad_sq]; kbnd [h.1]

lemma latArg : Limited (X 3 / AxK.cylrad X) :=
  lim100 (by kbnd [roomBound h, cylBound h])

lemma sPolar [ArcTheory] [ElemTheory] [TransferTheory] :
    Smooth X AxK.srad Ax.srad ∧ Smooth X AxK.latitude Ax.latitude := by
  have a := Smooth.proj (x := X) 1 (lim100 (by kbnd [roomBound h])).price
  have b := Smooth.proj (x := X) 2 (lim100 (by kbnd [roomBound h])).price
  have c := Smooth.proj (x := X) 3 (lim100 (by kbnd [roomBound h])).price
  have d := (a.pow 2).add (b.pow 2)
  have e : Smooth X AxK.cylrad Ax.cylrad := d.sqrt (cylPos h)
  rw [funext sradK, funext sradR]
  exact ⟨(d.add (c.pow 2)).sqrt (sradPos h),
    (c.div e (by kbnd [cylBound h])).atan (latArg h)⟩

end

section
variable [Request] [Design] [Block] [Ridge] [Loop] {b : Belt} {w : ℝ}
variable [AxK.Theory] [ArcTheory] [ElemTheory] [TransferTheory]

namespace Small

variable (s : b.Small w)
include s

lemma findLocal {r : Hy BeltR} (l : b.Link r) {X} (h : X ∈ room) :
    Local w X b.find r.find := by
  refine s.sOf l (f := fun X => vec2 (AxK.srad X) (AxK.latitude X))
    (g := fun X => vec2 (Ax.srad X) (Ax.latitude X)) ?_ h.1
  intro i; fin_cases i
  · exact (sPolar h).1
  · exact (sPolar h).2

lemma find_adapted : Adapted 0 room b.find :=
  let ⟨_,l⟩ := exists_link b
  adapted (fun _ h => s.findLocal l h)

lemma find_price (X) (h : X ∈ room) :
    ∀ Y ∈ disc 0 X, Price (-w) (b.find Y) :=
  let ⟨_,l⟩ := exists_link b
  (s.findLocal l h).price

lemma find_rate : Rate w room b.find :=
  ⟨s.find_adapted.mono s.w_nonneg, fun X h Y d =>
    s.find_price X h Y (disc_anti s.w_nonneg d)⟩

lemma find_disc {X Y} (h : X ∈ room) (d : Y ∈ disc w X) :
    b.find Y ∈ disc 0 (b.find X) := by
  apply mem_disc.mpr
  simpa only [neg_add_cancel, sub_zero] using
    (s.find_adapted.hol _ h).high_sub_disc (s.find_price _ h)
      (disc_anti s.w_nonneg d) mem_disc_self (mem_disc.mp d)

end Small
end

/-! ### Unrotate

The numerical projection estimate will be taken near longitude zero.
This keeps the first two spatial coordinates individually localized,
so the remaining estimates need very little cancellation.
-/

structure Center (X : KV 4) : Prop where
  one : |X 1 - 3| ≤ 1e-10
  two : |X 2| ≤ 1e-10
  three : |X 3| ≤ 1e-10

section
variable [AxK.Theory]

lemma Center.loc {X} (c : Center X) :
    |AxK.srad X - 3| ≤ 1e-9 ∧ |AxK.cylrad X - 3| ≤ 1e-9 := by
  rw [sradK, AxK.cylrad]
  kbnd [c.one,c.two,c.three]

lemma Center.room {X} (c : Center X) : X ∈ room := by
  change |_ - _| ≤ _ ∧ 2 ≤ _; kbnd [c.loc]

lemma Center.room_rot {X y} (c : Center (AxK.rot y X)) : X ∈ Belt.room := by
  change |_ - _| ≤ _ ∧ 2 ≤ _
  rw [← AxK.srad_rot y X, ← AxK.cylrad_rot y X]
  exact c.room

lemma rot_diff (y) (X Y : KV 4) :
    AxK.rot y X - AxK.rot y Y = AxK.rot y (X-Y) := by
  simp only [← AxK.rotM_mulVec, Matrix.mulVec_sub]

variable [Request] [Design] [Block] [Ridge] [Loop]

lemma find_rot (b : Belt) (y X) : b.find (AxK.rot y X) = b.find X := by
  rw [find, find, AxK.srad_rot, AxK.latitude, AxK.cylrad_rot]
  rfl

variable [GenericAPI.SizeTheory] {b : Belt} {w : ℝ}

lemma Small.unrotate (s : b.Small w) (t y) {z} (h : size z ≤ 20) :
    let X := AxK.rot (-y) (b.send t y z)
    |X 1 - 3| ≤ 1e-12 ∧ X 2 = 0 ∧ |X 3| ≤ 1e-12 := by
  have e := b.send_shift t y z 0 (-y)
  rw [AxK.shiftT_zero, add_zero, add_neg_cancel] at e
  dsimp only
  rw [← e, send, AxK.polar_eq, polar_eq]
  dsimp only [vec4_1, vec4_2, vec4_3]
  rw [K.cos_zero, K.sin_zero]
  kbnd [s.toPolarLoc h]

lemma Small.center (s : b.Small w) (t y) {z} (h : size z ≤ 20)
    {X} (d : size (X - b.send t y z) ≤ 1e-12) : Center (AxK.rot (-y) X) := by
  let D := AxK.rot (-y) X - AxK.rot (-y) (b.send t y z)
  let v := X - b.send t y z
  have dr (i) : |v i| ≤ 1e-12 := atom d i
  have dd : |D 1| ≤ 2e-12 ∧ |D 2| ≤ 2e-12 ∧ |D 3| ≤ 2e-12 := by
    rw [show D = AxK.rot (-y) v from rot_diff ..]
    dsimp only [AxK.rot, vec4_1, vec4_2, vec4_3]
    kbnd [dr 1,dr 2,dr 3]
  dsimp only [D, Pi.sub_apply] at dd
  have g := s.unrotate t y h
  dsimp only at g
  constructor <;> kbnd [g,dd]

end

/-! ### Differentials -/

section

def cylD (X v : KV 4) : K :=
  (X 1 * v 1 + X 2 * v 2) / AxK.cylrad X

def sphereD (X v : KV 4) : K :=
  (X 1 * v 1 + X 2 * v 2 + X 3 * v 3) / AxK.srad X

def latD (X v : KV 4) : K :=
  (v 3 * AxK.cylrad X - X 3 * cylD X v) / AxK.cylrad X ^ 2 /
    (1 + (X 3 / AxK.cylrad X)^2)

variable {A : Type} [Add A] [SMul K A] {p u : A} {f : A → KV 4} {v : KV 4}
variable (hf : HasDifZ f p u v) (h : f p ∈ room)
include hf

lemma rotChain (y) :
    HasDifZ (fun q => AxK.rot y (f q)) p u (AxK.rot y v) := by
  have mul (a : K) (i) : HasDifZ (fun q => a * f q i) p u (a * v i) :=
    ((HasDifZ.const a).mul (hf.apply i)).congr_value (by karith)
  exact hasDifZ_pi_iff.mpr (all4 (hf.apply 0) ((mul _ _).sub (mul _ _))
    ((mul _ _).add (mul _ _)) (hf.apply 3))

lemma sqChain (i) : HasDifZ (fun q => f q i ^ 2) p u (2 * (f p i * v i)) :=
  ((hf.apply i).pow 2).congr_value (by rw [Nat.cast_ofNat, show (2:ℕ)-1=1 from rfl]; karith)

variable [AxK.Theory] [ElemTheory]
include h

lemma cylChain :
    HasDifZ (fun q => AxK.cylrad (f q)) p u (cylD (f p) v) := by
  have pos := lt_of_lt_of_le (by kbnd [] : (0:K) < 0.01) (cylPos h)
  refine (((sqChain hf _).add (sqChain hf _)).sqrt pos).congr_value ?_
  rw [cylD, AxK.cylrad, ← mul_add, mul_div_mul_left _ _ (by kbnd [])]

lemma sphereChain :
    HasDifZ (fun q => AxK.srad (f q)) p u (sphereD (f p) v) := by
  have pos := lt_of_lt_of_le (by kbnd [] : (0:K) < 0.01) (sradPos h)
  simp only [sradK]
  refine ((((sqChain hf _).add (sqChain hf _)).add (sqChain hf _)).sqrt pos).congr_value ?_
  rw [sphereD, sradK, ← mul_add, ← mul_add, mul_div_mul_left _ _ (by kbnd [])]

lemma latChain [ArcTheory] [TransferTheory] :
    HasDifZ (fun q => AxK.latitude (f q)) p u (latD (f p) v) :=
  atanChain ((hf.apply 3).div (cylChain hf h) (by kbnd [cylBound h])) (latArg h)

end

/-! ### Projection estimate -/

lemma triple {a b c x y z B : K}
    (hx : |x| ≤ 2 * B) (hy : |y| ≤ 2 * B) (hz : |z| ≤ 2 * B)
    (h : |a| ≤ 1e-6 ∧ |b| ≤ 1e-6 ∧ |c| ≤ 1e-6) :
    |a*x + b*y + c*z| ≤ 0.00001 * B := by
  have one (a x) (ha : |a| ≤ (1e-6:K)) (hx : |x| ≤ 2 * B) :
      |a*x| ≤ 1e-6 * (2 * B) := by
    rw [abs_mul]
    exact mul_le_mul ha hx (abs_nonneg _) (by kbnd [])
  exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add (one a x h.1 hx) (one b y h.2.1 hy))) (one c z h.2.2 hz)).trans
      (by karith [(abs_nonneg _).trans hx]))

lemma rotated (v : KV 4) (y) [GenericAPI.SizeTheory] :
    |AxK.rot y v 1| ≤ 2 * size v ∧
    |AxK.rot y v 2| ≤ 2 * size v ∧
    |AxK.rot y v 3| ≤ 2 * size v := by
  have one {a : K} (ha : |a| ≤ 1) (i) : |a * v i| ≤ size v := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (entry v _)
  have c := one (K.abs_cos_le_one y)
  have s := one (K.abs_sin_le_one y)
  rw [two_mul]
  exact ⟨(abs_sub _ _).trans (add_le_add (c 1) (s 2)),
    (abs_add_le ..).trans (add_le_add (s 1) (c 2)),
    (entry v 3).trans (le_add_of_nonneg_right (size_nonneg _))⟩

section

variable [Request] [Design] [Block] [Ridge] [Loop]

/-- Unscaled differential multiplied by the belt length. -/
def lin (b : Belt) (X v : KV 4) : KV 2 := vec2
  (b.mag.rad / (b.mag.delta (AxK.srad X)).sqrt * sphereD X v)
  (b.mag.rad * latD X v)

variable {b : Belt} {w : ℝ}

namespace Small

variable [AxK.Theory] (s : b.Small w)
include s

section

variable {X : KV 4} (c : Center X) {v : KV 4} {B : K}
variable (hx : |v 1| ≤ 2 * B) (hy : |v 2| ≤ 2 * B) (hz : |v 3| ≤ 2 * B)
include c hx hy hz

lemma lin_zero : |b.lin X v 0 - K.sqrt 3 * v 1| ≤ 0.00001 * B := by
  let a := b.mag.rad / (b.mag.delta (AxK.srad X)).sqrt / AxK.srad X
  have e : b.lin X v 0 - K.sqrt 3 * v 1 =
      (a * X 1 - K.sqrt 3) * v 1 + (a * X 2) * v 2 + (a * X 3) * v 3 := by
    rw [lin, vec2_zero, sphereD]
    unfold a; karith
  rw [e]
  apply triple hx hy hz
  unfold a Magnitude.delta KerrK.delta
  kbnd [c.one,c.two,c.three,c.loc,s.rad,s.spin]

lemma lin_one : |b.lin X v 1 - v 3| ≤ 0.00001 * B := by
  let a := b.mag.rad / AxK.cylrad X ^ 2 / (1 + (X 3 / AxK.cylrad X)^2)
  let d := -(a * X 3) / AxK.cylrad X
  have e : b.lin X v 1 - v 3 =
      (d * X 1) * v 1 + (d * X 2) * v 2 + (a * AxK.cylrad X - 1) * v 3 := by
    rw [lin, vec2_one, latD, cylD]
    unfold d a; karith
  rw [e]
  apply triple hx hy hz
  unfold d a
  kbnd [c.one,c.two,c.three,c.loc,s.rad]

end

lemma linError [GenericAPI.SizeTheory] {X} (c : Center X) (y) (v : KV 4) :
    size (b.lin X (AxK.rot (-y) v) - gold y v) ≤ 0.00001 * size v := by
  obtain ⟨hx,hy,hz⟩ := rotated v (-y)
  apply size2
  · have e : gold y v 0 = K.sqrt 3 * AxK.rot (-y) v 1 := by
      rw [gold, vec2_zero, rt3, AxK.rot, vec4_1, K.sin_neg, K.cos_neg]
      karith
    rw [Pi.sub_apply, e]
    exact s.lin_zero c hx hy hz
  · exact s.lin_one c hx hy hz

variable [ElemTheory] [ArcTheory] [TransferTheory]

section

variable {A : Type} [Add A] [SMul K A] {p u : A} {f : A → KV 4} {v : KV 4}

lemma findChain (hf : HasDifZ f p u v) (h : f p ∈ room) :
    HasDifZ (fun q => b.find (f q)) p u (b.len⁻¹ • b.lin (f p) v) := by
  let g X := b.mag.unmer (vec2 (AxK.srad X) (AxK.latitude X))
  have hd : HasDifZ (fun q => g (f q)) p u (b.lin (f p) v) := by
    apply hasDifZ_pi_iff.mpr
    intro i; fin_cases i
    · exact s.distanceChain (sphereChain hf h) h.1
    · change HasDifZ (fun q => b.mag.rad * AxK.latitude (f q)) p u (b.mag.rad * _)
      exact ((HasDifZ.const _).mul (latChain hf h)).congr_value (by karith)
  exact ((hd.sub (.const b.origin)).congr_value (sub_zero _)).const_smul _

lemma findRotChain (hf : HasDifZ f p u v) {y} (c : Center (AxK.rot y (f p))) :
    HasDifZ (fun q => b.find (f q)) p u
      (b.len⁻¹ • b.lin (AxK.rot y (f p)) (AxK.rot y v)) := by
  simpa only [find_rot] using s.findChain (rotChain hf y) c.room

end

variable [GenericAPI.SizeTheory]

lemma find_difZ (t y) {z} (h : size z ≤ 20) (v) :
    size (b.len • difZ b.find (b.send t y z) v - gold y v) ≤ 0.00001 * size v := by
  have c : Center (AxK.rot (-y) (b.send t y z)) :=
    s.center t y h (by rw [sub_self,size_zero]; kbnd [])
  have e := (s.findRotChain (u := v) .id c).difZ
  rw [e, smul_smul, mul_inv_cancel₀ s.len_pos.ne', one_smul]
  exact s.linError c y v

end Small
end

/-! ### Lipschitz estimates -/

lemma line_deriv (x v : KV 4) (s : K) :
    HasDifZ (fun t => x + t • v) s 1 v :=
  ((HasDifZ.const _).add (HasDifZ.id.smul (.const _))).congr_value
    (by rw [zero_add, smul_zero, one_smul, add_zero])

variable [GenericAPI.SizeTheory]

lemma size_vec {n : ℕ} [NeZero n] {v : KV n} {B} (h : ∀ i, |v i| ≤ B) :
    size v ≤ B := by
  refine size_le_iff.mpr ⟨(abs_nonneg _).trans (h 0), ?_⟩
  rintro ⟨i,_⟩; exact h i

lemma lipStep [IntegrationTheory] {n : ℕ} [NeZero n] {f : K → KV n} {d : KV n} {B : K}
    (hf : LiftsOn f (Set.Icc 0 1))
    (hd : ∀ s ∈ Set.Icc 0 1, ∃ v, HasDifZ f s 1 v ∧ size (v - d) ≤ B) :
    size (f 1 - f 0 - d) ≤ B := by
  choose! v h using hd
  apply size_vec
  intro i
  obtain ⟨s,hs,e⟩ := mean_valueZ zero_lt_one (hf.apply i) (fun s hs =>
    (h s (Set.Ioo_subset_Icc_self hs)).1.apply i)
  rw [sub_zero, mul_one] at e
  rw [Pi.sub_apply, Pi.sub_apply, e]
  exact atom (h s (Set.Ioo_subset_Icc_self hs)).2 i

lemma patch_line {x y} (hx : x ∈ patch) (hy : y ∈ patch) {s : K} (hs : s ∈ Set.Icc 0 1) :
    y + s • (x-y) ∈ patch := by
  have e : bot2 (y + s • (x-y)) = bot2 y + s • (bot2 x - bot2 y) :=
    ext2 rfl rfl
  have e' : bot2 y + s • (bot2 x - bot2 y) = s • bot2 x + (1-s) • bot2 y := by
    rw [smul_sub, sub_smul, one_smul, add_sub_left_comm]
  change size _ ≤ _
  rw [e,e']
  apply (size_add_le ..).trans
  have hp := sub_nonneg.mpr hs.2
  rw [size_smul,size_smul,abs_of_nonneg hs.1,abs_of_nonneg hp]
  apply (add_le_add (mul_le_mul_of_nonneg_left hx hs.1) (mul_le_mul_of_nonneg_left hy hp)).trans
  karith

variable [Request] [Design] [Block] [Ridge] [Loop] {b : Belt} {w : ℝ}

namespace Small

variable [AxK.Theory] (s : b.Small w)
include s

lemma jac_bound (t y) {z} (h : size z ≤ 20) (v) :
    size (b.jac t y z *ᵥ v) ≤
      5 * max |v 0| |v 1| + 2 * b.len * size (bot2 v) := by
  apply size_vec
  intro i
  have one {a x A X : K} (ha : |a| ≤ A) (hx : |x| ≤ X) : |a*x| ≤ A*X := by
    rw [abs_mul]
    exact mul_le_mul ha hx (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h2 : |v 2| ≤ size (bot2 v) := entry (bot2 v) 0
  have h3 : |v 3| ≤ size (bot2 v) := entry (bot2 v) 1
  have hl := (abs_of_pos s.len_pos).le
  obtain ⟨mr,ml⟩ := s.frame_mer t y h i
  change |b.jac t y z i ⬝ᵥ v| ≤ _
  rw [dotProduct, Fin.sum_univ_four, jac_zero, jac_one,
    b.jac_mer _ _ _ i 2 le_rfl, b.jac_mer _ _ _ i 3 (by decide)]
  have plus {a d A D : K} (ha : |a| ≤ A) (hd : |d| ≤ D) : |a+d| ≤ A+D :=
    (abs_add_le ..).trans (add_le_add ha hd)
  apply (plus (plus (plus (one (dt_abs i) (le_max_left _ |v 1|))
      (one (s.axis_i t y h i) (le_max_right |v 0| _)))
      (one (one hl mr) h2)) (one (one hl ml) h3)).trans
  karith

variable [ArcTheory] [ElemTheory] [TransferTheory]

section

variable [IntegrationTheory]

lemma lip {x y} (hx : x ∈ patch) (hy : y ∈ patch) :
    size (b.send4 x - b.send4 y) ≤
      5 * max |x 0 - y 0| |x 1 - y 1| + 2 * b.len * size (bot2 (x-y)) := by
  have lift : LiftsOn (fun t => b.send4 (y + t • (x-y))) (Set.Icc (0:K) 1) :=
    s.send_rate.lifts.comp ((LiftsOn.const _).add (LiftsOn.id.smul (.const _)))
      (fun _ h => patch_line hx hy h)
  rw [show b.send4 x - b.send4 y =
    b.send4 (y + (1:K) • (x-y)) - b.send4 (y + (0:K) • (x-y)) - 0 by
      rw [sub_zero, zero_smul, add_zero, one_smul, add_sub_cancel]]
  apply lipStep lift
  intro t ht
  have hp := patch_line hx hy ht
  refine ⟨_, s.sendChain (line_deriv y (x-y) t) hp, ?_⟩
  rw [sub_zero]
  exact s.jac_bound _ _ hp _

lemma send_lip (t y t' y') {z z'} (h : size z ≤ 20) (h' : size z' ≤ 20) :
    size (b.send t y z - b.send t' y' z') ≤
      5 * max |t-t'| |y-y'| + 2 * b.len * size (z-z') := by
  let x := stack2 (vec2 t y) z
  let x' := stack2 (vec2 t' y') z'
  have e : bot2 x = z := bot2_stack2 ..
  have e' : bot2 x' = z' := bot2_stack2 ..
  have hx : size (bot2 x) ≤ 20 := by rw [e]; exact h
  have hx' : size (bot2 x') ≤ 20 := by rw [e']; exact h'
  have u := s.lip hx hx'
  unfold send4 at u
  rw [show bot2 (x-x') = bot2 x - bot2 x' from ext2 rfl rfl, e,e',
    show x 0 = t from rfl, show x' 0 = t' from rfl, show x 1 = y from rfl,
    show x' 1 = y' from rfl] at u
  exact u

lemma find_est (t y) {z v} (h : size z ≤ 20) (hv : size v ≤ 1000 * b.len) :
    size (b.len • (b.find (b.send t y z + v) - z) - gold y v) ≤ 0.00001 * size v := by
  let X := b.send t y z
  let f (a : K) := b.len • b.find (X + a • v)
  have inside a (ha : a ∈ Set.Icc (0:K) 1) :
      Center (AxK.rot (-y) (X + a • v)) := by
    apply s.center t y h
    rw [add_sub_cancel_left, size_smul]
    kbnd [ha,hv,s.len_tiny,s.len_pos,size_nonneg v]
  have lift : LiftsOn f (Set.Icc 0 1) :=
    (LiftsOn.const _).smul (s.find_adapted.lifts.comp
      ((LiftsOn.const _).add (LiftsOn.id.smul (.const _))) (fun a ha =>
        (inside a ha).room_rot))
  have e : f 1 - f 0 = b.len • (b.find (b.send t y z + v) - z) := by
    unfold f X
    rw [one_smul, zero_smul, add_zero, s.find_send t y h, smul_sub]
  rw [← e]
  apply lipStep lift
  intro a ha
  have d := (s.findRotChain (line_deriv X v a) (inside a ha)).const_smul b.len
  rw [smul_smul, mul_inv_cancel₀ s.len_pos.ne', one_smul] at d
  exact ⟨_, d, s.linError (inside a ha) y v⟩

end

/-! ### Image contains the motion disc -/

lemma send_disc_aux (t y) {z} (h : size z ≤ 20) {Y} (d : Y ∈ disc w (b.send t y z)) :
    ∃ t' y' z', t' ∈ disc 0 t ∧ y' ∈ disc 0 y ∧ z' ∈ disc 0 z ∧ b.send t' y' z' = Y := by
  let X := b.send t y z
  have hi : High 0 (Y-X) := disc_anti s.w_nonneg d
  have c : Center (AxK.rot (-y) Y) :=
    s.center t y h (size_vec (fun i => (tiny20 (hi.apply i)).trans (by kbnd [])))
  have hr : High 0 (AxK.rot (-y) Y - AxK.rot (-y) X) := by
    rw [rot_diff]
    obtain ⟨p,hp,hv⟩ := hi
    exact ⟨p,hp,AxK.price_rot _ hv⟩
  have hy1 : Low 0 (AxK.rot (-y) Y 1) := low100 (by kbnd [c.one])
  have hy2 : High 0 (AxK.rot (-y) Y 2) := by
    have v : High 0 (AxK.rot (-y) Y 2 - AxK.rot (-y) X 2) := hr.apply 2
    have he : AxK.rot (-y) X 2 = 0 := (s.unrotate t y h).2.1
    rwa [he, sub_zero] at v
  refine ⟨Y 0, AxK.longitude y Y, b.find Y, ?_, ?_, ?_, ?_⟩
  · have h0 : High 0 (Y 0 - X 0) := hi.apply 0
    exact h0
  · apply mem_disc.mpr
    rw [AxK.longitude, add_sub_cancel_left]
    exact atan_small (by simpa only [sub_zero] using hy2.div hy1)
  · rw [← s.find_send t y h]
    exact s.find_disc (s.send_mem t y h) d
  · apply s.send_inv c.room_rot.1
    change 0 < AxK.rot (-y) Y 1
    kbnd [c.one]

lemma send_disc {q} (h : q ∈ patch) : disc w (b.send4 q) ⊆ b.send4 '' disc 0 q := by
  intro Y d
  rw [send4] at d
  obtain ⟨t,y,z,ht,hy,hz,e⟩ := s.send_disc_aux (q 0) (q 1) h d
  refine ⟨stack2 (vec2 t y) z, high_pi_iff.mpr
    (all4 ht hy (High.apply hz 0) (High.apply hz 1)), ?_⟩
  rw [send4, bot2_stack2]
  exact e

end Small

section
omit [Request] [Design] [Block] [Ridge]

lemma box_small {z} (h : z ∈ b.box) : size z < 2 := by
  obtain ⟨a,ha,d⟩ := h
  have h2 (i) : |z i| < 2 :=
    (d.apply i).abs.lt (.ofNat _) (by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm a i).trans_lt ha.2.1)
  exact (size2 (le_max_left ..) (le_max_right ..)).trans_lt
    (max_lt (h2 0) (h2 1))

omit [GenericAPI.SizeTheory] in
lemma box_disc {z} (h : z ∈ b.box) : disc 0 z ⊆ b.box :=
  let ⟨a,ha,d⟩ := h
  fun _ e => ⟨a,ha,d.on_disc e⟩
end

namespace Small

variable [AxK.Theory] [ArcTheory] [ElemTheory] [TransferTheory]
variable (s : b.Small w)
include s

lemma area_disc {X} (h : X ∈ b.area) : disc w X ⊆ b.area := by
  obtain ⟨z,hz,t,y,rfl⟩ := h
  intro Y d
  have p : size z ≤ 20 := (box_small hz).le.trans (by kbnd [])
  obtain ⟨t',y',z',_,_,dz,e⟩ := s.send_disc_aux t y p d
  exact ⟨z',box_disc hz dz,t',y',e⟩

/-! ### Assembly -/

lemma transfer {r} (l : b.Link r) : b.Transfer r where
  send := modelsOn_of_drawsAt (fun _ h => s.send_draw l h)
  send_tame := tameZ_of_drawsAt (fun _ h => s.send_draw l h)
  frame := modelsOn_of_drawsAt (fun _ h => s.frame_draw l h)
  frame_tame := tameZ_of_drawsAt (fun _ h => s.frame_draw l h)
  toPolar := modelsOn_of_drawsAt (fun _ h => (s.toLocal l h).draw)
  toPolar_tame := tameZ_of_drawsAt (fun _ h => (s.toLocal l h).draw)
  ofPolar := modelsOn_of_drawsAt (fun _ h => (s.ofLocal l h).draw)
  ofPolar_tame := tameZ_of_drawsAt (fun _ h => (s.ofLocal l h).draw)
  find := modelsOn_of_drawsAt (fun _ h => (s.findLocal l h).draw)
  find_tame := tameZ_of_drawsAt (fun _ h => (s.findLocal l h).draw)

lemma regular [IntegrationTheory] : b.Regular w :=
  let ⟨_,l⟩ := exists_link b
  {
    w_nonneg := s.w_nonneg
    len_price := s.len_price
    len_pos := s.len_pos
    len_le := s.len_tiny.trans (by kbnd [])
    rad_near := s.rad.trans (by kbnd [])
    box_small := box_small
    box_disc := box_disc
    toPolar_mem := s.toPolar_mem
    ofPolar_toPolar := s.ofPolar_toPolar
    toPolar_ofPolar := s.toPolar_ofPolar
    toPolar_near := s.toPolar_near
    toPolar_bound := s.toPolar_bound
    scaleR_bounds := s.scaleR_bounds
    toPolar_hasDifZ := fun h _ => s.toPolarChain .id h
    room_of_near := room_of_near
    polar_mem := s.polar_mem
    send_mem := fun t y => s.send_mem t y
    srad_send := fun t y => s.srad_send t y
    latitude_send := fun t y => s.latitude_send t y
    find_send := fun t y => s.find_send t y
    send_find := s.send_find
    send_near := fun t y => s.send_near t y
    ridge := fun t y => s.ridge t y
    send_hasDifZ := s.send_hasDifZ
    jac_send := s.jac_send
    jac_zero := b.jac_zero
    jac_one := b.jac_one
    jac_mer := b.jac_mer
    frame_zero := b.frame_zero
    frame_one := b.frame_one
    axis_bound := fun t y => s.axis_bound t y
    frame_bound := fun t y => s.frame_bound t y
    frame_mer := s.frame_mer
    frame_det := fun t y => s.frame_det t y
    frame_inv := fun t y => s.frame_inv t y
    send_rev := fun t y z => b.send_rev t y z
    send_shift := fun dt dy t y z => b.send_shift t y z dt dy
    frame_rev := b.frame_rev
    frame_shift := fun dt dy t y z => b.frame_shift t y z dt dy
    send_lip := s.send_lip
    find_difZ := s.find_difZ
    find_est := s.find_est
    send_disc := s.send_disc
    area_disc := s.area_disc
    send_rate := s.send_rate
    frame_rate := s.frame_rate
    toPolar_rate :=
      ⟨adapted (fun _ h => s.toLocal l h), fun _ h => (s.toLocal l h).price⟩
    ofPolar_adapted := adapted (fun _ h => s.ofLocal l h)
    ofPolar_price := fun _ h => (s.ofLocal l h).price
    find_adapted := s.find_adapted
    find_price := s.find_price
    find_rate := s.find_rate
    transfer := s.transfer
  }

end Small

end

theorem makeGeometry
    [Request] [Design] [Block] [Ridge] [Loop] [Loop.Layout]
    [ArcTheory] [ElemTheory] [GenericAPI.SizeTheory]
    [TransferTheory] [IntegrationTheory] [AxK.Theory] : Geometry where
  small :=
    let ⟨δ,pos,h⟩ := threshold
    ⟨δ,pos,fun b v g d => (h b v g d).regular⟩
  base l := (small_base l).regular

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Glide.Belt.makeGeometry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Belt

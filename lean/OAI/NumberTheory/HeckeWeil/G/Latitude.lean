module
public import OAI.NumberTheory.HeckeWeil.G.Center
public import OAI.NumberTheory.HeckeWeil.AR.WBT

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Web Filter
open scoped unitInterval

/-! # Lattice webs and their axial coordinate -/

variable {F : Frame} {A B : F} {W : Web F} [Lat W]
variable {x x' : W A} {y y' : W B}

attribute [local simp] Lat.rate_one

@[simp] lemma le_act_iff (g : A ⟶ᵍ B) (x x' : W A) :
    g ▷ᵍ x ≤ g ▷ᵍ x' ↔ x ≤ x' :=
  (ord g).le_iff_le

lemma act_mono (W : Web F) [Lat W] (g : A ⟶ᵍ B) : Monotone (W.act g) :=
  (ord g).monotone

lemma ten_inf (x : W A) (y y' : W B) :
    x ⊗ᵍ (y ⊓ y') = x ⊗ᵍ y ⊓ x ⊗ᵍ y' := by
  apply (W.act_isometry (F.swap A B)).injective
  simp [Lat.act_inf, Lat.inf_ten]

lemma ten_sup (x : W A) (y y' : W B) :
    x ⊗ᵍ (y ⊔ y') = x ⊗ᵍ y ⊔ x ⊗ᵍ y' := by
  apply (W.act_isometry (F.swap A B)).injective
  simp [Lat.act_sup, Lat.sup_ten]

@[simp] lemma le_ten_iff (x x' : W A) (y : W B) :
    x ⊗ᵍ y ≤ x' ⊗ᵍ y ↔ x ≤ x' := by
  simp only [← inf_eq_left, ← Lat.inf_ten, (isometry_ten_r y).injective.eq_iff]

@[simp] lemma le_ten_iff' (x : W A) (y y' : W B) :
    x ⊗ᵍ y ≤ x ⊗ᵍ y' ↔ y ≤ y' := by
  rw [← le_act_iff (F.swap A B)]
  simp

lemma ten_mono (hx : x ≤ x') (hy : y ≤ y') : x ⊗ᵍ y ≤ x' ⊗ᵍ y' :=
  ((le_ten_iff ..).mpr hx).trans ((le_ten_iff' ..).mpr hy)

lemma ten_shift (x : W A) (y : W B) (s : ℝ) :
    x ⊗ᵍ shift y s = shift (x ⊗ᵍ y) s := by
  apply (W.act_isometry (F.swap A B)).injective
  simp [Lat.act_shift, Lat.shift_ten]

lemma shift_ten_shift (x : W A) (y : W B) (s t : ℝ) :
    shift x s ⊗ᵍ shift y t = shift (x ⊗ᵍ y) (s + t) := by
  rw [ten_shift, Lat.shift_ten, shift_shift]

@[simp] lemma anchor_ten_anchor (s t : ℝ) :
    (anchor s : W A) ⊗ᵍ (anchor t : W B) = anchor (s + t) := by
  simp [anchor, shift_ten_shift]

@[simp] lemma act_anchor (g : A ⟶ᵍ B) (s : ℝ) :
    g ▷ᵍ (anchor s : W A) = anchor s := by simp [anchor, Lat.act_shift]

@[simp] lemma len_act (g : A ⟶ᵍ B) (x : W A) : len (g ▷ᵍ x) = len x := by
  simpa using pair_act g x (anchor 1)

lemma len_zero_ten (y : W B) : len (W.o A ⊗ᵍ y) = len y := by
  have h := size_sq_shift (W.o A ⊗ᵍ y) 1
  simp [← ten_shift, size_sq_shift] at h
  linarith

@[simp] lemma len_ten (x : W A) (y : W B) : len (x ⊗ᵍ y) = len x + len y := by
  have h := dist_sq_shift (x ⊗ᵍ y) (W.o A ⊗ᵍ y) 1
  rw [← Lat.shift_ten, dist_ten_r, dist_ten_r, len_zero_ten] at h
  simp [o, dist_origin, size_sq_shift] at h
  linarith

@[simp] lemma len_powPt (x : W A) (n : ℕ) : len (powPt x n) = n * len x := by
  induction n with
  | zero => simp
  | succ n ih => rw [powPt_succ, len_ten, ih, Nat.cast_succ]; ring

lemma powPt_shift (x : W A) (s : ℝ) (n : ℕ) :
    powPt (shift x s) n = shift (powPt x n) (n * s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powPt_succ, powPt_succ, ih, shift_ten_shift, Nat.cast_succ, add_mul, one_mul, add_comm s]

lemma abs_len_sub_le_drift (x x' : W A) : |len x - len x'| ≤ drift x x' := by
  apply ge_of_tendsto (tendsto_drift x x')
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := abs_len_sub (powPt x n) (powPt x' n)
  rw [le_div_iff₀' (by positivity)]
  simpa [← mul_sub, abs_mul] using h

lemma Center.len_zero (hx : Center x) : len x = 0 := by
  simpa [hx.drift_zero] using abs_len_sub_le_drift x 0

lemma center_iff_len [TrivialCenter W] : Center x ↔ len x = 0 :=
  ⟨Center.len_zero, TrivialCenter.center x⟩

/-- Zero-length part. -/
def dev (x : W A) : W A := shift x (-len x)

@[simp] lemma len_dev (x : W A) : len (dev x) = 0 := by simp [dev, len_shift]

lemma center_dev [TrivialCenter W] (x : W A) : Center (dev x) :=
  TrivialCenter.center _ (len_dev _)

lemma Center.dev (hx : Center x) : G.dev x = x := by simp [G.dev, hx.len_zero]

@[simp] lemma dev_shift (x : W A) (t : ℝ) : dev (shift x t) = dev x := by
  simp [dev, len_shift, shift_shift]

@[simp] lemma shift_dev (x : W A) : shift (dev x) (len x) = x := by
  simp [dev, shift_shift]

@[simp] lemma dev_zero : dev (0 : W A) = 0 := by simp [dev]

@[simp] lemma dev_ten (x : W A) (y : W B) :
    dev (x ⊗ᵍ y) = dev x ⊗ᵍ dev y := by
  unfold dev
  rw [shift_ten_shift, len_ten, neg_add]

@[fun_prop] lemma continuous_dev : Continuous (dev : W A → W A) := by
  unfold dev; fun_prop

lemma dist_sq_dev (x x' : W A) :
    dist (dev x) (dev x') ^ 2 = dist x x' ^ 2 - (len x - len x') ^ 2 := by
  unfold dev
  rw [dist_sq_shift_both, Lat.rate_one]; ring

lemma dist_dev_le (x x' : W A) : dist (dev x) (dev x') ≤ dist x x' := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_sq_dev]
  exact sub_le_self _ (sq_nonneg _)

lemma dist_sq_ten_dev (hx : Center (dev x)) (hx' : Center (dev x')) (y y' : W B) :
    dist (x ⊗ᵍ y) (x' ⊗ᵍ y') ^ 2 =
      dist x x' ^ 2 + dist y y' ^ 2 + 2 * (len x - len x') * (len y - len y') := by
  have h := hx.dist_sq_ten hx' (dev y) (dev y')
  rw [← dev_ten, ← dev_ten, dist_sq_dev, dist_sq_dev, dist_sq_dev,
    len_ten, len_ten] at h
  linarith

lemma drift_eq_len (hx : Center (dev x)) (hx' : Center (dev x')) :
    drift x x' = |len x - len x'| := by
  rw [← sq_eq_sq₀ (drift_nonneg ..) (abs_nonneg _), sq_abs, (short ..).drift_sq,
      coupling, dist_sq_ten_dev hx hx']
  ring

lemma pair_ten_left_dev (hx : Center (dev x)) (hy : Center (dev y))
    (x' : W A) (y' : W B) :
    pair (x ⊗ᵍ y) (x' ⊗ᵍ y') =
      pair x x' + pair y y' + len x * len y' + len y * len x' := by
  have h := hx.pair_ten_left hy x' y'
  unfold dev at h
  rw [shift_ten_shift, pair_shift_left, pair_shift_left, pair_shift_left, len_ten] at h
  linarith

/-! Commutation with dilations automatically follows from chords. -/

/-- To commute with dilation at all scales, it suffices to
commute up to unit scale. -/
lemma radial_extends {Y : Type*} [Cone Y] {Z : Type*} (d : ℝ → Z → Z)
    (dnonpos : ∀ s, s ≤ 0 → ∀ z, d s z = d 0 z)
    (dinv : ∀ s, 0 < s → ∀ z, d s⁻¹ (d s z) = z)
    (f : Z → Y) (hf : ∀ (t : I) z, f (d t z) = dil t (f z)) (s : ℝ) (z : Z) :
    f (d s z) = dil s (f z) := by
  rcases le_total s 0 with h | h
  · rw [dnonpos s h, dil_nonpos h]
    simpa using hf 0 z
  rcases le_total s 1 with h' | h'
  · exact hf ⟨s, h, h'⟩ z
  have e := hf ⟨s⁻¹, by positivity, inv_le_one_of_one_le₀ h'⟩ (d s z)
  have hs : 0 < s := by linarith
  rw [dinv s hs] at e
  rw [e, dil_inv_dil hs]

section
variable [Conic W]

lemma act_dil (g : A ⟶ᵍ B) (x : W A) (s : ℝ) : g ▷ᵍ dil s x = dil s (g ▷ᵍ x) := by
  refine radial_extends dil (fun _ h _ => by simp [dil_nonpos h])
    (fun _ h => inv_dil_dil h) (W.act g) ?_ s x
  intro t z
  rw [← chord_zero_left, act_chord, act_zero, chord_zero_left]

lemma ten_dil (x : W A) (y : W B) (s : ℝ) :
    dil s x ⊗ᵍ dil s y = dil s (x ⊗ᵍ y) := by
  let d (s : ℝ) (z : W A × W B) := (dil s z.1, dil s z.2)
  refine radial_extends d (fun _ h _ => by simp [d, dil_nonpos h])
    (fun _ h _ => by simp [d, inv_dil_dil h]) (fun z => z.1 ⊗ᵍ z.2) ?_ s (x, y)
  intro t z
  simp only [d, ← chord_zero_left, ten_chord, ten_zero]

lemma act_cadd (g : A ⟶ᵍ B) (x x' : W A) :
    g ▷ᵍ cadd x x' = cadd (g ▷ᵍ x) (g ▷ᵍ x') := by
  simp [cadd_eq, act_dil, act_chord]

lemma ten_cadd (x x' : W A) (y y' : W B) :
    cadd x x' ⊗ᵍ cadd y y' = cadd (x ⊗ᵍ y) (x' ⊗ᵍ y') := by
  simp [cadd_eq, ten_dil, ten_chord]

lemma Center.dil (hx : Center x) (s : ℝ) : Center (AR.dil s x) := by
  rcases le_total s 0 with h | h
  · simp [dil_nonpos h]
  unfold Center at *
  rw [ten_dil, size_dil h, size_dil h, mul_pow, hx]
  ring

lemma Center.cadd (hx : Center x) (hx' : Center x') : Center (AR.cadd x x') :=
  (hx.chord hx' _).dil _

lemma dev_dil (x : W A) (s : ℝ) : dev (dil s x) = dil s (dev x) := by
  rcases le_total s 0 with h | h
  · simp [dil_nonpos h]
  simp [dev, len_dil h, dil_shift h]

lemma powPt_dil (x : W A) (s : ℝ) (n : ℕ) :
    powPt (dil s x) n = dil s (powPt x n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [powPt_succ, powPt_succ, ih, ten_dil]

end

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.InCap.gact {a b} (hx : InCap a b x) (g : A ⟶ᵍ B) :
    InCap a b (g ▷ᵍ x) :=
  ⟨by simpa using act_mono W g hx.1, by simpa using act_mono W g hx.2⟩

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.InCap.gten {a b c d} (hx : InCap a b x) (hy : InCap c d y) :
    InCap (a + c) (b + d) (x ⊗ᵍ y) :=
  ⟨by simpa using ten_mono hx.1 hy.1, by simpa using ten_mono hx.2 hy.2⟩

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.Capped.gact (hx : Capped x) (g : A ⟶ᵍ B) :
    Capped (g ▷ᵍ x) := by
  obtain ⟨a, b, h⟩ := hx.cap
  exact (h.gact g).capped

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.Capped.gten (hx : Capped x) (hy : Capped y) :
    Capped (x ⊗ᵍ y) := by
  obtain ⟨a, b, h⟩ := hx.cap
  obtain ⟨c, d, j⟩ := hy.cap
  exact (h.gten j).capped

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.Tight.gact (hx : Tight x) (g : A ⟶ᵍ B) :
    Tight (g ▷ᵍ x) :=
  isClosed_tight.mem_of_tendsto (hx.tendsto_clip.gact g)
    (Eventually.of_forall fun _ => ((capped_clip ..).gact g).tight)

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.Tight.gten (hx : Tight x) (hy : Tight y) :
    Tight (x ⊗ᵍ y) :=
  isClosed_tight.mem_of_tendsto (hx.tendsto_clip.gten hy.tendsto_clip)
    (Eventually.of_forall fun _ => ((capped_clip ..).gten (capped_clip ..)).tight)

end OAI.NumberTheory.HeckeWeil.G

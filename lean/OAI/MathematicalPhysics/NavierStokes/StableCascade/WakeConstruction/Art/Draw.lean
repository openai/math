module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstruction.Wizard
import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Theory
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Extract
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Mount
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Cube

/-!
# Drawing the wake: construction

On a cell we apply the compact homotopy to a final writing payload,
restoring scale and amplitude to obtain a compact impulse (`lump`).
Here we assemble, masking lanes per the inscription.

* Internally we use the compact lift, `ink`; the vorticity content
  is called `dye`. Reading on the exact site mesh.
* Pitch-cube mean via a support lemma (`lit_spot`), the primitive integral
  identity, the gain calibration and finally the Writer's moment
  price. Size by paying only the three lanes present.
* Externally we use `draw` — periodize. On the whole center cube
  the ink and dye are recovered (as impulse and curl).
* The comparison to the tower weight pays only inactive lanes.
* Warrant for analytic variations.

The implementation and subsidiary lemmas can stay private since
we require only the rendered prices.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.DifferentialForms.SolenoidalCutoff
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.WakeConstruction.Art

open Set _root_.MeasureTheory Activation LocalizedVorticity MemoryGeometry LocalizedVorticity.SDK
open PacketWriting Analysis.AsymptoticField Metric Function
open scoped ContDiff FastVector

section

/-!
## Writing site geometry

Each cube of the program is a pitch cube, with a margin containing
the tower lanes. Cubes are closed; the margin lets us count exactly
the lanes *of the site*, without contributions from neighboring lanes,
even on cube boundaries.

We also verify the price calibration: the packet dipole unit, in
physical coordinates, is the reading unit times a built-in gain.
-/

variable {d : Dim}

abbrev spot (b : Station) (j : d.Raw b) (k : Fin 3) : d.Tower :=
  Dim.lane (b := b) (k, j)

def active (s : Spec d) : d.Tower → Bool
  | .inl i => s.live _ i.2
  | .inr i => s.live _ i.2

lemma active_spot (s : Spec d) (b : Station) (j : d.Raw b) (k : Fin 3) :
    active s (spot b j k) = s.live b j := by cases b <;> rfl

lemma spot_injective (b : Station) (j : d.Raw b) : Function.Injective (spot b j) := by
  intro k k'
  cases b <;> simp [spot, Dim.lane]

@[elab_as_elim]
lemma spots {motive : d.Tower → Prop} (i : d.Tower)
    (h : ∀ b j k, motive (spot b j k)) : motive i :=
  match i with
  | .inl (k, j) => h _ j k
  | .inr (k, j) => h _ j k

variable (T : Studio d)

abbrev port := (gallery T).port
abbrev rad := (gallery T).rad
abbrev h (i : d.Tower) := (port T i).h
abbrev amp := (gallery T).fee

/-- Coordinate in one writing cell. -/
def read (i : d.Tower) (y : R3) := (h T i)⁻¹ • (y - (port T i).center)

def Lit (i : d.Tower) (y : R3) : Prop := ‖read T i y‖ ≤ rad T i

lemma spot_h (b : Station) (j : d.Raw b) (k : Fin 3) :
    h T (spot b j k) = T.x.h (T.x.E b) := by cases b <;> rfl

lemma spot_center (b : Station) (j : d.Raw b) (k : Fin 3) :
    (port T (spot b j k)).center = T.paint b (k, j) := by cases b <;> rfl

lemma spot_amp (b : Station) (j : d.Raw b) (k : Fin 3) :
    amp T (spot b j k) = T.x.level b * (T.x.E b ^ (-3.05 : ℝ) * T.x.h (T.x.E b)) := by
  cases b <;> rfl

section Calibration

variable [T.x.Tuned]

lemma h_range (i : d.Tower) : h T i ∈ Icc T.x.V⁻¹ 1 := by
  induction i using spots with | h b j k =>
  rw [spot_h]
  constructor <;> cases b <;> weave

lemma h_pos (i : d.Tower) : 0 < h T i := lt_of_lt_of_le (by weave) (h_range T i).1

lemma amp_range (i : d.Tower) : amp T i ∈ Icc 0 1 := by
  induction i using spots with | h b j k =>
  rw [spot_amp]
  constructor <;> cases b <;> unfold Root.level Root.strength <;> weave

omit [T.x.Tuned] in
lemma calibration (b : Station) (j : d.Raw b) (k : Fin 3) :
    amp T (spot b j k) * h T (spot b j k) ^ 4 =
      scale T.x b * T.x.E b ^ (0.0001 : ℝ) := by
  have hn : 0 < T.x.E b ^ (-3.05 : ℝ) * T.x.h (T.x.E b) ^ 5 := by cases b <;> weave
  rw [spot_amp, spot_h, Root.level]
  unfold scale
  rw [mul_right_comm (_ / _), mul_right_comm _ (_ ^ (_ : ℝ)) (_ ^ 4),
    mul_assoc (_ / _), mul_assoc _ (T.x.h _) _, ← pow_succ', div_mul_cancel₀ _ hn.ne']

lemma rad_range (i : d.Tower) : rad T i ∈ Icc (PacketWriting.radius T) T.x.N' := by
  rcases i with i | i
  · exact ⟨le_rfl, show PacketWriting.radius T ≤ _ by weave⟩
  · change 4 * (2 * PacketWriting.radius T) ∈ _
    constructor <;> weave

lemma rad_pos (i : d.Tower) : 0 < rad T i := lt_of_lt_of_le (by weave) (rad_range T i).1

lemma cell_fee (b : Station) (j : d.Raw b) (k : Fin 3) :
    amp T (spot b j k) * h T (spot b j k) *
      (T.x.N' ^ 2 * T.x.E b ^ (0.00001 : ℝ)) ≤ Art.fee T.x b / 3 := by
  rw [spot_amp, spot_h]
  cases b <;> unfold Root.level Art.fee Root.strength <;> weave

end Calibration

variable (x : Root)

lemma scale_pos (b : Station) : 0 < scale x b := by
  cases b <;> unfold scale Root.strength <;> weave

lemma mesh_pos (b : Station) : 0 < x.mesh b := by cases b <;> weave

/-- Inner margin of a pitch cube. -/
def heart (b : Station) (j : d.Raw b) : Set R3 :=
  {y | ∀ l, |y l - x.raw (d := d) j l| < 0.49 * x.mesh b}

lemma ratio {m : ℝ} (hm : 0 < m) : 0.49 * m ≤ m / 2 := by linarith

lemma heart_cube (b : Station) (j : d.Raw b) :
    heart x b j ⊆ R.cube x b j := by
  intro y hy
  exact LayerGeneration.mem_cube_iff.mpr fun l => (hy l).le.trans (ratio (mesh_pos x b))

section

variable [T.x.Tuned]

lemma lit_heart {b : Station} {j : d.Raw b} {k : Fin 3} {y}
    (hy : Lit T (spot b j k) y) : y ∈ heart T.x b j := by
  let i := spot b j k
  have hk : (((k.val + 1 : ℕ) : ℝ)) ≤ 3 := by exact_mod_cast k.isLt
  intro l
  rw [← sub_add_sub_cancel (y l) ((port T i).center l)]
  have he : y - (port T i).center = h T i • read T i y :=
    (smul_inv_smul₀ (h_pos T i).ne' _).symm
  have ha : |y l - ((port T i).center l)| ≤ h T i * T.x.N' := by
    apply (PiLp.norm_apply_le (y - (port T i).center) l).trans
    rw [he, norm_smul, Real.norm_of_nonneg (h_pos T i).le]
    exact mul_le_mul_of_nonneg_left (hy.trans (rad_range T i).2) (h_pos T i).le
  apply lt_of_le_of_lt (abs_add_le _ _)
  apply lt_of_le_of_lt (add_le_add_left ha _)
  dsimp only [i]
  rw [spot_center, spot_h]
  change T.x.h _ * _ + |T.x.raw (d := d) j l +
    (T.x.h _ * (128 * T.x.N') * ((k.val + 1 : ℕ) : ℝ)) - _| < _
  rw [add_sub_cancel_left]
  cases b <;> weave [hk, Nat.cast_nonneg (α := ℝ) (k.val + 1)]

end

lemma heart_unique {b : Station} {j j' : d.Raw b} {y}
    (hy : y ∈ R.cube x b j) (hy' : y ∈ heart x b j') : j = j' := by
  funext l
  have hc : |x.raw (d := d) j l - x.raw (d := d) j' l| < x.mesh b := by
    apply lt_of_le_of_lt (abs_sub_le _ (y l) _)
    rw [abs_sub_comm _ (y l)]
    exact lt_of_lt_of_eq (add_lt_add_of_le_of_lt (LayerGeneration.mem_cube_iff.mp hy l)
      ((hy' l).trans_le (ratio (mesh_pos x b)))) (add_halves _)
  change |_ + x.mesh b * ((j l : ℕ) : ℝ) - (_ + x.mesh b * ((j' l : ℕ) : ℝ))| < _ at hc
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos (mesh_pos x b)] at hc
  have hab : |((j l : ℕ) : ℝ) - ((j' l : ℕ) : ℝ)| < 1 :=
    lt_of_mul_lt_mul_left (by rw [mul_one]; exact hc) (mesh_pos x b).le
  rw [abs_lt, neg_lt_sub_iff_lt_add, sub_lt_iff_lt_add] at hab
  norm_cast at hab
  omega

section

variable [x.Tuned] (hp : x.Pins d)
include hp

lemma near {b : Station} {j : d.Raw b} {y}
    (hy : y ∈ R.cube x b j) : ‖y - x.center b‖ ≤ 64 * x.B := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (x.raw j) _).trans
  rw [← dist_eq_norm (x.raw j)]
  refine (add_le_add (LayerGeneration.norm_sub_of_mem_cube hy) (x.raw_dist hp b j)).trans ?_
  cases b <;> weave

lemma small_cube {b : Station} {j : d.Raw b} {y}
    (hy : y ∈ R.cube x b j) : ‖y‖ ≤ x.L / 4 := by
  refine (norm_le_norm_sub_add y (x.center b)).trans ?_
  exact (add_le_add (near x hp hy) (x.center_le b)).trans (by weave)

lemma far {j : d.Raw .ord} {j' : d.Raw .spec} {y}
    (hy : y ∈ R.cube x .ord j) (hy' : y ∈ R.cube x .spec j') : False := by
  have h := norm_sub_le_norm_sub_add_norm_sub (x.center .ord) y (x.center .spec)
  rw [norm_sub_rev _ y] at h
  have k := h.trans (add_le_add (near x hp hy) (near x hp hy'))
  rw [show x.center .ord = 0 from rfl, zero_sub, norm_neg, x.spec_norm] at k
  exact not_le_of_gt (by weave) k

end

variable [T.x.Tuned]

lemma lit_cube {b : Station} {j : d.Raw b} {k : Fin 3} {y}
    (hy : Lit T (spot b j k) y) : y ∈ R.cube T.x b j :=
  heart_cube _ _ _ (lit_heart T hy)

lemma lit_zone {s : Spec d} {i : d.Tower} {y}
    (hi : active s i = true) (hy : Lit T i y) : y ∈ s.zone T.x := by
  induction i using spots with | h b j k =>
  rw [active_spot] at hi
  exact fun _ => ⟨b, j, hi, lit_heart T hy⟩

variable (hp : T.x.Pins d)
include hp

lemma lit_small {i : d.Tower} {y} (hy : Lit T i y) : ‖y‖ ≤ T.x.L / 4 := by
  induction i using spots with | h b j k =>
  exact small_cube _ hp (lit_cube T hy)

lemma lit_spot {b : Station} {j : d.Raw b} {i : d.Tower} {y}
    (hy : y ∈ R.cube T.x b j) (hi : Lit T i y) : ∃ k, spot b j k = i := by
  induction i using spots with | h b' j' k =>
  have hb : b = b' := by
    have hy' := lit_cube T hi
    cases b <;> cases b' <;> try rfl
    · exact (far _ hp hy hy').elim
    · exact (far _ hp hy' hy).elim
  subst b'
  rw [heart_unique _ hy (lit_heart T hi)]
  exact ⟨_, rfl⟩

end

section

/-!
## Writing impulse of one lane

Take a compact primitive in unit cell coordinates *before*
scaling and periodizing. This permits exact identification of its
mean at fixed dipole price.
-/

variable {d : Dim}

variable (T : Studio d)

def lump (i : d.Tower) (v : LocalizedVorticity.VF) : LocalizedVorticity.VF :=
  (amp T i * h T i) • fun y => bogCurl 0 (rad T i) v (read T i y)

def patch (i : d.Tower) (v : LocalizedVorticity.VF) : LocalizedVorticity.VF :=
  fun y => v (read T i y)

/-! ### Primitive of a packet -/

variable {R : ℝ} {v : LocalizedVorticity.VF}

section

variable (hR : 0 < R)
include hR

lemma bog_smooth (hv : LocalizedVorticity.IsPacket R v) : ContDiff ℝ ∞ (bogCurl 0 R v) :=
  (Bog.bogCurl_est ℂ 0 hR).global le_rfl hv.smooth

lemma bog_support (hv : LocalizedVorticity.IsPacket R v) : support (bogCurl 0 R v) ⊆ closedBall 0 R :=
  Bog.support_bogCurl hR hv.supp.support

lemma bog_curl (hv : LocalizedVorticity.IsPacket R v) : curl (bogCurl 0 R v) = v :=
  Bog.curl_bogCurl_solution hR (hv.smooth.of_le (by decide)) hv.supp.support hv.div

lemma bog_mean (hv : LocalizedVorticity.IsPacket R v) : (∫ y, bogCurl 0 R v y) = dipole v := by
  rw [← dipole_curl ((bog_smooth hR hv).of_le (by decide))
    (.of_support_subset_isCompact (isCompact_closedBall ..) (bog_support hR hv)),
    bog_curl hR hv]

lemma bog_test {m : Mode} {v : ℂ → LocalizedVorticity.VF} {D : ℝ} (ht : TestVF m v)
    (hp : ∀ z ∈ disk, LocalizedVorticity.IsPacket R (v z))
      (hs : ∀ z ∈ disk, LocalizedVorticity.SupLe (v z) D) :
    TestVF m (fun z => bogCurl 0 R (v z)) := by
  cases m with
  | hol =>
    rw [TestVF.hol_iff] at ht ⊢
    intro y
    have h := Bog.bogCurl_est ℂ 0 hR
    refine LocalizedVorticity.hol_field_op
      (fun f => bogCurl 0 R f y) ?_ ?_ ?_ (C := Bog.totalCost * R)
      isOpen_ball
      (fun z hz => (hp z hz).smooth.continuous) hs ht
    · intro f g hf hg
      have ha := h.add (hf.sub hg).continuousOn hg.continuousOn (mem_univ y)
      rw [sub_add_cancel, Pi.add_apply] at ha
      rw [ha, add_sub_cancel_right]
    · exact fun _ hf a => h.smul a hf.continuousOn (mem_univ y)
    · exact fun _ _ hf hb => h.norm_le hf.continuousOn (fun y _ => hb y) y (mem_univ y)
  | real =>
    rw [TestVF.real_iff] at ht ⊢
    intro z hz y
    have he : v z = fun y => ofRealVec ℂ (reVec ℂ (v z y)) := by
      funext u
      exact (ofRealVec_reVec (ht z hz u)).symm
    rw [he, Bog.bogCurl_ofRealVec, imVec_ofRealVec]

end

/-! ### Physical scale -/

lemma patch_off {i : d.Tower} (hv : LocalizedVorticity.IsPacket (rad T i) v) {y} (hy : ¬ Lit T i y) :
    patch T i v y = 0 :=
  hv.supp (lt_of_not_ge hy)

lemma curl_patch (i : d.Tower) (f : LocalizedVorticity.VF) (y) :
    curl (patch T i f) y = (h T i)⁻¹ • patch T i (curl f) y := by
  unfold patch read
  simp only [sub_eq_add_neg]
  rw [curl_op.comp_add_right (fun z => f ((h T i)⁻¹ • z)), curl_op.comp_smul]

variable [T.x.Tuned]

lemma jet_patch (i : d.Tower) {f : LocalizedVorticity.VF} {D}
    (hf : JetBoundOn depth 1 (1 / (depth + 1 : ℝ)) f univ D) :
    LocalizedVorticity.Jets depth ((T.x.V ^ 2) ^ depth * D) (patch T i f) := by
  have hf' := hf.scale (a := T.x.V ^ 2) (by weave)
  intro y _
  unfold patch read
  simp only [sub_eq_neg_add]
  refine ((hf'.everywhere _).precomp_smul (inv_nonneg.mpr (h_pos T i).le) ?_).shift
  have ⟨hh, _⟩ := h_range T i
  unfold depth
  push_cast
  weave [hh]

variable {i : d.Tower}

lemma lump_off (hv : LocalizedVorticity.IsPacket (rad T i) v) {y} (hy : ¬ Lit T i y) :
    lump T i v y = 0 := by
  have hz : bogCurl 0 (rad T i) v (read T i y) = 0 := by
    by_contra hn
    exact hy (mem_closedBall_zero_iff.mp (bog_support (rad_pos T i) hv hn))
  simp [lump, hz]

lemma lump_curl (hv : LocalizedVorticity.IsPacket (rad T i) v) (y) :
    curl (lump T i v) y = amp T i • patch T i v y := by
  change curl ((amp T i * h T i) • patch T i (bogCurl 0 (rad T i) v)) y = _
  rw [curl_op.restrict.const_smul_pi, Pi.smul_apply, curl_patch, bog_curl (rad_pos T i) hv,
    smul_smul, mul_inv_cancel_right₀ (h_pos T i).ne']

lemma lump_mean (hv : LocalizedVorticity.IsPacket (rad T i) v) :
    (∫ y, lump T i v y) = (amp T i * h T i ^ 4) • dipole v := by
  simp only [lump, read, Pi.smul_apply]
  rw [integral_smul, integral_sub_right_eq_self
      (fun y => bogCurl 0 _ v ((h T i)⁻¹ • y)),
    Measure.integral_comp_inv_smul_of_nonneg _ _ (h_pos T i).le,
    bog_mean (rad_pos T i) hv, smul_smul, show Module.finrank ℝ R3 = 3 by simp,
    mul_assoc, ← pow_succ']

lemma lump_smooth (hv : LocalizedVorticity.IsPacket (rad T i) v) : ContDiff ℝ ∞ (lump T i v) :=
  let hr : ContDiff ℝ ∞ (read T i) := by unfold read; fun_prop
  ((bog_smooth (rad_pos T i) hv).comp hr).const_smul (amp T i * h T i)

lemma lump_test {m : Mode} {f : ℂ → LocalizedVorticity.VF} {D : ℝ} (ht : TestVF m f)
    (hp : ∀ z ∈ disk, LocalizedVorticity.IsPacket (rad T i) (f z))
      (hs : ∀ z ∈ disk, LocalizedVorticity.SupLe (f z) D) :
    TestVF m (fun z => lump T i (f z)) := by
  have h : TestVF m (fun z y => bogCurl 0 (rad T i) (f z) (read T i y)) :=
    fun y => bog_test (rad_pos T i) ht hp hs (read T i y)
  exact h.rsmul _

variable (hK : Bog.totalCost ≤ PacketWriting.radius T)
include hK

lemma factor (i : d.Tower) : Bog.totalCost * rad T i ≤ T.x.N' ^ 2 := by
  obtain ⟨h₁, h₂⟩ := rad_range T i
  rw [sq]
  exact mul_le_mul ((hK.trans h₁).trans h₂) h₂ (rad_pos T i).le ((rad_pos T i).le.trans h₂)

lemma lump_jet (hv : LocalizedVorticity.Jets depth (T.x.high 800) v) :
    LocalizedVorticity.Jets depth (T.x.high 801) (lump T i v) := by
  have hk := Bog.totalCost_pos
  have hr := rad_pos T i
  have hwide : 1 ≤ rad T i / Bog.totalCost :=
    (one_le_div hk).mpr (hK.trans (rad_range T i).1)
  have hb := (Bog.bogCurl_est ℂ 0 hr).jetOn le_rfl zero_le_one hwide
    ((hv.mono le_rfl (by norm_num) le_rfl).subset (subset_univ _))
  apply ((jet_patch T i (hb.lower 1)).const_smul (amp T i * h T i)).weaken
  obtain ⟨ha₀, ha₁⟩ := amp_range T i
  have hh₀ := h_pos T i
  have hh₁ := (h_range T i).2
  weave [ha₀, ha₁, hh₀, hh₁, factor T hK i, hk, hr]

lemma lump_size {b : Station} {j : d.Raw b} {k : Fin 3}
    (hv : LocalizedVorticity.IsPacket (rad T (spot b j k)) v)
    (hs : LocalizedVorticity.SupLe v (T.x.E b ^ (0.00001 : ℝ))) (y : R3) :
    let i := spot b j k
    max ‖lump T i v y‖ ‖T.x.h (T.x.E b) • amp T i • patch T i v y‖ ≤ Art.fee T.x b / 3 := by
  rw [← spot_h T b j k]
  intro i
  apply le_trans _ (cell_fee T b j k)
  have ha := mul_nonneg (amp_range T i).1 (h_pos T i).le
  have hD := (norm_nonneg _).trans (hs y)
  apply max_le
  · rw [lump, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha]
    apply mul_le_mul_of_nonneg_left _ ha
    exact ((Bog.bogCurl_est ℂ 0 (rad_pos T i)).norm_le
      hv.smooth.continuous.continuousOn (fun y _ => hs y) _ (mem_univ _)).trans
      (mul_le_mul_of_nonneg_right (factor T hK i) hD)
  · rw [smul_smul, mul_comm (h T i), norm_smul, Real.norm_of_nonneg ha]
    apply mul_le_mul_of_nonneg_left _ ha
    exact (hs _).trans (le_mul_of_one_le_left hD (by weave))

end

/-! ## Assembly -/
section
variable {d : Dim} (T : Studio d) (s : Spec d) (f : d.Tower → LocalizedVorticity.VF)

def live := Finset.univ.filter (fun i => active s i = true)

def ink : LocalizedVorticity.VF := fun y =>
  ∑ i ∈ live s, lump T i (f i) y

def dye : LocalizedVorticity.VF := fun y =>
  ∑ i ∈ live s, amp T i • patch T i (f i) y

def draw : LocalizedVorticity.VF := periodize T.x.L (ink T s f)

lemma mem_live (i : d.Tower) : i ∈ live s ↔ active s i = true := by simp [live]

/-- Resources at a single scale. -/
structure Fund : Prop where
  pins : T.x.Pins d
  card : (Fintype.card d.Tower : ℝ) ≤ T.x.V ^ 10
  kernel : Bog.totalCost ≤ PacketWriting.radius T

variable {T s f} {z : d.Z → ℂ} [T.x.Tuned]

/-! ### Compact support and price -/

lemma patch_support (F : Fund T) (I : Image T s z f) (i : d.Tower) :
    support (patch T i (f i)) ⊆ closedBall 0 (T.x.L / 4) := by
  intro y hy
  apply mem_closedBall_zero_iff.mpr
  apply lit_small T F.pins (i := i)
  exact not_not.mp fun h => hy (patch_off T (I.has i) h)

omit [T.x.Tuned] in
lemma dye_off (I : Image T s z f) {y}
    (hy : ∀ i ∈ live s, ¬ Lit T i y) : dye T s f y = 0 :=
  Finset.sum_eq_zero fun i hi => by rw [patch_off T (I.has i) (hy i hi), smul_zero]

lemma dye_support (F : Fund T) (I : Image T s z f) :
    support (dye T s f) ⊆ closedBall 0 (T.x.L / 4) := by
  intro y hy
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hy (dye_off I fun _ _ hi => h (lit_small T F.pins hi))

lemma ink_off (I : Image T s z f) {y}
    (hy : ∀ i ∈ live s, ¬ Lit T i y) : ink T s f y = 0 :=
  Finset.sum_eq_zero fun i hi => lump_off T (I.has i) (hy i hi)

lemma ink_support (F : Fund T) (I : Image T s z f) :
    support (ink T s f) ⊆ closedBall 0 (T.x.L / 4) := by
  intro y hy
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hy (ink_off I fun _ _ hi => h (lit_small T F.pins hi))

lemma ink_curl (I : Image T s z f) : curl (ink T s f) = dye T s f := by
  funext y
  unfold ink dye
  rw [curl_op.sum (fun i _ => (lump_smooth T (I.has i)).differentiable (by decide) y)]
  exact Finset.sum_congr rfl fun i _ => lump_curl T (I.has i) y

lemma ink_jet (F : Fund T) (I : Image T s z f) :
    LocalizedVorticity.Jets depth (T.x.high 899) (ink T s f) := by
  apply (JetBoundOn.sum (fun i _ => lump_jet T F.kernel (I.jet i))).weaken
  rw [Finset.sum_const, nsmul_eq_mul]
  have h : ((live s).card : ℝ) ≤ T.x.V ^ 10 :=
    le_trans (by exact_mod_cast Finset.card_le_univ _) F.card
  weave [h]

/-! ### Charting the periodization -/

section

omit [T.x.Tuned]

def Chart (L : ℝ) (y u : R3) : Prop :=
  ∀ v : LocalizedVorticity.VF, support v ⊆ closedBall 0 (L / 4) → periodize L v y = v u

lemma L_pos (T : Studio d) : 0 < T.x.L := by weave

lemma gap (T : Studio d) : T.x.L / 4 < T.x.L / 2 :=
  div_lt_div_of_pos_left (L_pos T) (by norm_num) (by norm_num)

lemma chart (T : Studio d) (y : R3) : ∃ u, Chart T.x.L y u := by
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox (L_pos T) y
  exact ⟨_, (eventually_periodize_shift (L_pos T) (gap T) hk).self_of_nhds⟩

lemma chart_center {L : ℝ} (hL : 0 < L) {y} (hy : y ∈ LayerGeneration.cube 0 L) :
    Chart L y y := by
  intro v hv
  refine periodize_of_coord hL hv (fun i => ?_)
  have h : |y i| ≤ L / 2 := by simpa using LayerGeneration.mem_cube_iff.mp hy i
  exact h.trans_lt (by linarith only [hL])

end

lemma chart_cube (F : Fund T) {b : Station} {j : d.Raw b} {y}
    (hy : y ∈ R.cube T.x b j) : Chart T.x.L y y := by
  apply chart_center (L_pos T)
  apply LayerGeneration.mem_cube_iff.mpr
  intro l
  simpa only [PiLp.zero_apply, sub_zero, Real.norm_eq_abs] using
    ((PiLp.norm_apply_le y l).trans (small_cube _ F.pins hy)).trans (gap T).le

lemma Chart.packet (F : Fund T) (I : Image T s z f) {y u}
    (g : Chart T.x.L y u) (i : d.Tower) :
    (port T i).packet T.mainCaps.toRoom (f i) y = patch T i (f i) u :=
  g _ (patch_support F I i)

lemma Chart.ink (F : Fund T) (I : Image T s z f) {y u} (g : Chart T.x.L y u) :
    draw T s f y = ink T s f u :=
  g _ (ink_support F I)

lemma Chart.dye (F : Fund T) (I : Image T s z f) {y u} (g : Chart T.x.L y u) :
    curl (draw T s f) y = dye T s f u := by
  rw [draw, curl_periodize (L_pos T) (gap T) (ink_support F I), ink_curl I]
  exact g _ (dye_support F I)

/-! ### Reduction to a live site -/

section

variable {b : Station} {j : d.Raw b} (F : Fund T) (hj : s.live b j = true)
include F hj

lemma lanes {y} (hy : y ∈ R.cube T.x b j)
    {g : d.Tower → V 3 ℂ} (hg : ∀ i, ¬ Lit T i y → g i = 0) :
    ∑ i ∈ live s, g i = ∑ k, g (spot b j k) := by
  symm
  refine Finset.sum_of_injOn _ (spot_injective b j).injOn ?_ ?_ (fun _ _ => rfl)
  · intro k _
    exact (mem_live _ _).mpr ((active_spot ..).trans hj)
  · intro i _ hi
    apply hg
    intro hl
    obtain ⟨k, hk⟩ := lit_spot T F.pins hy hl
    exact hi ⟨k, Finset.mem_univ _, hk⟩

variable (I : Image T s z f)
include I

lemma on_lanes {y} (hy : y ∈ R.cube T.x b j) :
    draw T s f y = ∑ k, lump T (spot b j k) (f (spot b j k)) y := by
  rw [(chart_cube F hy).ink F I]
  unfold ink
  exact lanes F hj hy fun i => lump_off T (I.has i)

lemma curl_lanes {y} (hy : y ∈ R.cube T.x b j) :
    curl (draw T s f) y = ∑ k, amp T (spot b j k) • patch T (spot b j k) (f (spot b j k)) y := by
  rw [(chart_cube F hy).dye F I]
  unfold dye
  apply lanes F hj hy
  intro i hi
  rw [patch_off T (I.has i) hi, smul_zero]

lemma site_size {y} (hy : y ∈ R.cube T.x b j) :
    max ‖draw T s f y‖ (T.x.h (T.x.E b) * ‖curl (draw T s f) y‖) ≤ Art.fee T.x b := by
  have hh : 0 ≤ T.x.h (T.x.E b) := (spot_h T b j 0) ▸ (h_pos T (spot b j 0)).le
  have hc (k : Fin 3) := lump_size T F.kernel (I.has (spot b j k)) (I.canvas.sup _) y
  have add (D : ℝ) : (∑ _k : Fin 3, D / 3) ≤ D := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by push_cast; rw [mul_div_cancel₀ _ (by norm_num)])
  apply max_le
  · rw [on_lanes F hj I hy]
    exact (norm_sum_le_of_le _ fun k _ => (max_le_iff.mp (hc k)).1).trans (add _)
  · rw [← Real.norm_of_nonneg hh, ← norm_smul, curl_lanes F hj I hy, Finset.smul_sum]
    exact (norm_sum_le_of_le _ fun k _ => (max_le_iff.mp (hc k)).2).trans (add _)

omit hj F in
lemma lane_mean (k : Fin 3) :
    (∫ y in R.cube T.x b j, lump T (spot b j k) (f (spot b j k)) y) =
      (scale T.x b * T.x.E b ^ (0.0001 : ℝ)) • dipole (f (spot b j k)) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, lump_mean T (I.has _), calibration]
  exact fun y hy => lump_off T (I.has _) (fun hl => hy (lit_cube T hl))

lemma site_mean :
    mean T.x (draw T s f) b j =
      (T.x.E b ^ (0.0001 : ℝ)) • ∑ k, dipole (f (spot b j k)) := by
  rw [mean, setIntegral_congr_fun (LayerGeneration.measurableSet_cube ..)
    (fun _ hy => on_lanes F hj I hy), integral_finsetSum]
  · simp_rw [lane_mean I]
    rw [← Finset.smul_sum, smul_smul, inv_mul_cancel_left₀ (scale_pos T.x b).ne']
  · exact fun k _ => (lump_smooth T (I.has _)).continuous.continuousOn.integrableOn_compact
      (LayerGeneration.isCompact_cube ..)

end

lemma color (F : Fund T) (I : Image T s z f) :
    Color T.x s z (draw T s f) where
  smooth := contDiff_periodize (L_pos T) (gap T) (ink_support F I)
    (ContDiff.sum (fun i _ => lump_smooth T (I.has i)))
  per := isPer_periodize _ _
  jet := JetBoundOn.periodize (hj := (ink_jet F I)) (L_pos T) (gap T) (ink_support F I)
  quiet y hy := by
    have m : y ∈ LayerGeneration.cube 0 T.x.L := by
      by_contra h
      exact hy fun h' => (h h').elim
    have g := chart_center (L_pos T) m
    rw [g.ink F I, g.dye F I]
    have hd : ∀ i ∈ live s, ¬ Lit T i y :=
      fun i hi hl => hy (lit_zone T ((mem_live _ _).mp hi) hl)
    exact ⟨ink_off I hd, dye_off I hd⟩
  size _ _ hj _ := site_size F hj I
  reading _ j hj := by rw [site_mean F hj I]; exact I.canvas.moment j hj

/-! ### Comparison with the terminal weight -/

lemma full_weight (F : Fund T) (I : Image T s z f) {y u} (g : Chart T.x.L y u) :
    (gallery T).weight T.mainCaps f y = ∑ i, amp T i • patch T i (f i) u := by
  rw [Board.weight, Board.load_eq, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, Pi.one_apply, one_mul, g.packet F I, Complex.coe_smul]

lemma dark_fee (I : Image T s z f) {i} (hi : i ∉ live s) (y) :
    ‖amp T i • patch T i (f i) y‖ ≤ Real.exp (-T.x.e 290.5) := by
  rw [norm_smul, Real.norm_of_nonneg (amp_range T i).1]
  apply (mul_le_of_le_one_left (norm_nonneg _) (amp_range T i).2).trans
  induction i using spots with | h b j k =>
  rw [mem_live, active_spot, Bool.not_eq_true] at hi
  exact I.canvas.dark (k, j) hi _

lemma seam (F : Fund T) (I : Image T s z f) :
    LocalizedVorticity.SupLe ((gallery T).weight T.mainCaps f - curl (draw T s f))
      (Real.exp (-T.x.e 290.6)) := by
  classical
  intro y
  obtain ⟨u, g⟩ := chart T y
  rw [Pi.sub_apply, full_weight F I g, g.dye F I, dye,
    ← Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
  apply (norm_sum_le_of_le _ (n := fun _ => Real.exp (-T.x.e 290.5)) _).trans
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ \ live s).card : ℝ) ≤ T.x.V ^ 10 :=
      le_trans (by exact_mod_cast Finset.card_le_univ _) F.card
    weave [hcard]
  · exact fun _ hi => dark_fee I (Finset.mem_sdiff.mp hi).2 u

/-! ### Tests -/

omit [T.x.Tuned] in
lemma test_chart_sum (s : Spec d) {m : Mode} {u : ℂ → LocalizedVorticity.VF}
    {v : ℂ → d.Tower → LocalizedVorticity.VF}
    (h : ∀ i, TestVF m (fun w => v w i))
    (e : ∀ w ∈ disk, ∀ y y', Chart T.x.L y y' → u w y = ∑ i ∈ live s, v w i y') :
    TestVF m u := by
  have hh := TestVF.sum (F := v) (live s) (fun i _ => h i)
  intro y k
  obtain ⟨y', g⟩ := chart T y
  refine (hh y' k).congr (fun w hw => ?_)
  simp only [e w hw y y' g, Finset.sum_apply]

lemma test (F : Fund T) {m : Mode}
    {z : ℂ → d.Z → ℂ} {f : ℂ → d.Tower → LocalizedVorticity.VF}
    (I : ∀ w ∈ disk, Image T s (z w) (f w)) (ht : ∀ i, TestVF m (fun w => f w i)) :
    TestColor m (fun w => draw T s (f w)) where
  val := by
    refine test_chart_sum (T := T) s (v := fun w i => lump T i (f w i)) ?_
      (fun w hw _ _ g => g.ink F (I w hw))
    exact fun i => lump_test T (ht i) (fun w hw => (I w hw).has i)
      (fun w hw y => ((I w hw).jet i y (mem_univ y)).norm_le)
  curl := by
    refine test_chart_sum (T := T) s (v := fun w i => amp T i • patch T i (f w i)) ?_
      (fun w hw _ _ g => g.dye F (I w hw))
    exact fun i => TestVF.rsmul (fun y => ht i (read T i y)) _

theorem ready (F : Fund T) : Ready T ⟨draw T⟩ where
  color := color F
  seam := seam F
  test := test F

end

public theorem supply :
    WStep (Album.Paid Width.Sized Root.TunedTable) (Easel : Easel.Works) := by
  filter_upwards with p
  intros
  let e : Easel := ⟨fun i => ⟨draw (Studio.current i)⟩⟩
  refine ⟨e, ⟨?_⟩⟩
  filter_upwards [Album.Paid.mounts, Width.Sized.pins, Root.TunedTable.tuned,
    holds_le_scalePower (p.S_pos 215) Bog.totalCost] with i hm hp ht hK
  apply ready
  exact ⟨hp, by simpa only [Nat.card_eq_fintype_card] using hm.ok.card, by weave [hK]⟩

end StableCascade.WakeConstruction.Art

end

end OAI.MathematicalPhysics.NavierStokes

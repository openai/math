module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.RecordApprox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Approx
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecBasic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Recording

/-!
# Recording settings

Construction of an elementary dictionary sufficient to approximate compatible settings.

* Individual profiles: periodic rational trigonometric polynomials, times
  smooth transition masks to maintain precise support control.
* Local settings in the E chamber: add a correction from I to ensure
  compatibility. To keep the formula global, use an elementary periodic
  "unwrapping" map equal to the identity inside a central cube.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching

open _root_.Set _root_.Filter Metric SmoothBranching.Feas SmoothBranching.Approx
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## Dictionary -/

@[expose] public section

abbrev S := PDE.Ein.Settings

def strides (P : ℝ) : V 4 := tx P 1

def Track {E : Type} [Coords E] (P : ℝ) (f : Ground E) : Prop :=
  ∀ i, Patch (strides P) (fun z => Coords.get (f.uncurry z) i)

open Real in
def clip (a : ℝ) : ℝ :=
  1 / 4 + smoothTransition (4 * a - 1) * (a - 1 / 4)

open Real in
def liftAngle (a : ℝ) : ℝ :=
  arctan (sin (2 * π * a) / clip (cos (2 * π * a))) / (2 * π)

def unwrap (x : V 3) : V 3 := fun i => liftAngle (x i)

-- Squared radius cutoff with rational endpoints.

def wash (a b c d : ℝ) (r : ℝ) :=
  Real.smoothTransition ((r - a) / (b - a)) *
    Real.smoothTransition ((d - r) / (d - c))

def RingMask (m : V 3 → ℝ) : Prop :=
  (∀ x, m x ≠ 0 → radF x ∈ Icc 0.112 0.140) ∧
    ∃ a b c d : ℚ, m = fun x => wash a b c d (radF x ^ 2)

def liftSettings (z : V 4) : S → S :=
  EAlg.pullS (jacmat World.switchF z) (WJ.hess World.switchF z)

def bring (i : Ground S) (z : V 4) : S :=
  liftSettings z (i.uncurry (World.switchF z))

/-- Global correction to the east setting on the annulus. Add a cut-off mismatch
both terms of which are computed at the **same** unwrapped point, so already-compatible
settings are preserved everywhere. In the center unwrapping is the identity. -/
def fuse (m : V 3 → ℝ) (i e : Ground S) : Ground S := fun t x =>
  let y := unwrap x
  e t x + m y • (bring i (tx t y) - e.uncurry (tx t y))

def Shell (P : ℝ) (f : Ground S) : Prop :=
  Track P f ∨ ∃ m i e, RingMask m ∧ Track P i ∧ Track P e ∧ f = fuse m i e

structure Archive (P : ℝ) (s : Setup) : Prop where
  periodic : s.Periodic P
  timed : ∃ pad, s.Timed pad
  localS : Shell P s.localS
  recvX : ∀ j, Track P (s.recvX j)
  sendX : ∀ j, Track P (s.sendX j)
  recvC : ∀ j, Track P (s.recvC j)
  sendC : ∀ j, Track P (s.sendC j)
  recvA : ∀ j, Track P (s.recvA j)
  sendA : ∀ j, Track P (s.sendA j)

@[instance_reducible]
def makeRecorder : Recorder := ⟨Archive⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Recording.makeRecorder

end

/-! ## One profile -/

variable {k : ℕ∞} {P : ℝ}
variable {E F : Type}

theorem strides_pos (hp : 0 < P) (i) : 0 < strides P i := by
  cases i using Fin.cases with
  | zero => exact hp
  | succ i => rw [strides, tx_succ]; exact zero_lt_one

theorem split_shift (t : ℝ) (x : V 3) (q : Micro.Λ 4) :
    tx t x + shift (strides P) q =
      tx (t + q 0 • P) (x + Micro.grid (fun j => q j.succ)) := by
  funext i
  cases i using Fin.cases <;> simp [strides, shift, Micro.grid, zsmul_eq_mul]

theorem per_of_two {f : Ground E} (ht : Function.Periodic f P)
    (hs : ∀ t, Micro.TPer (f t)) : Per (strides P) f.uncurry := by
  intro z q
  rw [← tx_sp z, split_shift, Ground.uncurry_tx, Ground.uncurry_tx, ht.zsmul (q 0) (z 0)]
  exact hs _ _ _

theorem shift_two {f : Ground E} (hf : Per (strides P) f.uncurry)
    (t x) (r : ℤ) (s : Micro.Λ 3) :
    f (t + r • P) (x + Micro.grid s) = f t x := by
  simpa only [split_shift, Ground.uncurry_tx, Fin.cons_zero, Fin.cons_succ]
    using hf (tx t x) (Fin.cons r s)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Loop (k : ℕ∞) (P : ℝ) (f : Ground E) : Prop where
  cd : ContDiff ℝ k f.uncurry
  per : Per (strides P) f.uncurry

structure Grows (k : ℕ∞) (P : ℝ) (f : Ground E) (u : ℕ → Ground E) : Prop where
  target : Loop k P f
  loop : ∀ n, Loop ⊤ P (u n)
  tends : ∀ z, TendsCAt k atTop (fun n => (u n).uncurry) f.uncurry z

variable {f : Ground E} {g : Ground F} {u : ℕ → Ground E} {v : ℕ → Ground F}

theorem loopOf (hf : Profile k f) (ht : Function.Periodic f P) : Loop k P f :=
  ⟨hf.cd, per_of_two ht hf.per⟩

theorem Loop.time (hf : Loop k P f) : Function.Periodic f P := by
  have h : Micro.grid (0 : Micro.Λ 3) = 0 := funext fun _ => Int.cast_zero
  intro t
  funext x
  simpa [h] using shift_two hf.per t x 1 0

theorem Loop.profile (hf : Loop k P f) : Profile k f :=
  ⟨hf.cd, fun t x q => by simpa using shift_two hf.per t x 0 q⟩

theorem Loop.prod (hf : Loop k P f) (hg : Loop k P g) :
    Loop k P (fun t x => (f t x, g t x)) :=
  ⟨hf.cd.prodMk hg.cd, fun z q => Prod.ext (hf.per z q) (hg.per z q)⟩

theorem Grows.prod (hu : Grows k P f u) (hv : Grows k P g v) :
    Grows k P (fun t x => (f t x, g t x)) (fun n t x => (u n t x, v n t x)) :=
  ⟨hu.target.prod hv.target, fun n => (hu.loop n).prod (hv.loop n),
    fun z => (hu.tends z).prodMk (hv.tends z)⟩

theorem Grows.subsequence (hu : Grows k P f u) {j : ℕ → ℕ} (hj : ∀ n, n ≤ j n) :
    Grows k P f (u ∘ j) :=
  ⟨hu.target, fun _ => hu.loop _, fun z =>
    (hu.tends z).reindex (tendsto_atTop_mono hj tendsto_id)⟩

section

variable [Coords E] [CoordSpace E]

theorem coordZero (i : Coords.Index E) : Coords.get (0 : E) i = 0 :=
  CoordSpace.coord0_zero (some i)

theorem zeroCoord (x : E) (h : ∀ i, Coords.get x i = 0) : x = 0 := by
  have := CoordSpace.bound x 0 le_rfl (fun i => by simp [h])
  simpa using this

theorem charts [Fintype (Coords.Index E)] :
    ∃ L : (Coords.Index E → ℝ) →L[ℝ] E, Function.LeftInverse Coords.get L ∧
      Function.LeftInverse L Coords.get := by
  let A : E →ₗ[ℝ] Coords.Index E → ℝ := {
    toFun := Coords.get
    map_add' := fun x y => funext (CoordSpace.add x y)
    map_smul' := fun r x => funext (CoordSpace.smul r x) }
  have hin : Function.Injective A := by
    intro x y h
    have : A (x - y) = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (zeroCoord _ (congrFun this))
  have hsu : Function.Surjective A := by
    intro y
    obtain ⟨x, hx⟩ := CoordSpace.surj y
    exact ⟨x, funext hx⟩
  let e := LinearEquiv.ofBijective A ⟨hin, hsu⟩
  exact ⟨e.symm.toLinearMap.toContinuousLinearMap, e.apply_symm_apply, e.symm_apply_apply⟩

def face {A : Type} [Coords A] (i : Coords.Index A) (u : Ground A) (z : V 4) :=
  Coords.get (u.uncurry z) i

theorem support_face (i : Coords.Index E) (u : Ground E) :
    tsupport (face i u) ⊆ tsupport u.uncurry :=
  closure_mono fun _ hx h => hx (by rw [face, h, coordZero])

theorem support_faces (u : Ground E) :
    tsupport u.uncurry ⊆ ⋃ i, tsupport (face i u) := by
  apply closure_minimal _ (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _)
  intro z hz
  by_contra h
  exact hz (zeroCoord _ fun i => by
    by_contra he
    exact h (mem_iUnion.mpr ⟨i, subset_tsupport _ he⟩))

def tol (n : ℕ) : ℝ := 1 / (n + 1)

def PreservesZero {A : Type} [Coords A] (f u : Ground A) : Prop :=
  ∀ i, face i f = 0 → face i u = 0

theorem track_grows (hp : 0 < P) (hf : Loop k P f) :
    ∃ u, Grows k P f u ∧ ∀ n, Track P (u n) ∧ PreservesZero f (u n) ∧
      tsupport (u n).uncurry ⊆ thickening (tol n) (tsupport f.uncurry) := by
  let := Fintype.ofFinite (Coords.Index E)
  have hs := strides_pos hp
  have hp' (i) : Per (strides P) (face i f) := by intro z q; simp only [face, hf.per z q]
  have hc' (i) : ContDiff ℝ k (face i f) :=
    (CoordSpace.coordL (some i)).contDiff.comp hf.cd
  choose g hg ht using fun i => exists_patch hs (hp' i) (hc' i)
  obtain ⟨L, hL, hL'⟩ := charts (E := E)
  let G n z i := g i n z
  let u n := Ground.curry (L ∘ G n)
  have he n : (u n).uncurry = L ∘ G n := Ground.uncurry_curry _
  have hh n i : face i (u n) = g i n := by
    ext z
    rw [face, he, Function.comp_apply, hL]
  refine ⟨u, ⟨hf, fun n => ⟨?_, ?_⟩, fun z => ?_⟩, fun n => ⟨?_, ?_, ?_⟩⟩
  · rw [he]
    exact L.contDiff.comp (contDiff_pi.mpr fun i => (hg i n).1.smooth)
  · rw [he]
    exact fun z q => congrArg L (funext fun i => (hg i n).1.per hs z q)
  · simp only [he]
    rw [show f.uncurry = L ∘ (Coords.get ∘ f.uncurry) from funext fun _ => (hL' _).symm]
    have h : TendsCAt k atTop G (Coords.get ∘ f.uncurry) z :=
      .pi fun i => ht i z (mem_univ _)
    exact h.clm L
  · intro i
    change Patch _ (face _ _)
    rw [hh]
    exact (hg i n).1
  · intro i hz
    rw [hh]
    have h := (hg i n).2
    rw [hz, tsupport_zero, thickening_empty] at h
    exact tsupport_eq_empty_iff.mp (subset_empty_iff.mp h)
  · refine (support_faces _).trans (iUnion_subset fun i => ?_)
    rw [hh]
    exact (hg i n).2.trans (thickening_subset_of_subset _ (support_face _ _))

end

/-! ## Channel support -/

theorem sp_smooth : ContDiff ℝ ∞ (sp : V 4 → V 3) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ

variable {R : Set (V 3)} {span pad : ℝ}

/-- A thin enough neighborhood of a support projects to the correct region inside
the central cube; uniform over all times by periodicity. -/
theorem clearance (hp : 0 < P) (hf : Loop k P f)
    (hR : IsOpen R) (hs : footprint f ⊆ sp ⁻¹' R) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, thickening δ (tsupport f.uncurry) ∩ sp ⁻¹' cube ⊆
      sp ⁻¹' R ∩ thickening ε (footprint f) := by
  let K := txCLE 3 '' (Icc 0 P ×ˢ cube)
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall ..)).image (txCLE 3).continuous
  let U := sp ⁻¹' R ∩ thickening ε (footprint f)
  have hU : IsOpen U := (hR.preimage sp_smooth.continuous).inter isOpen_thickening
  have hdis : K \ U ⊆ (tsupport f.uncurry)ᶜ := by
    rintro z ⟨⟨a, ha, rfl⟩, hn⟩ hz
    have h : txCLE 3 a ∈ footprint f :=
      ⟨hz, by rw [mem_preimage, txCLE_apply, sp_tx]; exact ha.2⟩
    exact hn ⟨hs h, self_subset_thickening hε _ h⟩
  obtain ⟨δ, hδ, hsub⟩ := (hK.diff hU).exists_thickening_subset_open
    (isClosed_tsupport _).isOpen_compl hdis
  refine ⟨δ, hδ, ?_⟩
  rintro z ⟨hz, hc⟩
  obtain ⟨q, hq⟩ := (existsUnique_add_zsmul_mem_Ico hp (z 0) 0).exists
  rw [zero_add] at hq
  let k : Micro.Λ 4 := Fin.cons q 0
  let r := shift (strides P) k
  have hp' (x : V 4) : sp (x + r) = sp x := by
    funext i
    change x i.succ + r i.succ = _
    simp [r, shift, k, sp]
  have he (x) : x + r ∈ tsupport f.uncurry ↔ x ∈ tsupport f.uncurry :=
    Iff.of_eq (hf.per.tsupport_per x k)
  have hk : z + r ∈ K := by
    refine ⟨((z + r) 0, sp (z + r)), ⟨?_, (hp' z).symm ▸ (show sp z ∈ cube from hc)⟩,
      by rw [txCLE_apply]; exact tx_sp (z + r)⟩
    simpa [r, shift, k, strides, zsmul_eq_mul] using Ico_subset_Icc_self hq
  have hu : z + r ∈ U := by
    by_contra hn
    obtain ⟨x, hx, hd⟩ := mem_thickening_iff.mp hz
    rw [dist_comm, ← dist_add_right _ _ r] at hd
    exact hsub (mem_thickening_iff.mpr ⟨_, ⟨hk, hn⟩, hd⟩) ((he _).mpr hx)
  constructor
  · rw [mem_preimage, ← hp']
    exact hu.1
  · obtain ⟨x, hx, hd⟩ := mem_thickening_iff.mp hu.2
    rw [← sub_add_cancel x r] at hx hd
    rw [dist_add_right] at hd
    refine mem_thickening_iff.mpr ⟨_, ⟨(he _).mp hx.1, ?_⟩, hd⟩
    rw [mem_preimage, ← hp']
    exact hx.2

def Season {A : Type} [Zero A] (late : Bool) (s p : ℝ) (f : Ground A) :=
  if late then Late s p f else Early s p f

variable {late : Bool}

def lo (late : Bool) (s : ℝ) := if late then s/2 else 0
def hi (late : Bool) (s : ℝ) := if late then s else s/2

theorem season_iff {A : Type} [Zero A] {f : Ground A} :
    Season late span pad f ↔ ∀ t x, f t x ≠ 0 →
      t - slabNo span t * span ∈ Icc (lo late span + pad) (hi late span - pad) := by
  cases late <;> simp [Season, Early, Late, lo, hi]

theorem season_of_close {A : Type} [Zero A] {f g : Ground A}
    (hs : 0 < span) (hp : 0 < pad) (hf : Season late span pad f)
    (h : tsupport g.uncurry ⊆ thickening (pad/2) (tsupport f.uncurry)) :
    Season late span (pad/2) g := by
  rw [season_iff] at *
  intro t x he
  have he' : tx t x ∈ Function.support g.uncurry := by simpa
  have ht := h (subset_tsupport _ he')
  rw [tsupport, thickening_closure] at ht
  obtain ⟨z, hz, hd⟩ := mem_thickening_iff.mp ht
  have hb := (dist_le_pi_dist _ _ 0).trans_lt hd
  rw [tx_zero, Real.dist_eq, abs_lt] at hb
  have ⟨h₁, h₂⟩ := hf _ _ hz
  have eq : slabNo span t = slabNo span (z 0) := by
    have hl : 0 ≤ lo late span := by unfold lo; split <;> linarith
    have hu : hi late span ≤ span := by unfold hi; split <;> linarith
    apply Int.floor_eq_iff.mpr
    rw [le_div_iff₀ hs, div_lt_iff₀ hs]
    constructor
    · linarith only [h₁, hl, hb.1, hp]
    · linarith only [h₂, hu, hb.2, hp]
  rw [eq]
  exact ⟨by linarith only [h₁, hb.1], by linarith only [h₂, hb.2]⟩

theorem tol_pos (n) : 0 < tol n := by unfold tol; positivity

theorem tol_tends (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, tol n ≤ ε :=
  tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hε)

section

variable [Coords E] [CoordSpace E]

structure Layer (late : Bool) (span pad : ℝ) (R : Set (V 3))
    (k : ℕ∞) (P : ℝ) (f : Ground E) (u : ℕ → Ground E) : Prop where
  grows : Grows k P f u
  track : ∀ n, Track P (u n)
  zero : ∀ n, PreservesZero f (u n)
  season : ∀ n, Season late span (pad/2) (u n)
  supp : ∀ n, footprint (u n) ⊆ sp ⁻¹' R
  near : ∀ n, footprint (u n) ⊆ thickening (tol n) (footprint f)

theorem Layer.eq_zero (h : Layer late span pad R k P f u) (n) (hf : f = 0) :
    u n = 0 := by
  funext t x
  refine zeroCoord _ fun i => ?_
  have hz : face i f = 0 := by rw [hf]; exact funext fun _ => coordZero i
  simpa [face] using congrFun (h.zero n i hz) (tx t x)

/-- Pass to a subsequence to arrange support conditions at every index. -/
theorem exists_layer (late) (hR : IsOpen R) (hs : 0 < span) (ha : 0 < pad)
    (hp : 0 < P) (hc : Profile k f) (ht : Function.Periodic f P)
    (hf : Season late span pad f) (hr : footprint f ⊆ sp ⁻¹' R) :
    ∃ u, Layer late span pad R k P f u := by
  obtain ⟨u, hg, hu⟩ := track_grows hp (loopOf hc ht)
  have h (n) : ∃ m ≥ n, Season late span (pad/2) (u m) ∧
      footprint (u m) ⊆ sp ⁻¹' R ∩ thickening (tol n) (footprint f) := by
    obtain ⟨δ, hd, hsub⟩ := clearance hp hg.target hR hr (tol_pos n)
    obtain ⟨m, hmn, h₁, h₂⟩ := ((eventually_ge_atTop n).and
      ((tol_tends δ hd).and (tol_tends (pad/2) (half_pos ha)))).exists
    exact ⟨m, hmn, season_of_close hs ha hf ((hu m).2.2.trans (thickening_mono h₂ _)),
      fun _ hx => hsub ⟨thickening_mono h₁ _ ((hu m).2.2 hx.1), hx.2⟩⟩
  choose j hj he hb using h
  exact ⟨_, hg.subsequence hj, fun _ => (hu _).1, fun _ => (hu _).2.1, he,
    fun n _ hx => (hb n hx).1, fun n _ hx => (hb n hx).2⟩

omit [CoordSpace E] in
theorem near_family {f : ℕ → Ground E} {u : ℕ → ℕ → Ground E}
    (h : ∀ j, Layer late span pad R k P (f j) (u j))
    {n} {ε : ℝ} (hε : tol n ≤ ε) :
    (⋃ j, footprint (u j n)) ⊆ thickening ε (⋃ j, footprint (f j)) :=
  iUnion_subset fun j => ((h j).near n).trans ((thickening_mono hε _).trans
    (thickening_subset_of_subset _ (subset_iUnion (fun j => footprint (f j)) j)))

end

/-! ## Passing settings across the annulus -/

section

open Real

public theorem clip_lower (a : ℝ) : 1/4 ≤ clip a := by
  unfold clip
  apply le_add_of_nonneg_right
  rcases le_total a (1/4) with h | h
  · rw [smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · exact mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.mpr h)

theorem unwrap_smooth : ContDiff ℝ ∞ unwrap := by
  have hc : ContDiff ℝ ∞ clip :=
    contDiff_const.add ((smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul (contDiff_id.sub contDiff_const))
  refine contDiff_pi.mpr fun i =>
    (contDiff_arctan.comp ((contDiff_const.mul (contDiff_apply ℝ ℝ i)).sin.div
      (hc.comp (contDiff_const.mul (contDiff_apply ℝ ℝ i)).cos) ?_)).div_const _
  exact fun _ => (lt_of_lt_of_le (by norm_num) (clip_lower _)).ne'

theorem unwrap_periodic : Micro.TPer unwrap := by
  intro x q
  funext i
  have he : 2 * π * (x i + Micro.grid q i) = 2 * π * x i + q i * (2 * π) := by
    unfold Micro.grid; ring
  simp only [unwrap, liftAngle, Pi.add_apply, he, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]

theorem unwrap_eq {x : V 3} (hx : rad x ≤ 1/6) : unwrap x = x := by
  funext i
  have hi : |x i| ≤ 1/6 := (norm_le_pi_norm x i).trans ((norm_le_rad x).trans hx)
  have hu : |2 * π * x i| ≤ π/3 := by
    rw [abs_mul, abs_of_pos (show 0 < 2 * π by positivity)]
    exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (by ring)
  have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hu
  rw [cos_abs, cos_pi_div_three] at hc
  have he : clip (cos (2 * π * x i)) = cos (2 * π * x i) := by
    rw [clip, smoothTransition.one_of_one_le (by linarith only [hc]), one_mul, add_sub_cancel]
  have ht : |2 * π * x i| < π/2 := hu.trans_lt (by linarith only [pi_pos])
  rw [unwrap, liftAngle, he, ← tan_eq_sin_div_cos,
    arctan_tan (abs_lt.mp ht).1 (abs_lt.mp ht).2,
    mul_div_cancel_left₀ _ (by positivity)]

theorem sqF : ContDiff ℝ ∞ (fun x => radF x ^ 2) := contDiff_radF.pow 2

theorem small_mask {x} (h : radF x ∈ Icc 0.112 0.140) : rad x ≤ 1/6 :=
  ((le_radF_iff (by norm_num) (by norm_num)).mp h.1).trans (by norm_num [rflip])

theorem RingMask.smooth {m} (hm : RingMask m) : ContDiff ℝ ∞ m := by
  obtain ⟨_, a, b, c, d, rfl⟩ := hm
  exact (smoothTransition.contDiff.comp ((sqF.sub contDiff_const).div_const _)).mul
    (smoothTransition.contDiff.comp ((contDiff_const.sub sqF).div_const _))

theorem wash_one {a b c d r : ℝ} (hab : a < b) (hcd : c < d) (h : r ∈ Icc b c) :
    wash a b c d r = 1 := by
  rw [wash, smoothTransition.one_of_one_le, smoothTransition.one_of_one_le, mul_one]
  · exact (one_le_div (sub_pos.mpr hcd)).mpr (sub_le_sub_left h.2 _)
  · exact (one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_right h.1 _)

theorem wash_off {a b c d r : ℝ} (hab : a < b) (hcd : c < d)
    (h : wash a b c d r ≠ 0) : r ∈ Icc a d := by
  unfold wash at h
  constructor <;> apply le_of_not_gt <;> intro hf <;> apply h
  · apply mul_eq_zero_of_left
    exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hf.le) (sub_nonneg.mpr hab.le))
  · apply mul_eq_zero_of_right
    exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hf.le) (sub_nonneg.mpr hcd.le))

end

def seam (ε : ℝ) := Icc (0.123 - ε) (0.133 + ε)

theorem sq_band {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    r ^ 2 ∈ Icc (a^2) (b^2) ↔ r ∈ Icc a b := by
  simp only [mem_Icc, sq_le_sq₀ ha hr, sq_le_sq₀ hr hb]

theorem existsMask {ε : ℝ} (he : 0 < ε) :
    ∃ m, RingMask m ∧ (∀ x, m x ≠ 0 → radF x ∈ seam ε) ∧
      ∃ δ > 0, ∀ x, radF x ∈ seam δ → m x = 1 := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min he (by norm_num : (0 : ℝ) < 0.005))
  have hsmall := (lt_min_iff.mp hq').2
  let s : ℝ := q
  let t := s / 2
  let a := 0.123 - s
  let b := 0.123 - t
  let c := 0.133 + t
  let d := 0.133 + s
  have la : 0.112 ≤ a := by unfold a s; linarith only [hsmall]
  have ud : d ≤ 0.140 := by unfold d s; linarith only [hsmall]
  have ha : 0 ≤ a := le_trans (by norm_num) la
  have hc : 0 ≤ c := add_nonneg (by norm_num) (half_pos hq).le
  have ht : t < s := half_lt_self hq
  have hab : a < b := sub_lt_sub_left ht _
  have hcd : c < d := add_lt_add_right ht _
  have hab' : a^2 < b^2 := pow_lt_pow_left₀ hab ha (by decide)
  have hcd' : c^2 < d^2 := pow_lt_pow_left₀ hcd hc (by decide)
  let m (x : V 3) := wash (a^2) (b^2) (c^2) (d^2) (radF x ^ 2)
  have hs (x) (hx : m x ≠ 0) : radF x ∈ Icc a d :=
    (sq_band ha (hc.trans hcd.le) ((radF_pos _).le)).mp (wash_off hab' hcd' hx)
  refine ⟨m, ⟨fun x hx => Icc_subset_Icc la ud (hs x hx), ?_⟩, ?_,
    t, half_pos hq, fun x hx => wash_one hab' hcd' ?_⟩
  · refine ⟨(0.123 - q)^2, (0.123 - q/2)^2, (0.133 + q/2)^2, (0.133 + q)^2, ?_⟩
    push_cast
    rfl
  · have hse : s ≤ ε := (lt_min_iff.mp hq').1.le
    exact fun x hx => Icc_subset_Icc (sub_le_sub_left hse _) (add_le_add_right hse _) (hs x hx)
  · exact (sq_band (ha.trans hab.le) hc ((radF_pos _).le)).mpr hx

open SmoothBranching.World

theorem switch_jac {z w : V 4} (h : sp z = sp w) : jacmat switchF z = jacmat switchF w := by
  ext i j
  simp only [jacmat_apply, pd, fderiv_switchF_eq h]

-- Used also in execution; uniform in the time variable.

public theorem switch_hess {z w : V 4} (h : sp z = sp w) : WJ.hess switchF z = WJ.hess switchF w := by
  funext i j
  have he : Function.Periodic (pd j switchF) (z - w) := by
    intro x
    have hs : sp (x + (z - w)) = sp x := by
      change sp x + (sp z - sp w) = _
      rw [h, sub_self, add_zero]
    rw [pd, pd, fderiv_switchF_eq hs]
  change fderiv ℝ (pd j switchF) z _ = fderiv ℝ (pd j switchF) w _
  calc
    _ = fderiv ℝ (pd j switchF) (w + (z - w)) (Pi.single i 1) := by rw [add_sub_cancel]
    _ = _ := by rw [← fderiv_comp_add_right, show (fun x => pd j switchF (x + (z - w))) = _
      from funext he]

open scoped Topology

theorem det_ne {z} (h : OnBelt (radF (sp z))) : (jacmat switchF z).det ≠ 0 := by
  have e : switchI ∘ switchF =ᶠ[𝓝 z] id :=
    (eventually_beltF h).mono fun _ hu => switchI_switchF hu
  have a := congrArg Matrix.det e.jacmat_eq
  rw [jacmat_comp (contDiff_switchI.differentiable (by simp) _)
    (contDiff_switchF.differentiable (by simp) _), Matrix.det_mul, jacmat_id, Matrix.det_one] at a
  intro eq
  rw [eq, mul_zero] at a
  exact zero_ne_one a

theorem lift_smooth {p : V 4 × S} (h : OnBelt (radF (sp p.1))) :
    ContDiffAt ℝ ∞ (fun p : V 4 × S => liftSettings p.1 p.2) p := by
  have hj : ContDiff ℝ ∞ (jacmat switchF) :=
    contDiff_matrix.mpr fun i j => contDiff_pi.mp (contDiff_switchF.pd j (by simp)) i
  have hh : ContDiffAt ℝ ∞ (WJ.hess switchF) p.1 :=
    WJ.hess_cd contDiff_switchF.contDiffAt
      (by simp [show (2 : ℕ∞ω) = 1 + 1 by norm_num, ← add_assoc])
  exact EAlg.pullS_cd ((hj.comp contDiff_fst).contDiffAt)
    (hh.comp p contDiffAt_fst) contDiffAt_snd
    (det_ne h)

variable {i e : Ground S} {I J : ℕ → Ground S} {m : V 3 → ℝ}

theorem bring_periodic (hi : Function.Periodic i P) (t x) :
    bring i (tx (t + P) x) = bring i (tx t x) := by
  have h : sp (tx (t+P) x) = sp (tx t x) := by simp
  simp only [bring, switchF_tx, Ground.uncurry_tx, ← sub_sub, hi.sub_eq,
    liftSettings, switch_jac h, switch_hess h]

def wrap (z : V 4) := tx (z 0) (unwrap (sp z))

theorem wrap_smooth : ContDiff ℝ ∞ wrap :=
  (txCLE 3).contDiff.comp ((contDiff_apply ℝ ℝ 0).prodMk (unwrap_smooth.comp sp_smooth))

theorem fuse_tends (hm : RingMask m)
    (hi : ∀ z, TendsCAt k atTop (fun n => (I n).uncurry) i.uncurry z)
    (he : ∀ z, TendsCAt k atTop (fun n => (J n).uncurry) e.uncurry z)
    (z : V 4) :
    TendsCAt k atTop (fun n => (fuse m (I n) (J n)).uncurry) (fuse m i e).uncurry z := by
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hw : TendsCAt k (atTop (α := ℕ)) (fun _ => wrap) wrap z :=
    (wrap_smooth.of_le hk).contDiffAt.tendsCAt
  by_cases hz : radF (unwrap (sp z)) ∉ Icc 0.112 0.140
  · have h := (continuous_radF.comp (unwrap_smooth.continuous.comp sp_smooth.continuous)).continuousAt
      (isClosed_Icc.isOpen_compl.mem_nhds hz)
    have heq : ∀ᶠ w in 𝓝 z, ∀ i (e : Ground S), e.uncurry w = (fuse m i e).uncurry w := by
      filter_upwards [h] with w hw i e
      have he : m (unwrap (sp w)) = 0 := Classical.byContradiction fun h => hw (hm.1 _ h)
      simp [Ground.uncurry, fuse, he]
    exact (he z).congr ((tendsto_snd.eventually heq).mono fun _ h => h _ _)
      (heq.mono fun _ h => h _ _)
  have h : OnBelt (radF (sp (wrap z))) := by
    rw [wrap, sp_tx]
    exact Icc_subset_Ioo (by norm_num) (by norm_num) (not_not.mp hz)
  have hi' := (hw.post (contDiff_switchF.of_le hk).contDiffAt).andThen (hi _)
  have hb : TendsCAt k atTop (fun n z => bring (I n) (wrap z)) (fun z => bring i (wrap z)) z :=
    (hw.prodMk hi').post ((lift_smooth h).of_le hk)
  have hm' := (hm.smooth.comp (unwrap_smooth.comp sp_smooth)).of_le hk
  exact (he z).add (hm'.contDiffAt.tendsCAt.smul (hb.sub (hw.andThen (he _))))

theorem fuse_loop (hm : RingMask m) (hi : Loop k P i) (he : Loop k P e) :
    Loop k P (fuse m i e) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    exact fun z => (fuse_tends (I := fun _ => i) (J := fun _ => e) hm
      (fun _ => hi.cd.contDiffAt.tendsCAt) (fun _ => he.cd.contDiffAt.tendsCAt) z).contDiffAt
  · apply per_of_two
    · intro t
      funext x
      simp only [fuse, Ground.uncurry_tx, he.time t, bring_periodic hi.time]
    · intro t x q
      simp only [fuse, unwrap_periodic x q, he.profile.per t x q]

def Match (i e : Ground S) : Prop :=
  ∃ ε > 0, ∀ z, radF (sp z) ∈ seam ε → e.uncurry z = bring i z

structure LocalUpgrade (k : ℕ∞) (P : ℝ) (i : Ground S) (I : ℕ → Ground S) : Prop where
  grows : Grows k P i I
  shell : ∀ n, Shell P (I n)

theorem upgrade_pair (hp : 0 < P) (hi : Loop k P i) (he : Loop k P e) (h : Match i e) :
    ∃ I J, LocalUpgrade k P i I ∧ LocalUpgrade k P e J ∧ ∀ n, Match (I n) (J n) := by
  obtain ⟨ε, heps, hm⟩ := h
  obtain ⟨m, hr, hs, δ, hd, hd'⟩ := existsMask heps
  obtain ⟨I, gi, gi'⟩ := track_grows hp hi
  obtain ⟨J, ge, ge'⟩ := track_grows hp he
  have eq : fuse m i e = e := by
    funext t x
    dsimp only [fuse]
    by_cases hz : m (unwrap x) = 0
    · rw [hz, zero_smul, add_zero]
    rw [hm _ (by rw [sp_tx]; exact hs _ hz), sub_self, smul_zero, add_zero]
  refine ⟨I, fun n => fuse m (I n) (J n), ⟨gi, fun n => Or.inl (gi' n).1⟩,
    ⟨⟨he, fun n => fuse_loop hr (gi.loop n) (ge.loop n), ?_⟩,
      fun n => Or.inr ⟨_, _, _, hr, (gi' n).1, (ge' n).1, rfl⟩⟩, fun n => ⟨δ, hd, ?_⟩⟩
  · rw [← eq]
    exact fuse_tends hr gi.tends ge.tends
  · intro z hz
    have hone := hd' _ hz
    have hrz := hr.1 _ (hone.symm ▸ one_ne_zero)
    change fuse m (I n) (J n) (z 0) (sp z) = bring (I n) z
    dsimp only [fuse]
    rw [unwrap_eq (small_mask hrz), hone, one_smul, tx_sp]
    exact add_sub_cancel ..

/-! ## Wire gauge from ordinary convergence -/

theorem Grows.iso (hu : Grows k P f u) (hp : 0 < P) {j : ℕ} (hj : j ≤ k) :
    (Ground.Iso j univ).Tendsto u atTop f := by
  intro ε hε
  have hjk : (j : ℕ∞ω) ≤ k := WithTop.coe_le_coe.mpr hj
  have hj' : (j : ℕ∞ω) ≤ ∞ := hjk.trans (WithTop.coe_le_coe.mpr le_top)
  filter_upwards [eventually_jnorm_sub_lt (strides_pos hp) hu.target.per
    (fun n => (hu.loop n).per) (fun z _ => hu.tends z) hjk hε] with n hn
  have hc := ((hu.loop n).cd.of_le hj').sub (hu.target.cd.of_le hjk)
  have h (i) (hi : i ≤ j) (z) (_ : z ∈ univ) :
      ‖iteratedFDerivWithin ℝ i ((u n).uncurry - f.uncurry) univ z‖ ≤ ε := by
    rw [iteratedFDerivWithin_univ]
    exact jnorm_le_iff.mp (hn z).le i hi
  change Gauge.ofNorm.cube j univ ((u n).uncurry - f.uncurry) ε
  refine Gauge.cube_ofNorm_iff.mpr ⟨hε.le, ?_⟩
  simpa only [one_pow, mul_one] using! Ultra.axBound_of_contDiffOn convex_univ
    uniqueDiffOn_univ hc.contDiffOn (M := fun _ => ε) h 1 1

variable {s : Setup} {t : ℕ → Setup}

def cut (s : Setup) := s.nx + s.nc + s.na

theorem wires_cut (hs : s.Timed pad) {a b : ℕ} (ha : cut s ≤ a) (hb : cut s ≤ b) :
    s.wires a = s.wires b := by
  let g : Ground Setup.Wire := fun t x => (s.localS t x, 0, 0, 0, 0, 0, 0)
  have h (i) (hi : cut s ≤ i) : s.wires i = g := by
    unfold cut at hi
    obtain ⟨rx, sx⟩ := hs.zeroX i (by omega)
    obtain ⟨rc, sc⟩ := hs.zeroC i (by omega)
    obtain ⟨ra, sa⟩ := hs.zeroA i (by omega)
    funext t x
    dsimp only [Setup.wires]
    rw [rx, sx, rc, sc, ra, sa]
    rfl
  exact (h _ ha).trans (h _ hb).symm

/-- Convergence of one profile at a time implies simultaneous convergence in the
gauge, thanks to exact tails beyond the channel counts. -/
theorem wires_tend (hp : 0 < P) (hs : s.Timed pad)
    (ht : ∀ n, (t n).Timed (pad/2)) (hk : ∀ n, s.Keys (t n))
    (hg : ∀ i, Grows k P (s.wires i) (fun n => (t n).wires i))
    (j : ℕ) (hj : j ≤ k) :
    (Setup.iso j).Tendsto (fun n => (t n).wires) atTop s.wires := by
  intro ε hε
  have : ∀ᶠ n in atTop, ∀ i ∈ Iic (cut s),
      Ground.Iso j univ ((t n).wires i - s.wires i) ε :=
    (eventually_all_finite (finite_Iic _)).mpr fun i _ => (hg i).iso hp hj ε hε
  filter_upwards [this] with n hn
  have he : cut (t n) = cut s := by
    rw [cut, cut, (hk n).nx, (hk n).nc, (hk n).na]
  refine ⟨hε.le, fun i => ?_⟩
  rcases le_total i (cut s) with hi | hi
  · exact hn i hi
  · change Ground.Iso j univ ((t n).wires i - s.wires i) ε
    rw [wires_cut hs hi le_rfl, wires_cut (ht n) (he.trans_le hi) he.le]
    exact hn _ self_mem_Iic

/-! ## Assembling the recordings -/

structure Upgrade (R : Set (V 3)) (k : ℕ∞) (P pad : ℝ)
    (s : Setup) (t : ℕ → Setup) : Prop where
  per : s.Periodic P
  time : s.Timed pad
  pos : 0 < pad
  keys : ∀ n, s.Keys (t n)
  localS : LocalUpgrade k P s.localS (fun n => (t n).localS)
  rx : ∀ i, Layer false s.span pad R k P (s.recvX i) (fun n => (t n).recvX i)
  sx : ∀ i, Layer true s.span pad R k P (s.sendX i) (fun n => (t n).sendX i)
  rc : ∀ i, Layer false s.span pad R k P (s.recvC i) (fun n => (t n).recvC i)
  sc : ∀ i, Layer true s.span pad R k P (s.sendC i) (fun n => (t n).sendC i)
  ra : ∀ i, Layer false s.span pad R k P (s.recvA i) (fun n => (t n).recvA i)
  sa : ∀ i, Layer true s.span pad R k P (s.sendA i) (fun n => (t n).sendA i)

theorem exists_upgrade (hR : IsOpen R) (hs : s.Smooth k) (hp : s.Periodic P)
    (ht : ∃ pad > 0, s.Timed pad) (hr : s.locus ⊆ sp ⁻¹' R)
    (hl : LocalUpgrade k P s.localS I) :
    ∃ pad t, Upgrade R k P pad s t ∧ ∀ n, (t n).localS = I n := by
  obtain ⟨p, hp', ht⟩ := ht
  simp only [Setup.locus, Setup.sensors, Setup.senders, union_subset_iff, iUnion_subset_iff] at hr
  choose rx hrx using fun i => exists_layer false hR hp.span_pos hp' hp.pos
    (hs.recvX i) (hp.recvX i) (ht.recvX i) (hr.1 i).1.1
  choose sx hsx using fun i => exists_layer true hR hp.span_pos hp' hp.pos
    (hs.sendX i) (hp.sendX i) (ht.sendX i) (hr.2 i).1.1
  choose rc hrc using fun i => exists_layer false hR hp.span_pos hp' hp.pos
    (hs.recvC i) (hp.recvC i) (ht.recvC i) (hr.1 i).1.2
  choose sc hsc using fun i => exists_layer true hR hp.span_pos hp' hp.pos
    (hs.sendC i) (hp.sendC i) (ht.sendC i) (hr.2 i).1.2
  choose ra hra using fun i => exists_layer false hR hp.span_pos hp' hp.pos
    (hs.recvA i) (hp.recvA i) (ht.recvA i) (hr.1 i).2
  choose sa hsa using fun i => exists_layer true hR hp.span_pos hp' hp.pos
    (hs.sendA i) (hp.sendA i) (ht.sendA i) (hr.2 i).2
  exact ⟨p, fun n => ⟨s.span, s.nx, s.nc, s.na, I n, fun i => rx i n, fun i => sx i n,
      fun i => rc i n, fun i => sc i n, fun i => ra i n, fun i => sa i n⟩,
    ⟨hp, ht, hp', fun _ => ⟨rfl, rfl, rfl, rfl⟩, hl, hrx, hsx, hrc, hsc, hra, hsa⟩, fun _ => rfl⟩

namespace Upgrade

variable (h : Upgrade R k P pad s t)
include h

theorem smooth (n) : (t n).Smooth ⊤ :=
  ⟨(h.localS.grows.loop n).profile,
   fun j => ((h.rx j).grows.loop n).profile, fun j => ((h.sx j).grows.loop n).profile,
   fun j => ((h.rc j).grows.loop n).profile, fun j => ((h.sc j).grows.loop n).profile,
   fun j => ((h.ra j).grows.loop n).profile, fun j => ((h.sa j).grows.loop n).profile⟩

theorem periodic (n) : (t n).Periodic P := by
  refine ⟨h.per.span_pos.trans_eq (h.keys n).span, h.per.pos, ?_,
    (h.localS.grows.loop n).time,
    fun j => ((h.rx j).grows.loop n).time, fun j => ((h.sx j).grows.loop n).time,
    fun j => ((h.rc j).grows.loop n).time, fun j => ((h.sc j).grows.loop n).time,
    fun j => ((h.ra j).grows.loop n).time, fun j => ((h.sa j).grows.loop n).time⟩
  rw [Setup.reps, ← (h.keys n).span]
  exact h.per.reps

theorem supp (n) : (t n).locus ⊆ sp ⁻¹' R :=
  union_subset
    (iUnion_subset fun j => union_subset
      (union_subset ((h.rx j).supp n) ((h.rc j).supp n)) ((h.ra j).supp n))
    (iUnion_subset fun j => union_subset
      (union_subset ((h.sx j).supp n) ((h.sc j).supp n)) ((h.sa j).supp n))

theorem timed (n) : (t n).Timed (pad/2) where
  recvX j := by rw [← (h.keys n).span]; exact (h.rx j).season n
  recvC j := by rw [← (h.keys n).span]; exact (h.rc j).season n
  recvA j := by rw [← (h.keys n).span]; exact (h.ra j).season n
  sendX j := by rw [← (h.keys n).span]; exact (h.sx j).season n
  sendC j := by rw [← (h.keys n).span]; exact (h.sc j).season n
  sendA j := by rw [← (h.keys n).span]; exact (h.sa j).season n
  zeroX j hj := by
    have hz := h.time.zeroX j ((h.keys n).nx.trans_le hj)
    exact ⟨(h.rx j).eq_zero n hz.1, (h.sx j).eq_zero n hz.2⟩
  zeroC j hj := by
    have hz := h.time.zeroC j ((h.keys n).nc.trans_le hj)
    exact ⟨(h.rc j).eq_zero n hz.1, (h.sc j).eq_zero n hz.2⟩
  zeroA j hj := by
    have hz := h.time.zeroA j ((h.keys n).na.trans_le hj)
    exact ⟨(h.ra j).eq_zero n hz.1, (h.sa j).eq_zero n hz.2⟩
  scale j τ x := by
    have hz := (h.rx j).zero n (EAlg.ix 1 1, ()) (funext fun _ => h.time.scale j _ _)
    have hx := congrFun hz (tx τ x)
    simp only [face, Ground.uncurry_tx] at hx
    exact hx

theorem existsTimed (n) : ∃ p > 0, (t n).Timed p :=
  ⟨_, half_pos h.pos, h.timed n⟩

theorem growsWires (i) :
    Grows k P (s.wires i) (fun n => (t n).wires i) :=
  h.localS.grows.prod ((h.rx i).grows.prod ((h.sx i).grows.prod ((h.rc i).grows.prod
    ((h.sc i).grows.prod ((h.ra i).grows.prod (h.sa i).grows)))))

attribute [local instance] makeRecorder

theorem records : @Records makeRecorder k P s t where
  keys := h.keys
  code n := show Archive _ _ from
    ⟨h.periodic n, ⟨_, h.timed n⟩, h.localS.shell n,
     fun j => (h.rx j).track n, fun j => (h.sx j).track n,
     fun j => (h.rc j).track n, fun j => (h.sc j).track n,
     fun j => (h.ra j).track n, fun j => (h.sa j).track n⟩
  tends := wires_tend h.per.pos h.time h.timed h.keys h.growsWires
  upper ε he := (tol_tends ε he).mono fun _ hn =>
    ⟨near_family h.rx hn, near_family h.sx hn, near_family h.rc hn,
     near_family h.sc hn, near_family h.ra hn, near_family h.sa hn⟩
  timed := ⟨_, half_pos h.pos, h.timed⟩

end Upgrade

attribute [local instance] makeRecorder

public theorem makeRecordApprox : @RecordApprox makeRecorder where
  dense {i e k P} c := by
    have wi := c.west
    have ee := c.east
    obtain ⟨I, J, hi, hj, h⟩ := upgrade_pair wi.periodic.pos
      (loopOf wi.smooth.localS wi.periodic.localS) (loopOf ee.smooth.localS ee.periodic.localS)
      c.compatible
    have hop : IsOpen {x : V 3 | rad x < 0.120} :=
      isOpen_lt continuous_rad continuous_const
    have hop' : IsOpen {x : V 3 | radF x ∈ Ioo 0.138 0.184} :=
      isOpen_Ioo.preimage continuous_radF
    obtain ⟨_, u, hu, hu'⟩ := exists_upgrade hop wi.smooth wi.periodic wi.timed wi.supp hi
    obtain ⟨_, v, hv, hv'⟩ := exists_upgrade hop' ee.smooth ee.periodic ee.timed ee.supp hj
    refine ⟨u, v, hu.records, hv.records, fun n => ⟨
      ⟨hu.smooth n, hu.periodic n, hu.existsTimed n,
        (hu.keys n).na.symm.trans wi.no_alloc, hu.supp n⟩,
      ⟨hv.smooth n, hv.periodic n, hv.existsTimed n, hv.supp n⟩,
      (hu.keys n).span.symm.trans (c.span.trans (hv.keys n).span), ?_⟩⟩
    change Match (u n).localS (v n).localS
    rw [hu', hv']
    exact h n

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Recording.makeRecordApprox

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Recording

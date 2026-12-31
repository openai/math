module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet.Axis
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Gear.Banded
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.WC.SignWaveRegion

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet

open scoped Names

open_stabilization_methods

/-!
# Packet: flag dynamics

For Hg2.2 and Hg3.3–3.4. Applies the discrete dynamics of `Flag`,
`Axis` to the sign transport from a periodic trial, using sharp
three-block estimates (Gear.Banded). Includes:

* `hull`: compact complete trapped dynamics at seams, sign flag
  cocycle, rough hyperbolicity;
* escape observable on phase space (for preventing rough
  high-frequency defects);
* angular cocycle with model divergence shift, sharp at source.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Packet

open SmoothBranching.Micro Branching.Gear SmoothBranching.Gear Set Filter Branching.EAlg SmoothBranching.EAlg
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.WJ EAlg.Reduced

local notation "J" => Fin 10
local notation "MatJ" => Matrix J J ℂ

structure Venue where
  θ : Turf
  P : ℝ
  κ : ℝ
  e : Enclosure
  r : Rack
  u : Ground (Ten ℝ)
  w : ℝ → WC 3 J

namespace Venue

variable (v : Venue)

def g : Bichar.Met := decode ∘ v.u.uncurry
def p := He.ham v.w
def l := He.rate v.w

def ld (j t : ℝ) (z : Ph) := dual (v.l j t z)
def S : ℝ := v.θ.S

def ν := 1.05 / v.S

def a : Axis where
  g := v.g
  P := v.P
  a := v.θ.a
  h := v.e.sheet
  src := v.e.north
  sink := v.e.south
  κ := v.κ
  slow := v.e.b
  k := v.e.k
  p := v.p
  bridges := v.r.bridges v.g

structure Valid : Prop where
  good : v.a.Good
  range : Range v.S v.κ
  zephyr : Zephyr v.P v.ν v.g disk
  rotates : Rotates v.P disk v.g v.w
  laws : v.e.Laws v.P v.κ v.a.source v.g v.r
  banded : ∃ C, 0 ≤ C ∧ Banded disk v.u v.w 1 C
  periodic : Function.Periodic v.u v.P
  smooth (x : V 4) : SmoothBranching.sp x ∈ disk → ContDiffAt ℝ 2 v.u.uncurry x

end Venue

variable {z : Ph}

section
variable {k : ℕ} {p : ℝ → Ph → ℝ} {P : ℝ}

lemma shift_ray (hp : Hamilton univ k p) (he : Function.Periodic p P)
    (hz : z.2 ≠ 0) (s t : ℝ) :
    ray p (s+P) z (t+P) = ray p s z t := by
  refine (hp.ray_eq (γ := fun r => ray p (s+P) z (r+P))
    isPreconnected_univ (subset_refl _) ?_ (mem_univ _) hz (ray_self ..) (mem_univ _)).symm
  intro r _
  rw [← he r]
  exact ((hp.ray_deriv (mem_univ _) hz (mem_univ _)).comp_add_const _ _).hasDerivWithinAt

lemma shift_amp {l : ℝ → Ph → MatJ} (hp : Hamilton univ k p)
    (he : Function.Periodic p P) (hl : HPath univ k 0 l) (h : Function.Periodic l P)
    (hz : z.2 ≠ 0) (s t : ℝ) :
    rayAmp p l (s+P) z (t+P) = rayAmp p l s z t := by
  refine (hp.amp_eq (g := fun r => rayAmp p l (s+P) z (r+P)) hl
    (mem_univ _) hz (mem_univ _) ?_ (rayAmp_self ..)).symm
  intro r _
  rw [← h r, ← shift_ray hp he hz s r]
  exact ((hp.amp_deriv hl (mem_univ _) hz (mem_univ _)).comp_add_const _ _).hasDerivWithinAt

end

lemma dual_path {I : Type} [Fintype I] [DecidableEq I]
    {k : ℕ} {l : ℝ → Ph → Matrix I I ℂ} (h : HPath univ k 0 l) :
    HPath univ k 0 (fun t z => dual (l t z)) := by
  simpa only [dual, neg_one_smul] using h.conjTranspose.const_smul (-1 : ℝ)

namespace Venue

def time (v : Venue) (n : ℤ) : ℝ := n * v.P

def seat (v : Venue) (n) (z) := ray v.p 0 z (v.time n)
def price (v : Venue) (j : ℝ) (n) (z) := rayAmp v.p (v.ld j) 0 z (v.time n)

variable {v : Venue}

@[simp] lemma time_zero : v.time 0 = 0 := by simp [time]
@[simp] lemma time_one : v.time 1 = v.P := by simp [time]
lemma time_add (n m) : v.time (n+m) = v.time n + v.time m := by simp [time, add_mul]
lemma time_neg (n) : v.time (-n) = -(v.time n) := by simp [time]

lemma seat_zero : v.seat 0 z = z := by rw [seat, time_zero, ray_self]
lemma price_zero (j) : v.price j 0 z = 1 := by rw [price, time_zero, rayAmp_self]

namespace Valid

variable (h : v.Valid)
include h

lemma P_pos : 0 < v.P := h.good.P_pos
lemma ham : Hamilton univ 120000 v.p := h.good.ham
lemma pp (n) : Function.Periodic v.p (v.time n) := h.good.period.int_mul _
lemma path (j) : HPath univ 120000 0 (v.l j) :=
  (h.rotates.region.of_le (by decide)).path_rate j false

lemma pathd (j) : HPath univ 120000 0 (v.ld j) := dual_path (h.path j)

lemma pl (j n) : Function.Periodic (v.l j) (v.time n) := by
  refine Function.Periodic.int_mul (c := v.P) (fun t => ?_) n
  have eq : Ground.dt v.w (t + v.P) = Ground.dt v.w t := by
    funext x
    unfold Ground.dt
    rw [← deriv_comp_add_const]
    simp only [h.rotates.period _]
  unfold l He.rate
  rw [eq, h.rotates.period]

lemma pld (j n) : Function.Periodic (v.ld j) (v.time n) := by
  intro t
  unfold ld
  rw [h.pl]

lemma seat_ne (hz : z.2 ≠ 0) (n) : (v.seat n z).2 ≠ 0 :=
  h.ham.ray_ne (mem_univ _) hz (mem_univ _)

lemma seat_add (hz : z.2 ≠ 0) (n m) :
    v.seat (n+m) z = v.seat n (v.seat m z) := by
  rw [seat, time_add, seat,
    ← shift_ray h.ham (h.pp m) (h.seat_ne hz m), zero_add]
  exact (h.ham.ray_ray (mem_univ _) hz (mem_univ _) (mem_univ _)).symm

lemma price_add (hz : z.2 ≠ 0) (j n m) :
    v.price j (n+m) z = v.price j n (v.seat m z) * v.price j m z := by
  rw [price, time_add, price,
    ← shift_amp h.ham (h.pp m) (h.pathd j) (h.pld j m) (h.seat_ne hz m), zero_add]
  exact (h.ham.amp_amp (h.pathd j) (mem_univ _) hz (mem_univ _) (mem_univ _)).symm

lemma price_class (j n) : HClass 120000 0 (v.price j n) :=
  (h.ham.path_amp_end (h.pathd j) (mem_univ _)).slice (mem_univ _)

lemma seat_cd (hz : z.2 ≠ 0) (n) : ContDiffAt ℝ 1 (v.seat n) z :=
  ((h.ham.cd_ray (mem_univ 0) hz (mem_univ (v.time n))).of_le
    (by norm_num)).comp z
      (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

lemma forward (hz : z.2 ≠ 0) (n : ℕ) :
    (He.hop v.P v.p)^[n] z = v.seat n z := by
  induction n with
  | zero => rw [Nat.cast_zero, seat_zero]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ,
      add_comm, h.seat_add hz, seat, seat, time_one]
    rfl

lemma back (hz : z.2 ≠ 0) (n : ℕ) :
    (He.hopBack v.P v.p)^[n] z = v.seat (-n) z := by
  induction n with
  | zero => rw [Nat.cast_zero, neg_zero, seat_zero]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ, neg_add_rev,
      h.seat_add hz, He.hopBack]
    refine Eq.trans ?_ (shift_ray h.ham (h.pp 1) (h.seat_ne hz _) 0 (v.time (-1)))
    rw [time_neg, zero_add, neg_add_cancel, time_one]

end Valid

open SmoothBranching.Bichar (normed)

def step (v : Venue) (n) (z) := normed (v.seat n z)

def hull (v : Venue) : Set Ph :=
  {z | rad z.2 = 1 ∧ ∀ n, (v.seat n z).1 ∈ disk}

lemma step_zero (hz : rad z.2 = 1) : v.step 0 z = z := by
  rw [step, seat_zero, Bichar.normed_eq hz]

lemma center (hz : z ∈ v.hull) : z.1 ∈ disk :=
  by simpa only [seat_zero] using hz.2 0

lemma nz (hz : z ∈ v.hull) : z.2 ≠ 0 :=
  rad_pos_iff.mp (hz.1.symm ▸ zero_lt_one)

open SmoothBranching.He (Trapped inflate sky)
open SmoothBranching.Bichar (Through)

namespace Valid

variable (h : v.Valid)
include h

lemma step_normed (hz : z.2 ≠ 0) (n) :
    v.step n (normed z) = v.step n z := by
  obtain ⟨r, hr, he⟩ := Bichar.exists_rescale z
  change normed z = dilPhase r z at he
  rw [he, step, seat, h.ham.ray_dil (mem_univ _) hz (mem_univ _) hr]
  exact Bichar.normed_rescale hr _

lemma step_add (hz : z.2 ≠ 0) (n m) :
    v.step (n+m) z = v.step n (v.step m z) := by
  rw [step, h.seat_add hz]
  exact (h.step_normed (h.seat_ne hz m) n).symm

lemma step_hull (hz : z ∈ v.hull) (m) : v.step m z ∈ v.hull := by
  refine ⟨Bichar.rad_normed (h.seat_ne (nz hz) m), fun n => ?_⟩
  change (v.step n (v.step m z)).1 ∈ disk
  rw [← h.step_add (nz hz)]
  exact hz.2 _

lemma price_normed (hz : z.2 ≠ 0) (j n) :
    v.price j n (normed z) = v.price j n z := by
  obtain ⟨r, hr, he⟩ := Bichar.exists_rescale z
  change normed z = dilPhase r z at he
  rw [he, (h.price_class ..).dil hz hr, Real.rpow_zero, one_smul]

lemma trapped (hz : z.2 ≠ 0) (hs : ∀ n, sky (v.seat n z) ∈ inflate disk) :
    Trapped v.P v.p (inflate disk) z :=
  ⟨hz, fun n => h.forward hz n ▸ hs n, fun n => h.back hz n ▸ hs (-n)⟩

lemma compact : IsCompact v.hull := by
  have cp : IsCompact (disk ×ˢ {x : V 3 | rad x = 1}) :=
    compact_disk.prod (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace Ang))
  have hs : v.hull ⊆ disk ×ˢ {x | rad x = 1} := fun _ hz => ⟨center hz, hz.1⟩
  refine cp.of_isClosed_subset (isClosed_of_closure_subset fun z hz => ?_) hs
  have hu : rad z.2 = 1 := (closure_minimal hs cp.isClosed hz).2
  refine ⟨hu, fun n => ?_⟩
  have hn : z.2 ≠ 0 := rad_pos_iff.mp (hu.symm ▸ zero_lt_one)
  have hs' : (fun x => (v.seat n x).1) '' v.hull ⊆ disk :=
    image_subset_iff.mpr fun _ hx => hx.2 n
  exact closure_minimal hs' compact_disk.isClosed <|
    mem_closure_image (h.seat_cd hn n).continuousAt.fst hz

variable [TurnAPI]

lemma cast_ray {s t : ℝ} (hz : Through v.g (SmoothBranching.sp ⁻¹' interior disk) s z t) :
    ray v.p s z t = Bichar.ray v.g s z t :=
  h.rotates.ray_eq h.zephyr (hz.mono (preimage_mono interior_subset))

lemma to_hull (hz : rad z.2 = 1)
    (ht : ∀ t, Through v.g (SmoothBranching.sp ⁻¹' interior disk) 0 z t) :
    z ∈ v.hull := by
  refine ⟨hz, fun n => interior_subset ?_⟩
  rw [seat, h.cast_ray (ht _)]
  simpa using (ht (v.time n)).finish

lemma lift (hz : Trapped v.P v.p (inflate disk) z) :
    ∃ y ∈ v.hull, sky z = sky y ∧
    ∀ t, Through v.g (SmoothBranching.sp ⁻¹' interior disk) 0 y t := by
  obtain ⟨y, hy, he, hc, -⟩ := h.rotates.lifts h.zephyr (subset_refl _) hz
  exact ⟨y, h.to_hull hy hc.through, he, hc.through⟩

lemma through (hz : z ∈ v.hull) :
    ∀ t, Through v.g (SmoothBranching.sp ⁻¹' interior disk) 0 z t := by
  obtain ⟨y, hy, he, ht⟩ := h.lift (h.trapped (nz hz) fun n =>
    He.sky_mem_inflate (h.seat_ne (nz hz) n) (hz.2 n))
  have bound {w} (hw : w ∈ v.hull) : ‖w.1‖ < 1/2 :=
    h.zephyr.basin.norm_lt (center hw)
  have : dist z.1 y.1 < 1 :=
    (dist_le_norm_add_norm ..).trans_lt <|
      (add_lt_add (bound hz) (bound hy)).trans_eq (add_halves _)
  rwa [He.eq_of_sky_eq he this (hz.1.trans hy.1.symm)]

end Valid

/-! ### The three projectors -/

private def bandReal (u : Ten ℝ) (ζ : V 4) :=
  ![proj0 u ζ, proj1 u ζ, proj2 u ζ]

private lemma band_map (u ζ i) : Banded.band u ζ i =
    Complex.ofRealHom.mapMatrix (bandReal u ζ i) := by
  fin_cases i <;> rfl

lemma band_splits {u : Ten ℝ} {ζ : V 4} (h : Good u)
    (hne : ζ ≠ 0) (hn : quadChar (body u) ζ = 0) :
    Splits fun i => (Banded.band u ζ i)ᴴ := by
  constructor
  · simp only [Fin.sum_univ_three, band_map, ← Matrix.conjTranspose_add, ← map_add]
    change (Complex.ofRealHom.mapMatrix (proj0 u ζ + proj1 u ζ + proj2 u ζ))ᴴ = 1
    rw [proj_sum, map_one, Matrix.conjTranspose_one]
  · intro i
    have hi : bandReal u ζ i * bandReal u ζ i = bandReal u ζ i := by
      fin_cases i
      · exact proj0_idem h hne
      · exact proj1_idem h hne hn
      · exact proj2_idem h hne
    rw [band_map, ← Matrix.conjTranspose_mul, ← map_mul, hi]
  · intro i j he
    have hi : bandReal u ζ j * bandReal u ζ i = 0 := by
      fin_cases j <;> fin_cases i <;> try exact (he rfl).elim
      · exact proj01 h hne hn
      · exact proj02 h hn
      · exact proj10 h hne hn
      · exact proj12 h hne hn
      · exact proj20 h hn
      · exact proj21 h hne hn
    rw [band_map, band_map, ← Matrix.conjTranspose_mul, ← map_mul, hi, map_zero,
      Matrix.conjTranspose_zero]

lemma band_cd {u : Ph → Ten ℝ} {ζ : Ph → V 4}
    (hu : ContDiffAt ℝ 1 u z) (hζ : ContDiffAt ℝ 1 ζ z)
    (h : Good (u z)) (hne : ζ z ≠ 0) (i) :
    ContDiffAt ℝ 1 (fun y => (Banded.band (u y) (ζ y) i)ᴴ) z := by
  simp only [band_map]
  have hb : ContDiffAt ℝ 1 (fun y => bandReal (u y) (ζ y) i) z := by
    fin_cases i
    · exact proj0_cd hu hζ h hne
    · exact proj1_cd hu hζ h hne
    · exact proj2_cd hu hζ h hne
  let M : Matrix J J ℝ →ₗ[ℝ] MatJ := Complex.ofRealCLM.toLinearMap.mapMatrix
  let N : MatJ →ₗ[ℝ] MatJ := (Matrix.conjTransposeLinearEquiv J J ℝ ℂ).toLinearMap
  exact (N.comp M).toContinuousLinearMap.contDiff.contDiffAt.comp z hb

def projector (v : Venue) (z : Ph) (i) :=
  (Banded.band (v.u 0 z.1) (Bichar.wav (decode (v.u 0 z.1)) z.2) i)ᴴ

lemma projector_normed : v.projector (normed z) = v.projector z := by
  obtain ⟨r, hr, he⟩ := Bichar.exists_rescale z
  rw [he]
  funext i
  change (Banded.band _ (Bichar.wav _ (r • z.2)) i)ᴴ = _
  rw [Bichar.wav_smul _ _ hr.le, Banded.band, proj0_smul _ hr.ne',
    proj1_smul _ hr.ne', proj2_smul _ hr.ne']
  rfl

namespace Valid
open SmoothBranching.Extensions

variable (h : v.Valid)
include h

lemma there (n i) :
    (Banded.there v.u (v.time n) z i)ᴴ = v.projector z i := by
  have he := h.periodic.int_mul n 0
  rw [zero_add] at he
  rw [Banded.there, Bichar.cov, Function.comp_apply, Ground.uncurry_tx, time, he]
  rfl

lemma sliced (hz : z ∈ v.hull) : Sliced (decode (v.u 0 z.1)) := by
  rw [← Ground.uncurry_tx v.u 0]
  exact (h.zephyr.reg _ (by simpa using center hz)).sliced

lemma split (hz : z ∈ v.hull) : Splits (v.projector z) := by
  have hg := (sliced_decode _).mp (h.sliced hz)
  refine band_splits hg (Bichar.wav_spec (h.sliced hz) (nz hz)).ne ?_
  rw [decode, Bichar.wav_scale (Real.exp_pos _)]
  exact (Bichar.wav_spec hg (nz hz)).null

lemma projector_cd (hz : z ∈ v.hull) (i) :
    ContDiffAt ℝ 1 (fun y => v.projector y i) z := by
  have hu : ContDiffAt ℝ 1 (fun y : Ph => v.u 0 y.1) z := by
    simp only [← Ground.uncurry_tx v.u 0]
    exact ((h.smooth (tx 0 z.1) (by simpa using center hz)).of_le (show 1 ≤ _ by decide)).comp z
      (contDiffAt_const.tx contDiffAt_fst)
  have hs := h.sliced hz
  have hw : ContDiffAt ℝ 1 (fun y : Ph => Bichar.wav (decode (v.u 0 y.1)) y.2) z :=
    ContDiffAt.comp (f := fun y : Ph => (decode (v.u 0 y.1), y.2)) (g := fun d => Bichar.wav d.1 d.2) z (Bichar.cd_wav hs (nz hz)) ((decode_cd hu).prodMk contDiffAt_snd)
  unfold projector
  exact band_cd (u := fun y => v.u 0 y.1) (ζ := fun y => Bichar.wav (decode (v.u 0 y.1)) y.2) hu hw
    ((sliced_decode _).mp hs) (Bichar.wav_spec hs (nz hz)).ne i

lemma price_dual (hz : z.2 ≠ 0) (j n) :
    v.price j n z = (rayAmp v.p (v.l j) (v.time n) (v.seat n z) 0)ᴴ :=
  h.ham.amp_dual (h.path j) (mem_univ _) hz (mem_univ _)

lemma price_step (hz : z.2 ≠ 0) (j n m) :
    v.price j (n+m) z = v.price j n (v.step m z) * v.price j m z := by
  rw [step, h.price_normed (h.seat_ne hz _), h.price_add hz]

end Valid

lemma l_shift (j d t) :
    v.l (d+j) t = sobShift d (v.p t) (v.l j t) :=
  WC.rate_add ..

namespace Valid

variable (h : v.Valid)
include h

lemma price_shift (hz : z.2 ≠ 0) (j n) :
    v.price j n z =
      (freqRad (j-1/2) z / freqRad (j-1/2) (v.seat n z)) • v.price (1/2) n z := by
  have eq := h.ham.amp_shift (h.path (1/2)) (mem_univ (v.time n)) (h.seat_ne hz n)
    (mem_univ 0) (j-1/2)
  rw [show ray v.p (v.time n) (v.seat n z) 0 = z from
      (h.ham.ray_ray (mem_univ _) hz (mem_univ _) (mem_univ _)).trans (ray_self ..),
    ← funext (l_shift _ _), sub_add_cancel] at eq
  rw [h.price_dual hz, h.price_dual hz, eq, Matrix.conjTranspose_smul, star_trivial]

variable [TurnAPI]

lemma sharp {C} (hb : Banded disk v.u v.w 1 C) (hz : z ∈ v.hull) (n) :
    Banded.Sharp 1 C (-v.time n)
      (fun i => (v.projector (v.step n z) i)ᴴ)
      (fun i => (v.projector z i)ᴴ)
      (v.price (1/2) n z)ᴴ := by
  have ht := h.through hz (v.time n)
  have hr := hb (v.time n) (v.seat n z) 0 (by rw [seat, h.cast_ray ht]; exact ht.rev)
  have he : ray (He.ham v.w) (v.time n) (v.seat n z) 0 = z :=
    (h.ham.ray_ray (mem_univ _) (nz hz) (mem_univ _) (mem_univ _)).trans (ray_self ..)
  rw [he, zero_sub] at hr
  rw [step, projector_normed, h.price_dual (nz hz), Matrix.conjTranspose_conjTranspose]
  suffices ∀ n z, (fun i => (v.projector z i)ᴴ) = Banded.there v.u (v.time n) z by
    rw [this n, this 0, time_zero]
    exact hr
  intro n z
  funext i
  rw [← h.there n, Matrix.conjTranspose_conjTranspose]

lemma lower (hz : z ∈ v.hull) (j n) :
    Lower (v.projector z) (v.projector (v.step n z)) (v.price j n z) := by
  rw [h.price_shift (nz hz)]
  apply Lower.scale
  obtain ⟨_, -, hb⟩ := h.banded
  intro i j hij
  exact Matrix.conjTranspose_injective (by simpa only [Matrix.conjTranspose_mul, mul_assoc,
    Matrix.conjTranspose_zero] using (h.sharp hb hz n).triangle _ _ hij)

variable {q : ℝ}

lemma loop_hull (hz : Loop v.P v.g z q) : z ∈ v.hull :=
  h.to_hull (by rw [← hz.fixed]; exact (hz.through v.P).lives.rad_pRay) hz.through

lemma loop_step (hz : Loop v.P v.g z q) (n) : v.step n z = z := by
  have hu := h.loop_hull hz
  have h1 : v.step 1 z = z := by
    rw [step, seat, time_one, h.cast_ray (hz.through _)]
    exact hz.fixed
  induction n using Int.induction_on with
  | zero => exact step_zero hu.1
  | succ n ih => rw [h.step_add (nz hu), h1, ih]
  | pred n ih => nth_rw 1 [← h1]; rw [← h.step_add (nz hu), sub_add_cancel, ih]

lemma loop_price (hz : Loop v.P v.g z q) (j n m) :
    v.price j (n+m) z = v.price j n z * v.price j m z := by
  rw [h.price_step (nz (h.loop_hull hz)), h.loop_step hz]

lemma loop_pow (hz : Loop v.P v.g z q) (j k) (n : ℕ) :
    v.price j k z ^ n = v.price j (n*k) z := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, price_zero]
  | succ n ih => rw [pow_succ, ih, ← h.loop_price hz, Nat.cast_succ, add_mul, one_mul]

lemma half_band (hz : Loop v.P v.g z q) :
    Band v.P 1 (v.projector z) (v.price (1/2) 1 z) (v.price (1/2) (-1) z) := by
  have hu := h.loop_hull hz
  obtain ⟨C, hC, hb⟩ := h.banded
  have hs n := h.sharp hb hu n
  simp only [h.loop_step hz] at hs
  have hl n := h.lower hu (1/2) n
  simp only [h.loop_step hz] at hl
  have ht (n : ℕ) : 0 ≤ -(v.time (-n)) := by
    rw [time_neg, neg_neg, time, Int.cast_natCast]
    exact mul_nonneg (Nat.cast_nonneg _) h.P_pos.le
  constructor
  · refine ⟨C, fun n => ?_⟩
    rw [h.loop_pow hz, mul_neg_one]
    simpa [time] using (hs _).total (ht n)
  · intro i hi
    refine (hl _).diag_growth (h.split hu) ⟨C, fun n => ?_⟩
    rw [h.loop_pow hz, mul_neg_one, ← Matrix.norm_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← mul_assoc]
    refine ((hs _).decay i hi (ht n)).trans ?_
    rw [time_neg, neg_neg, time, Int.cast_natCast, ← mul_assoc]
    have := h.P_pos
    gcongr
    norm_num
  · refine (hl _).diag_growth (h.split hu) ⟨C, fun n => ?_⟩
    rw [h.loop_pow hz, mul_one, ← Matrix.norm_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← mul_assoc]
    simpa [time] using (hs n).screen

lemma price_rev (hz : Loop v.P v.g z q) (j) :
    v.price j 1 z * v.price j (-1) z = 1 := by rw [← h.loop_price hz, add_neg_cancel, price_zero]

lemma band (hz : Loop v.P v.g z q) (j) :
    Band v.P (halfRate j q) (v.projector z) (v.price j 1 z) (v.price j (-1) z) := by
  let r := -((j-1/2)*q)
  have hr : v.price j 1 z = Real.exp (-r*v.P) • v.price (1/2) 1 z := by
    rw [h.price_shift (nz (h.loop_hull hz)), freqRad, freqRad,
      ← Real.div_rpow (rad_nonneg _) (rad_nonneg _), seat, time_one,
      h.cast_ray (hz.through _), ← Bichar.mult, hz.mult, ← Real.exp_mul,
      show v.P*q*(j-1/2) = -r*v.P by unfold r; ring]
  have he : v.price j (-1) z = Real.exp (r*v.P) • v.price (1/2) (-1) z := by
    refine (left_inv_eq_right_inv ?_ (h.price_rev hz _)).symm
    rw [hr, smul_mul_assoc, mul_smul_comm, ← h.loop_price hz, neg_add_cancel, price_zero,
      smul_smul, ← Real.exp_add, neg_mul r, add_neg_cancel, Real.exp_zero, one_smul]
  rw [hr, he]
  exact (h.half_band hz).scale r

lemma power_growth (hz : Loop v.P v.g z q) (j) :
    Growth v.P (halfRate j q) (rayAmp v.p (v.l j) 0 z v.P) := by
  have hn := nz (h.loop_hull hz)
  have hd := h.ham.amp_dual (h.path j) (mem_univ (v.time 1))
    (h.seat_ne hn 1) (mem_univ 0)
  rw [show ray v.p (v.time 1) (v.seat 1 z) 0 = z from
    (h.ham.ray_ray (mem_univ _) hn (mem_univ _) (mem_univ _)).trans (ray_self ..)] at hd
  have eq : (rayAmp v.p (v.l j) 0 z v.P)ᴴ = v.price j (-1) z := by
    rw [← time_one, ← hd]
    change rayAmp v.p (v.ld j) _ _ _ = _
    have e := shift_amp h.ham (h.pp 1) (h.pathd j) (h.pld j 1) (h.seat_ne hn 1) 0 (v.time (-1))
    rw [time_neg, zero_add, neg_add_cancel, ← time_neg] at e
    rw [e]
    calc
      _ = v.price j (-1) (v.step 1 z) := (h.price_normed (h.seat_ne hn _) ..).symm
      _ = _ := by rw [h.loop_step hz]
  simpa only [← eq, Matrix.conjTranspose_conjTranspose] using (h.band hz j).full.conjTranspose

/-! ### Hyperbolicity for rough levels -/

def flag (h : v.Valid) (j : ℝ) : FlagCocycle J v.hull where
  f n z := ⟨_, h.step_hull z.2 n⟩
  a n z := v.price j n z
  p z := v.projector z
  cf _ := Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun z =>
    ((Bichar.cd_normed (n := 1) (h.seat_ne (nz z.2) _)).continuousAt.comp
      (h.seat_cd (nz z.2) _).continuousAt).comp continuous_subtype_val.continuousAt) _
  ca _ := continuous_iff_continuousAt.mpr fun z =>
    ((h.price_class ..).cd (nz z.2)).continuousAt.comp continuous_subtype_val.continuousAt
  cp i := continuous_iff_continuousAt.mpr fun z =>
    (h.projector_cd z.2 i).continuousAt.comp continuous_subtype_val.continuousAt
  f_zero z := Subtype.ext (step_zero z.2.1)
  f_add _ _ z := Subtype.ext (h.step_add (nz z.2) ..)
  a_zero _ := price_zero _
  a_add _ _ z := h.price_step (nz z.2) ..
  split z := h.split z.2
  lower n z := h.lower z.2 j n

end Valid

def rough (v : Venue) := Icc (1/2) (v.S - 29/100)

namespace Valid

variable [TurnAPI] (h : v.Valid) {j : ℝ}
include h

lemma hyperbolic (hj : j ∈ v.rough) : (h.flag j).Hyperbolic := by
  have := isCompact_iff_compactSpace.mp h.compact
  apply FlagCocycle.hyperbolic
  intro x
  obtain ⟨y,hy,ht⟩ := h.laws.trapped x (fun t _ =>
    (h.through x.2 t).mono (preimage_mono interior_subset))
  obtain ⟨q,hq,hl⟩ : ∃ q, (q = 0 ∨ q ∈ poleQ v.κ) ∧ Loop v.P v.g y q := by
    rcases hy with rfl | rfl | hk
    · exact ⟨_, .inr v.a.kappa_q, h.laws.source_loop⟩
    · exact ⟨_, .inr h.good.sink_q, h.laws.sink_loop⟩
    · exact ⟨_, .inl rfl, h.laws.bridge_loop _ hk⟩
  let z : v.hull := ⟨_, h.loop_hull hl⟩
  have hf n : (h.flag j).f n z = z := Subtype.ext (h.loop_step hl n)
  refine ⟨z, ?_, hf, (h.flag j).fixed_decay h.P_pos hf (h.range.rough hj hq) (h.band hl j)⟩
  apply tendsto_subtype_rng.mpr
  refine ht.congr (fun n => ?_)
  change _ = v.step n x
  rw [step, seat, h.cast_ray (h.through x.2 _), time, Int.cast_natCast]
  rfl

lemma growth (hj : j ∈ v.rough) (hz : Trapped v.P v.p (inflate disk) z)
    {u : J → ℂ} (hu : u ≠ 0) (L : ℝ) :
    ∃ n, L * (Int.natAbs n + 2 : ℝ) < ‖v.price j n z *ᵥ u‖ := by
  obtain ⟨y,hy,he,-⟩ := h.lift hz
  obtain ⟨n,hn⟩ := (h.hyperbolic hj).growth ⟨y,hy⟩ hu L
  exact ⟨n, by rw [(He.descends_hclass (h.price_class ..)).eq (nz hy) he]; exact hn⟩

local notation "H" => HClass 120000 0

variable {m : Ph → ℝ}

def escape (h : v.Valid) (hj : j ∈ v.rough) (hm : H m) (hn : ∀ z, 0 ≤ m z)
    (hk : ∀ z, z.2 ≠ 0 → m z = 0 → sky z ∈ inflate disk) :
    Escape J Ph where
  K := He.reps 0 1
  f := v.seat
  a := v.price j
  mask := m
  compact := He.compact_reps ..
  f_zero _ := seat_zero
  a_zero _ := price_zero j
  f_add hz := h.seat_add (He.nz_reps zero_lt_one hz)
  a_add hz := h.price_add (He.nz_reps zero_lt_one hz) j
  ca n _ hz :=
    ((h.price_class j n).cd (He.nz_reps zero_lt_one hz)).continuousAt.continuousWithinAt
  cm n _ hz :=
    have k := He.nz_reps zero_lt_one hz
    ((hm.cd (h.seat_ne k n)).continuousAt.comp (h.seat_cd k n).continuousAt).continuousWithinAt
  nonneg := hn
  growth hz he _ :=
    have k := He.nz_reps zero_lt_one hz
    h.growth hj (h.trapped k fun n => hk _ (h.seat_ne k n) (he n))

theorem observable (hj : j ∈ v.rough) (hm : H m) (hn : ∀ z, 0 ≤ m z)
    (hk : ∀ z, z.2 ≠ 0 → m z = 0 → sky z ∈ inflate disk) :
    ∃ (c : ℝ) (a : ℝ → Ph → MatJ), HPath univ 120000 0 a ∧
      (∀ t z, z.2 ≠ 0 → hTime a t z +
        (hamApply (v.p t) (a t) z + a t z * v.ld j t z + (v.ld j t z)ᴴ * a t z) = 0) ∧
      ∀ z, z.2 ≠ 0 → ∀ u, qform u (1 - (a 0 z - a v.P z + (c * m z) • 1)) ≤ 0 := by
  let M : Submodule ℝ (Ph → MatJ) :=
    { carrier := {b | H b}
      zero_mem' := HClass.zero
      add_mem' := HClass.add
      smul_mem' := fun r _ h => HClass.const_smul h r }
  let E := h.escape hj hm hn hk
  have hs (c : ℝ) (n) : E.pull n (fun z => (1 + c * E.mask z) • 1) ∈ M := by
    have k : H (fun z => (1 + c * E.mask z) • (1 : MatJ)) := by
      simpa only [add_zero] using! ((HClass.const 1).add (hm.const_smul c)).smul
        (HClass.const (1 : MatJ))
    exact (h.ham.path_cong (h.pathd j) (mem_univ (v.time n)) k).slice (mem_univ 0)
  obtain ⟨c, -, b, hb, k⟩ := E.escape_form M hs
  change H b at hb
  have hp := h.ham.path_cong (h.pathd j) (mem_univ v.P) hb
  refine ⟨c, _, hp, fun _ _ hz =>
    h.ham.cong_eqn (h.pathd j) (mem_univ _) hb (mem_univ _) hz, fun z hz u => ?_⟩
  obtain ⟨y,hy,he⟩ : sky z ∈ sky '' He.reps 0 1 :=
    by rw [He.sky_image_reps _ zero_lt_one]; exact He.live hz
  rw [rayCong_self, ← (He.descends_hclass hm).eq hz he,
    ← (He.descends_hclass hb).eq hz he,
    ← (He.descends_hclass (hp.slice (mem_univ _))).eq hz he,
    ← time_one]
  exact k y hy u

end Valid
end Venue

/-! ### Indicial shift and angular flag cocycle -/

namespace Tube
open SmoothBranching.Stab.Packet.Tube

open SmoothBranching.Geometry

variable {u : Packet.Tube} {a : Axis}

/-- Generator shift at physical indicial transport: minus half divergence. -/
def shift (u : Packet.Tube) (t : ℝ) (x : V 3) := -divergence (u.v t) x / 2

def load (u : Packet.Tube) (a : Axis) (x : Ang) (t : ℝ) :=
  u.shift t (a.h.phase t (a.step x t)).1

def toll (u : Packet.Tube) (a : Axis) (x : Ang) :=
  ∫ t in (0:ℝ)..a.P, u.load a x t

/-- Accumulated shift exponent. -/
def bill (u : Packet.Tube) (a : Axis) (n : ℤ) (x : Ang) :=
  Int.inductionOn' (motive := fun _ => ℝ) n 0 0
    (fun m _ v => v + u.toll a (a.f m x))
    (fun m _ v => v - u.toll a (a.f (m-1) x))

lemma bill_zero (x) : u.bill a 0 x = 0 := Int.inductionOn'_self

lemma bill_plus (n x) : u.bill a (n+1) x = u.bill a n x + u.toll a (a.f n x) := by
  rcases le_or_gt 0 n with hn|hn
  · unfold bill; rw [Int.inductionOn'_add_one hn]
  · obtain ⟨k,rfl⟩ : ∃ k, n = k-1 := ⟨_, (add_sub_cancel_right n 1).symm⟩
    unfold bill
    rw [sub_add_cancel, Int.inductionOn'_sub_one (by omega), sub_add_cancel]

lemma bill_minus (n x) : u.bill a (n-1) x = u.bill a n x - u.toll a (a.f (n-1) x) := by
  rw [eq_sub_iff_add_eq, ← bill_plus, sub_add_cancel]

variable [Sheet.RayAPI]

lemma bill_one (h : a.Good) (x) : u.bill a 1 x = u.toll a x := by
  rw [← zero_add (1 : ℤ), bill_plus, bill_zero, zero_add, h.f_zero]

lemma bill_add (h : a.Good) (n m x) :
    u.bill a (n+m) x = u.bill a n (a.f m x) + u.bill a m x := by
  induction n using Int.induction_on with
  | zero => rw [zero_add,bill_zero,zero_add]
  | succ n ih =>
    rw [add_right_comm, bill_plus, ih, bill_plus, h.laws.f_add, add_right_comm]
  | pred n ih =>
    rw [sub_add_eq_add_sub, bill_minus, ih, bill_minus,
      ← sub_add_eq_add_sub, ← sub_add_eq_add_sub, h.laws.f_add]

namespace Good
open SmoothBranching.Stab.Packet.Tube.Good

variable (h : u.Good a)
include h

omit [Sheet.RayAPI] in
lemma shift : Smooth 100000 u.shift := by
  have hc : ContDiff ℝ 100000 (fun p : ℝ × V 3 => fderiv ℝ (u.v p.1) p.2) :=
    ContDiff.fderiv (f := fun p => u.v p.1)
      (h.smooth_v.cd.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by decide)
  refine ⟨(ContDiff.neg ?_).div_const 2, ?_⟩
  · exact ContDiff.sum fun i _ =>
      contDiff_pi.mp (hc.clm_apply contDiff_const) i
  · intro t x k
    unfold Tube.shift divergence pd
    rw [← fderiv_comp_add_right, show (fun x => u.v t (x+grid k)) = u.v t from
      funext fun x => h.smooth_v.per t x k]

variable (ha : a.Good)
include ha

private def loadFn (u : Packet.Tube) (a : Axis) (p : V 3 × ℝ) :=
  u.shift p.2 (a.h.phase p.2 (a.h.step a.g 0 p.1 p.2)).1

private lemma load_cd (x : Ang) (t) :
    ContDiffAt ℝ 1 (loadFn u a) (x.1,t) := by
  let f := fun p : V 3 × ℝ => (p.2,a.h.step a.g 0 p.1 p.2)
  let g := fun p : V 3 × ℝ => (p.2,(Function.uncurry a.h.phase (f p)).1)
  have hf : ContDiffAt ℝ 1 f (x.1,t) := contDiffAt_snd.prodMk (ha.laws.step_reg x t)
  have hh : ContDiffAt ℝ 1 (Function.uncurry a.h.phase) (f (x.1,t)) :=
    (ha.reg.phase t (a.step x t).2).of_le (by decide)
  have hg : ContDiffAt ℝ 1 g (x.1,t) :=
    contDiffAt_snd.prodMk (hh.comp (f := f) (x.1,t) hf).fst
  exact (h.shift.cd.contDiffAt.of_le (show 1 ≤ _ by decide)).comp (x.1,t) hg

lemma load_cont (x) : Continuous (u.load a x) :=
  continuous_iff_continuousAt.mpr fun t =>
    (h.load_cd ha x t).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

lemma toll_ll : LocallyLipschitz (u.toll a) := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_rad_eq 1).prod (isCompact_uIcc (a := 0) (b := a.P)))
    (f := loadFn u a) (by
      rintro ⟨x,t⟩ hx
      obtain ⟨k,U,hU,H⟩ := (h.load_cd ha ⟨x,hx.1⟩ t).exists_lipschitzOnWith
      exact ⟨k,U,mem_nhdsWithin_of_mem_nhds hU,H⟩)
  apply LipschitzWith.locallyLipschitz (K := K * ‖a.P‖₊)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, toll, toll, ← intervalIntegral.integral_sub
    ((h.load_cont ha x).intervalIntegrable ..) ((h.load_cont ha y).intervalIntegrable ..),
    NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs a.P, mul_right_comm,
    show |a.P| = |a.P-0| by rw [sub_zero]]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  rw [← dist_eq_norm]
  simpa [Prod.dist_eq,Subtype.dist_eq] using!
    hK.dist_le_mul (x := (x.1,t)) (y := (y.1,t))
      ⟨x.2,uIoc_subset_uIcc ht⟩ ⟨y.2,uIoc_subset_uIcc ht⟩

lemma bill_ll (n) : LocallyLipschitz (u.bill a n) := by
  induction n using Int.induction_on with
  | zero =>
    rw [funext bill_zero]
    exact (LipschitzWith.const _).locallyLipschitz
  | succ n ih =>
    rw [funext (bill_plus _)]
    exact ih.add ((h.toll_ll ha).comp (ha.ll_f _))
  | pred n ih =>
    rw [funext (bill_minus _)]
    exact ih.sub ((h.toll_ll ha).comp (ha.ll_f _))

end Good

omit [Sheet.RayAPI] in
lemma toll_eq (x) : u.toll a x = -u.logJac a (fun t => (a.step x t : V 3)) / 2 := by
  unfold toll load shift logJac
  rw [intervalIntegral.integral_div, intervalIntegral.integral_neg]

end Tube

namespace Venue

open SmoothBranching.Geometry

def post (v : Venue) (x : Ang) := v.a.h.phase 0 x

variable {v : Venue} {u : Packet.Tube}

namespace Valid

variable (h : v.Valid)
include h

lemma post_ray (x : Ang) (t) :
    v.a.h.phase t (v.a.step x t) = Bichar.normed (ray v.p 0 (v.post x) t) := by
  rw [show ray v.p 0 (v.post x) t = Bichar.ray v.a.g 0 (v.post x) t from
    (h.good.agree 0 x t x.2).self_of_nhds]
  exact (h.good.pole.valid.invariant 0 x t).symm

lemma post_step (x) (n) :
    v.post (v.a.f n x) = v.step n (v.post x) := by
  have hp : Function.Periodic v.a.h.phase v.a.P :=
    fun s => funext (h.good.pole.periodic.phase_period s)
  rw [post, ← hp.int_mul_eq n]
  exact h.post_ray ..

lemma post_hull (x : Ang) : v.post x ∈ v.hull := by
  refine ⟨h.good.pole.valid.unit .., fun n => ?_⟩
  change rad (v.step n (v.post x)).1 ≤ 0.133
  rw [← h.post_step, post, h.good.pole.valid.rad_phase]
  exact (h.good.inside _ _ (v.a.f n x).2).le

lemma post_N : v.post v.a.N = v.a.source := by rw [post, h.good.coe_N]; rfl
lemma post_S : v.post v.a.S = v.e.sink := by rw [post, h.good.coe_S]; rfl

lemma post_cd (x : Ang) : ContDiffAt ℝ 1 (v.a.h.phase 0) x.1 :=
  ((h.good.reg.phase 0 x.2).of_le (by decide)).comp x.1
    (contDiffAt_const.prodMk contDiffAt_id)

end Valid

def reply (v : Venue) (x : Ang) := v.projector (v.post x)

def entry (v : Venue) (u : Packet.Tube) (ζ : ℂ) (n) (x : Ang) :=
  ζ⁻¹^n • Real.exp (u.bill v.a n x) • v.price v.S n (v.post x)

namespace Valid

variable {ζ : ℂ} (h : v.Valid)
include h

lemma reply_ll (i) : LocallyLipschitz fun x => v.reply x i :=
  Axis.Good.angular (g := fun y => v.projector (v.a.h.phase 0 y) i) <| fun x =>
    (h.projector_cd (h.post_hull x) i).comp x.1 (h.post_cd x)

variable [Sheet.RayAPI]

lemma entry_add (hz : ‖ζ‖ = 1) (n m x) :
    v.entry u ζ (n+m) x = v.entry u ζ n (v.a.f m x) * v.entry u ζ m x := by
  have hn : ζ⁻¹ ≠ 0 := by rw [Ne, inv_eq_zero, ← norm_eq_zero, hz]; exact one_ne_zero
  unfold entry
  rw [Tube.bill_add h.good, Real.exp_add, h.price_step (nz (h.post_hull x)),
    h.post_step, zpow_add₀ hn, smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul]

omit h [Sheet.RayAPI] in
private lemma aux_ll {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (c : ℂ) {f : Ang → ℝ} {g : Ang → E}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => c • Real.exp (f x) • g x) :=
  have hc : ContDiff ℝ 1 (fun p : ℝ × E => c • Real.exp p.1 • p.2) :=
    (contDiff_fst.exp.smul contDiff_snd).const_smul _
  hc.locallyLipschitz.comp (hf.prodMk hg)

lemma entry_ll (hu : u.Good v.a) (ζ) (n) : LocallyLipschitz (v.entry u ζ n) := by
  let g (y) := v.price v.S n (v.a.h.phase 0 y)
  have hd (x : Ang) : ContDiffAt ℝ 1 g x.1 := by
    have hd : ContDiffAt ℝ 1 (v.price v.S n) (v.a.h.phase 0 x.1) :=
      ((h.price_class ..).cd (nz (h.post_hull x))).of_le (by decide)
    exact hd.comp (f := v.a.h.phase 0) x.1 (h.post_cd x)
  have hp : LocallyLipschitz (fun x => v.price v.S n (v.post x)) :=
    Axis.Good.angular hd
  exact aux_ll _ (hu.bill_ll h.good n) hp

variable [TurnAPI]

def roof (h : v.Valid) (hu : u.Good v.a) (hz : ‖ζ‖ = 1) : FlagCocycle J Ang where
  f := v.a.f
  a := v.entry u ζ
  p := v.reply
  cf := h.good.c_f
  ca n := (h.entry_ll hu ζ n).continuous
  cp i := (h.reply_ll i).continuous
  f_zero := h.good.f_zero
  f_add := h.good.laws.f_add
  a_zero x := by simp [entry,Tube.bill_zero,price_zero]
  a_add := h.entry_add hz
  split x := h.split (h.post_hull x)
  lower n x := by
    unfold reply entry
    rw [h.post_step]
    intro i j hij
    rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      h.lower (h.post_hull x) _ _ hij, smul_zero, smul_zero]

variable (hu : u.Good v.a) (hz : ‖ζ‖ = 1)

lemma roof_band {x q} (hl : Loop v.P v.g (v.post x) q)
    (hf : ∀ n, v.a.f n x = x) (f : ℝ → V 3) (he : ∀ t, (v.a.step x t).1 = f t) :
    let F := h.roof hu hz
    Band v.P (indicial v.S q v.a u f) (F.p x) (F.a 1 x) (F.a (-1) x) := by
  change Band _ (halfRate v.S q + u.logJac v.a f / v.a.P / 2) (v.projector (v.post x))
    (v.entry u ζ 1 x) (v.entry u ζ (-1) x)
  let r := u.logJac v.a f / v.a.P / 2
  have b : u.bill v.a 1 x = -r * v.P := by
    rw [Tube.bill_one h.good, Tube.toll_eq, funext he]
    change _ = -(u.logJac v.a f / v.P / 2) * v.P
    field [h.P_pos.ne']
  have c : u.bill v.a (-1) x = r * v.P := by
    have e := Tube.bill_add (u := u) h.good (-1) 1 x
    rw [neg_add_cancel, Tube.bill_zero, hf, b, neg_mul] at e
    exact sub_eq_zero.mp e.symm
  rw [entry, entry, b, c]
  exact ((h.band hl v.S).scale r).phase (by simp [hz]) (by simp [hz])

abbrev north (v : Venue) (u : Packet.Tube) := indicial v.S v.κ v.a u v.a.src

variable [Sheet.PoleAPI]

lemma north_band :
    let F := h.roof hu hz
    Band v.P (north v u) (F.p v.a.N) (F.a 1 v.a.N) (F.a (-1) v.a.N) :=
  h.roof_band hu hz (by rw [h.post_N]; exact h.laws.source_loop) h.good.f_N _ h.good.step_N

lemma roof_hyp : (h.roof hu hz).Hyperbolic := by
  let F := h.roof hu hz
  apply F.hyperbolic
  intro x
  by_cases hx : x = v.a.N
  · subst x
    have hf n : F.f n v.a.N = v.a.N := h.good.f_N n
    exact ⟨v.a.N, tendsto_const_nhds.congr (fun n => (hf n).symm), hf, F.fixed_decay
      h.P_pos hf (h.good.indicial_src hu h.range) (h.north_band hu hz)⟩
  · have hf n : F.f n v.a.S = v.a.S := h.good.f_S n
    exact ⟨v.a.S, h.good.tends_S hx, hf, F.fixed_decay h.P_pos hf (h.good.indicial_sink hu h.range)
      (h.roof_band hu hz (by rw [h.post_S]; exact h.laws.sink_loop) h.good.f_S _ h.good.step_S)⟩

section
omit h [Sheet.RayAPI] [Sheet.PoleAPI] [TurnAPI]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Ang → E}

private lemma ll2 [FiniteDimensional ℝ E]
    (L : E →ₗ[ℝ] E →ₗ[ℝ] E) (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => L (f x) (g x)) :=
  let C : E →L[ℝ] E →L[ℝ] E := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp L)
  ((C.contDiff.comp contDiff_fst).clm_apply contDiff_snd).locallyLipschitz.comp (hf.prodMk hg)

private lemma lmm {A B : Ang → MatJ} (ha : LocallyLipschitz A) (hb : LocallyLipschitz B) :
    LocallyLipschitz (fun x => A x * B x) :=
  ll2 (LinearMap.mul ℝ MatJ) ha hb

private lemma lls (s : ℝ) (hf : LocallyLipschitz f) :
    LocallyLipschitz (fun x => s • f x) :=
  (contDiff_id.const_smul (𝕜 := ℝ) s).locallyLipschitz.comp hf

end

lemma roof_sharp {x} (hx : x ≠ v.a.S) :
    (h.roof hu hz).Sharp (Real.exp (-north v u * v.P)) v.a.N x := by
  let F := h.roof hu hz
  let s := Real.exp (-north v u * v.P)
  obtain ⟨hp,ht⟩ := F.sharp_power h.good.f_N (h.north_band hu hz)
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
    (neg_neg_of_pos (h.good.indicial_src hu h.range).1) h.P_pos),
    hp, ht, h.good.tends_N hx, ?_⟩
  have hp : LocallyLipschitz (F.past s) := lls _ (h.entry_ll hu ζ (-1))
  have hd : LocallyLipschitz (F.d 1 1) :=
    lmm (lmm ((h.reply_ll 1).comp (h.good.ll_f 1)) (h.entry_ll hu ζ 1)) (h.reply_ll 1)
  have ht : LocallyLipschitz (F.tt s) := lls _ (hd.comp (h.good.ll_f (-1)))
  obtain ⟨g,hg,he⟩ := h.good.errors hx (hp.prodMk ht)
  exact ⟨g,hg,he.mono fun _ hy n => max_le_iff.mp (hy n)⟩

end Valid

/-- Physical model lower term at phase. -/
def key (v : Venue) (u : Packet.Tube) (t : ℝ) (z : Ph) :=
  v.ld v.S t z + u.shift t z.1 • 1

structure Beam (v : Venue) (u : Packet.Tube) (L : ℝ → V 3 → MatJ) : Prop where
  smooth : Smooth 100000 L
  value (t x b) : rad x = 1 → |b| ≤ u.ε →
    L t (v.a.loc t x b) = v.key u t (v.a.h.phase t x)

namespace Valid
open SmoothBranching.Micro.Extensions

variable (h : v.Valid) (hu : u.Good v.a)
include h hu

lemma beam : ∃ L, v.Beam u L := by
  have c (t) (x) (hx : rad x = 1) :
      ContDiffAt ℝ 100000 (fun p : ℝ × V 3 => v.key u p.1 (v.a.h.phase p.1 p.2)) (t,x) := by
    have hc := (h.good.reg.phase t hx).of_le (show 100000 ≤ _ by decide)
    have hn : (v.a.h.phase t x).2 ≠ 0 := h.good.pole.valid.p_ne t x
    have hd := ((h.pathd v.S).cd (mem_univ t) hn).of_le (show 100000 ≤ _ by decide)
    exact (hd.comp (t,x) (f := fun p => (p.1,v.a.h.phase p.1 p.2))
      (contDiffAt_fst.prodMk hc)).add <|
        ((hu.shift.cd.contDiffAt.comp (t,x) (contDiffAt_fst.prodMk hc.fst)).smul contDiffAt_const)
  obtain ⟨L,s,b⟩ := hu.extend 100000 (by decide) (fun t x => v.key u t (v.a.h.phase t x)) c
  exact ⟨L,s,b⟩

variable {ζ : ℂ} (hz : ‖ζ‖ = 1) [Sheet.RayAPI] [TurnAPI]
variable {L : ℝ → V 3 → MatJ}

lemma matched (hb : v.Beam u L) : Match v.a u (h.roof hu hz) L ζ := by
  have hb0 (t) (x : Ang) : L t (v.a.h.phase t x).1 = v.key u t (v.a.h.phase t x) := by
    rw [← hb.value t _ 0 x.2 (by simpa using hu.pos.le), Axis.loc_zero]
  refine ⟨rfl,hz,fun t x b hx hk =>
    (hb.value _ _ _ hx hk).trans (hb0 t ⟨x,hx⟩).symm, fun x y => ?_⟩
  let q := ray v.p 0 (v.post x)
  let a t := v.ld v.S t (q t)
  have hn := nz (h.post_hull x)
  have ca : Continuous a :=
    continuousOn_univ.mp (h.ham.cont_along (h.pathd _) (mem_univ _) hn)
  have cr := hu.load_cont h.good x
  let b t := a t + u.load v.a x t • 1
  have cb : Continuous b := ca.add (cr.smul continuous_const)
  have eq t : L t (v.a.h.phase t (v.a.step x t)).1 = b t := by
    rw [hb0]
    unfold key b Tube.load a q
    rw [h.post_ray x t]
    obtain ⟨r,hr,he⟩ := Bichar.exists_rescale (q t)
    change Bichar.normed (ray v.p 0 (v.post x) t) = dilPhase r _ at he
    rw [he, (h.pathd _).dil (mem_univ _) (h.ham.ray_ne (mem_univ _) hn (mem_univ _)) hr,
      Real.rpow_zero, one_smul]
  refine ⟨fun t => ampAlong b 0 t *ᵥ (ζ⁻¹ • y), ?_, ?_, ?_⟩
  · dsimp only
    rw [ampAlong_self, Matrix.one_mulVec, smul_inv_smul₀ (by rw [Ne, ← norm_eq_zero, hz]; exact one_ne_zero)]
  · change ampAlong b 0 v.P *ᵥ _ = v.entry u ζ 1 x *ᵥ y
    unfold b
    rw [ampScale ca cr, entry, zpow_one, Matrix.mulVec_smul, Matrix.smul_mulVec ζ⁻¹,
      price, time_one, Tube.bill_one h.good]
    rfl
  · intro t
    rw [eq]
    simpa only [Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec] using
      (ampDeriv cb 0 t).cmat_vec (hasDerivAt_const t (ζ⁻¹ • y))

end Valid
end Venue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet

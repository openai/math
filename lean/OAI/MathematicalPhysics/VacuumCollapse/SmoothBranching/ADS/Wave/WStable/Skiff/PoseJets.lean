module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan.Fan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFRibbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude

/-!
# The symmetry generators on transverse profiles

In the reflecting proof we need motions of polarized axial
packets, falling both in the vertical sector (odd in latitude)
and in the horizontal one. In each of these, there are motions
that stay in the same axial Fourier mode, and motions with
angular momentum ±1. We work on *individual* sidebands
and specify helicity zero (the other determined by parity).

Exact action in the transverse coordinates of `Fan.wrap`
is given by `sprit` (see `go_wrap`). Here we track the
differential operators through screen coordinates, taking
care that the reconstructed field has no bandwidth loss.
See ADS (e.g. §H, stability calculations). We also
record the exact action of an even axial potential.

We estimate the action after peeling off a multiple of
the frequency (`rim`). For centered horizontal boosts
the remainder is price 0; also estimates of first differences
in frequency. For vertical motions we spell out a better
approximation: the leading statistics on the transverse
plane are just displacement operators (`shiftOp`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack Mem WGeo Fan Ward
open scoped ComplexConjugate

open scoped ZoomCalc.FPrice ZoomCalc.KRing

class JetKit : Prop where
  [toApprentice : Ward.Apprentice]
  [toKinematics : Kinematics]
  [toRibbonTheory : RibbonTheory]

theorem JetKit.provider
    [Ward.Apprentice] [Kinematics] [RibbonTheory] : JetKit := .mk
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Skiff.JetKit.provider

open JetKit in
attribute [scoped instance]
  toApprentice toKinematics toRibbonTheory

-- Most lemmas below work with the same ambient toolkit (internal).

set_option linter.unusedSectionVars false
variable [JetKit]

/-! ## The seven motions on an axial slot

Vertical boost taken at absolute origin, horizontal boost centered.
Dilation is also centered.
-/

inductive Gen
  | time
  | dilation
  | z
  | boost
  | x (s : Bool)
  | heel (s : Bool)
  | tilt (s : Bool)

def Gen.twin : Gen → Gen
  | .x s => .x !s
  | .heel s => .heel !s
  | .tilt s => .tilt !s
  | g => g

def Gen.change (b : Bool) : Gen → Bool
  | .z | .boost | .tilt _ => !b
  | _ => b

variable [Request] [Design] [Block]
def liftZ : Oar := ![0, 0, 1]

def circ (s : Bool) : Oar :=
  ![((K.sqrt 2)⁻¹ : K), KC.I * shade s * ↑((K.sqrt 2)⁻¹), 0]

def Gen.step : Gen → K
  | .x s | .heel s | .tilt s => shade s
  | _ => 0

def Gen.go (t : K) : Gen → Rad → Rad
  | .time => aft
  | .dilation => dilate - t • aft
  | .z => zed liftZ
  | .boost => roc liftZ
  | .x s => zed (circ s)
  | .heel s => Ward.heel (circ s) t
  | .tilt s => rot (circ s)

@[simp] theorem shade_not (s) : shade (!s) = -shade s := by cases s <;> simp [shade]

@[simp] theorem Gen.twin_step (g : Gen) : g.twin.step = -g.step := by
  cases g <;> simp [twin, step]

@[simp] theorem Gen.twin_change (g : Gen) (b : Bool) : g.twin.change b = g.change b := by
  cases g <;> rfl

lemma star_liftZ : star liftZ = liftZ := by ext1 i; fin_cases i <;> simp [liftZ]

lemma star_circ (s) : star (circ s) = circ (!s) := by
  ext1 i; fin_cases i <;> simp [circ]

lemma Gen.tube {p} {s} (hs : RowGood p s) {u} (hu : Tube p s u) (t : K) (g : Gen) :
    Tube p s (g.go t u) := by
  cases g
  · exact tube_aft hs hu
  · exact Tube.locus.sub (tube_dilate hs hu) (Tube.locus.smulK (tube_aft hs hu) _)
  · exact tube_zed hs hu _
  · exact tube_roc hs hu _
  · exact tube_zed hs hu _
  · exact tube_heel hs hu _ _
  · exact tube_rot hs hu _

/-! ## The local symbol

Use radial / tangential / vertical components on the sky at
longitude ψ + φ. A, R and S refer to tilt axes vertical, radial
and tangential. Table already incorporates the stamp change.
-/

structure Jet where
  t : K
  φ : K
  z : K
  h : K
  V : KC
  E : KC
  D : KC
  A : KC
  R : KC
  S : KC

def ringlet (s : Bool) (φ : K) : KC :=
  ↑((K.sqrt 2)⁻¹) * KC.phase (shade s * φ)

namespace Jet

variable (j : Jet)

def vert : KC := -KC.I * j.z * j.E

def radial : KC := j.h * (j.V - j.D) + j.z * j.S

def tangential : KC := -↑j.z * j.R + j.h * j.A

def act : Gen → KC
  | .time => KC.I * j.E
  | .dilation => j.D
  | .z => j.vert
  | .boost => j.z * (j.V - j.D) - j.h * j.S + j.t * j.vert
  | .x s => ringlet s j.φ * (-KC.I * j.h * j.E)
  | .heel s => ringlet s j.φ * (j.radial + KC.I * shade s * j.tangential)
  | .tilt s => ringlet s j.φ * (j.R + KC.I * shade s * j.S)

/-- Switching helicity and latitude parity. -/
def reflect (c : KC) : Jet :=
  ⟨j.t, j.φ, -j.z, j.h, c*j.V, c*j.E, c*j.D, c*j.A, -c*j.R, -c*j.S⟩

theorem act_reflect (b : Bool) (g : Gen) :
    (j.reflect (shade b)).act g = ↑(shade (g.change b)) * j.act g := by
  cases g <;>
    simp only [Gen.change, shade_not, act, vert, radial, tangential, reflect, KC.ofK_neg] <;>
    ring

/-! Verification of the table from elementary readings by a
packet functional. -/

def cosine (ψ : K) : KC := K.cos (ψ+j.φ)
def sine (ψ : K) : KC := K.sin (ψ+j.φ)

def rPart (ψ : K) (b : Oar) : KC := j.cosine ψ * b 0 + j.sine ψ * b 1

def dPart (ψ : K) (b : Oar) : KC := j.cosine ψ * b 1 - j.sine ψ * b 0

structure Read (j : Jet) (ψ : K) (n : KS2) (F : Rad →ₗ[KC] KC) (u : Rad) (c : KC) : Prop where
  soft : SoftZ u
  view : (fun i => (n.1 i : KC)) = ![j.h * j.cosine ψ, j.h * j.sine ψ, j.z]
  value : F u = c * j.V
  dens (f : KS2 → KC) : F (mADens f u) = f n * (c * j.E)
  dil : F (dilate u) = c * (j.D + j.t * (KC.I * j.E))
  ang (a : Space) :
    F (tilt a u) = c * (j.rPart ψ (fun i => a i) * j.R +
      j.dPart ψ (fun i => a i) * j.S + a 2 * j.A)
  sky (f : KS2 → KC) (w : Rad)
    (hw : w = u - dilate u ∨ ∃ a, w = tilt a u) :
    F (skyMul f w) = f n * F w

theorem sine_cosine (ψ) : j.sine ψ ^ 2 + j.cosine ψ ^ 2 = 1 := by
  rw [sine, cosine, ← KC.ofK_pow, ← KC.ofK_pow, ← KC.ofK_add, K.sin_sq_add_cos_sq, KC.ofK_one]

theorem rPart_circ (ψ s) :
    j.rPart ψ (circ s) = KC.phase (ψ*shade s) * ringlet s j.φ := by
  have a : j.cosine ψ + j.sine ψ * KC.I * shade s = KC.phase (shade s * (ψ+j.φ)) := by
    cases s <;> apply KC.ext <;>
      simp [shade, cosine, sine, KC.phase_re, KC.phase_im, -neg_add_rev, K.cos_neg, K.sin_neg]
  rw [mul_add, KC.phase_add, mul_comm (shade s) ψ] at a
  simp only [rPart, circ, Matrix.cons_val_zero, Matrix.cons_val_one, ringlet]
  linear_combination (↑((K.sqrt 2)⁻¹) : KC) * a

theorem dPart_circ (ψ s) :
    j.dPart ψ (circ s) = KC.phase (ψ*shade s) * ringlet s j.φ * KC.I * shade s := by
  rw [← rPart_circ]
  cases s <;> simp [dPart, rPart, shade, circ] <;> kring

namespace Read

variable {j} {ψ : K} {n : KS2} {F : Rad →ₗ[KC] KC} {u : Rad} {c : KC}
variable (h : j.Read ψ n F u c)

include h

theorem flag_eq (b) :
    flag b n = j.h * j.rPart ψ b + j.z * b 2 := by
  simp [flag, Fin.sum_univ_three, congrFun h.view, rPart]
  ring

theorem zed_eq (b) :
    F (zed b u) = -KC.I * ((j.h * j.rPart ψ b + j.z * b 2) * (c*j.E)) := by
  rw [zed, map_smul, h.dens, smul_eq_mul, h.flag_eq]

theorem rot_sum (b) :
    (∑ i, b i * F (tilt (ei i) u)) =
      c * (j.rPart ψ b * j.R + j.dPart ψ b * j.S + b 2 * j.A) := by
  simp [h.ang, Fin.sum_univ_three, rPart, dPart, ei, Pi.single_apply]
  ring

theorem rot_eq (b) :
    F (rot b u) = c * (j.rPart ψ b * j.R + j.dPart ψ b * j.S + b 2 * j.A) := by
  simp only [rot, map_sum, map_smul, smul_eq_mul, h.rot_sum]

theorem sail_eq (b) :
    j.rPart ψ (fun i => sail b i n) = -↑j.z * j.dPart ψ b ∧
    j.dPart ψ (fun i => sail b i n) = j.z * j.rPart ψ b - j.h * b 2 ∧
    sail b 2 n = j.h * j.dPart ψ b := by
  simp [sail, rPart, dPart, Fin.sum_univ_three, cross3, ei, Pi.single_apply, congrFun h.view]
  refine ⟨by ring, ?_, by ring⟩
  linear_combination -↑j.h * b 2 * j.sine_cosine ψ

theorem heel_eq (b) :
    F (heel b j.t u) = c * (j.rPart ψ b * j.radial + j.dPart ψ b * j.tangential +
      b 2 * (j.z * (j.V - j.D) - j.h * j.S)) := by
  rw [heel_apply, roc_eq b h.soft, map_sub, map_add, F.map_smul_of_tower, h.zed_eq,
    h.sky _ _ (.inl rfl), h.flag_eq, map_sub, h.dil, h.value, map_sum]
  simp only [h.sky _ _ (.inr ⟨_, rfl⟩)]
  rw [h.rot_sum (fun i => sail b i n), (h.sail_eq b).1, (h.sail_eq b).2.1,
    (h.sail_eq b).2.2, radial, tangential, KC.smul_def]
  ring

theorem aft_eq :
    F (aft u) = KC.I * (c*j.E) := by
  rw [aft, map_smul, h.dens, Pi.one_apply, one_mul, smul_eq_mul]

theorem formula (g : Gen) :
    F (g.go j.t u) = KC.phase (ψ*g.step) * (c * j.act g) := by
  cases g <;> simp only [Gen.go, Gen.step, act, mul_zero, KC.phase_zero, one_mul]
  · rw [h.aft_eq]; ring
  · rw [Pi.sub_apply, Pi.smul_apply, map_sub, F.map_smul_of_tower, h.dil, h.aft_eq, KC.smul_def]
    ring
  · rw [h.zed_eq]
    simp [rPart, liftZ, vert]; ring
  · rw [show roc liftZ u = heel liftZ j.t u + j.t • zed liftZ u by
      rw [heel_apply, sub_add_cancel], map_add, F.map_smul_of_tower, h.heel_eq, h.zed_eq]
    simp [rPart, dPart, liftZ, vert, KC.smul_def]
    ring

  · rw [h.zed_eq, rPart_circ]; simp [circ]; ring
  · rw [h.heel_eq, rPart_circ, dPart_circ]; simp [circ]; ring
  · rw [h.rot_eq, rPart_circ, dPart_circ]; simp [circ]; ring

end Read
end Jet

abbrev Screen := Y → KC
abbrev east : Y := arr2 1 0
abbrev north : Y := arr2 0 1

/-! ### Flipping latitude -/

def flipY : Y →ₗ[K] Y where
  toFun := yflip
  map_add' y z := by ext i; fin_cases i <;> simp [yflip, add_comm]
  map_smul' c y := by ext i; fin_cases i <;> simp [yflip]

@[simp] theorem flip2 (y) : yflip (yflip y) = y := by ext i; fin_cases i <;> simp [yflip]

theorem flip_price {p : ℝ} {y : Y} (hy : Price p y) : Price p (yflip y) := by
  intro i
  fin_cases i
  · exact hy.apply 0
  · exact (hy.apply 1).neg

theorem flip_band {p q : ℝ} {u : Screen} (hu : PhaseBand p q u) : PhaseBand p q (u ∘ yflip) :=
  hu.precomp flipY (fun y h => by simpa using flip_price (y := yflip y) h) (fun _ => flip_price)

theorem flip_dif {u : Screen} (y) (hu : HolAt u (yflip y)) (v) :
    difZ (u ∘ yflip) y v = difZ u (yflip y) (yflip v) := by
  have hy : HolAt yflip y := HolAt.id.linear flipY
  have e : difZ yflip y v = flipY (difZ (fun x => x) y v) := HolAt.id.difZ_linear flipY v
  rw [Function.comp_def, hu.difZ_comp hy, e, difZ_id]; rfl

@[simp] theorem flip_east : yflip east = east := by simp [east, yflip]
@[simp] theorem flip_north : yflip north = -north := by ext i; fin_cases i <;> simp [north, yflip]
@[simp] theorem flip_0 (y) : yflip y 0 = y 0 := rfl
@[simp] theorem flip_1 (y) : yflip y 1 = -y 1 := rfl

/-! ## Symbol at the transverse coordinate -/

def zLat (y : Y) : K := plume * y 1

def spanLat (y : Y) : K := K.sqrt (1 - (zLat y)^2)

variable [Book] [Loom] [Prime]

def radius (i : Side) : K := |Pose.beta i|

def azim (i : Side) (y : Y) : K := -((Fan.line i).σ * plume * y 0)

def qShift (i : Side) (y : Y) : K := -(radius i * plume * y 0)

def energy (i : Side) (k : K) (u : Screen) (y : Y) : KC :=
  ↑((Pose.beta i)⁻¹) * freq i k * u y +
  -KC.I * ↑((radius i * plume)⁻¹) * difZ u y east

def clock (i : Side) (k : K) (u : Screen) (y : Y) : KC :=
  KC.I * qShift i y * energy i k u y - u y / 2

def jet (i : Side) (k : K) (j : Fin 2) (u : Screen) (y : Y) : Jet where
  t := (Fan.line i).τ
  φ := azim i y
  z := zLat y
  h := spanLat y
  V := u y
  E := energy i k u y
  D := clock i k u y
  A := -KC.I * freq i k * u y
  R := KC.I * ↑((spanLat y)⁻¹) * (↑(zLat y) * freq i k + winding j / 2) * u y
  S := spanLat y * ↑(plume⁻¹) * difZ u y north

def sprit (i : Side) (k : K) (g : Gen) (u : Screen) : Screen :=
  fun y => (jet i k 0 u y).act g

/-- Put in the second helicity. -/
def pairHel (b : Bool) (u : Screen) : Fin 2 → Screen :=
  ![u, shade b • (u ∘ yflip)]

variable {u : Screen}

theorem band_pairHel {p : ℝ} (hu : Band p u) (b : Bool) (j : Fin 2) :
    Band p (pairHel b u j) := by
  fin_cases j
  · exact hu
  · exact (flip_band hu).const_smul (shade b)

theorem dif_smulK (hu : Band 0 u) (c : K) (y v) :
    difZ (c • u) y v = ↑c * difZ u y v :=
  ((hu.holAt _).difZ_const_smul ..).trans (KC.smul_def ..)

theorem jet_reflect (hu : Band 0 u) (i k b y) :
    jet i k 1 (pairHel b u 1) y = (jet i k 0 u (yflip y)).reflect (shade b) := by
  have hz : zLat (yflip y) = -zLat y := by simp [zLat]
  have hs : spanLat (yflip y) = spanLat y := by rw [spanLat, hz, neg_sq]; rfl
  change jet _ _ _ (shade b • (u ∘ yflip)) _ = _
  simp only [jet, Jet.reflect, azim, flip_0, hz, hs, neg_neg, clock, energy, qShift,
    dif_smulK (flip_band hu), flip_dif y (hu.holAt _), Pi.smul_apply, Function.comp_apply,
    KC.smul_def, arr2_0, arr2_1, winding, flip_east, flip_north, (hu.holAt _).difZ_dir_neg]
  congr 1 <;> kring +merge

theorem act_pairHel (hu : Band 0 u) (i k b j y g) :
    (jet i k j (pairHel b u j) y).act g =
    pairHel (g.change b) (sprit i k g u) j y := by
  fin_cases j
  · rfl
  rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, jet_reflect hu, Jet.act_reflect]
  exact (KC.smul_def ..).symm

lemma far (hu : Band 0 u) {y : Y} (hy : ¬Price 0 y) (i k j g) :
    (jet i k j u y).act g = 0 := by
  have hz : ¬Price (-0) y := by rwa [neg_zero]
  have hd (v) : difZ u y v = 0 := (hu.difZ v).eq_zero hz
  simp only [jet, clock, energy, hu.eq_zero hz, hd, mul_zero, add_zero, zero_div, sub_zero]
  cases g <;> simp only [Jet.act, Jet.radial, Jet.tangential, Jet.vert,
    mul_zero, add_zero, sub_zero]

/-! ## Recovering the generator packet -/

abbrev tuned (s : RayRow) (i : Side) (k : K) :=
  Tuned s (1-a₀) (1-a₀) (1-a₀) plume (Fan.line i) (fun _ => g i k)

def read (i : Side) (k : K) (j : Fin 2) (ψ : K) (y : Y) : Rad →ₗ[KC] KC where
  toFun v := (Fan.line i).unpackOne plume j (fun _ => g i k) v ψ y
  map_add' _ _ := by rw [Line.unpackOne_add]; rfl
  map_smul' _ _ := by rw [Line.unpackOne_smul]; rfl

def half : K := (K.sqrt 2)⁻¹

def page (u : Screen) : Pattern KC := fun _ y => half • u y

def seated (i : Side) (k : K) (j : Fin 2) (u : Screen) (x : Rad) : Prop :=
  (Fan.line i).unpackOne plume j (fun _ => g i k) x = page u

def view (i : Side) (ψ : K) (y : Y) : KS2 :=
  (Fan.line i).sky plume ψ y

abbrev pitch := 1 - a₀

theorem pitch_pos : 0 < pitch := by
  have h : 1 < c 20 :=
    ((one_le_pow₀ (by decide)).trans_lt (Slot.step_spec Request.k).base).trans_le
      (c_start (by decide))
  exact sub_pos.mpr ((div_lt_one (by exact_mod_cast (zero_lt_one.trans h))).mpr (by exact_mod_cast h))

lemma spin_one : KS3.rotate 1 = 1 := by
  ext i j
  simp [KS3.rotate, KS3.adj, KS3.val_one, kone_mulQ, kmulQ_one, Matrix.one_apply,
    Pi.single_apply]

lemma view_eq (i ψ y) :
    view i ψ y = KS2.longitude (ψ+azim i y) (zLat y) := by
  rw [azim, ← sub_eq_add_neg]
  apply Subtype.ext
  change (KS3.rotate 1).mulVec ((KS2.longitude (ψ - (Fan.line i).σ * plume * y 0) (zLat y)).1) = _
  rw [spin_one, Matrix.one_mulVec]

lemma zLat_small {y : Y} (hy : Price 0 y) : |zLat y| < 1 := by
  unfold zLat
  have : 0 < 1 - a₀ := pitch_pos
  zprice +sign [plume_price, hy.apply 1]

lemma g_div (i k) : g i k / plume^2 = freq i k :=
  mul_div_cancel_left₀ _ plank_pos.ne'

lemma axle_page (i k) (u : Screen) (ψ y) :
    axle plume (fun _ => g i k) (page u) ψ y = freq i k * (↑half * u y) := by
  rw [axle, g_div, KC.smul_def]; simp [page, KC.smul_def, difZ_const]

lemma screen_page (i ψ y) :
    (Fan.line i).screen plume ψ y =
      ((Fan.line i).τ + qShift i y, ψ + azim i y, zLat y) := by
  rw [Line.screen, qShift, azim, ← sub_eq_add_neg, ← sub_eq_add_neg]
  rfl

lemma dif_page (hu : Band 0 u) (ψ y v) :
    difZ (page u ψ) y v = ↑half * difZ u y v := dif_smulK hu _ _ _

lemma energy_page (i k) (hu : Band 0 u) (ψ y) :
    (Fan.line i).energy plume (fun _ => g i k) (page u) ψ y =
      ↑half * energy i k u y := by
  rw [Line.energy, axle_page, dif_page hu, energy, KC.smul_def, KC.smul_def]
  simp only [Fan.line, east, radius]
  ring

lemma clock_page (i k) (hu : Band 0 u) (ψ y) :
    KC.I * (Fan.line i).clockOp plume (fun _ => g i k) (page u) ψ y =
      ↑half * (clock i k u y + (Fan.line i).τ * (KC.I * energy i k u y)) := by
  rw [Line.clockOp, screen_page, energy_page i k hu, clock, KC.smul_def, page, KC.smul_def]
  dsimp
  kring

lemma ang_page (i k j) (hu : Band 0 u) (ψ y a) :
    let t := jet i k j u y;
    -KC.I * (Fan.line i).ang plume j (fun _ => g i k) a (page u) ψ y =
    ↑half * (t.rPart ψ (fun i => a i) * t.R + t.dPart ψ (fun i => a i) * t.S + a 2 * t.A) := by
  simp only [Line.ang, screen_page, axle_page, dif_page hu, Jet.rPart, Jet.dPart,
    Jet.cosine, Jet.sine, jet, spanLat, north]
  simp only [page, KC.smul_def]
  kring +merge

variable {s : RayRow} {i : Side} {k : K} {j : Fin 2} {x : Rad}

lemma read_apply (i k j ψ y x) :
    read i k j ψ y x = (Fan.line i).unpackOne plume j (fun _ => g i k) x ψ y := rfl

lemma sky_read (h : tuned s i k) (hx : Tube pitch s x) (f j ψ y) :
    read i k j ψ y (skyMul f x) = f (view i ψ y) * read i k j ψ y x := by
  let w : Rad := fun z => (erg z)⁻¹ • x z
  have hw : Tube pitch s w := (TubeTheory.tubeRules h.row).inv_energy hx
  have e (f) : skyMul f x = mADens f w := sky_eq h.row hx f
  have e1 : mADens 1 w = x := by rw [← e]; funext z; simp [skyMul]
  rw [e, read_apply, read_apply, ← e1, Tuned.dens h _ _ hw, Tuned.dens h _ _ hw]
  simp only [view, Pi.one_apply, one_mul]

lemma jet_read (h : tuned s i k) (hx : Tube pitch s x)
    (hu : Band 0 u) (xu : seated i k j u x) (ψ y) (hy : Price 0 y) :
    (jet i k j u y).Read ψ (view i ψ y) (read i k j ψ y) x half where
  soft := hx.ess.1
  view := by
    rw [view_eq, KS2.longitude_val _ _ (zLat_small hy).le]
    ext1 l; fin_cases l <;> simp [jet, Jet.cosine, Jet.sine, spanLat]
  value := by rw [read_apply, xu, page, KC.smul_def]; rfl
  dens f := by
    unfold seated at xu
    simp only [read_apply, Tuned.dens h j f hx, xu, energy_page _ _ hu]
    rfl
  dil := by rw [dilate, map_smul, smul_eq_mul, read_apply, Tuned.clock h j hx, xu,
      clock_page _ _ hu]; rfl
  ang a := by
    have ha := Tuned.ang h j a hx
    rw [show (Fan.line i).frm = 1 from rfl, spin_one, Matrix.one_mulVec, xu] at ha
    rw [tilt_eq, map_smul, smul_eq_mul, read_apply, ha]
    exact ang_page i k j hu ψ y a
  sky f w hw := by
    apply sky_read h
    rcases hw with rfl | ⟨a,rfl⟩
    · exact Tube.locus.sub hx (tube_dilate h.row hx)
    · exact tube_tilt h.row hx _

lemma web_unpack (h : tuned s i k) (hx : Tube pitch s x) (j) :
    Web pitch 0 0 ((Fan.line i).unpackOne plume j (fun _ => g i k) x) := by
  simpa only [CutWeb, sub_self, two_mul] using Tuned.unpackOne_web h j hx

lemma jet_formula (h : tuned s i k) (hx : Tube pitch s x)
    (hu : Band 0 u) (xu : seated i k j u x) (ψ y) (d : Gen) :
    read i k j ψ y (d.go (Fan.line i).τ x) =
    KC.phase (ψ*d.step) * (↑half * (jet i k j u y).act d) := by
  by_cases hy : Price 0 y
  · exact (jet_read h hx hu xu ψ y hy).formula d
  rw [far hu hy, mul_zero, mul_zero, read_apply]
  exact (web_unpack h (d.tube h.row hx _) j).eq_zero _ (by rwa [neg_zero])

lemma stamp_const (c ψ : K) :
    stamp plume (fun _ => c) ψ = KC.phase (ψ * (c / plank)) := by
  have hs : saw (fun _ => c) ψ = 0 := by
    have hm := RibbonTheory.mean_saw (p:=0) (.const c)
    change integralZ circleZ (fun _ => saw (fun _ => c) ψ) = 0 at hm
    rwa [circleZ_const] at hm
  rw [stamp, primitive, hs, circleZ_const, zero_add, smul_eq_mul, mul_div_assoc]
  rfl

lemma jet_bridge (h : tuned s i k) (hx : Tube pitch s x)
    (hu : Band 0 u) (b) (xu : seated i k j (pairHel b u j) x) (d : Gen) :
    seated i (k+d.step) j (pairHel (d.change b) (sprit i k d u) j) (d.go (Fan.line i).τ x) := by
  have gap : (fun _ : K => g i (k+d.step)) =
      (fun _ => g i k) + (fun _ => plank*d.step) := by
    funext; simp only [g, freq, ← add_assoc, mul_add, Pi.add_apply]
  unfold seated
  funext ψ y
  rw [gap, Line.unpackOne_stamp_add, stamp_const, mul_div_cancel_left₀ _ plank_pos.ne',
    Pi.smul_apply, smul_eq_mul, ← read_apply,
    jet_formula h hx (band_pairHel hu ..) xu, act_pairHel hu, KC.conj_phase, ← mul_assoc,
    ← KC.phase_add, neg_add_cancel, KC.phase_zero, one_mul, page, KC.smul_def]

/-! ## Specialize to wrap -/

lemma cut_page {p : ℝ} (hu : Band p u) :
    CutWeb (pitch+p) pitch pitch (page u) := by
  unfold CutWeb
  rw [add_sub_cancel_left, show pitch+p+pitch-2*pitch=p by ring]
  exact Web.const (hu.const_smul half)

def hat (i : Side) (k : K) (b : Bool) (u : Screen) : Rad :=
  (Fan.line i).render plume (fun _ _ => g i k) (fun j => page (pairHel b u j))

lemma hat_tube (h : tuned s i k) (hu : Band 0 u) (b) :
    Tube pitch s (hat i k b u) :=
  TunedPair.render_tube (fun _ => h) fun j => by
    simpa only [add_zero] using cut_page (band_pairHel hu b j)

lemma hat_seated (h : tuned s i k) (hu : Band 0 u) (b j) :
    seated i k j (pairHel b u j) (hat i k b u) :=
  congrFun (TunedPair.recover_render (fun _ => h) (u:=fun j => page (pairHel b u j)) (fun j => by
    simpa only [add_zero] using cut_page (band_pairHel hu b j))) j

lemma half_ne : half ≠ 0 := inv_ne_zero ((K.sqrt_pos.mpr (by norm_num)).ne')

lemma seated_band (h : tuned s i k) (hx : Tube pitch s x)
    (xu : seated i k j u x) : Band 0 u := by
  have hb := (web_unpack h hx j).band 0
  rw [xu] at hb
  change Band 0 (half • u) at hb
  have hb' := hb.const_smul half⁻¹
  change Band 0 (half⁻¹ • half • u) at hb'
  rwa [inv_smul_smul₀ half_ne] at hb'

lemma seated_eq_hat (h : tuned s i k) (hx : Tube pitch s x)
    {b} (xu : ∀ j, seated i k j (pairHel b u j) x) : x = hat i k b u := by
  refine (TunedPair.render_recover (fun _ => h) hx).symm.trans ?_
  exact congrArg _ (funext xu)

lemma go_hat (h : tuned s i k) (hu : Band 0 u) (b) (d : Gen)
    (h' : tuned s i (k+d.step)) :
    Band 0 (sprit i k d u) ∧ d.go (Fan.line i).τ (hat i k b u) =
      hat i (k+d.step) (d.change b) (sprit i k d u) :=
  let hx := hat_tube h hu b
  let hd := d.tube h.row hx (Fan.line i).τ
  let xd j := jet_bridge h hx hu b (hat_seated h hu b j) d
  ⟨seated_band h' hd (xd 0), seated_eq_hat h' hd xd⟩

lemma page_pack (u : Screen) (i k j) :
    (Fan.line i).packOne plume j (fun _ => g i k) (page u) =
    half • (Fan.line i).packOne plume j (fun _ => g i k) (fun _ => u) :=
  ((Fan.line i).packOneLinear plume j (fun _ => g i k)).map_smul_of_tower half (fun _ => u)

lemma hat_eq (i k b u) :
    hat i k b u = half •
      ((Fan.line i).packOne plume 0 (fun _ => g i k) (fun _ => u) +
        shade b • (Fan.line i).packOne plume 1 (fun _ => g i k) (fun _ => u ∘ yflip)) := by
  rw [hat, Line.render, Fin.sum_univ_two, page_pack, page_pack, ← smul_add]
  exact congrArg (half • ·) (congrArg (_ + ·)
    (((Fan.line i).packOneLinear plume 1 (fun _ => g i k)).map_smul_of_tower (shade b) (fun _ => u ∘ yflip)))

lemma step_price (d : Gen) : Price 0 d.step := by
  have h (b) : Price 0 (shade b) := by cases b; exact Price.one.neg; exact Price.one
  cases d <;> simp [Gen.step, h]

lemma shift_tuned (h : tuned s i k) {d : Gen} {t}
    (h' : tuned t i (k+d.step)) : tuned s i (k+d.step) := by
  have upd (x) (hx : Price (-pitch) (g i k/plume^2 - x)) :
      Price (-pitch) (g i (k+d.step)/plume^2 - x) := by
    rw [g_div] at *
    rw [freq, ← add_assoc, add_sub_right_comm]
    exact hx.add ((step_price d).mono (neg_nonpos.mpr pitch_pos.le))
  exact { h with
    ribbon := h'.ribbon
    wind := h'.wind
    lip := h'.lip
    closeF := fun ψ => upd _ (h.closeF ψ)
    closeG := fun ψ => upd _ (h.closeG ψ) }

section Wrap
variable [Rotor] [Through] [FanTheory]

lemma fan_tuned (i) (hk : GoodK k) : tuned (row i k) i k := by
  simpa only [add_zero] using FanTheory.tuned (s:=0) le_rfl (by norm_num) i hk

lemma wrap_hat (i) (hk : GoodK k) (hu : Band 0 u) (b) :
    wrap i k b u = hat i k b u := by
  rw [hat_eq, FanTheory.wrap_split _ hk _ hu]; rfl

theorem go_wrap (i) (d : Gen) (hk : GoodK k) (hk' : GoodK (k+d.step)) (hu : Band 0 u) (b) :
    Band 0 (sprit i k d u) ∧
    d.go (Fan.line i).τ (wrap i k b u) =
      wrap i (k+d.step) (d.change b) (sprit i k d u) := by
  have h := fan_tuned i hk
  have r := go_hat h hu b d (shift_tuned h (fan_tuned i hk'))
  rw [wrap_hat _ hk hu, wrap_hat _ hk' r.1]
  exact r

end Wrap

/-! ## Scales -/

variable {p : ℝ} {y : Y}

lemma phase_error {a : K} (ha : Price pitch a) :
    Price (2*pitch) (KC.phase a - (1 + a * KC.I)) := by
  have h : Arc KC.phase :=
    .phase .id (fun t ht => by rw [sub_zero]; exact High.price ht)
  have hd : difZ KC.phase 0 1 = _ := HasDifZ.id.phase.difZ
  have r := h.price_sub_sum_range (fun _ _ => Price.phase _) pitch_pos ha 2
  simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
    coeffZ_zero, one_smul, pow_one, coeffZ_one, hd, KC.phase_zero, KC.ofK_one,
    one_mul, mul_one, zero_add, KC.smul_def, Nat.cast_ofNat] using r

@[scoped fprice] theorem plume_cost : ExactPrice pitch plume := plume_price
@[scoped fprice] theorem plank_cost : ExactPrice (2*pitch) plank := plank_price
@[scoped fprice] theorem root_two : ExactPrice 0 (K.sqrt 2) := by fprice; norm_num
@[scoped fprice] theorem half_cost : ExactPrice 0 half := by
  simpa only [half, neg_zero] using root_two.inv

@[scoped fprice] theorem shade_cost (b) : ExactPrice 0 (shade b) := by
  cases b <;> simp only [shade, Bool.false_eq_true, ↓reduceIte] <;> fprice

@[scoped fprice] theorem ringlet_cost (s φ) : ExactPrice 0 (ringlet s φ) := by
  change ExactPrice 0 (↑half * _ : KC); fprice

lemma zLat_cost (hy : Price 0 y) : Price pitch (zLat y) := by
  unfold zLat; fprice [hy]

lemma span_sq (hy : Price 0 y) : spanLat y ^ 2 = 1 - zLat y ^ 2 :=
  K.sq_sqrt (sub_nonneg.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (zLat_small hy)).le)

lemma span_sub (hy : Price 0 y) : Price (2*pitch) (spanLat y - 1) := by
  have a : 1 ≤ spanLat y + 1 := le_add_of_nonneg_left (K.sqrt_nonneg _)
  have b : Low 0 (spanLat y + 1) := by
    apply ExactPrice.one.low.of_abs_le; rw [abs_one]; exact a.trans (le_abs_self _)
  rw [show spanLat y - 1 = -(zLat y ^ 2)/(spanLat y + 1) by
    rw [eq_div_iff b.ne_zero]
    linear_combination span_sq hy]
  fprice [zLat_cost hy, b]

lemma span_cost (hy : Price 0 y) : ExactPrice 0 (spanLat y) := by
  have h := (span_sub hy).high (mul_pos (by norm_num) pitch_pos)
  simpa only [add_sub_cancel] using ExactPrice.one.add h

variable [Rotor] [Through] [FanTheory]

@[scoped fprice] theorem beta_cost (i) : ExactPrice 0 (Pose.beta i) :=
  (fan_tuned i GoodK.zero).valid.radius

@[scoped fprice] theorem radius_cost (i) : ExactPrice 0 (radius i) :=
  (beta_cost i).abs

@[scoped fprice] theorem τ_cost (i) : Price 0 (Fan.line i).τ :=
  (fan_tuned i GoodK.zero).valid.time

theorem freq_cost (i) (hk : GoodK k) : ExactPrice (-2*pitch) (freq i k) := by
  have h : ExactPrice (-2*pitch) (freq i k / Pose.beta i) := (fan_tuned i hk).freq
  simpa only [add_zero, div_mul_cancel₀ _ (beta_cost i).ne_zero] using h.mul (beta_cost i)

theorem g_cost (i) (hk : GoodK k) : ExactPrice 0 (g i k) := by
  unfold g; fprice [freq_cost i hk]

lemma qShift_cost (i) (hy : Price 0 y) : Price pitch (qShift i y) := by
  unfold qShift; fprice [hy]

lemma qShift_ratio (i y) : qShift i y * (Pose.beta i)⁻¹ = azim i y := by
  change -(radius i * plume * y 0) * _ = -(Pose.beta i / radius i * plume * y 0)
  have hr : radius i ^ 2 = Pose.beta i ^ 2 := sq_abs _
  kring +merge [hr, (radius_cost i).ne_zero, (beta_cost i).ne_zero]

lemma azim_cost (i) (hy : Price 0 y) : Price pitch (azim i y) := by
  rw [← qShift_ratio]; fprice [qShift_cost i hy]

lemma ringlet_sub (i s) (hy : Price 0 y) : Price pitch (ringlet s (azim i y) - half) := by
  have hf : Price pitch (shade s * azim i y) := by fprice [azim_cost i hy]
  rw [← sub_zero (shade s * azim i y)] at hf
  have h := Price.phase_sub hf
  rw [KC.phase_zero] at h
  simpa only [ringlet, half, zero_add, mul_sub, mul_one] using half_cost.price.ofK.mul h

lemma ringlet_span (i s) (hy : Price 0 y) :
    Price pitch (ringlet s (azim i y) * spanLat y - half) := by
  rw [show _ * (spanLat y : KC) - (half : KC) =
    ringlet s (azim i y) * ↑(spanLat y - 1) + (ringlet s (azim i y) - half) by kring]
  fprice [ringlet_sub i s hy, span_sub hy] with [pitch_pos]

lemma ringlet_heel (i s) (hy : Price 0 y) :
    Price (2*pitch) (ringlet s (azim i y) * spanLat y * (shade s - KC.I * azim i y)
      - (half : KC) * shade s) := by
  have hn : Price (2*pitch) (ringlet s (azim i y) * (shade s - KC.I * azim i y)
      - (half : KC) * shade s) := by
    have ha : Price pitch (-(shade s * azim i y)) := by fprice [azim_cost i hy]
    rw [show ringlet s _ * _ - (half : KC) * shade s =
        -ringlet s (azim i y) * shade s *
          (KC.phase (-(shade s * azim i y)) - (1 + ↑(-(shade s * azim i y)) * KC.I)) by
      have hz : KC.phase (shade s * azim i y) * KC.phase (-(shade s * azim i y)) = 1 := by
        rw [← KC.phase_add, add_neg_cancel, KC.phase_zero]
      have sq : shade s ^ 2 = 1 := by cases s <;> simp [shade]
      unfold ringlet half; kring +merge [hz, sq]]
    fprice [phase_error ha]
  fslide [span_sub hy] [azim_cost i hy] with [pitch_pos]
  simpa only [KC.ofK_one, mul_one] using hn

/-! ### Removing the pole

Horizontal *centered boosts* have better remainder than horizontal
translations (price 0 vs −pitch, i.e. bounded vs order 1/plume).
The subprincipal cancellation uses that the transverse coordinate
is based on the *sheared* longitude.

We also want to estimate increments of these remainders. Package
a jet in four inputs so we can look at differences of jets. -/

def Gen.pole (i : Side) : Gen → KC
  | .time => KC.I * ↑((Pose.beta i)⁻¹)
  | .x _ => -KC.I * half * ↑((Pose.beta i)⁻¹)
  | .heel s => (half : KC) * shade s
  | .z | .dilation | .tilt _ | .boost => 0

def Gen.loss : Gen → ℝ
  | .heel _ => 0
  | .z | .dilation | .tilt _ | .boost | .time | .x _ => pitch

theorem Gen.loss_range (d : Gen) : 0 ≤ d.loss ∧ d.loss ≤ pitch := by
  cases d <;> simp [loss, pitch_pos.le]

@[scoped fprice] theorem Gen.pole_cost (i) (d : Gen) : Price 0 (d.pole i) := by
  cases d <;> unfold pole <;> fprice

lemma paint {A : Type} [Prices A] {p : ℝ} {x : A} (y : A) (e : x = y)
    (h : Price p y) : Price p x := e.symm ▸ h

def rim (i : Side) (k : K) (d : Gen) (u : Screen) : Screen :=
  sprit i k d u - (d.pole i * freq i k) • u

structure Port where
  V : KC
  U : KC
  east : KC
  north : KC

namespace Port
variable (o : Port)
instance : Sub Port := ⟨fun a b => ⟨a.V-b.V, a.U-b.U, a.east-b.east, a.north-b.north⟩⟩

structure Ready (p : ℝ) (o : Port) : Prop where
  V : Price p o.V
  U : Price (p-2*pitch) o.U
  east : Price p o.east
  north : Price p o.north

def ev (i : Side) : KC :=
  ↑((Pose.beta i)⁻¹) * o.U + -KC.I * ↑((radius i * plume)⁻¹) * o.east

def inspect (i : Side) (y : Y) : Jet where
  t := (Fan.line i).τ
  φ := azim i y
  z := zLat y
  h := spanLat y
  V := o.V
  E := o.ev i
  D := KC.I * qShift i y * o.ev i - o.V / 2
  A := -KC.I * o.U
  R := KC.I * ↑((spanLat y)⁻¹) * (↑(zLat y) * o.U - 2 * o.V)
  S := spanLat y * ↑(plume⁻¹) * o.north

def rimValue (i : Side) (y : Y) (d : Gen) : KC :=
  (o.inspect i y).act d - d.pole i * o.U

lemma rim_sub (o' : Port) (i y d) :
    (o-o').rimValue i y d = o.rimValue i y d - o'.rimValue i y d := by
  have he : (o-o').ev i = o.ev i - o'.ev i := by
    simp only [ev, show (o-o').U = o.U-o'.U from rfl, show (o-o').east = o.east-o'.east from rfl]
    ring
  cases d <;> simp only [rimValue, inspect, Jet.act, Jet.vert, Jet.radial, Jet.tangential,
    show (o-o').U = o.U-o'.U from rfl, show (o-o').north = o.north-o'.north from rfl,
    show (o-o').V = o.V-o'.V from rfl, he] <;> kring

variable {o}

lemma Ready.errE (h : Ready p o) (i) :
    Price (p-pitch) (o.ev i - ↑((Pose.beta i)⁻¹) * o.U) := by
  rw [ev, add_sub_cancel_left]
  fprice [h.east]

lemma Ready.energy (h : Ready p o) (i) :
    Price (p-2*pitch) (o.ev i) := by
  unfold ev
  fprice [h.U, h.east] with [pitch_pos]

lemma Ready.D (h : Ready p o) (i) (hy : Price 0 y) :
    Price (p-pitch) (o.inspect i y).D := by
  simp only [inspect]
  fprice [h.energy i, qShift_cost i hy, h.V] with [pitch_pos]

lemma Ready.errD (h : Ready p o) (i) (hy : Price 0 y) :
    Price p ((o.inspect i y).D - KC.I * azim i y * o.U) := by
  rw [← qShift_ratio, inspect]
  dsimp only
  refine paint (KC.I * qShift i y * (o.ev i - ↑((Pose.beta i)⁻¹)*o.U) - o.V/2) (by kring +merge) ?_
  fprice [qShift_cost i hy, h.errE i, h.V]

lemma Ready.R (h : Ready p o) (i) (hy : Price 0 y) :
    Price (p-pitch) (o.inspect i y).R := by
  simp only [inspect]
  fprice [span_cost hy, zLat_cost hy, h.U, h.V] with [pitch_pos]

lemma Ready.S (h : Ready p o) (i) (hy : Price 0 y) :
    Price (p-pitch) (o.inspect i y).S := by
  simp only [inspect]
  fprice [span_cost hy, h.north]

lemma Ready.vert (h : Ready p o) (i) (hy : Price 0 y) :
    Price (p-pitch) (o.inspect i y).vert := by
  simp only [Jet.vert, inspect]
  fprice [h.energy i, zLat_cost hy]

lemma Ready.shift (h : Ready p o) (i) (hy : Price 0 y) (s) :
    Price (p-pitch) (o.rimValue i y (.x s)) := by
  refine paint (-KC.I * (
      (ringlet s (azim i y) * spanLat y - half) * o.ev i +
      half * (o.ev i - ↑((Pose.beta i)⁻¹)*o.U))) ?_ ?_
  · simp only [rimValue, Jet.act, inspect, Gen.pole]; ring
  fprice [h.errE i, h.energy i, ringlet_span i s hy]

lemma Ready.heel (h : Ready p o) (i) (hy : Price 0 y) (s) :
    Price p (o.rimValue i y (.heel s)) := by
  let j := o.inspect i y
  refine paint (
    (ringlet s (azim i y) * spanLat y * (shade s - KC.I * azim i y)
      - (half : KC) * shade s) * o.U +
    ringlet s (azim i y) *
      (spanLat y * (o.V - (j.D - KC.I * azim i y * o.U)) +
        zLat y * j.S + KC.I * shade s * (-↑(zLat y) * j.R))) ?_ ?_
  · simp only [rimValue, Jet.act, Gen.pole, Jet.radial, Jet.tangential]
    change ringlet s (azim i y) *
      (spanLat y * (o.V - j.D) + zLat y * j.S + KC.I * shade s *
        (-↑(zLat y) * j.R + spanLat y * (-KC.I*o.U))) - _ = _
    kring +merge
  dsimp only [j]
  fprice [ringlet_heel i s hy, h.U, h.V, h.errD i hy, h.R i hy, h.S i hy,
    span_cost hy, zLat_cost hy]

lemma inspect_z (o : Port) (i y) : (o.inspect i y).z = zLat y := rfl
lemma inspect_V (o : Port) (i y) : (o.inspect i y).V = o.V := rfl
lemma inspect_h (o : Port) (i y) : (o.inspect i y).h = spanLat y := rfl
lemma inspect_t (o : Port) (i y) : (o.inspect i y).t = (Fan.line i).τ := rfl
lemma inspect_φ (o : Port) (i y) : (o.inspect i y).φ = azim i y := rfl

lemma Ready.rim_price (h : Ready p o) (i) (hy : Price 0 y) (d : Gen) :
    Price (p-d.loss) (o.rimValue i y d) := by
  cases d
  · refine paint (KC.I * (o.ev i - ↑((Pose.beta i)⁻¹)*o.U)) ?_ ?_
    · simp only [rimValue, Jet.act, Gen.pole, inspect]; ring
    rw [Gen.loss]; fprice [h.errE i]
  · simpa only [rimValue, Gen.pole, zero_mul, sub_zero, Gen.loss, Jet.act] using h.D i hy
  · simpa only [rimValue, Gen.pole, zero_mul, sub_zero, Gen.loss, Jet.act] using h.vert i hy
  · rw [Gen.loss, rimValue, Gen.pole, zero_mul, sub_zero, Jet.act]
    simp only [inspect_z, inspect_V, inspect_h, inspect_t]
    fprice [zLat_cost hy, h.V, h.D i hy, span_cost hy, h.S i hy, h.vert i hy] with [pitch_pos]
  · exact h.shift i hy _
  · rw [Gen.loss, sub_zero]; exact h.heel i hy _
  · rw [Gen.loss, rimValue, Gen.pole, zero_mul, sub_zero, Jet.act]
    fprice [h.R i hy, h.S i hy]

end Port

@[scoped fprice] lemma east_cost : Price 0 east := by
  intro j; fin_cases j
  · exact Price.one
  · exact Price.zero

@[scoped fprice] lemma north_cost : Price 0 north := by
  intro j; fin_cases j
  · exact Price.zero
  · exact Price.one

def tab (i : Side) (k : K) (u : Screen) (y : Y) : Port :=
  ⟨u y, freq i k * u y, difZ u y east, difZ u y north⟩

lemma inspect_tab (i k u y) : (tab i k u y).inspect i y = jet i k 0 u y := by
  simp only [Port.inspect, Port.ev, tab, jet, energy, clock, winding, arr2_0]
  congr 1 <;> kring +merge

lemma rim_tab (i k u y d) : rim i k d u y = (tab i k u y).rimValue i y d := by
  rw [Port.rimValue, inspect_tab, rim, Pi.sub_apply, Pi.smul_apply, sprit, tab,
    smul_eq_mul, mul_assoc]

lemma dif_cost (hu : Band 0 u) (pu : Price p u) {v} (pv : Price 0 v) (y) :
    Price p (difZ u y v) := by
  simpa only [add_zero, sub_zero] using hu.price_difZ pu pv y

lemma tab_ready (i) (hk : GoodK k) (hu : Band 0 u) (pu : Price p u) (y) :
    Port.Ready p (tab i k u y) where
  V := pu.apply y
  U := by simp only [tab]; fprice [freq_cost i hk, pu]
  east := dif_cost hu pu east_cost y
  north := dif_cost hu pu north_cost y

lemma tab_pair (i) (hk : GoodK k) {l} (h : Price 0 (k-l))
    (hu : Band 0 u) {v} (hv : Band 0 v) (pv : Price 0 v) (puv : Price (2*pitch) (u-v)) (y) :
    Port.Ready (2*pitch) (tab i k u y - tab i l v y) := by
  have hd {d} (pd : Price 0 d) : Price (2*pitch) (difZ u y d - difZ v y d) := by
    rw [← (hu.holAt _).difZ_sub (hv.holAt _)]
    exact dif_cost (hu.sub hv) puv pd y
  refine ⟨puv.apply y, ?_, hd east_cost, hd north_cost⟩
  simp only [show ∀ a b : Port, (a-b).U = a.U-b.U from fun _ _ => rfl, tab]
  refine paint (↑(freq i k)*(u-v) y + ↑(k-l)*v y) ?_ ?_
  · rw [Pi.sub_apply, freq, freq]; kring +merge
  fprice [freq_cost i hk, puv, h, pv]

lemma rim_far (hu : Band 0 u) (hy : ¬Price 0 y) (i k d) : rim i k d u y = 0 := by
  simp [rim, sprit, far hu hy, hu.eq_zero (x:=y) (by rwa [neg_zero])]

lemma rim_price (i) (hk : GoodK k) (hu : Band 0 u) (pu : Price p u) (d : Gen) :
    Price (p-d.loss) (rim i k d u) := by
  intro y
  by_cases hy : Price 0 y
  · rw [rim_tab]
    exact (tab_ready i hk hu pu y).rim_price i hy d
  rw [rim_far hu hy]; exact Price.zero

lemma rim_diff (i) (hk : GoodK k) {l} (h : Price 0 (k-l))
    (hu : Band 0 u) {v} (hv : Band 0 v) (pv : Price 0 v) (puv : Price (2*pitch) (u-v))
    (d : Gen) :
    Price (2*pitch-d.loss) (rim i k d u - rim i l d v) := by
  intro y; rw [Pi.sub_apply]
  by_cases hy : Price 0 y
  · rw [rim_tab, rim_tab, ← Port.rim_sub]
    exact (tab_pair i hk h hu hv pv puv y).rim_price i hy d
  rw [rim_far hu hy, rim_far hv hy, sub_zero]; exact Price.zero

lemma rim_band (i) (d : Gen) (hk : GoodK k) (hk' : GoodK (k+d.step)) (hu : Band 0 u) :
    Band 0 (rim i k d u) :=
  (go_wrap i d hk hk' hu true).1.sub (hu.const_smul (d.pole i * freq i k))

/-! ### Vertical displacements -/

def shiftOp (a b : KC) (u : Screen) : Screen :=
  fun y => -a * difZ u y north + KC.I * b * (y 1 : K) * u y

def Gen.Vertical (d : Gen) := d.change true = false

def Gen.move : Gen → KC
  | .z => 0
  | .boost => 1
  | .tilt s => -KC.I * shade s * half
  | _ => 0

def Gen.kick (i : Side) : Gen → KC
  | .z => -↑((Pose.beta i)⁻¹)
  | .boost => -↑(Fan.line i).τ * ↑((Pose.beta i)⁻¹)
  | .tilt _ => half
  | _ => 0

def gust (i : Side) (k : K) (d : Gen) : Screen → Screen :=
  shiftOp d.move (d.kick i * g i k)

lemma vertical_cases {d : Gen} (hd : d.Vertical) :
    d = .z ∨ d = .boost ∨ ∃ s, d = .tilt s := by
  cases d <;> simp_all [Gen.Vertical, Gen.change]

lemma Port.rush {o : Port} (h : Ready p o) (i) (hy : Price 0 y)
    {d : Gen} (hd : d.Vertical) :
    Price p ((o.inspect i y).act d -
      (-d.move * (↑(plume⁻¹) * o.north) + KC.I * d.kick i * zLat y * o.U)) := by
  have hS : Price p ((o.inspect i y).S - ↑(plume⁻¹)*o.north) := by
    simp only [inspect]
    fslide [span_sub hy] [h.north] with [pitch_pos]
    rw [KC.ofK_one, one_mul, sub_self]; exact Price.zero
  have hV : Price p ((o.inspect i y).vert - (-KC.I * zLat y * (↑((Pose.beta i)⁻¹)*o.U))) := by
    simp only [Jet.vert, inspect]
    fslide [h.errE i] [zLat_cost hy]
    rw [sub_self]; exact Price.zero
  have hR : Price p ((o.inspect i y).R - KC.I*(zLat y*o.U)) := by
    simp only [inspect]
    refine paint (KC.I * ↑((spanLat y)⁻¹) * (-2*o.V) +
      KC.I * ↑((spanLat y)⁻¹ - (1:K)⁻¹)*(zLat y*o.U)) (by kring +merge) ?_
    fprice +diff [span_sub hy, span_cost hy, h.V, zLat_cost hy, h.U] with [pitch_pos]
  rcases vertical_cases hd with rfl|rfl|⟨s,rfl⟩ <;> rw [Gen.move, Gen.kick, Jet.act]
  · exact paint _ (by kring +merge) hV
  · simp only [inspect_z, inspect_V, inspect_h, inspect_t]
    rw [add_sub_assoc, sub_eq_add_neg, add_assoc]
    apply Price.add
    · fprice [zLat_cost hy, h.V, h.D i hy] with [pitch_pos]
    fslide [span_sub hy, hS, hV] [h.north] with [pitch_pos]
    exact paint 0 (by kring +merge) Price.zero
  · simp only [inspect_φ]
    fslide [ringlet_sub i s hy, hR, hS] [h.north, zLat_cost hy, h.U]
    exact paint 0 (by kring +merge) Price.zero

lemma sprit_vert (i) (hk : GoodK k) {d : Gen} (hd : d.Vertical)
    (hu : Band 0 u) (pu : Price p u) :
    Price (pitch+p) (plume • sprit i k d u - gust i k d u) := by
  intro y
  simp only [Pi.sub_apply, Pi.smul_apply, KC.smul_def, sprit, gust, shiftOp]
  by_cases hy : Price 0 y
  · rw [← inspect_tab]
    refine paint _ ?_ (plume_cost.price.ofK.mul
      (Port.rush (tab_ready i hk hu pu y) i hy hd))
    simp only [tab, zLat, g, plank]; kring +merge [plume_pos.ne']
  have hy' : ¬Price (-0) y := by rwa [neg_zero]
  have h0 : difZ u y north = 0 := (hu.difZ north).eq_zero hy'
  rw [hu.eq_zero hy', far hu hy, h0, mul_zero, mul_zero, mul_zero, add_zero, sub_zero]
  exact Price.zero

@[scoped fprice] theorem Gen.move_cost (d : Gen) : Price 0 d.move := by
  cases d <;> unfold move <;> fprice

@[scoped fprice] theorem Gen.kick_cost (i) (d : Gen) : Price 0 (d.kick i) := by
  cases d <;> unfold kick <;> fprice

/-! ## Axial potentials

Also record how a (regular) external potential acts on a slot.
When the potential is constant across the equatorial profile to
some accuracy we will be able to use error estimates on profiles;
for the cusp calculation we'll get an explicit leading form in
a blow-up by 1/plume.
-/

def film (f : KS2 → KC) : Screen :=
  fun y => f (KS2.longitude 0 (zLat y))

structure Film (f : KS2 → KC) : Prop where
  reg : RegularZ pitch f Set.univ
  axial (φ z) : f (KS2.longitude φ z) = f (KS2.longitude 0 z)
  even (z) : f (KS2.longitude 0 (-z)) = f (KS2.longitude 0 z)

namespace Film
variable {f : KS2 → KC}

lemma hel (h : Film f) (u b j y) :
    pairHel b (film f * u) j y = film f y * pairHel b u j y := by
  fin_cases j
  · rfl
  · simp [pairHel, KC.smul_def, film, zLat, h.even]
    ring

lemma sky (h : Film f) (i) (hk : GoodK k) (hu : Band 0 u) (b) :
    Band 0 (film f * u) ∧ skyMul f (wrap i k b u) = wrap i k b (film f * u) := by
  have t := fan_tuned i hk
  have w := hat_tube t hu b
  have z := tube_sky t.row w h.reg
  rw [wrap_hat _ hk hu]
  have e (j) : seated i k j (pairHel b (film f * u) j) (skyMul f (hat i k b u)) := by
    funext ψ y
    rw [← read_apply, sky_read t w, view_eq, h.axial, read_apply, hat_seated t hu b, page,
      page, h.hel, KC.smul_def, KC.smul_def, film]
    ring
  have hb : Band 0 (film f * u) := seated_band t z (e 0)
  exact ⟨hb, (seated_eq_hat t z e).trans (wrap_hat _ hk hb _).symm⟩

end Film

def fare (i : Side) (k : K) (u : Screen) : Screen :=
  (-KC.I) • sprit i k .time u

def f0 (i : Side) (k : K) : K := (Pose.beta i)⁻¹ * g i k

theorem fare_price (i) (hk : GoodK k) (hu : Band 0 u) (pu : Price p u) :
    Price (p+pitch) (plank • fare i k u - f0 i k • u) := by
  refine paint (plank • (-KC.I) • rim i k .time u) ?_ ?_
  · rw [rim, fare, smul_sub, smul_sub, Gen.pole]
    congr 1
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, KC.smul_def, f0, g]
    kring +merge
  have h := rim_price i hk hu pu Gen.time
  rw [Gen.loss] at h
  fprice [h]

lemma erg_step (k : K) : k + Gen.time.step = k := add_zero _

lemma fare_wrap (i) (hk : GoodK k) (hu : Band 0 u) (b) :
    Band 0 (fare i k u) ∧ mADens 1 (wrap i k b u) = wrap i k b (fare i k u) := by
  have f := go_wrap i .time hk (by rwa [erg_step]) hu b
  refine ⟨f.1.const_smul (-KC.I), ?_⟩
  have e : aft (wrap i k b u) = wrap i k b (sprit i k .time u) := by
    rw [erg_step] at f; exact f.2
  rw [fare, wrap_smul, ← e, aft, smul_smul, neg_mul, KC.I_mul_I, neg_neg, one_smul]

theorem Film.dens {f : KS2 → KC} (h : Film f) (i) (hk : GoodK k) (hu : Band 0 u) (b) :
    Band 0 (film f * fare i k u) ∧
    mADens f (wrap i k b u) = wrap i k b (film f * fare i k u) := by
  have w := fare_wrap i hk hu b
  have s := h.sky i hk w.1 b
  refine ⟨s.1, ?_⟩
  rw [← s.2, ← w.2]
  funext z
  rw [skyMul, mADens_at, mADens_at, Pi.one_apply, smul_smul, mul_one, mul_comm]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff

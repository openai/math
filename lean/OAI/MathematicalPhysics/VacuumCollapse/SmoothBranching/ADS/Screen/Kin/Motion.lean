module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Logbook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionCorrect

/-!
# Moving cabin frames

Spatial rotations between frames, through the cabin halo. For a
small analytic motion of frames, we can evaluate paths in the moving
frames; and split derivatives (field motion and rotation).

Constructor for `Screen.CollarTheory`. We prove the trimming role
(`Motion.trimmed`, `Motion.still`): as axes vary, we take the
straight derivative and add a spatial Lie correction, giving
the right cabin variation but cut off to preserve the wall response;
it is also free in the exterior linearized vacuum equation. See
`Kin.Ledger` for the work identities and fixed axes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave Wave.Lab Ext Filter
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

/- Uniform implementation sections with full contract context. -/

set_option linter.unusedSectionVars false

open Cal Ext.EE.Spot Surf AxK
open Bridge hiding srad
open Work BaseWork Face Rock Kiosk

variable [GenericTheory] [ElemTheory] [ArcTheory] [KmanTheory] [Cal.ZoomTheory]
  [AxK.Theory] [WAction.Skin.Theory] [IntegrationTheory] [KBridgeTheory]
  [TorusAPI.SpaceTheory] [TorusAPI.HaarTheory]
  [LinearTheory] [EE.Theory] [WAction.Theory] [ADS.Collar.Theory]
  [AFTheory] [SS.ToolsTheory] [WidthTheory] [KShellTheory]
  [Feedback] [RelayTheory]
variable [DetuneTheory]

open CabinDR Logbook

namespace Motion
open Matrix
variable {N : Panel} {σ : Speed} {Q R : KMat 3 3} {b : Burden}

lemma diagonal {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (f : K → K → A)
    (l : ∀ z ∈ delta, Arc (f z)) (r : ∀ z ∈ delta, Arc (f · z)) :
    difZ (fun z => f z z) 0 1 = difZ (f · 0) 0 1 + difZ (f 0) 0 1 := by
  have e : disc 0 (0 : K) = delta := Set.ext fun y => by rw [mem_disc, sub_zero];rfl
  have h : HolAt (Function.uncurry f) (0, 0) := by
    refine ⟨0, ?_⟩
    rw [disc_prod, e]
    exact hol_prod (fun _ hz => (l _ hz).hol) (fun _ hz => (r _ hz).hol)
  have i := HasDifZ.id (x := 0) (v := (1 : K))
  have c := HasDifZ.const (x := (0 : K)) (v := 1) (0 : K)
  refine ((i.pair i).comp h).difZ.trans ?_
  rw [show ((1, 1) : K × K) = (1, 0)+(0, 1) by simp [Prod.mk_add_mk], h.difZ_dir_add]
  exact congrArg₂ (· + ·) ((i.pair c).comp h).difZ.symm ((c.pair i).comp h).difZ.symm

abbrev Frame := KMat 3 3
abbrev Seated := Seating ftn

/-- Map coordinates of R to coordinates of Q. -/
def via (Q R : Frame) := cell (Qᵀ * R)

section

variable (q : Seated Q) (r : Seated R) {w : ℝ} {y y' : KV 4}
include q

lemma self : via Q Q = 1 := by rw [via, q.axes.1, cell_one]

lemma mat (R) : cabinMat Q * via Q R = cabinMat R := by
  rw [q.C, via, cell_mul, smul_mul_assoc, ← mul_assoc, mul_eq_one_comm.mpr q.axes.1, one_mul];rfl

lemma point (R y) : toLab ftn Q (via Q R *ᵥ y) = toLab ftn R y := by
  rw [toLab, mulVec_mulVec, mat q];rfl

lemma field (R b y) :
    (here R b).1 y =
      (via Q R)ᵀ * (here Q b).1 (via Q R *ᵥ y) * via Q R := by
  simp only [here, dome, inner, point q]
  rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← mul_assoc, ← transpose_mul, mat q,
    mul_assoc _ (cabinMat Q), mat q]

include r

lemma back (x) :
    via Q R *ᵥ toCabin ftn R x = toCabin ftn Q x := by
  rw [← q.cabin_lab (_ *ᵥ _), point q, r.lab_cabin]

lemma radius (y) :
    srad (via Q R *ᵥ y) = srad y := by
  apply mul_left_cancel₀ (half_pos pos).ne'
  rw [← q.lab_srad, point q, r.lab_srad]

lemma into : Set.MapsTo (via Q R *ᵥ ·) cabin cabin :=
  fun y hy => ⟨by rw [radius q r]; exact hy.1, by rw [radius q r]; exact hy.2⟩

lemma disc_map (d : y ∈ disc w y') :
    via Q R *ᵥ y ∈ disc w (via Q R *ᵥ y') := by
  have h : Price 0 (via Q R) := cell_price _
    (by zprice [price_AX _ q.tr, price_AX _ r.axes.1])
  rw [mem_disc, ← mulVec_sub]
  zprice [h, mem_disc.mp d]

lemma regular (reg : RegularZ w (here Q b).1 cabin) :
    RegularZ w (here R b).1 cabin := by
  have k : RegularZ w id cabin := ⟨.id, fun _ _ => fun _ a _ => a⟩
  have m : RegularZ w (via Q R *ᵥ ·) cabin := k.linear (toLin' (via Q R))
  have h := reg.comp m
    (into q r) (fun _ _ _ => disc_map q r)
  rw [funext (field q R b)]
  exact ((RegularZ.const _).mul h).mul (.const _)

end

variable {w : ℝ} {y : KV 4}

lemma cheap (hw : 0 ≤ w) (hy : y ∈ kThick w cabin) : Price 0 (ksp y) := by
  rw [← price_krad_iff, ← Bridge.srad]
  exact Price.of_le (.ofNat 5) (Bridge.srad _ ▸ krad_nonneg _) (halo_radius hw hy).le

variable {G : K → Frame}

lemma arc_cell (h : Arc G) : Arc (fun z => cell (G z)) := by
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp only [cell00, cell0s, cells, ktx_succ, ktx_zero]
  all_goals first | exact .const _ | exact h _ _

lemma arc_tr {n} {A : K → KMat n n} (h : Arc A) :
    Arc (fun z => (A z)ᵀ) :=
  fun i j => h j i

lemma arc_mulVec {n} {A : K → KMat n n} {x : K → KV n} (h : Arc A) (j : Arc x) :
    Arc (fun z => A z *ᵥ x z) :=
  h.bilinear j toLin'.toLinearMap

structure Spins (w : ℝ) (G : K → Frame) : Prop where
  width : 0 ≤ w
  seated : ∀ z ∈ delta, Seated (G z)
  arc : Arc G
  small : ∀ z ∈ delta, High w (G z - G 0)

namespace Spins
variable (m : Spins w G)
include m

lemma base : Seated (G 0) := m.seated _ zero_mem_delta

lemma arcMat : Arc (fun z => cabinMat (G z)) :=
  arc_cell ((Arc.const _).smul m.arc)

lemma out (Q) : Arc (fun z => via Q (G z)) :=
  arc_cell ((Arc.const _).mul m.arc)

lemma closish {u v} (hu : u ∈ delta) (hv : v ∈ delta) (hy : y ∈ kThick w cabin) :
    via (G u) (G v) *ᵥ y ∈ disc w y := by
  have q := m.seated _ hu
  have h : High w (G v - G u) := by simpa using (m.small v hv).sub (m.small u hu)
  rw [mem_disc, show (via (G u) (G v) *ᵥ y) - y =
    (via (G u) (G v) *ᵥ y) - via (G u) (G u) *ᵥ y by rw [self q, one_mulVec]]
  rw [via, via, cell_vec, cell_vec, ← ktx_sub, sub_self, ← sub_mulVec, ← mul_sub]
  exact High.ktx .zero (by zprice [cheap m.width hy, h, price_AX _ q.tr])

lemma eval {A : Type} [Arcs A] {f : KV 4 → A}
    (h : ∀ x ∈ cabin, Hol f (disc w x))
    {u} (hu : u ∈ delta) (hy : y ∈ kThick w cabin) :
    Arc (fun v => f (via (G u) (G v) *ᵥ y)) ∧
    Arc (fun v => f (via (G v) (G u) *ᵥ y)) :=
  let ⟨_, k, d⟩ := hy
  ⟨h _ k (arc_mulVec (m.out _) (.const _)) (fun _ hv => disc_subset d (m.closish hu hv hy)),
   h _ k (arc_mulVec (arc_cell ((arc_tr m.arc).mul (.const _))) (.const _))
     (fun _ hv => disc_subset d (m.closish hv hu hy))⟩

end Spins

structure Wheel (N : Panel) (σ : Speed) (G : K → Frame) (F : K → Burden) : Prop where
  inside : ∀ z ∈ delta, Inside N σ (G z) (F z)
  path : PathB ftn F
  arc : Arc G
  small : ∀ z ∈ delta, High N.q.width (G z - G 0)

variable {F : K → Burden}

namespace Wheel
variable (m : Wheel N σ G F) (hy : y ∈ kThick N.q.width cabin)
include m

lemma spins : Spins N.q.width G :=
  ⟨(m.inside _ zero_mem_delta).worthy.width, fun _ h => seat (m.inside _ h), m.arc, m.small⟩

include hy

lemma wheel {u} (hu : u ∈ delta) :
    Arc (fun z => (here (G z) (F u)).1 y) :=
  let e := m.spins.eval (m.inside _ hu).wide.bulk.reg.hol hu hy
  let a := m.spins.out (G u)
  (((arc_tr a).mul e.1).mul a).congr fun _ _ => (field (m.spins.seated _ hu) _ _ _).symm

lemma straight {u} (hu : u ∈ delta) :
    Shoots (fun z => (here (G u) (F z)).1 y) ((here (G u) (varB F)).1 y) :=
  let q := m.spins.seated _ hu
  (static_through q m.path m.spins.width
    (fun _ hz => regular (m.spins.seated _ hz) q (m.inside _ hz).wide.bulk.reg) hy).2

lemma split :
    (vary (Logbook.path G F)).1 y =
      (here (G 0) (varB F)).1 y + difZ (fun z => (here (G z) (F 0)).1 y) 0 1 := by
  rw [← (m.straight hy zero_mem_delta).val]
  exact diagonal (fun t u => (here (G u) (F t)).1 y)
    (fun _ h => m.wheel hy h) (fun _ h => (m.straight hy h).arc)

omit hy

lemma ready : PathReady N (Logbook.path G F) where
  ready _ h := (m.inside _ h).ready
  path := ⟨fun x hx => arc_diag (fun t u => (here (G u) (F t)).1 x)
    (fun _ h => m.wheel (subset_kThick hx) h)
    (fun _ h => (m.straight (subset_kThick hx) h).arc), m.path.screen⟩

end Wheel

lemma wheeling (h : Trail N σ G F) : Wheel N σ G F :=
  ⟨h.inside, h.path, h.arc, h.small⟩

lemma walk (h : Trail N σ G F) : Walk N σ G F :=
  ⟨h, (wheeling h).ready.path⟩

/-! ## Trimming

The discrepancy in the derivative from moving frames in the cabin
will be made up by a gauge change (rotation there), localized to
preserve the response at infinity. Here we do the kinematics; the
last part will check admissibility for the linearized equation.
-/

def L (G : K → Frame) z := cell (G z * (G 0)ᵀ)
def velocity (G : K → Frame) := difZ (L G) 0 1
def run (G : K → Frame) x z := L G z *ᵥ x

/-- Cut off conservatively: 1 on radius ≤ 1/4, vanishes at 1/2. -/
def veil (v : KV 3) := K.smoothTransition (2 - 8 * (v ⬝ᵥ v))
def hooding (x : KV 4) := veil (ksp x)

def Y (G : K → Frame) (x : KV 4) := hooding x • (velocity G *ᵥ x)

def shear (G : K → Frame) (g : LabTen) θ x :=
  difZ (g θ) x (velocity G *ᵥ x)

/-- Lie correction to the compact metric. Uses a pure spatial vector,
so needs no stamp; use the derivative of the fixed phase slice since
we'll also evaluate outside the closed domain at phase zero. -/
def correct (G : K → Frame) (g : LabTen) : LabTen := fun θ x =>
  (Jac (Y G) x)ᵀ * g θ x +
    hooding x • shear G g θ x +
    g θ x * Jac (Y G) x

variable {g : LabTen} {x : KV 4} {θ : Phase}

lemma radius_sq (x) : srad x ^ 2 = ksp x ⬝ᵥ ksp x := by rw [Bridge.srad, krad_sq]
lemma radius_nn (x) : 0 ≤ srad x := Bridge.srad _ ▸ krad_nonneg _

lemma open_eye (low : srad x < 1/4) : hooding x = 1 := by
  rw [hooding, veil, ← radius_sq]
  apply K.smoothTransition.one_of_one_le
  linarith only [pow_le_pow_left₀ (radius_nn _) low.le 2]

lemma shut (high : 1/2 < srad x) : hooding x = 0 := by
  rw [hooding, veil, ← radius_sq]
  apply K.smoothTransition.zero_of_nonpos
  linarith only [pow_le_pow_left₀ (by norm_num) high.le 2]

section
variable {a b : K}

lemma smooth_hood (ha : 0 ≤ a) : SmoothZ hooding (shell a b) := by
  have h : SmoothZ (fun x => x ⬝ᵥ x) (belt a b) :=
    .sum (t := Finset.univ) (f := fun (x : KV 3) i => x i * x i)
      (fun i _ => (identity.apply i).mul (identity.apply i))
  have k : SmoothZ veil (belt a b) :=
    ((SmoothZ.const 2).sub ((SmoothZ.const 8).mul h)).smoothTransition (belt_compact ha)
  exact pre_vec Bridge.sp k (fun _ j => j)

lemma smooth_Y (G) (ha : 0 ≤ a) : SmoothZ (Y G) (shell a b) :=
  (smooth_hood ha).smul (identity.linear (toLin' (velocity G)))

lemma hol (G x) : HolAt (Y G) x :=
  let ⟨_, h⟩ := smooth_Y (b := krad (space x)) G (le_refl 0)
  ⟨_, h.hol x ⟨krad_nonneg _, le_rfl⟩⟩

end

lemma jac_open (G) (low : srad x < 1/4) :
    Jac (Y G) x = velocity G := by
  refine (hol G x).Jac_eqR fun v => ?_
  apply (HasDifZ.id.linear (toLin' (velocity G))).congr
  filter_upwards [near_outer low] with _ h
  rw [Y, open_eye h, one_smul];rfl

lemma dead (G g θ) (high : 1/2 < srad x) :
    correct G g θ x = 0 := by
  have e : Jac (Y G) x = 0 := by
    refine (hol G x).Jac_eqR fun v => ?_
    rw [zero_mulVec]
    apply (HasDifZ.const 0).congr
    filter_upwards [near_inner high] with _ h
    rw [Y, shut h, zero_smul]
  simp [correct, e, shut high]

abbrev area := (Set.univ : Set Phase) ×ˢ band

lemma smooth (G) (h : SmoothT g band) :
    SmoothZ (Function.uncurry (correct G g)) area := by
  have j : SmoothZ (fun z => Jac (Y G) z.2) area := by
    have w : SmoothZ (fun z => Y G z.2) area :=
      (smooth_Y G gate_nn).pre_snd (fun _ k => k.2)
    exact .pi (fun i => .pi fun k => (w.apply i).difZ_snd (.const _))
  have v := h.smooth.difZ_snd (identity.snd.linear (toLin' (velocity G)))
  have c : SmoothZ (fun z => hooding z.2) area :=
    (smooth_hood gate_nn).pre_snd (fun _ k => k.2)
  exact (((j.linear (transposeLinearEquiv _ _ K K).toLinearMap).mul h.smooth).add
    (c.smul v)).add (h.smooth.mul j)

lemma run_some (G x z) :
    run G x z = ktx (x 0) ((G z * (G 0)ᵀ) *ᵥ ksp x) :=
  cell_vec _ _

lemma run_time (G x z) : run G x z 0 = x 0 := by rw [run_some, ktx_zero]

lemma rz (x) : kZ x = 2 / (1 + srad x ^ 2) - 1 := by rw [radius_sq];rfl

namespace Spins
variable (m : Spins w G)
include m

lemma L0 : L G 0 = 1 := by rw [L, mul_eq_one_comm.mpr m.base.axes.1, cell_one]

lemma dL : HasDifZ (L G) 0 1 (velocity G) :=
  (Shoots.of_arc (arc_cell (m.arc.mul (.const _)))).dif

lemma start (x) : run G x 0 = x := by rw [run, m.L0, one_mulVec]

lemma speed (x) :
    HasDifZ (run G x) 0 1 (velocity G *ᵥ x) :=
  m.dL.linear (toLin'.toLinearMap.flip x)

lemma move {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : KV 4 → A} (h : HolAt f x) :
    HasDifZ (fun z => f (run G x z)) 0 1 (difZ f x (velocity G *ᵥ x)) := by
  simpa only [m.start] using ((m.speed x).comp (g := f) (by rw [m.start]; exact h))

lemma mat (z) :
    cabinMat (G z) = L G z * cabinMat (G 0) := by
  rw [L, m.base.C, cell_mul, mul_smul_comm, mul_assoc, m.base.axes.1, mul_one];rfl

lemma on (y z) :
    run G (toLab ftn (G 0) y) z = toLab ftn (G z) y := by
  rw [run, toLab, toLab, mulVec_smul, mulVec_mulVec, ← m.mat]

lemma radius (x) {z} (hz : z ∈ delta) :
    srad (run G x z) = srad x := by
  rw [← m.base.lab_cabin x, m.on, (m.seated z hz).lab_srad, m.base.lab_srad]

lemma radius' (x) {z} (hz : z ∈ delta) :
    krad (space (run G x z)) = krad (space x) := by
  change krad (ksp _) = krad (ksp _)
  rw [← Bridge.srad, ← Bridge.srad, m.radius x hz]

lemma runs {a b} (hx : x ∈ shell a b) {z} (hz : z ∈ delta) :
    run G x z ∈ shell a b := by rw [shell_iff, m.radius x hz]; exact shell_iff.mp hx

lemma exact_z (x) {z} (hz : z ∈ delta) :
    kZ (run G x z) = kZ x := by rw [rz, rz, m.radius x hz]

end Spins

/-! ### Turning in the halo -/

lemma hol_z (x) : HolAt kZ x :=
  nice_z x

lemma small_num : 10*ftn < 1 := tiny lifePos (.ofNat _)

lemma inner_low (q : Seated Q) (ww : 0 ≤ w) (hy : y ∈ kThick w cabin) :
    srad (toLab ftn Q y) < 1 / 4 := by
  rw [q.lab_srad]
  linarith only [mul_lt_mul_of_pos_left (halo_radius ww hy) pos, small_num]

lemma zone_nonzero (h : srad x < 1) : kZ x ≠ 0 :=
  z_ne h (a := srad x) (shell_iff.mpr ⟨le_rfl, le_rfl⟩)

/-- At fixed phase zero, we recover regularity even where it is
not given for the whole lab field. -/
lemma halo_hol (q : Seated Q) (ww : 0 ≤ w)
    (reg : RegularZ w (here Q b).1 cabin)
    (hy : y ∈ kThick w cabin) :
    HolAt (b.1 0) (toLab ftn Q y) := by
  let x := toLab ftn Q y
  have c : HolAt (toCabin ftn Q) x :=
    (HolAt.const _).smul (HolAt.id.linear (toLin' (cabinMat Q)⁻¹))
  have h : HolAt (here Q b).1 (toCabin ftn Q x) := by
    rw [show x = _ by rfl, q.cabin_lab]
    obtain ⟨_, k, d⟩ := hy
    exact ⟨_, (reg.hol _ k).center d⟩
  have k : HolAt (fun t => unpack Q t ((here Q b).1 (toCabin ftn Q t))) x :=
    ((hol_z _).pow 2).smul (((HolAt.const _).mul (h.comp c)).mul (.const _))
  apply k.congr
  filter_upwards [near_outer ((inner_low q ww hy).trans (by norm_num : _ < (1 : K)))] with t ht
  simpa only [q.lab_cabin] using! Logbook.read q (y := toCabin ftn Q t)
    (by rw [q.lab_cabin]; exact zone_nonzero ht) b.1

namespace Spins
variable (m : Spins w G)
include m

def turn (G : K → Frame) (g : LabTen) θ x z :=
  (L G z)ᵀ * g θ (run G x z) * L G z

lemma turn_step (h : HolAt (g θ) x) (low : srad x < 1/4) :
    HasDifZ (turn G g θ x) 0 1 (correct G g θ x) := by
  have tr : HasDifZ (fun z => (L G z)ᵀ) 0 1 (velocity G)ᵀ :=
    m.dL.linear (transposeLinearEquiv _ _ K K).toLinearMap
  rw [correct, jac_open G low, open_eye low, one_smul]
  simpa only [m.start, m.L0, transpose_one, mul_one, one_mul]
    using! ((tr.mul (m.move h)).mul m.dL)

lemma here_turn (b y) {z} (hz : z ∈ delta) :
    let x := toLab ftn (G 0) y
    pack (G 0) x (turn G b.1 0 x z) = (here (G z) b).1 y := by
  change (_ : K) • (_ * turn G b.1 0 _ z * _) = inner ftn (G z) b.1 y
  rw [inner, turn, ← m.on y z, m.exact_z _ hz, m.mat z, transpose_mul]
  simp only [mul_assoc]

lemma through
    (reg : RegularZ w (here (G 0) b).1 cabin)
    (hy : y ∈ kThick w cabin) :
    difZ (fun z => (here (G z) b).1 y) 0 1 =
      inner ftn (G 0) (correct G b.1) y :=
  let d := m.turn_step (halo_hol m.base m.width reg hy) (inner_low m.base m.width hy)
  ((d.linear (pack _ _)).congr (Belt.deltaNear.mono (fun _ h => m.here_turn b y h))).difZ

end Spins

lemma velocity_match (m : Wheel N σ G F) :
    Set.EqOn (vary (Logbook.path G F)).1
      (here (G 0) (varB F + (correct G (F 0).1, 0))).1 (kThick N.q.width cabin) := by
  intro y hy
  rw [m.split hy, m.spins.through (m.inside _ zero_mem_delta).wide.bulk.reg hy, here_add]
  rfl

/-! ### Symmetries -/

lemma slice {u} (h : SmoothT g u) (θ) (hx : x ∈ u) : HolAt (g θ) x := by
  have e : Lab.stamp 0 g θ = g θ := by funext; simp [Lab.stamp]
  exact e ▸ stamp_hol h.smooth hx 0 θ

lemma shift_add (t x) : shiftT t x = x + ktx t 0 := by
  conv_rhs => lhs; rw [← ktx_ksp x]
  rw [← ktx_add, add_zero];rfl

lemma run_shift (G t x z) :
    run G (shiftT t x) z = shiftT t (run G x z) := by
  simp only [run_some, shiftT, ktx_zero, ksp_ktx]

lemma hood_shift (t x) : hooding (shiftT t x) = hooding x := by rw [hooding, shiftT, ksp_ktx];rfl

lemma mirror (x) : mirDisk *ᵥ x = parity x := by
  rw [mir_cell, cell_vec, neg_mulVec, one_mulVec];rfl

lemma mir_sq : mirDisk * mirDisk = 1 := by rw [mir_cell, cell_mul, neg_mul_neg, one_mul, cell_one]

lemma mir_tr : mirDiskᵀ = mirDisk := by simp [mirDisk]

lemma run_par (G x z) :
    run G (parity x) z = mirDisk *ᵥ run G x z := by
  rw [run, run, L, ← mirror, ← parityM_eq, mulVec_mulVec, mulVec_mulVec, Bridge.commute]

lemma hood_par (x) : hooding (parity x) = hooding x := by
  rw [hooding, parity, ksp_ktx, veil, dotProduct_neg, neg_dotProduct, neg_neg];rfl

namespace Spins
variable (m : Spins w G)
include m

lemma shift_y (t x) : Y G (shiftT t x) = Y G x := by
  have d := (m.speed x).add (.const (ktx t 0))
  rw [add_zero] at d
  rw [Y, Y, hood_shift, ← (m.speed (shiftT t x)).difZ, funext (run_shift G t x),
    funext (fun z => shift_add t (run G x z)), d.difZ]

lemma par_y (x) : Y G (parity x) = mirDisk *ᵥ Y G x := by
  rw [Y, Y, hood_par, mulVec_smul, ← (m.speed (parity x)).difZ, funext (run_par G x)]
  exact congrArg (_ • ·) ((m.speed x).linear (toLin' mirDisk)).difZ

lemma shift_J (t x) : Jac (Y G) (shiftT t x) = Jac (Y G) x := by
  apply Matrix.ext_of_mulVec_single; intro i
  generalize (Pi.single i 1 : KV 4) = v
  have d : HasDifZ (shiftT t) x v v := by
    rw [funext (shift_add t)]
    simpa only [add_zero] using HasDifZ.id (x := x) (v := v) |>.add (.const (ktx t 0))
  rw [← ((hol G (shiftT t x)).hasDifZ_JacR v).difZ,
    ← (d.comp (hol G _)).difZ, funext (m.shift_y t)]
  exact ((hol G x).hasDifZ_JacR v).difZ

lemma par_J (x) : Jac (Y G) (parity x) = mirDisk * Jac (Y G) x * mirDisk := by
  have e : Jac (Y G) (parity x) * mirDisk = mirDisk * Jac (Y G) x := by
    apply Matrix.ext_of_mulVec_single; intro i
    generalize (Pi.single i 1 : KV 4) = v
    have d : HasDifZ parity x v (mirDisk *ᵥ v) := by
      rw [← funext mirror]
      exact HasDifZ.id.linear (toLin' mirDisk)
    rw [← mulVec_mulVec, ← mulVec_mulVec,
      ← ((hol G (parity x)).hasDifZ_JacR _).difZ,
      ← (d.comp (hol G _)).difZ, funext m.par_y]
    exact (((hol G x).hasDifZ_JacR v).linear (toLin' mirDisk)).difZ
  rw [← e, mul_assoc, mir_sq, mul_one]

variable {a b : K} (s : SmoothT g (shell a b))
include s

lemma shift (hx : x ∈ shell a b) {t θ'}
    (e : ∀ y ∈ shell a b, g θ' (shiftT t y) = g θ y) :
    correct G g θ' (shiftT t x) = correct G g θ x := by
  have k : shiftT t x ∈ shell a b := by rw [shell_iff, shift_rad]; exact shell_iff.mp hx
  have d : shear G g θ' (shiftT t x) = shear G g θ x := by
    rw [shear, ← (m.move (slice s θ' k)).difZ]
    exact ((m.move (slice s θ hx)).congr (Belt.deltaNear.mono fun z h => by
      rw [run_shift, e _ (m.runs hx h)])).difZ
  rw [correct, correct, m.shift_J, e x hx, hood_shift, d]

lemma phase (hx : x ∈ shell a b) {θ'}
    (e : ∀ y ∈ shell a b, g θ' y = g θ y) :
    correct G g θ' x = correct G g θ x := by
  have z (x) : shiftT 0 x = x := by rw [shiftT, add_zero, ktx_ksp]
  simpa only [z] using m.shift s hx (t := 0) (θ := θ) (θ' := θ') (fun y hy => by rw [z]; exact e y hy)

lemma time {t v} (hx : ktx t v ∈ shell a b) {p θ'}
    (e : ∀ r u, ktx r u ∈ shell a b → g θ' (ktx (r+p) u) = g θ (ktx r u)) :
    correct G g θ' (ktx (t+p) v) = correct G g θ (ktx t v) := by
  have h := m.shift s hx (t := p) (θ := θ) (θ' := θ') (fun y hy => by
    simpa only [shiftT, ktx_ksp] using e (y 0) (ksp y) (by rwa [ktx_ksp]))
  simpa only [shiftT, ktx_zero, ksp_ktx] using h

lemma symm (hx : x ∈ shell a b)
    (h : ∀ y ∈ shell a b, (g θ y).IsSymm) :
    (correct G g θ x).IsSymm := by
  have d := m.move (slice s θ hx)
  have e : (shear G g θ x)ᵀ = shear G g θ x :=
    ((d.linear (transposeLinearEquiv _ _ K K).toLinearMap).congr (Belt.deltaNear.mono
      fun _ hz => (h _ (m.runs hx hz)).eq)).difZ.symm.trans d.difZ
  simp only [Matrix.IsSymm, correct, transpose_add, transpose_mul, (h x hx).eq, transpose_transpose,
    transpose_smul, e]
  abel

lemma reflected (hx : x ∈ shell a b)
    (h : ∀ y ∈ shell a b, g θ (parity y) = mirDisk * g θ y * mirDisk) :
    correct G g θ (parity x) = mirDisk * correct G g θ x * mirDisk := by
  have k : parity x ∈ shell a b := by rw [shell_iff, par_rad]; exact shell_iff.mp hx
  have d : shear G g θ (parity x) = mirDisk * shear G g θ x * mirDisk := by
    rw [shear, ← (m.move (slice s θ k)).difZ]
    let l := (LinearMap.mulRight K mirDisk).comp (LinearMap.mulLeft K mirDisk)
    apply HasDifZ.difZ
    apply ((m.move (slice s θ hx)).linear l).congr
    filter_upwards [Belt.deltaNear] with z hz
    rw [run_par, mirror, h _ (m.runs hx hz)];rfl
  have q (x : KMat 4 4) : mirDisk * (mirDisk * x) = x := by rw [← mul_assoc, mir_sq, one_mul]
  rw [correct, correct, m.par_J, h _ hx, hood_par, d]
  simp only [transpose_mul, mir_tr, mul_assoc, q, mul_add, add_mul, smul_mul_assoc, mul_smul_comm]

lemma invt (j : InvtT g (shell a b)) :
    InvtT (correct G g) (shell a b) := by
  intro θ t v hx
  simpa only [AxK.parity, ktx_zero, ksp_ktx] using m.reflected s (θ := θ) hx (fun y hy => by
    simpa only [ktx_ksp] using! j θ (y 0) (ksp y) (by rwa [ktx_ksp]))

omit s

lemma output (h : FitG σ gate g) : Output gate (correct G g) where
  phase _ hx θ j hj := m.phase h.toSmoothT hx (fun _ hy => h.phase _ hy θ j hj)
  time θ _ _ hx j hj := m.time h.toSmoothT hx (fun _ _ hy => h.time θ _ _ hy j hj)
  smooth := smooth G h.toSmoothT
  symm θ _ hx := m.symm h.toSmoothT hx (h.symm θ)
  deck θ _ _ hx := m.time h.toSmoothT hx (h.deck θ)
  invt := m.invt h.toSmoothT h.invt

lemma neutral {j : Burden} (n : NeatB ftn j) (θ) (hx : x ∈ innerShell) :
    correct G j.1 θ x = correct G j.1 0 x :=
  m.phase (n.smooth.mono Logbook.sub) hx (n.neutral θ)

end Spins

/-! ### No wall effect -/

structure Shadow (j : LabTen) : Prop where
  output : Output gate j
  van : ∀ θ x, 1/2 < srad x → j θ x = 0

lemma Spins.shadow (m : Spins w G) (h : FitG σ gate g) :
    Shadow (correct G g) :=
  ⟨m.output h, fun _ _ => dead _ _ _⟩

lemma wall_rad (t) (v : KS2) : srad (ktx t v.1) = 1 := by
  rw [Bridge.srad, ksp_ktx, KSph.krad_val]

lemma wall_band (t) (v : KS2) : ktx t v.1 ∈ band :=
  shell_iff.mpr (by rw [wall_rad]; exact ⟨gate_one.le, le_rfl⟩)

lemma wall_tip (t) (v : KS2) :
    ∀ᶠ x in FG.side (ktx t v.1), 1/2 < srad x :=
  (near_inner (x := ktx t v.1) (by rw [wall_rad]; norm_num)).filter_mono inf_le_left

lemma wall_nice (h : SmoothT g band) (ν θ t) (v : KS2) :
    niceM (Lab.stamp ν g θ) (ktx t v.1) :=
  niceM_zoom.mpr (stamp_hol h.smooth (wall_band t v) ν θ)

namespace Shadow
variable {j : LabTen} (s : Shadow j)
include s

lemma coeff (n) : coef n j = coef n 0 := by
  funext θ ⟨t, v⟩
  exact FG.coef_side (krad_eq_one.mp (KSph.krad_val v))
    (niceM_zoom.mpr (slice s.output.toSmoothT θ (wall_band t v)))
    (niceM_zoom.mpr (slice .zero θ (wall_band t v)))
    ((wall_tip t v).mono (fun _ h => s.van _ _ h)) n

lemma clean (h : FitG σ gate g) : CleanVar σ.ν g j := by
  intro θ t v
  have e := wall_nice h.toSmoothT σ.ν θ t v
  exact (clean_zero σ.ν g θ t v).congr_side (krad_eq_one.mp (KSph.krad_val v))
    e (wall_nice .zero _ _ _ _) e (wall_nice s.output.toSmoothT _ _ _ _) (EventuallyEq.refl ..)
    ((wall_tip t v).mono fun _ h' => (s.van _ _ h').symm)

lemma ddrive (σ) : dDrive σ j = dDrive σ 0 := by rw [dDrive, dDrive, s.coeff]

lemma response (σ) (g) : dmom σ g j = 0 := by
  rw [← (dmom_linear σ g).zero, dmom, dmom, s.ddrive, s.coeff]

lemma fit (h : FitG σ gate g) : FitH σ gate j :=
  let k := FitH.zero h.pos gate_nn gate_one
  ⟨s.output.toSmoothT, h.radii, h.pos, s.output.symm, s.output.deck, s.output.invt, by
    obtain ⟨u, m, p⟩ := exists_between (max_lt gate_one (by norm_num : (1 : K)/2<1))
    refine ⟨u, ⟨(max_lt_iff.mp m).1, p⟩, fun θ x hx => ?_⟩
    rw [FG.RadialVar, s.van _ _ ((max_lt_iff.mp m).2.trans_le (shell_iff.mp hx).1), zero_mulVec],
    (s.coeff _).trans k.coef1, by rw [s.ddrive]; exact k.atf, by rw [s.ddrive]; exact k.odd⟩
end Shadow

/-! ### Exterior vacuum -/

open WAction

namespace Spins
variable (m : Spins w G)
include m

lemma rate (x) : Y G x ⬝ᵥ dz K kZ x = 0 := by
  have e := ((m.move (hol_z x)).congr
    (g := fun _ => kZ x) (Belt.deltaNear.mono (fun _ h => m.exact_z x h))).difZ
  rw [difZ_const, (hol_z x).difZ_eq_sum_DR] at e
  have i : velocity G *ᵥ x ⬝ᵥ dz K kZ x = 0 := by exact e.symm
  rw [Y, smul_dotProduct, i, smul_zero]

lemma stamped (s : SmoothT g band) (hx : x ∈ band) (ν θ) :
    Lab.stamp ν (correct G g) θ x = wLie .ric (Y G) 0 (Lab.stamp ν g θ) x := by
  have h := stamp_hol s.smooth hx ν θ
  have i : difZ (Lab.stamp ν g θ) x (velocity G *ᵥ x) = shear G g (θ+x 0 • ν) x := by
    rw [shear, ← (m.move h).difZ]
    exact ((m.move (slice s (θ+x 0 • ν) hx)).congr (Eventually.of_forall fun _ => by
      rw [Lab.stamp, run_time])).difZ
  simp only [wLie, Pi.zero_apply, mul_zero, zero_smul, sub_zero]
  rw [Spy.lie_eval (niceM_zoom.mpr h), add_comm (difZ ..)]
  rw [show Y G x = hooding x • _ from rfl, h.difZ_dir_smul, i];rfl

end Spins

lemma vac_lie {f : Inn} (h : f =ᶠ[hood x] 0) (X) :
    wLie .den X 0 f x = 0 := by
  have e : dm f x = 0 := (dm_congr (niceM_zoom.mpr (.const _)) h.symm).symm.trans (dm_const ..)
  simp only [wLie, Pi.zero_apply, mul_zero, zero_smul, sub_zero, lieDen, e, hood_self h]
  ext; simp [EE.lieDen]

abbrev OpenAir (x : KV 4) := ∀ᶠ y in nhdsZ x, y ∈ exterior

lemma air (hx : OpenAir x) : x ∈ exterior := of_eventually_nhdsZ hx

lemma fresh (hx : OpenAir x) : kZ x ≠ 0 := by
  apply zone_nonzero
  refine ((shell_iff.mp (air hx)).2).lt_of_ne ?_
  intro e
  obtain ⟨p, r⟩ := hx
  obtain ⟨q, h⟩ := exists_price x
  obtain ⟨t, k⟩ := exists_gt (p-q)
  have y : (1+mon t) • x ∈ exterior := by
    apply r
    rw [mem_disc, add_smul, one_smul, add_sub_cancel_left]
    zprice [h, k]
  have a := (shell_iff.mp y).2
  rw [Bridge.srad, ksp_smul, krad_smul, ← Bridge.srad, e, mul_one,
    abs_of_pos (add_pos zero_lt_one (mon_pos _))] at a
  linarith only [a, mon_pos t]

lemma extend {j : LabTen} (s : SmoothT j band)
    (e : ∀ θ x, OpenAir x → j θ x = 0)
    (θ) (hx : x ∈ exterior) : j θ x = 0 := by
  obtain ⟨u, h⟩ := slice s θ (beyond hx)
  obtain ⟨y, d, k⟩ := Bridge.inside (gate_nn.trans gate_middle.le) room hx u
  apply (h.center d).eqOn_disc_of_eventuallyEq (.const _)
    ((eventually_eventually_nhdsZ k).mono (e θ))
  rw [disc_eq d]; exact mem_disc_self

abbrev den (k : Inn) := WAction.T .den kZ (vol k) k

section
variable (f : FitG σ gate g)
variable (v : ∀ θ x, x ∈ exterior → res σ.ν g θ x = 0)

include v in
lemma vac (hx : OpenAir x) (θ) :
    den (Lab.stamp σ.ν g θ) =ᶠ[hood x] 0 := by
  rw [hood_zoom]
  filter_upwards [eventually_eventually_nhdsZ hx] with y hy
  have nz : ADS.Collar.z y ≠ 0 := fresh hy
  have e := v (θ+y 0 • σ.ν) y (air hy)
  rw [res, Lab.stamped, unstamp, FG.res, add_sub_cancel_right, FG.stripM_of_ne nz] at e
  exact (smul_eq_zero_iff_right (inv_ne_zero (pow_ne_zero _ nz))).mp e

include f

lemma metric (hx : OpenAir x) (θ) :
    IsMetricAt (Lab.stamp σ.ν g θ) x :=
  ⟨niceM_zoom.mpr (stamp_hol f.smooth (beyond (air hx)) _ _), by
    rw [hood_zoom]
    exact hx.mono fun _ hy => f.symm _ _ (beyond hy), f.det _ _ (beyond (air hx))⟩

include v

variable (m : Spins w G)
include m

lemma inert (hx : OpenAir x) (θ) :
    let k := Lab.stamp σ.ν g θ
    dT .den kZ (vol k) k (Lab.stamp σ.ν (correct G g) θ) x = 0 := by
  intro k
  have n := metric f hx θ
  have r := WAction.Theory.interior (by simp) (nice_z x) n (fresh hx)
  have law : MotionLaws kZ (vol k) k x (Y G) 0 :=
    r.motion n.isVolumeAt (niceV_zoom.mpr (hol G x)) (nice_const _)
      (Eventually.of_forall fun y => by rw [m.rate, Pi.zero_apply, smul_zero])
  have e := law.lie_T .den
  refine ((dT_slot .den kZ (vol k) k x).congr ?_ ?_).trans
    (e.symm.trans (vac_lie (vac v hx θ) _))
  · exact niceM_zoom.mpr (stamp_hol (m.output f).smooth (beyond (air hx)) _ _)
  · rw [hood_zoom]
    exact hx.mono fun _ hy => m.stamped f.toSmoothT (beyond hy) σ.ν θ

lemma harmless (c : Clean σ.ν g) (θ) (hx : x ∈ exterior) :
    linRes σ.ν g (correct G g) θ x = 0 := by
  have o := m.shadow f
  refine extend (DetuneTheory.output_linRes f (o.fit f) c (o.clean f)).toSmoothT ?_ θ hx
  intro φ y hy
  have n : ADS.Collar.z y ≠ 0 := fresh hy
  rw [linRes, stamped₂, unstamp, FG.dres, FG.stripM_of_ne n]
  exact smul_eq_zero_of_right _ (inert f v m hy _)

end

/-! ## The trimmed derivative -/

def adjusted (G : K → Frame) (F : K → Burden) : Burden :=
  varB F + (correct G (F 0).1, 0)

section
variable (t : Trail N σ G F)
include t

lemma trimmed : Trim N σ G F (adjusted G F) := by
  have w := wheeling t
  have m := walk t
  have n := m.current
  have s := w.spins.shadow n.fit
  have k := s.fit n.fit
  obtain ⟨_, l⟩ := m.pencil
  have p : FitH σ gate (varB F).1 := l.fit
  apply m.trimmed
  refine ⟨p.add k, l.clean.add (s.clean n.fit) p k, ?_, ?_, ?_, velocity_match w, ?_⟩
  · rw [adjusted, Prod.fst_add, dDrive_add]
    simp only [s.ddrive, dDrive_zero, add_zero]
  · rw [adjusted, Prod.fst_add, (dmom_linear _ _).add p.wall_smooth k.wall_smooth, s.response, add_zero]
  · intro φ y hy
    simp only [adjusted, Prod.fst_add, Pi.add_apply]
    rw [m.neutral φ y hy, w.spins.neutral n.neat φ hy]
  · simp [adjusted]

lemma still {χ} (k : PathTone N χ)
    (h : ∀ z ∈ delta, Quiet N σ (G z) (F z) (χ z)) :
    SameB ftn
      (dLoad N σ (G 0) (F 0) (χ 0) (adjusted G F) +
        feed N σ (G 0) (F 0) (Kiosk.variation χ)) 0 := by
  have m := walk t
  refine (m.variation k (trimmed t) (fun z hz => .inr (h z hz).van) ?_).silent
    (fun z hz => (h z hz).van)
  intro θ x hx
  have w := (wheeling t).spins
  have q := h _ zero_mem_delta
  obtain ⟨_, l⟩ := m.pencil
  have p : FitH σ gate (varB F).1 := l.fit
  rw [adjusted, Prod.fst_add]
  refine Eq.symm ((linRes_linear q.fit θ (beyond hx)).add p.toSmoothT
    (w.output q.fit).toSmoothT |>.trans ?_)
  rw [harmless q.fit (vacant q) w q.cleanG θ hx, add_zero]
end

end Motion

theorem makeCollarTheory : Screen.CollarTheory where
  cabin_room := Logbook.room
  ledger := Logbook.booked
  aligned_dLoad := Logbook.aligned
  balance := Logbook.balance
  cabin_path i p a h := Motion.Wheel.ready ⟨i, p, a, h⟩
  fixed := Logbook.fixed
  var_load t k := Logbook.varyLoad t k
  trim t k h := ⟨_, Motion.trimmed t, Motion.still t k h⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Kin.makeCollarTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin

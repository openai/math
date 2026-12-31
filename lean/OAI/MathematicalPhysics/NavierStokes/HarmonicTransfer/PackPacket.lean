module

public import Mathlib.Analysis.Normed.Ring.Ultra
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConvergentFamilies
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigonometricField
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frequency
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Time
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Cylindrical packets

Summable families indexed by the universal `Label`, with coefficients in
our space of fields. Each coefficient goes with an implicit angular factor
`exp(i m θ)`; the other carriers (time and axial) are included in the
coefficient itself. Here we collect basic operations including differentiating
always referring to the physical field (factor included).

We then introduce the horizontal frame and reduction (for mean fluxes), and
panels: tiles with the standard horizontal domain and caps, possibly with more
variables.

Also: open scoped FastPack to activate instance caches (aliases, reducible for data).
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField

section

variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X}

namespace FastPack

-- Packets
fast_pack (Pack Label (TrigonometricField b))

end FastPack

end

/-! ## Packets -/

section
open scoped FastPack

variable [Scale] {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Packets of carrier waves. -/
abbrev Packet (b : Tile X) := Pack Label (TrigonometricField b)

namespace Packet
variable {b : Tile X}

/-- Packet restricted to a point. -/
def ev (x : X) : Packet b →+* Pack Label 𝓒 :=
  Pack.ringLift (TrigonometricField.evL x) rfl fun _ _ => rfl

@[simp] theorem ev_apply (x : X) (f : Packet b) (i) : ev x f i = f i x := rfl

theorem ext_ev {f g : Packet b} (h : ∀ x ∈ b.dom, ev x f = ev x g) : f = g :=
  Pack.ext fun i => TrigonometricField.ext fun x hx => DFunLike.congr_fun (h x hx) i

@[fun_prop]
theorem continuous_ev (x : X) : Continuous (ev x : Packet b → _) :=
  (Pack.map (TrigonometricField.evL x)).continuous

theorem norm_at_le (f : Packet b) (i) (x : X) : ‖f i x‖ ≤ ‖f‖ :=
  ((f i).norm_apply_le _).trans (f.norm_apply_le i)

theorem norm_le {f : Packet b} {C : ℝ} (h : ∀ i x, x ∈ b.dom → ‖f i x‖ ≤ C) : ‖f‖ ≤ C :=
  Pack.norm_le fun i => TrigonometricField.norm_le (h i)

theorem norm_ev_le (x : X) (f : Packet b) : ‖ev x f‖ ≤ ‖f‖ :=
  Pack.norm_le fun i => norm_at_le f i x

theorem norm_le_ev {f : Packet b} {C : ℝ} (h : ∀ x ∈ b.dom, ‖ev x f‖ ≤ C) : ‖f‖ ≤ C :=
  norm_le fun i x hx => ((ev x f).norm_apply_le i).trans (h x hx)

private lemma ev_mul (f g : Packet b) (i) (x : X) : (f * g) i x = (ev x f * ev x g) i :=
  DFunLike.congr_fun (map_mul (ev x) f g) i

theorem mul_at (f g : Packet b) (i) (x : X) :
    (f * g) i x = ∑' j, f j x * g (i - j) x := by
  rw [ev_mul, Pack.mul_apply]
  rfl

theorem norm_mul_at_le {f g : Packet b} {i} {x : X} {C : ℝ}
    (h : ∀ j k, j + k = i → ‖f j x * g k x‖ ≤ C) : ‖(f * g) i x‖ ≤ C := by
  rw [ev_mul]
  exact Pack.norm_mul_apply_le h

theorem mul_at_zero {f g : Packet b} {i} {x : X}
    (h : ∀ j k, j + k = i → f j x * g k x = 0) : (f * g) i x = 0 := by
  rw [ev_mul]
  exact Pack.mul_apply_eq_zero h

@[simp] theorem ev_star (x : X) (f : Packet b) : ev x (star f) = star (ev x f) := rfl

@[simp]
theorem ev_single (x : X) (i) (f : TrigonometricField b) :
    ev x (Pack.single i f) = Pack.single i (f x) :=
  Pack.map_single (TrigonometricField.evL x) i f

/-- Directional derivative. -/
def pd (v : X) : Packet b →L[𝓒] Packet b := Pack.map (TrigonometricField.pd v)

@[simp] theorem pd_apply (v : X) (f : Packet b) (i) : pd v f i = TrigonometricField.pd v (f i) := rfl

theorem pd_bound {v : X} (hv : v ∈ b.cap) (f : Packet b) : ‖pd v f‖ ≤ ‖f‖ :=
  Pack.norm_le fun i => (TrigonometricField.pd_bound hv (f i)).trans (f.norm_apply_le i)

theorem pd_comm (v w : X) (f : Packet b) : pd v (pd w f) = pd w (pd v f) :=
  Pack.ext fun _ => TrigonometricField.pd_comm _ _ _

theorem pd_star (v : X) (f : Packet b) : pd v (star f) = star (pd v f) :=
  Pack.ext fun _ => TrigonometricField.pd_star _ _

theorem pd_add_dir (v w : X) (f : Packet b) : pd (v + w) f = pd v f + pd w f :=
  Pack.ext fun _ => TrigonometricField.pd_add_dir _ _ _

theorem pd_smul_dir (t : 𝓡) (v : X) (f : Packet b) : pd (t • v) f = t • pd v f :=
  Pack.ext fun _ => TrigonometricField.pd_smul_dir _ _ _

theorem pd_mul (v : X) (f g : Packet b) : pd v (f * g) = pd v f * g + f * pd v g :=
  Pack.lift_deriv _ (TrigonometricField.pd_mul v) _ _

theorem pd_single (v : X) (i) (f : TrigonometricField b) :
    pd v (Pack.single i f) = Pack.single i (TrigonometricField.pd v f) :=
  Pack.map_single ..

theorem pd_part (v : X) (p : Label → Prop) (f : Packet b) :
    pd v (f.part p) = (pd v f).part p :=
  Pack.map_part ..

theorem pd_zero_dir (f : Packet b) : pd 0 f = 0 :=
  Pack.ext fun _ => TrigonometricField.pd_zero_dir _

theorem pd_one (v : X) : pd v (1 : Packet b) = 0 := by
  simpa using pd_mul v (1 : Packet b) 1

theorem star_scale (f : Packet b) {a : Label → 𝓒} {r : ℝ} (ha : ∀ i, ‖a i‖ ≤ r)
    (hs : ∀ i, a (-i) = star (a i)) :
    star (Pack.scale a ha f) = Pack.scale a ha (star f) := by
  refine Pack.ext fun i => ?_
  rw [Pack.star_apply, Pack.scale_apply, hs, star_smul, star_star]
  rfl

theorem star_part (f : Packet b) {p : Label → Prop} (hs : ∀ i, p (-i) ↔ p i) :
    star (f.part p) = (star f).part p := by
  classical
  refine Pack.ext fun i => ?_
  rw [Pack.star_apply, Pack.part_apply, Pack.part_apply, Pack.star_apply]
  simp only [hs, apply_ite star, star_zero]

theorem part_coeff (p : Label → Prop) (f : Packet b) (i : Label) :
    ∃ c : 𝓒, f.part p i = c • f i := by
  classical
  rw [Pack.part_apply]
  split
  · exact ⟨1, (one_smul _ _).symm⟩
  · exact ⟨0, (zero_smul _ _).symm⟩

theorem pd_scale (v : X) (f : Packet b) {a : Label → 𝓒} {r : ℝ} (ha : ∀ i, ‖a i‖ ≤ r) :
    pd v (Pack.scale a ha f) = Pack.scale a ha (pd v f) :=
  Pack.ext fun _ => map_smul (TrigonometricField.pd v) _ _

end Packet

namespace Label

/-- The angular multiplier. -/
def im : Label →+ 𝓒 where
  toFun i := cI * m i
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]

theorem im_eq (i : Label) : im i = cI * m i := rfl

theorem norm_im_le (i : Label) : ‖im i‖ ≤ 1 := by
  rw [im_eq, norm_mul, norm_cI, one_mul]
  exact IsUltrametricDist.norm_intCast_le_one ..

@[simp] theorem star_im (i : Label) : star (im i) = -im i := by simp [im_eq, neg_mul (α := 𝓒)]

theorem norm_im_smul_le {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓒 E] (i : Label) (x : E) :
    ‖im i • x‖ ≤ ‖x‖ := by
  rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_im_le i)

end Label

namespace Packet
variable {b : Tile X}

/-- Angular derivative. -/
def da : Packet b →L[𝓒] Packet b :=
  Pack.scale Label.im Label.norm_im_le

@[simp] theorem da_apply (f : Packet b) (i) : da f i = Label.im i • f i := rfl

theorem da_bound (f : Packet b) : ‖da f‖ ≤ ‖f‖ :=
  Pack.norm_le fun i => (Label.norm_im_smul_le i (f i)).trans (f.norm_apply_le i)

theorem da_mul (f g : Packet b) : da (f * g) = da f * g + f * da g :=
  Pack.scale_mul ..

theorem pd_da (v : X) (f : Packet b) : pd v (da f) = da (pd v f) :=
  pd_scale v f Label.norm_im_le

theorem da_star (f : Packet b) : da (star f) = star (da f) :=
  (star_scale f Label.norm_im_le (fun i => by simp)).symm

theorem da_single (i) (f : TrigonometricField b) :
    da (Pack.single i f) = Pack.single i (Label.im i • f) :=
  Pack.scale_single ..

theorem da_part (p : Label → Prop) (f : Packet b) :
    da (f.part p) = (da f).part p := by
  refine Pack.ext fun i => ?_
  by_cases p i <;> simp [*]

theorem da_map {c : Tile Y} (l : TrigonometricField b →L[𝓒] TrigonometricField c) (f : Packet b) :
    da (Pack.map l f) = Pack.map l (da f) :=
  Pack.ext fun _ => (map_smul l _ _).symm

theorem da_one : da (1 : Packet b) = 0 := by
  simpa using da_mul (1 : Packet b) 1

end Packet

end

/-!
## The horizontal frame

We always use a left-associated product, with time and axial coordinate as
the first two factors. To state results without knowing the number of factors,
we only remember the horizontal coordinate frame.
-/

section
open scoped FastPack

variable [Scale] {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

variable (X) in
/-- Horizontal coordinates and directions. -/
class Frame where
  t : X →L[𝓡] 𝓡
  z : X →L[𝓡] 𝓡
  et : X
  ez : X
  t_et : t et = 1
  t_ez : t ez = 0
  z_et : z et = 0
  z_ez : z ez = 1

variable [Frame X]

namespace Frame

attribute [simp] t_et t_ez z_et z_ez

instance (priority := high) : Frame (𝓡 × 𝓡) where
  t := .fst _ _ _
  z := .snd _ _ _
  et := (1, 0)
  ez := (0, 1)
  t_et := rfl
  t_ez := rfl
  z_et := rfl
  z_ez := rfl

theorem t_base (x : 𝓡 × 𝓡) : t x = x.1 := rfl
theorem z_base (x : 𝓡 × 𝓡) : z x = x.2 := rfl
theorem et_base : et = ((1, 0) : 𝓡 × 𝓡) := rfl
theorem ez_base : ez = ((0, 1) : 𝓡 × 𝓡) := rfl

instance : Frame (X × Y) where
  t := t.comp (.fst _ _ _)
  z := z.comp (.fst _ _ _)
  et := (et, 0)
  ez := (ez, 0)
  t_et := t_et
  t_ez := t_ez
  z_et := z_et
  z_ez := z_ez

theorem t_prod (x : X × Y) : t x = t x.1 := rfl
theorem z_prod (x : X × Y) : z x = z x.1 := rfl
theorem et_prod : et = ((et, 0) : X × Y) := rfl
theorem ez_prod : ez = ((ez, 0) : X × Y) := rfl

def setT (x : X) (a : 𝓡) : X := x + (a - t x) • et
def setZ (x : X) (a : 𝓡) : X := x + (a - z x) • ez

@[simp] theorem t_setT (x : X) (a : 𝓡) : t (setT x a) = a := by simp [setT]
@[simp] theorem t_setZ (x : X) (a : 𝓡) : t (setZ x a) = t x := by simp [setZ]
@[simp] theorem z_setT (x : X) (a : 𝓡) : z (setT x a) = z x := by simp [setT]
@[simp] theorem z_setZ (x : X) (a : 𝓡) : z (setZ x a) = a := by simp [setZ]
@[simp] theorem setT_same (x : X) : setT x (t x) = x := by simp [setT]
@[simp] theorem setZ_same (x : X) : setZ x (z x) = x := by simp [setZ]
@[simp] theorem setT_setT (x : X) (a b : 𝓡) : setT (setT x a) b = setT x b := by
  simp [setT, add_assoc, ← add_smul]
@[simp] theorem setZ_setZ (x : X) (a b : 𝓡) : setZ (setZ x a) b = setZ x b := by
  simp [setZ, add_assoc, ← add_smul]

theorem setT_base (x : 𝓡 × 𝓡) (a : 𝓡) : setT x a = (a, x.2) := by
  ext <;> simp [setT, et_base, t_base]

theorem setZ_base (x : 𝓡 × 𝓡) (a : 𝓡) : setZ x a = (x.1, a) := by
  ext <;> simp [setZ, ez_base, z_base]

theorem setT_prod (x : X × Y) (a : 𝓡) : setT x a = (setT x.1 a, x.2) := by
  ext <;> simp [setT, et_prod, t_prod]

theorem setZ_prod (x : X × Y) (a : 𝓡) : setZ x a = (setZ x.1 a, x.2) := by
  ext <;> simp [setZ, ez_prod, z_prod]

end Frame

variable {X₀ : ℕ → Type} [Model X X₀] {b : Tile X}

namespace TrigonometricField

abbrev dt : TrigonometricField b →L[𝓒] TrigonometricField b := pd Frame.et
abbrev dz : TrigonometricField b →L[𝓒] TrigonometricField b := pd Frame.ez

end TrigonometricField

namespace Packet

abbrev dt : Packet b →L[𝓒] Packet b := pd Frame.et
abbrev dz : Packet b →L[𝓒] Packet b := pd Frame.ez

/-- Angular mean. -/
def mean : Packet b →L[𝓒] Packet b := Pack.partL _ (Label.m · = 0)

/-- Complement of angular mean. -/
def pane : Packet b →L[𝓒] Packet b := Pack.partL _ (Label.m · ≠ 0)

/-- K-label projection. -/
def kp : Packet b →L[𝓒] Packet b := Pack.partL _ Label.isK

end Packet

namespace Label

open Classical in
/-- Scale for reducing mean-mode fluxes. -/
def cr (i : Label) : 𝓒 :=
  if isK i ∧ m i = 0 then K else if isD i ∧ m i = 0 then kd else 1

theorem one_le_norm_cr (i : Label) : 1 ≤ ‖cr i‖ := by
  unfold cr
  split_ifs
  · simpa using (show 1 ≤ ‖K‖ by tfast)
  · simpa using (show 1 ≤ ‖kd‖ by tfast)
  · simp

theorem norm_cr_le (i : Label) : ‖cr i‖ ≤ ‖K‖ := by
  unfold cr
  split_ifs
  · simp
  · simpa using (show ‖kd‖ ≤ ‖K‖ by tfast)
  · simpa using (show 1 ≤ ‖K‖ by tfast)

theorem norm_inv_cr_le (i : Label) : ‖(cr i)⁻¹‖ ≤ 1 := by
  rw [norm_inv]; exact inv_le_one_of_one_le₀ (one_le_norm_cr i)

@[simp] theorem cr_ne (i : Label) : cr i ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (one_le_norm_cr i))

end Label

namespace Packet

def boost : Packet b →L[𝓒] Packet b :=
  Pack.scale Label.cr Label.norm_cr_le

def relax : Packet b →L[𝓒] Packet b :=
  Pack.scale (fun i => (Label.cr i)⁻¹) Label.norm_inv_cr_le

/-- Reduction: take a scaled axial derivative on the mean. -/
def red : Packet b →L[𝓒] Packet b := sealImpl (relax.comp (dz.comp mean) + pane)

/-- Axial derivative given reduction. -/
def gz : Packet b →L[𝓒] Packet b := sealImpl (boost.comp mean + dz.comp pane)

theorem red_eq (f : Packet b) : red f = relax (dz (mean f)) + pane f := by
  rw [red, sealImpl_eq]
  rfl

theorem gz_eq (f : Packet b) : gz f = boost (mean f) + dz (pane f) := by
  rw [gz, sealImpl_eq]
  rfl

end Packet

end

/-! ## Panels -/

open Set Filter Topology

variable [Scale] {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- The axial line (unbounded). -/
def zTile : Tile 𝓡 :=
  Tile.full (‖K‖⁻¹) (inv_pos.mpr (norm_pos_iff.mpr (cpowN_pos _).ne'))

@[simp] theorem zTile_dom : zTile.dom = univ := rfl
theorem zTile_cap : zTile.cap = {v | ‖v‖ ≤ ‖K‖⁻¹} := rfl

namespace FastPack

-- Concrete caches: shorten the tile parameters for the frames we use most.
-- Naming the canonical product structures can significantly shrink expressions
-- (particularly for rewrites with packets).
local macro "frame_space " X:term:max : command => `(
  fast_instances $X [NormedAddCommGroup]
  @[reducible] scoped instance (priority := high) :
      @NormedSpace 𝓡 $X _ NormedAddCommGroup.toSeminormedAddCommGroup := inferInstance
  scoped instance (priority := high) : FiniteDimensional 𝓡 $X := inferInstance
  -- Carry through the inferred product model family unchanged.
  @[reducible] scoped instance (priority := high + 1) :
      type_of% (inferInstance : Model $X _) := inferInstance)

local macro "frame_prod " X:term:max : command => `(
  frame_space $X
  fast_instances $X [Frame])

frame_space (𝓡 × 𝓡)
frame_prod ((𝓡 × 𝓡) × 𝓡)
frame_prod (((𝓡 × 𝓡) × 𝓡) × 𝓡)
frame_prod ((((𝓡 × 𝓡) × 𝓡) × 𝓡) × 𝓡)
frame_prod (((((𝓡 × 𝓡) × 𝓡) × 𝓡) × 𝓡) × 𝓡)

end FastPack

open scoped FastPack

/-- Horizontal tile: short time × axial line. -/
abbrev slab : Tile (𝓡 × 𝓡) := timeTile.prod zTile

/-- Horizontal packets. -/
abbrev Skt := Packet slab

theorem slab_mem {x : 𝓡 × 𝓡} : x ∈ slab.dom ↔ x.1 ∈ timeTile.dom := by simp [slab]

variable [Frame X]

open HarmonicTransfer.Frame

/-- Tile possessing horizontal coordinates with standard ranges. -/
class Panel (b : Tile X) : Prop where
  t_dom : ∀ {x}, x ∈ b.dom → t x ∈ timeTile.dom
  setT_dom : ∀ {x s}, x ∈ b.dom → s ∈ timeTile.dom → setT x s ∈ b.dom
  setZ_dom : ∀ {x s}, x ∈ b.dom → setZ x s ∈ b.dom
  t_cap : ∀ {v}, v ∈ b.cap → ‖t v‖ ≤ ‖K‖⁻¹
  z_cap : ∀ {v}, v ∈ b.cap → ‖z v‖ ≤ ‖K‖⁻¹
  setT_cap : ∀ {v s}, v ∈ b.cap → ‖s‖ ≤ ‖K‖⁻¹ → setT v s ∈ b.cap
  setZ_cap : ∀ {v s}, v ∈ b.cap → ‖s‖ ≤ ‖K‖⁻¹ → setZ v s ∈ b.cap

instance : Panel slab where
  t_dom hx := hx.1
  setT_dom _ hs := by simpa only [slab_mem, setT_base]
  setZ_dom hx := by rw [setZ_base]; exact ⟨hx.1, trivial⟩
  t_cap hv := hv.1
  z_cap hv := hv.2
  setT_cap hv hs := by rw [setT_base]; exact ⟨hs, hv.2⟩
  setZ_cap hv hs := by rw [setZ_base]; exact ⟨hv.1, hs⟩

instance (a : Tile X) [Panel a] (c : Tile Y) : Panel (a.prod c) where
  t_dom hx := by rw [t_prod]; exact Panel.t_dom hx.1
  setT_dom hx hs := by rw [setT_prod]; exact ⟨Panel.setT_dom hx.1 hs, hx.2⟩
  setZ_dom hx := by rw [setZ_prod]; exact ⟨Panel.setZ_dom hx.1, hx.2⟩
  t_cap hv := by rw [t_prod]; exact Panel.t_cap hv.1
  z_cap hv := by rw [z_prod]; exact Panel.z_cap hv.1
  setT_cap hv hs := by rw [setT_prod]; exact ⟨Panel.setT_cap hv.1 hs, hv.2⟩
  setZ_cap hv hs := by rw [setZ_prod]; exact ⟨Panel.setZ_cap hv.1 hs, hv.2⟩

namespace Panel
variable {b : Tile X} [Panel b]

theorem et_cap {s : 𝓡} (hs : ‖s‖ ≤ ‖K‖⁻¹) : s • et ∈ b.cap := by
  simpa [setT] using setT_cap (mem_of_mem_nhds b.cap_mem) hs

theorem ez_cap {s : 𝓡} (hs : ‖s‖ ≤ ‖K‖⁻¹) : s • ez ∈ b.cap := by
  simpa [setZ] using setZ_cap (mem_of_mem_nhds b.cap_mem) hs

variable {s : 𝓡} {x v : X}

theorem step_et_mem (hx : x ∈ b.dom) (hs : t x + s ∈ timeTile.dom) :
    x + s • et ∈ b.dom := by
  simpa [setT] using setT_dom hx hs

theorem step_ez_mem (hx : x ∈ b.dom) (s : 𝓡) : x + s • ez ∈ b.dom := by
  simpa [setZ] using setZ_dom (s := z x + s) hx

theorem step_t_cap (x) (hv : v ∈ b.cap) (hs : ‖s‖ ≤ 1) :
    ‖t (x + s • v) - t x‖ ≤ ‖K‖⁻¹ := by
  rw [map_add, add_sub_cancel_left, map_smul]
  exact um_smul_left hs (t_cap hv)

theorem step_z_cap (x) (hv : v ∈ b.cap) (hs : ‖s‖ ≤ 1) :
    ‖z (x + s • v) - z x‖ ≤ ‖K‖⁻¹ := by
  rw [map_add, add_sub_cancel_left, map_smul]
  exact um_smul_left hs (z_cap hv)

end Panel

/-- Weaker cap condition also for variable time slabs. -/
class FrameCap (b : Tile X) : Prop where
  et_cap : ∀ {s : 𝓡}, ‖s‖ ≤ ‖K‖⁻¹ → s • et ∈ b.cap
  ez_cap : ∀ {s : 𝓡}, ‖s‖ ≤ ‖K‖⁻¹ → s • ez ∈ b.cap

instance (priority := low) (b : Tile X) [Panel b] : FrameCap b :=
  ⟨Panel.et_cap, Panel.ez_cap⟩

instance (a : Tile X) [FrameCap a] (c : Tile Y) : FrameCap (a.prod c) where
  et_cap hs := ⟨FrameCap.et_cap hs, by simpa [et_prod] using mem_of_mem_nhds c.cap_mem⟩
  ez_cap hs := ⟨FrameCap.ez_cap hs, by simpa [ez_prod] using mem_of_mem_nhds c.cap_mem⟩

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes

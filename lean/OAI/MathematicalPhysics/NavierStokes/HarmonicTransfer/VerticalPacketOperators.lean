module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketFieldsAndMoments
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Integral
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoordinatesAcrossLayer
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigonometricField

/-!
# Vertical packet operators

See `HarmonicTransfer.Integral` for the Euler-Maclaurin convention. Here these are
bundled at the packet level. We use positive integrals on the strips, even
if the coordinate `q` runs backwards. These act one coefficient at a time.
Compare A14.2 and A16.4 in Paper II.

* **Y**: cell coordinate, on an η-grid of cell indices.
* **Q**: local coordinate inside each cell (strip coordinate).
* **singular**: derived operators with singular kernel for the rigid pad
  model at the end. Estimates there: see `SingularBasic`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open scoped FastPack
open Analysis.AsymptoticField ContinuousLinearMap

variable [Scale]

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {a : Tile X}

/-! ## Common to both coordinates -/

section
variable {Y : Type} {Y₀ : ℕ → Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {b : Tile Y} {φ : X → Y}

private theorem pull_mul (h : a.Maps b φ) (f g : Packet b) :
    Pack.map (TrigonometricField.pull h) (f * g) = Pack.map
      (TrigonometricField.pull h) f * Pack.map (TrigonometricField.pull h) g :=
  Pack.lift_mul _ _ _ (TrigonometricField.pull_mul h) _ _

private theorem pull_one (h : a.Maps b φ) :
    Pack.map (TrigonometricField.pull h) 1 = (1 : Packet a) := by
  rw [← Pack.single_zero_one, Pack.map_single, TrigonometricField.pull_one, Pack.single_zero_one]

end

section
variable {b : Band}

private theorem pull_integ (l r) (f : Packet (a.prod b.tile)) (g : Packet a) :
    Pack.map (b.integ l r) (f * Pack.map TrigonometricField.fst g) =
      Pack.map (b.integ l r) f * g := by
  refine Pack.ext (fun i => ?_)
  have h₁ := (Pack.hasSum_mul f (Pack.map TrigonometricField.fst g) i).map _ (b.integ l r).continuous
  simp only [Function.comp_def, Pack.map_apply, b.integ_mul_fst] at h₁
  exact h₁.unique (Pack.hasSum_mul (Pack.map (b.integ l r) f) g i)

end

/-! ## Cell operators -/

/-- Lift base data to a cell packet (constant along the y-axis). -/
def liftY : Packet a →L[𝓒] a.Ypk := Pack.map TrigonometricField.fst

/-- Evaluation at height `y` (clipped if outside `yBand.dom`). -/
def dipY (y : 𝓡) : a.Ypk →L[𝓒] Packet a := Pack.map (TrigonometricField.slice y)

/-- Cell-axis derivative. -/
def dy : a.Ypk →L[𝓒] a.Ypk := Pack.map (TrigonometricField.pd (0, 1))

/-- Primitive along the y-axis (from zero). -/
def priY : a.Ypk →L[𝓒] a.Ypk := Pack.map yBand.prim

/-- Block integral along the y-axis. -/
def intY (b : Block) : a.Ypk →L[𝓒] Packet a := Pack.map (yBand.integ 0 b.len)

/-- Prefix inside one block. On single-cell edges drop the virtual part
(`y` acts only as a parameter in that block). -/
def lowY (b : Block) : a.Ypk →L[𝓒] a.Ypk := if b.edge then 0 else priY

/-- Suffix inside one block (complementary to `lowY`). -/
def uppY (b : Block) : a.Ypk →L[𝓒] a.Ypk := liftY.comp (intY b) - lowY b

/-- Discrete (Euler–Maclaurin) correction for the density on the y-axis. -/
def emY : a.Ypk →L[𝓒] a.Ypk := Pack.map (yBand.em eta)

/-- Prefix primitive (previous blocks in full plus within-block primitive).
On EMC densities at cell index `y` this gives cumulative up to but excluding
the current cell. -/
def startY (b : Block) : (Block → a.Ypk) →L[𝓒] a.Ypk :=
  (liftY (a := a)).comp (∑ c, if c < b then (intY (a := a) c).comp (proj c) else 0) +
  (lowY b).comp (proj b)

/-- Suffix primitive; includes current cell. -/
def tailY (b : Block) : (Block → a.Ypk) →L[𝓒] a.Ypk :=
  (liftY (a := a)).comp (∑ c, if b < c then (intY (a := a) c).comp (proj c) else 0) +
  (uppY b).comp (proj b)

/-- Sum of block integrals. -/
def totalY : (Block → a.Ypk) →L[𝓒] Packet a :=
  ∑ c, (intY (a := a) c).comp (proj c)

/-! ## Cell formulas -/

theorem lowY_apply (b : Block) (f : a.Ypk) :
    lowY b f = if b.edge then 0 else priY f := by
  unfold lowY
  split <;> rfl

theorem uppY_apply (b : Block) (f : a.Ypk) : uppY b f = liftY (intY b f) - lowY b f := by
  simp only [uppY, sub_apply, comp_apply]

theorem totalY_apply (f : Block → a.Ypk) : totalY f = ∑ j, intY j (f j) := by
  simp only [totalY, sum_apply, comp_apply, proj_apply]

theorem startY_apply (i : Block) (f : Block → a.Ypk) :
    startY i f = liftY (∑ j with j < i, intY j (f j)) + lowY i (f i) := by
  simp only [startY, add_apply, comp_apply, ← Finset.sum_filter, sum_apply, proj_apply]

theorem tailY_apply (i : Block) (f : Block → a.Ypk) :
    tailY i f = liftY (∑ j with i < j, intY j (f j)) + uppY i (f i) := by
  simp only [tailY, add_apply, comp_apply, ← Finset.sum_filter, sum_apply, proj_apply]

omit [Scale] in
private theorem partition {G : Type} [AddCommMonoid G] (f : Block → G) (b : Block) :
    ∑ c, f c = (∑ c with c < b, f c) + ((∑ c with b < c, f c) + f b) := by
  have e : f b = ∑ c with c = b, f c := by simp [Finset.sum_filter]
  rw [e]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases lt_trichotomy c b with h | rfl | h
  · simp [h, h.ne, h.not_gt]
  · simp
  · simp [h, h.ne', h.not_gt]

theorem start_tail (b : Block) (f : Block → a.Ypk) :
    startY b f + tailY b f = liftY (totalY f) := by
  apply eq_sub_iff_add_eq'.mp
  simp only [totalY_apply, partition _ b, tailY_apply, startY_apply, uppY_apply,
    ContinuousLinearMap.map_add, add_sub_add_left_eq_sub, ← add_sub_assoc]

theorem liftY_coeff (f : Packet a) (i) : liftY f i = TrigonometricField.fst (f i) := rfl

theorem dipY_coeff (y : 𝓡) (f : a.Ypk) (i) : dipY y f i = TrigonometricField.slice y (f i) := rfl

theorem liftY_apply (f : Packet a) (i) {x} (hx : x ∈ a.ySlab.dom) :
    liftY f i x = f i x.1 := by
  rw [liftY_coeff, TrigonometricField.fst_apply _ hx]

theorem dipY_apply (f : a.Ypk) (i) {x y} (hx : x ∈ a.dom) (hy : y ∈ yBand.dom) :
    dipY y f i x = f i (x, y) := by
  rw [dipY_coeff, TrigonometricField.slice_apply _ hy hx]

@[simp] theorem liftY_one : liftY (a := a) 1 = 1 := pull_one _

@[simp] theorem dipY_one (y : 𝓡) : dipY (a := a) y 1 = 1 := pull_one _

theorem liftY_mul (f g : Packet a) : liftY (f * g) = liftY f * liftY g :=
  pull_mul _ f g

theorem dipY_mul (y : 𝓡) (f g : a.Ypk) : dipY y (f * g) = dipY y f * dipY y g :=
  pull_mul _ f g

@[simp] theorem dipY_liftY (y : 𝓡) (f : Packet a) : dipY y (liftY f) = f :=
  Pack.ext fun _ => by simp only [dipY_coeff, liftY_coeff, TrigonometricField.slice_fst]

theorem dy_eq : (dy : a.Ypk →L[𝓒] a.Ypk) = Packet.pd (0, 1) := rfl

theorem dy_coeff (f : a.Ypk) (i) : dy f i = TrigonometricField.pd (0, 1) (f i) := rfl

@[simp] theorem dy_liftY (f : Packet a) : dy (liftY f) = 0 :=
  Pack.ext fun _ => by
    simp only [dy_coeff, liftY_coeff, TrigonometricField.pd_fst,
      TrigonometricField.pd_zero_dir, map_zero, Pack.zero_apply]

theorem dy_mul (f g : a.Ypk) : dy (f * g) = dy f * g + f * dy g := by
  simp only [dy_eq, Packet.pd_mul]

theorem priY_coeff (f : a.Ypk) (i) : priY f i = yBand.prim (f i) := rfl

theorem intY_coeff (b : Block) (f : a.Ypk) (i) : intY b f i = yBand.integ 0 b.len (f i) := rfl

theorem emY_coeff (f : a.Ypk) (i) : emY f i = yBand.em eta (f i) := rfl

theorem priY_apply (f : a.Ypk) (i) {x y} (hx : x ∈ a.dom) (hy : y ∈ yBand.dom) :
    priY f i (x, y) = intervalIntegral 0 y (fun z => f i (x, z)) := by
  rw [priY_coeff]; exact yBand.prim_apply _ hx hy

theorem intY_apply (b : Block) (f : a.Ypk) (i) {x} (hx : x ∈ a.dom) :
    intY b f i x = intervalIntegral 0 b.len (fun z => f i (x, z)) := by
  rw [intY_coeff]; exact yBand.integ_apply _ zero_mem_yBand b.len_mem hx

theorem intY_mul_liftY (b : Block) (f : a.Ypk) (g : Packet a) :
    intY b (f * liftY g) = intY b f * g :=
  pull_integ _ _ f g

theorem intY_one (b : Block) : intY b 1 = b.len • (1 : Packet a) := by
  rw [intY, ← Pack.single_zero_one, Pack.map_single,
    yBand.integ_one zero_mem_yBand b.len_mem, sub_zero, Pack.single_smul, Pack.single_zero_one]

@[simp] theorem dy_priY (f : a.Ypk) : dy (priY f) = f :=
  Pack.ext fun i => yBand.pd_prim (f i)

theorem intY_dy (b : Block) (f : a.Ypk) :
    intY b (dy f) = dipY b.len f - dipY 0 f :=
  Pack.ext fun i => yBand.integ_vertical (f i) zero_mem_yBand b.len_mem

theorem dipY_zero_priY (f : a.Ypk) : dipY 0 (priY f) = 0 :=
  Pack.ext fun i => yBand.slice_prim_self (f i)

theorem dipY_len_priY (b : Block) (f : a.Ypk) :
    dipY b.len (priY f) = intY b f :=
  Pack.ext fun i => yBand.slice_prim (f i) b.len_mem

theorem priY_emY_step (f : a.Ypk) {y} (hy : y ∈ yBand.dom) :
    dipY (y + eta) (priY (emY f)) - dipY y (priY (emY f)) = eta • dipY y f :=
  Pack.ext fun i => yBand.slice_prim_em_step (f i) eta_short hy

theorem neg_uppY {b : Block} (hb : b.edge = false) (f : a.Ypk)
    (i x) (hx : x ∈ a.dom) (y) (hy : y ∈ yBand.dom) :
    (-uppY b f) i (x, y) = intervalIntegral 1 y (fun z => f i (x, z)) := by
  have hi : (1 : 𝓡) ∈ yBand.dom := yBand.hi_mem
  rw [uppY_apply, lowY_apply, hb, ite_eq_right Bool.false_ne_true, neg_sub, Pack.sub_apply,
    TrigonometricField.sub_apply, priY_apply _ _ hx hy,
      liftY_apply _ _ (show (x, y) ∈ a.ySlab.dom from ⟨hx, hy⟩),
    intY_apply _ _ _ hx, Block.len_eq_one hb]
  exact sub_eq_iff_eq_add'.mpr (intervalIntegral_add_adjacent
    (yBand.ni_interval (f i) hx zero_mem_yBand hi) (yBand.ni_interval (f i) hx hi hy)).symm

theorem point_intY (b : Block) (f : a.Ypk) (i) {x} (hx : x ∈ a.dom)
    {R : ℝ} (hf : ∀ y ∈ yBand.dom, ‖f i (x, y)‖ ≤ R) :
    ‖intY b f i x‖ ≤ ‖b.len‖ * R := by
  rw [intY_apply b f i hx]
  simpa only [sub_zero] using yBand.point_intervalIntegral_le (f i) hx hf zero_mem_yBand b.len_mem

theorem point_emY_sub (f : a.Ypk) (i) {x y} (hx : x ∈ a.dom) (hy : y ∈ yBand.dom)
    {R : ℝ} (hf : ∀ y ∈ yBand.dom, ‖f i (x, y)‖ ≤ R) :
    ‖(emY f - f) i (x, y)‖ ≤ ‖eta‖ / yBand.radius * R := by
  simp only [Pack.sub_apply, emY_coeff, TrigonometricField.sub_apply]
  exact yBand.point_em_sub (f i) hx hf eta_short hy

theorem norm_intY (b : Block) (f : a.Ypk) : ‖intY b f‖ ≤ ‖b.len‖ * ‖f‖ :=
  Pack.norm_le fun i => TrigonometricField.norm_le fun _ hx => point_intY b f i hx
    fun _ _ => (TrigonometricField.norm_apply_le _ _).trans (Pack.norm_apply_le _ _)

theorem norm_emY_sub (f : a.Ypk) :
    ‖emY f - f‖ ≤ ‖eta‖ / yBand.radius * ‖f‖ :=
  Pack.norm_le fun i => TrigonometricField.norm_le fun _ hx => point_emY_sub f i hx.1 hx.2
    fun _ _ => (TrigonometricField.norm_apply_le _ _).trans (Pack.norm_apply_le _ _)

theorem intY_lift_one (b : Block) (h : b.len = 1) (f : Packet a) : intY b (liftY f) = f := by
  simpa only [intY_one, h, one_smul, one_mul] using intY_mul_liftY b 1 f

/-! ## Strip operators -/

section
variable [CellCap a]

/-- Lift cell data to a strip packet (constant along the q-axis). -/
def liftQ : a.Ypk →L[𝓒] a.Qpkt := Pack.map TrigonometricField.fst

/-- Evaluation within a strip at `q` (clipped if outside `a.qBand.dom`). -/
def dipQ (q : 𝓡) : a.Qpkt →L[𝓒] a.Ypk := Pack.map (TrigonometricField.slice q)

/-- Strip-coordinate derivative. -/
def dq : a.Qpkt →L[𝓒] a.Qpkt := Pack.map (TrigonometricField.pd (0, 1))

/-- Lower integral, upper integral, whole strip (positive convention). -/
def loQ : a.Qpkt →L[𝓒] a.Qpkt := Pack.map a.qBand.prim
def hiQ : a.Qpkt →L[𝓒] a.Qpkt := Pack.map a.qBand.upper
def intQ : a.Qpkt →L[𝓒] a.Ypk := Pack.map a.qBand.total

/-- Within-strip primitive from the entry up to `q`. -/
def priQ (s : Strip) : a.Qpkt →L[𝓒] a.Qpkt :=
  if s.down then hiQ else loQ

/-- Prefix primitive within a cell, without scaling by cell width. -/
def startQ (s : Strip) : (Strip → a.Qpkt) →L[𝓒] a.Qpkt :=
  (liftQ (a := a)).comp (∑ r, if r < s then (intQ (a := a)).comp (proj r) else 0) +
  (priQ s).comp (proj s)

/-- Sum of strip integrals (without scaling by cell width). -/
def totalQ : (Strip → a.Qpkt) →L[𝓒] a.Ypk :=
  ∑ r, (intQ (a := a)).comp (proj r)

/-! ## Strip formulas -/

theorem totalQ_apply (f : Strip → a.Qpkt) : totalQ f = ∑ j, intQ (f j) := by
  simp only [totalQ, sum_apply, comp_apply, proj_apply]

theorem startQ_apply (i : Strip) (f : Strip → a.Qpkt) :
    startQ i f = liftQ (∑ j with j < i, intQ (f j)) + priQ i (f i) := by
  simp only [startQ, add_apply, comp_apply, ← Finset.sum_filter, sum_apply, proj_apply]

theorem liftQ_coeff (f : a.Ypk) (i) : liftQ f i = TrigonometricField.fst (f i) := rfl

theorem dipQ_coeff (y : 𝓡) (f : a.Qpkt) (i) : dipQ y f i = TrigonometricField.slice y (f i) := rfl

theorem liftQ_apply (f : a.Ypk) (i) {x} (hx : x ∈ a.qSlab.dom) :
    liftQ f i x = f i x.1 := by
  rw [liftQ_coeff, TrigonometricField.fst_apply _ hx]

theorem dipQ_apply (f : a.Qpkt) (i) {x y} (hx : x ∈ a.ySlab.dom) (hy : y ∈ a.qBand.dom) :
    dipQ y f i x = f i (x, y) := by
  rw [dipQ_coeff, TrigonometricField.slice_apply _ hy hx]

@[simp] theorem liftQ_one : liftQ (a := a) 1 = 1 := pull_one _

@[simp] theorem dipQ_one (y : 𝓡) : dipQ (a := a) y 1 = 1 := pull_one _

theorem liftQ_mul (f g : a.Ypk) : liftQ (f * g) = liftQ f * liftQ g :=
  pull_mul _ f g

theorem dipQ_mul (y : 𝓡) (f g : a.Qpkt) : dipQ y (f * g) = dipQ y f * dipQ y g :=
  pull_mul _ f g

@[simp] theorem dipQ_liftQ (y : 𝓡) (f : a.Ypk) : dipQ y (liftQ f) = f :=
  Pack.ext fun _ => by simp only [dipQ_coeff, liftQ_coeff, TrigonometricField.slice_fst]

theorem dq_eq : (dq : a.Qpkt →L[𝓒] a.Qpkt) = Packet.pd (0, 1) := rfl

theorem dq_coeff (f : a.Qpkt) (i) : dq f i = TrigonometricField.pd (0, 1) (f i) := rfl

@[simp] theorem dq_liftQ (f : a.Ypk) : dq (liftQ f) = 0 :=
  Pack.ext fun _ => by
    simp only [dq_coeff, liftQ_coeff, TrigonometricField.pd_fst,
      TrigonometricField.pd_zero_dir, map_zero, Pack.zero_apply]

theorem dq_mul (f g : a.Qpkt) : dq (f * g) = dq f * g + f * dq g := by
  simp only [dq_eq, Packet.pd_mul]

theorem loQ_coeff (f : a.Qpkt) (i) : loQ f i = a.qBand.prim (f i) := rfl

theorem hiQ_coeff (f : a.Qpkt) (i) : hiQ f i = a.qBand.upper (f i) := rfl

theorem intQ_coeff (f : a.Qpkt) (i) : intQ f i = a.qBand.total (f i) := rfl

theorem loQ_apply (f : a.Qpkt) (i) {x q} (hx : x ∈ a.ySlab.dom) (hq : q ∈ a.qBand.dom) :
    loQ f i (x, q) = intervalIntegral a.qBand.lo q (fun z => f i (x, z)) := by
  rw [loQ_coeff]; exact a.qBand.prim_apply _ hx hq

theorem hiQ_apply (f : a.Qpkt) (i) {x q} (hx : x ∈ a.ySlab.dom) (hq : q ∈ a.qBand.dom) :
    hiQ f i (x, q) = intervalIntegral q a.qBand.hi (fun z => f i (x, z)) := by
  rw [hiQ_coeff]; exact a.qBand.upper_apply _ hx hq

theorem intQ_apply (f : a.Qpkt) (i) {x} (hx : x ∈ a.ySlab.dom) :
    intQ f i x = intervalIntegral a.qBand.lo a.qBand.hi (fun z => f i (x, z)) := by
  rw [intQ_coeff]; exact a.qBand.total_apply _ hx

theorem intQ_mul_liftQ (f : a.Qpkt) (g : a.Ypk) :
    intQ (f * liftQ g) = intQ f * g :=
  pull_integ _ _ f g

theorem intQ_dq (f : a.Qpkt) :
    intQ (dq f) = dipQ a.qBand.hi f - dipQ a.qBand.lo f :=
  Pack.ext fun i => a.qBand.integ_vertical (f i) a.qBand.lo_mem a.qBand.hi_mem

@[simp] theorem dq_loQ (f : a.Qpkt) : dq (loQ f) = f :=
  Pack.ext fun i => a.qBand.pd_prim (f i)

@[simp] theorem dq_hiQ (f : a.Qpkt) : dq (hiQ f) = -f :=
  Pack.ext fun i => a.qBand.pd_upper (f i)

theorem dq_priQ (s : Strip) (f : a.Qpkt) : dq (priQ s f) = (s.sgn : 𝓡) • f := by
  by_cases h : s.down
  · simp only [priQ, Strip.sgn, ite_eq_left h, dq_hiQ, neg_one_smul]
  · simp only [priQ, Strip.sgn, ite_eq_right h, dq_loQ, one_smul]

theorem dq_startQ (s : Strip) (f : Strip → a.Qpkt) :
    dq (startQ s f) = (s.sgn : 𝓡) • f s := by
  simp only [startQ_apply, map_add, dq_liftQ, dq_priQ, zero_add]

theorem dipQ_start_priQ (s : Strip) (f : a.Qpkt) :
    dipQ s.start (priQ s f) = 0 := by
  refine Pack.ext (fun i => ?_)
  simp only [dipQ_coeff, Pack.zero_apply]
  by_cases h : s.down
  · simp only [Strip.start, priQ, ite_eq_left h, hiQ_coeff]
    exact a.qBand.slice_upper_self _
  · simp only [Strip.start, priQ, ite_eq_right h, loQ_coeff]
    exact a.qBand.slice_prim_self _

theorem dipQ_stop_priQ (s : Strip) (f : a.Qpkt) :
    dipQ s.stop (priQ s f) = intQ f := by
  refine Pack.ext (fun i => ?_)
  simp only [dipQ_coeff, intQ_coeff, Band.total]
  by_cases h : s.down
  · simp only [Strip.stop, priQ, ite_eq_left h, hiQ_coeff]
    exact a.qBand.slice_upper _ a.qBand.lo_mem
  · simp only [Strip.stop, priQ, ite_eq_right h, loQ_coeff]
    exact a.qBand.slice_prim _ a.qBand.hi_mem

end

/-! ## Singular operators -/

abbrev yAxis : Axis ySlab := yBand.axis slab

theorem yAxis_one : 1 ∈ yAxis.span := yBand.hi_mem

@[no_expose] def TrigonometricField.faceAvg :
    TrigonometricField ySlab →L[𝓒] TrigonometricField ySlab :=
  (yAxis.segment yAxis_one).run

theorem TrigonometricField.faceAvg_eq :
    TrigonometricField.faceAvg = (yAxis.segment yAxis_one).run := by rw [TrigonometricField.faceAvg]

/-- Average on the segment from 1 to y. -/
def faceAvg : Ypk →L[𝓒] Ypk := Pack.map TrigonometricField.faceAvg

/-- Divided difference (removable singularity at 1):
`(f(y) - f(1)) / (1-y)`. -/
def faceDif : Ypk →L[𝓒] Ypk := faceAvg.comp (-dy)

/-- Singular integral: primitive of the divided difference. -/
def singY : Ypk →L[𝓒] Ypk := priY.comp faceDif

namespace Elastic
open Packet

/-- Radial integral after taking the face average. -/
def op : Ypk →L[𝓒] Ypk := priY.comp faceAvg

/-- Elastic pressure from moment, normalized for input K times mass. -/
def pad : Ypk →L[𝓒] Ypk :=
  (cpowN (-Ex.e) / K ^ 2 : 𝓡) • op.comp (dz.comp dz)

theorem pad_apply (f : Ypk) :
    pad f = (cpowN (-Ex.e) / K ^ 2 : 𝓡) • op (dz (dz f)) := rfl

end Elastic
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes

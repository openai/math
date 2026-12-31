module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Model
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemBudOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PriceAngularFlood
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Meshwork
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PriceAngularNarrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanCombine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# At the controls of a cell

Reflecting proof, fixed increments (ADS `iprice`).

* Operations on cell shifts.
* `Console`: one of the panels in the local model, together with its stem and probes.
  We are especially interested in controls at cells on the lattice, but we also need
  these at various "ideal" values of the parameters.
* We need a local inverse with **fixed** frequency changes, and without
  geometric forces; `score` lists exactly the variables we must constrain.
* `Reach`: local rank criterion in terms of KT responses to the probes. We
  show how to parlay this into an inverse `augment` for that problem.
* `Paid`: the local system has been solved with a payment in probes.
* `Bundle`: interoperability over internal parameter spaces.
* Also local outputs, including variation estimates as the profile changes,
  and comparison to reference dose by width invariance.

This is linear algebra and passage to families; the physics to achieve
`Reach` is separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Pr
open ZoomCalc Mem

variable [Request] [Design] [Block] [Loom]
variable {X R Y S : Type} [Reps X R] [Reps Y S] {U : Set X} {V : Set Y}

namespace Shift

@[simp] theorem data_zero : (0 : Shift).data 0 = 0 := rfl

theorem data_add (v w : Shift) (a b) :
    (v + w).data (a + b) = v.data a + w.data b :=
  Bud.ext rfl rfl (zero_add _).symm (zero_add _).symm (zero_add _).symm rfl

theorem data_smul (v : Shift) (t b : K) :
    (t • v).data (t • b) = t • v.data b :=
  Bud.ext rfl rfl (smul_zero _).symm (smul_zero _).symm (smul_zero _).symm rfl

theorem price_data {v : Shift} {b : K} {p}
    (hv : Price p v) (hb : Price p b) : Price p (v.data b) :=
  ⟨hv.2.1, hb, .zero, .zero, .zero, hv.1⟩

namespace Joint

variable {x y : X → Shift}

theorem data (hx : Joint x U) {b : X → K} (hb : LiftsOn b U) :
    Bud.Joint (fun t => (x t).data (b t)) U :=
  ⟨hx.lam, hb, .const _, .const 0, .const _, hx.X⟩

theorem zero : Joint (fun _ => 0) U :=
  ⟨LiftsOn.const 0, .const _, .const _, .const _⟩

theorem add (hx : Joint x U) (hy : Joint y U) :
    Joint (fun t => x t + y t) U :=
  ⟨hx.X.addJ hy.X, hx.lam.add hy.lam, hx.ph.add hy.ph, hx.ctrl.add hy.ctrl⟩

theorem smul (hx : Joint x U) {a : X → K} (ha : LiftsOn a U) :
    Joint (fun t => a t • x t) U :=
  ⟨hx.X.smulJ ha, ha.smul hx.lam, ha.smul hx.ph, ha.smul hx.ctrl⟩

theorem comp (hx : Joint x U) {f : Y → X} (hf : LiftsOn f V) (hm : Set.MapsTo f V U) :
    Joint (fun t => x (f t)) V :=
  ⟨hx.X.compJ hf hm, hx.lam.comp hf hm, hx.ph.comp hf hm, hx.ctrl.comp hf hm⟩

theorem mono (hx : Joint x U) {V : Set X} (hv : V ⊆ U) : Joint x V :=
  hx.comp .id hv

theorem congr (hx : Joint x U) (g : Set.EqOn x y U) : Joint y U :=
  ⟨hx.X.congrJ fun _ h => congrArg Shift.X (g h), hx.lam.congr fun _ h => congrArg Shift.lam (g h),
    hx.ph.congr fun _ h => congrArg Shift.ph (g h),
    hx.ctrl.congr fun _ h => congrArg Shift.ctrl (g h)⟩

theorem glue₂ {P Q : X → Prop}
    (hp : DetectOn U P) (hq : DetectOn U Q) (hc : ∀ a ∈ U, P a ∨ Q a)
    (h : Joint x {a | a ∈ U ∧ P a}) (g : Joint x {a | a ∈ U ∧ Q a}) :
    Joint x U :=
  ⟨.glue₂J hp hq hc h.X g.X, .glue₂ hp hq hc h.lam g.lam, .glue₂ hp hq hc h.ph g.ph,
    .glue₂ hp hq hc h.ctrl g.ctrl⟩

end Joint

namespace Fits

variable {v w : Shift} {C D : Canopy} {e : Bool} {p q : ℝ}

theorem data (hv : Fits C e p v) (b) : Bud.Fits C e p (v.data b) :=
  ⟨hv.mobile, .zero, hv.X⟩

theorem mono (hv : Fits C e p v) (hp : p ≤ q) : Fits C e q v :=
  ⟨hv.X.mono hp, hv.mobile.mono hp⟩

variable [FitKit.Core]

theorem zero : Fits C e p 0 := ⟨.zero, .zero⟩

theorem add (hv : Fits C e p v) (hw : Fits C e p w) : Fits C e p (v + w) :=
  ⟨hv.X.add hw.X, hv.mobile.add hw.mobile⟩

theorem smul (hv : Fits C e p v) (a : K) : Fits C e p (a • v) :=
  ⟨hv.X.smul a, hv.mobile.smul a⟩

theorem transport (hv : Fits C e p v) (hc : C.Buffered e p) (hd : D.Buffered e p)
    (hm : C.Matched D) : Fits D e p v :=
  let h := (hv.data 0).transport hc hd hm
  ⟨h.X, h.lam⟩

end Fits

end Shift

/-! ## Consoles -/

structure Console where
  s : Stem
  primary : Bool
  probe : Key → Screen.Signal

namespace Console

variable (r : Console)

def face : Panel :=
  ⟨r.s.toBud, r.s.phCol, r.probe⟩

structure Joint (u : X → Console) (U : Set X) : Prop where
  s : Stem.Joint (fun t => (u t).s) U
  probe (k) : LiftsOn (fun z : X × K => (u z.1).probe k z.2) {z | z.1 ∈ U}

structure OK [Through] (p : ℝ) : Prop where
  perfect : r.s.Perfect r.primary p
  broad (k) : BroadAt p (r.probe k)

/-! ## KT detuning

We study the matrix of the response — in the KT system — to inserting the
probes. Its entries are the changes in frequency (`nu`) or in the multipliers
for chamber motion (`geo`). Only a subset of this matrix matters.
-/

/-- Extract the detuning variables. -/
def score (a : Aux) : Knobs
  | (i, none) => a.y.nu i
  | (i, some k) => a.geo i k

/-- Slots needed. -/
def Live : Key → Prop
  | (i, none) => r.s.Active i
  | (i, some _) => r.s.Pin i

def Supported (x : Knobs) : Prop :=
  ∀ k, ¬r.Live k → x k = 0

/-- Input a packet. -/
def inX (y : Sheaf) : Aux :=
  { (0 : Aux) with y.X := y }

abbrev back [Through] := r.s.back r.primary false

section
variable [Through] [Tide]

def response (k : Key) : Aux :=
  r.back (inX (-r.face.chord k))

/-- Local rank criterion: the matrix, restricted to the live block, has a
lower bound. Non-live columns are arbitrary. -/
def Reach : Prop :=
  ∀ {x}, r.Supported x → ∀ {q},
    Price q (score (press x r.response)) → Price (q - c 40) x

open Classical in
/-- Augmented by identity rows where not live. -/
def matrix : Matrix Key Key K :=
  Matrix.of fun i k => if r.Live i then score (r.response k) i else if i = k then 1 else 0

open scoped Matrix

def ctrl (a : Aux) : Knobs :=
  -(r.matrix⁻¹ *ᵥ score a)

/-- Solve with probes: use the KT inverse, then use the matrix inverse
to kill the detuning. -/
def augment (b : Aux) : Aux × Knobs :=
  let a := r.back b
  let x := r.ctrl a
  (a + press x r.response, x)

/-- Send forward through the KT system with probes. -/
def send (z : Aux × Knobs) : Aux :=
  r.s.ktMap z.1 + inX (press z.2 r.face.chord)

end

def shift (z : Aux × Knobs) : Shift :=
  ⟨z.1.y.X, z.1.y.lam, z.1.phase, z.2⟩

theorem price_shift {q} {z : Aux × Knobs} (h : Price q z) :
    Price q (shift z) :=
  ⟨h.1.1.2.2.2.2.2, h.1.1.1, h.1.2.2, h.2⟩

theorem fits_shift {z : Aux × Knobs} {C : Canopy} {e p} (h : z.1.Fits C e p) :
    (shift z).Fits C e p :=
  ⟨h.X, h.lam⟩

theorem joint_shift {z : X → Aux × Knobs} (hx : Aux.Joint (fun t => (z t).1) U)
    (hk : LiftsOn (fun t => (z t).2) U) : Shift.Joint (fun t => shift (z t)) U :=
  ⟨hx.y.X, hx.y.lam, hx.phase, hk⟩

theorem σ_shift (P : Panel) (z : Aux × Knobs) :
    P.σ (shift z) = difZ Bud.σ P.bud z.1.y :=
  difZ_line.symm.trans difZ_line

theorem ρ_shift (P : Panel) (z : Aux × Knobs) :
    P.ρ (shift z) = difZ Bud.ρ P.bud z.1.y :=
  difZ_line.symm.trans difZ_line

/-! ## Linear maps used in the augmented KT system -/

def scoreL : Aux →ₗ[K] Knobs where
  toFun := score
  map_add' _ _ := funext fun ⟨_, k⟩ => by cases k <;> rfl
  map_smul' _ _ := funext fun ⟨_, k⟩ => by cases k <;> rfl

theorem scoreL_apply (a : Aux) : scoreL a = score a := rfl

theorem price_score {q} {a : Aux} (ha : Price q a) : Price q (score a) := by
  rintro ⟨i, _|k⟩
  · exact ha.1.2.2.2.2.1 i
  · exact ha.2.1 i k

theorem score_zero (a : Aux) : score a = 0 ↔ a.y.nu = 0 ∧ a.geo = 0 := by
  constructor
  · exact fun h =>
      ⟨funext fun i => congrFun h (i, none),
        funext fun i => funext fun k => congrFun h (i, some k)⟩
  · rintro ⟨e, g⟩
    funext ⟨i, k⟩
    cases k with
    | none => exact congrFun e i
    | some k => exact congrFun (congrFun g i) k

theorem liftsOn_score {a : X → Aux} (h : Aux.Joint a U) :
    LiftsOn (fun t => score (a t)) U := by
  apply LiftsOn.pi
  rintro ⟨i, _|k⟩
  · exact h.y.nu.apply i
  · exact (h.geo.apply i).apply k

def inXL : Sheaf →ₗ[K] Aux where
  toFun := inX
  map_add' _ _ := Aux.ext
    (Bud.ext (add_zero _).symm (add_zero _).symm (add_zero _).symm
      (add_zero _).symm (add_zero _).symm rfl)
    (add_zero _).symm (add_zero _).symm
  map_smul' t _ := Aux.ext
    (Bud.ext (smul_zero t).symm (smul_zero t).symm (smul_zero t).symm
      (smul_zero t).symm (smul_zero t).symm rfl)
    (smul_zero t).symm (smul_zero t).symm

theorem inXL_apply (x : Sheaf) : inXL x = inX x := rfl

theorem price_inX {q} {x : Sheaf} (h : Price q x) : Price q (inX x) :=
  ⟨⟨.zero, .zero, .zero, .zero, .zero, h⟩, .zero, .zero⟩

theorem fits_inX {C : Canopy} {e p} {x : Sheaf} (h : Sheaf.Fits C e p x) :
    (inX x).Fits C e p :=
  ⟨.zero, .zero, h⟩

theorem joint_inX {x : X → Sheaf} (h : Sheaf.Joint x U) :
    Aux.Joint (fun t => inX (x t)) U :=
  ⟨⟨.const _, .const _, .const _, .const 0, .const _, h⟩, .const _, .const _⟩

theorem score_inX (x : Sheaf) : score (inX x) = 0 :=
  (score_zero _).mpr ⟨rfl, rfl⟩

/-! ## Solving the cell equation -/

variable [Through] [Tide]

theorem cell_shift {z : Aux × Knobs}
    (hs : score z.1 = 0) (hw : z.1.y.w = 0) (hW : z.1.y.W = 0) :
    r.face.cell (shift z) z.1.y.b = (r.send z).y.X := by
  obtain ⟨hν, hg⟩ := (score_zero _).mp hs
  have ex : (shift z).data z.1.y.b = z.1.y :=
    Bud.ext rfl rfl hw.symm hW.symm hν.symm rfl
  change _ = r.s.dG z.1.y + r.s.cols z.1 + press z.2 _
  rw [Panel.cell, ex]
  simp only [Stem.cols, hg, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
  rfl

/-- The equations solved by the augmented local inverse. In addition to
the KT rows we prescribe zero changes in frequency, and zero use of the
geometric columns. -/
structure Paid (z : Aux × Knobs) (b : Aux) : Prop where
  equation : r.send z = b
  score_zero : score z.1 = 0

namespace Paid
variable {r} {z : Aux × Knobs} {f : Aux} (h : r.Paid z f)
include h

theorem lam : z.1.y.lam = f.y.lam := by
  rw [← h.equation]; exact (add_zero _).symm

theorem b : z.1.y.b = f.y.b := by
  rw [← h.equation]; exact (add_zero _).symm

theorem w : z.1.y.w = f.y.w := by
  rw [← h.equation]; exact (add_zero _).symm

theorem W : z.1.y.W = f.y.W := by
  rw [← h.equation]; exact (add_zero _).symm

theorem ears {i} (hi : r.s.Active i) : r.s.dEars z.1.y i = f.y.nu i := by
  classical
  rw [← h.equation]
  change _ = (if r.s.Active i then r.s.dEars z.1.y i else z.1.y.nu i) + 0
  rw [ite_eq_left hi, add_zero]

theorem cell (hw : f.y.w = 0) (hW : f.y.W = 0) :
    r.face.cell (shift z) f.y.b = f.y.X := by
  rw [← h.b, cell_shift r h.score_zero (h.w.trans hw) (h.W.trans hW), h.equation]

open Classical in
theorem mass [CellarTheory] {e p} (hr : r.OK p) (he : e ≤ r.primary)
    (hz : z.1.Fits r.s.can e p) :
    r.face.σ (shift z) =
      (∑ i ∈ Finset.univ.erase 0, if r.s.Active i then f.y.nu i else 0) + f.y.lam * r.s.ears 0 := by
  rw [σ_shift]
  change difZ Bud.σ r.s.toBud _ = _
  rw [(CellarTheory.exam hr.perfect.toReady he).mass hz, h.lam]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
  split
  · exact h.ears ‹_›
  · rfl

end Paid

/-! ## Columns -/

namespace OK

variable {r} {p : ℝ} (hr : r.OK p)
include hr

omit [Tide] in
theorem up {q} (hp : p ≤ q) (hq : q ≤ auxTop) : r.OK q :=
  ⟨hr.perfect.up hp hq, fun k => (hr.broad k).mono hp⟩

omit [Tide] in
theorem full : r.OK auxTop := hr.up hr.perfect.top le_rfl

omit [Tide] in
theorem buffer : r.s.can.Buffered false p :=
  hr.perfect.deck.buffered (Bool.false_le _)

omit [Tide] in
theorem test (k) : Tide.Test 1.1 (r.probe k) :=
  ((hr.broad k).mono hr.buffer.tier.2).test

variable [FitKit.Core]

omit [Tide] in
theorem plain : Sheaf.Plain r.s.X :=
  hr.perfect.fits.X.plain hr.buffer

variable [FloodLaw]

theorem fits_chord (e k) : Sheaf.Fits r.s.can e p (r.face.chord k) :=
  (FloodLaw.fits (hr.broad k).test hr.buffer hr.perfect.fits.X).extend (Bool.false_le _)

theorem price_chord : Price (-(c 25 : ℝ)) r.face.chord :=
  fun k => (FloodLaw.testCol_price (hr.test k) hr.plain (hr.broad k).price
    hr.perfect.price.1.2.2.2.2.2).mono (by price [])

theorem price_bell : Price (-(c 25 : ℝ)) r.face.bell :=
  fun k => (FloodLaw.torque_price (hr.test k) hr.plain (hr.broad k).price
    (show Price 0 r.s.lam from hr.perfect.lam.symm ▸ Price.zero)
    hr.perfect.price.1.2.2.2.2.2).mono (by price [])

end OK

namespace Joint

variable {u : X → Console} (hu : Joint u U)
include hu

omit [Through] [Tide] in
theorem comp {f : Y → X} (hf : LiftsOn f V) (hm : Set.MapsTo f V U) :
    Joint (fun t => u (f t)) V :=
  ⟨hu.s.comp hf hm, fun k => (hu.probe k).comp
    (.pair (hf.comp (.fst .id) fun _ h => h) (.snd .id)) fun _ h => hm h⟩

variable [FitKit.Core] [FloodLaw] {p : ℝ}

theorem chord (h : ∀ t ∈ U, (u t).OK p) (k) :
    Sheaf.Joint (fun t => (u t).face.chord k) U :=
  FloodLaw.testCol_joint _ (fun t ht => (h t ht).test k)
    (fun t ht => ((h t ht).broad k).price)
    (fun t ht => (h t ht).plain) (hu.probe k) hu.s.bud.X

theorem bell (h : ∀ t ∈ U, (u t).OK p) (k) :
    LiftsOn (fun t => (u t).face.bell k) U :=
  FloodLaw.torque_joint _ (fun t ht => (h t ht).test k)
    (fun t ht => ((h t ht).broad k).price)
    (fun t ht => (h t ht).plain) (hu.probe k) hu.s.bud.lam hu.s.bud.X

end Joint

/-! ## The local inverse -/

omit [Through] [Tide] in
theorem score_press (x : Knobs) (v : Key → Aux) :
    score (press x v) = press x (fun k => score (v k)) := by
  simp only [press, ← scoreL_apply, map_sum, map_smul]

theorem ctrl_add (a b : Aux) : r.ctrl (a + b) = r.ctrl a + r.ctrl b := by
  simp only [ctrl, ← scoreL_apply, map_add, Matrix.mulVec_add, neg_add]

theorem ctrl_smul (a : Aux) (t : K) : r.ctrl (t • a) = t • r.ctrl a := by
  simp only [ctrl, ← scoreL_apply, map_smul, Matrix.mulVec_smul, smul_neg]

variable {r}
variable {x : Knobs} {a b : Aux} {e : Bool} {p : ℝ}

omit [Tide] in
theorem supported_map :
    r.Supported (score (r.s.ktMap a)) ↔ r.Supported (score a) := by
  have he (k) (hk : ¬r.Live k) : score (r.s.ktMap a) k = score a k := by
    rcases k with ⟨i, _|j⟩
    · exact ite_eq_right hk
    · exact congrFun (ite_eq_right hk) j
  exact ⟨fun h k hk => (he k hk).symm.trans (h k hk), fun h k hk => (he k hk).trans (h k hk)⟩

open scoped Matrix

theorem matrix_mulVec_off {i} (hi : ¬r.Live i) :
    (r.matrix *ᵥ x) i = x i := by
  simp only [Matrix.mulVec, dotProduct, matrix, Matrix.of_apply, ite_eq_right hi,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

namespace OK

variable (hr : r.OK p)
include hr

omit [Tide] in
theorem kit (he : e ≤ r.primary) : r.s.Kit r.primary e false p :=
  hr.perfect.atKit he (Bool.false_le _)

omit [Tide] in
theorem forward (he : e ≤ r.primary) (hb : b.Fits r.s.can e p) :
    r.s.ktMap (r.back b) = b :=
  (hr.kit he).out_back hb

omit [Tide] in
theorem supported_back (he : e ≤ r.primary) (hb : b.Fits r.s.can e p)
    (hs : r.Supported (score b)) : r.Supported (score (r.back b)) := by
  rwa [← supported_map, hr.forward he hb]

variable [FitKit.Core] [FloodLaw]

theorem supported_response (k) : r.Supported (score (r.response k)) :=
  hr.supported_back le_rfl (fits_inX (hr.fits_chord _ k).neg)
    (by rw [score_inX]; exact fun _ _ => rfl)

theorem matrix_eq (hx : r.Supported x) :
    score (press x r.response) = r.matrix *ᵥ x := by
  rw [score_press]
  funext i
  rw [press, Finset.sum_apply]
  by_cases hi : r.Live i
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      matrix, Matrix.of_apply, ite_eq_left hi]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · rw [matrix_mulVec_off hi, hx i hi]
    exact Finset.sum_eq_zero fun k _ => by rw [Pi.smul_apply, hr.supported_response k i hi,
      smul_zero]

section
variable (h : r.Reach)
include h

theorem det : IsUnit r.matrix.det := by
  refine isUnit_iff_ne_zero.mpr fun hn => ?_
  obtain ⟨x, hx, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hn
  have hs : r.Supported x := fun i hi =>
    (matrix_mulVec_off hi).symm.trans (congrFun hx0 i)
  refine hx (eq_of_price fun q => ?_)
  rw [sub_zero, ← add_sub_cancel_right q (c 40 : ℝ)]
  apply h hs
  rw [hr.matrix_eq hs, hx0]
  exact .zero

theorem mulVec_ctrl : r.matrix *ᵥ r.ctrl a = -score a := by
  rw [ctrl, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hr.det h),
    Matrix.one_mulVec]

theorem supported_ctrl (ha : r.Supported (score a)) : r.Supported (r.ctrl a) :=
  fun i hi => by
    rw [← matrix_mulVec_off (x := r.ctrl a) hi, hr.mulVec_ctrl h, Pi.neg_apply, ha i hi, neg_zero]

theorem score_ctrl (ha : r.Supported (score a)) :
    score (press (r.ctrl a) r.response) = -score a := by
  rw [hr.matrix_eq (hr.supported_ctrl h ha), hr.mulVec_ctrl h]

theorem ctrl_press (hx : r.Supported x) : r.ctrl (press x r.response) = -x := by
  rw [ctrl, hr.matrix_eq hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hr.det h),
    Matrix.one_mulVec]

theorem price_ctrl {q} (ha : r.Supported (score a)) (hp : Price q (score a)) :
    Price (q - c 40) (r.ctrl a) :=
  h (hr.supported_ctrl h ha) ((hr.score_ctrl h ha).symm ▸ hp.neg)
end

theorem fits_response (he : e ≤ r.primary) (k) :
    (r.response k).Fits r.s.can e p :=
  (hr.kit he).back (fits_inX (hr.fits_chord _ k).neg)

theorem price_response : Price (-(c 30 : ℝ)) r.response :=
  fun k => ((hr.kit le_rfl).price (fits_inX (hr.fits_chord _ k).neg)
    (price_inX (hr.price_chord k).neg)).mono (by price [])

variable [CellarTheory]

theorem back_press (he : e ≤ r.primary) (hb : b.Fits r.s.can e p) (x : Knobs) :
    (b - inX (press x r.face.chord)).Fits r.s.can e p ∧
    r.back (b - inX (press x r.face.chord)) = r.back b + press x r.response := by
  have eq : b - inX (press x r.face.chord) =
      b + press x (fun k => inX (-r.face.chord k)) := by
    simp only [press, ← inXL_apply, map_sum, map_smul, map_neg, smul_neg,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [eq]
  have hf (k) := fits_inX (hr.fits_chord e k).neg
  unfold press
  induction (Finset.univ : Finset Key) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, add_zero] using And.intro hb (Eq.refl (r.back b))
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, add_left_comm b,
      add_left_comm (r.back b)]
    refine ⟨((hf k).smul _).add ih.1, (hr.perfect.back_add he (Bool.false_le _)
      ((hf k).smul _) ih.1).trans ?_⟩
    exact congrArg₂ (· + ·) (hr.perfect.back_smul he (Bool.false_le _) (hf k) _) ih.2

theorem fits_aug (he : e ≤ r.primary) (hb : b.Fits r.s.can e p) :
    (r.augment b).1.Fits r.s.can e p := by
  obtain ⟨hg, eg⟩ := hr.back_press he hb (r.ctrl (r.back b))
  exact (congrArg (Aux.Fits _ _ _) eg).mp ((hr.kit he).back hg)

theorem paid (h : r.Reach) (he : e ≤ r.primary) (hb : b.Fits r.s.can e p)
    (hs : r.Supported (score b)) : r.Paid (r.augment b) b where
  equation := by
    obtain ⟨hg, eg⟩ := hr.back_press he hb (r.ctrl (r.back b))
    exact eq_sub_iff_add_eq.mp ((congrArg _ eg.symm).trans (hr.forward he hg))
  score_zero := by
    have sg := hr.supported_back he hb hs
    exact (map_add scoreL _ _).trans (by
      rw [scoreL_apply, scoreL_apply, hr.score_ctrl h sg, add_neg_cancel])

omit [CellarTheory] in
theorem price_aug (h : r.Reach) (he : e ≤ r.primary) (hb : b.Fits r.s.can e p)
    (hs : r.Supported (score b)) {q} (hp : Price q b) :
    Price (q - c 43) (r.augment b) :=
  have pa := (hr.kit he).price hb hp
  have px := hr.price_ctrl h (hr.supported_back he hb hs) (price_score pa)
  ⟨(pa.mono (by price [])).add ((price_press px hr.price_response).mono (by price [])),
    px.mono (by price [])⟩

omit [FloodLaw] in
theorem aug_add (he : e ≤ r.primary) (ha : a.Fits r.s.can e p) (hb : b.Fits r.s.can e p) :
    r.augment (a + b) = r.augment a + r.augment b := by
  have e : r.back (a + b) = _ := hr.perfect.back_add he (Bool.false_le _) ha hb
  simp only [augment, e, ctrl_add, press_add]
  exact Prod.ext (add_add_add_comm _ _ _ _) rfl

omit [FloodLaw] in
theorem aug_smul (he : e ≤ r.primary) (ha : a.Fits r.s.can e p) (t : K) :
    r.augment (t • a) = t • r.augment a := by
  have e : r.back (t • a) = _ := hr.perfect.back_smul he (Bool.false_le _) ha t
  simp only [augment, e, ctrl_smul, press_smul, ← smul_add]
  rfl

/-- Prepay part of a control: then the remaining solution simply subtracts the payment. -/
theorem aug_offset (h : r.Reach) (he : e ≤ r.primary) (hb : b.Fits r.s.can e p)
    (hx : r.Supported x) :
    r.augment (b - inX (press x r.face.chord)) = r.augment b - (0, x) := by
  simp only [augment, (hr.back_press he hb x).2, ctrl_add, hr.ctrl_press h hx,
    ← sub_eq_add_neg, press_sub]
  refine Prod.ext ?_ rfl
  exact (add_add_sub_cancel _ _ _).trans (sub_zero _).symm

end OK

namespace Paid

variable [CellarTheory] {z w : Aux × Knobs}

theorem add (hz : r.Paid z a) (hw : r.Paid w b)
    (hr : r.OK p) (he : e ≤ r.primary)
    (fz : z.1.Fits r.s.can e p) (fw : w.1.Fits r.s.can e p) :
    r.Paid (z + w) (a + b) where
  equation := by
    have h : r.s.ktMap (z.1 + w.1) = r.s.ktMap z.1 + r.s.ktMap w.1 :=
      (CellarTheory.exam hr.perfect.toReady he).out_add false fz fw
    simp only [← hz.equation, ← hw.equation, send, Prod.fst_add, Prod.snd_add,
      h, press_add, ← inXL_apply, map_add]
    exact add_add_add_comm ..
  score_zero := by rw [Prod.fst_add, ← scoreL_apply, map_add, scoreL_apply, scoreL_apply,
    hz.score_zero, hw.score_zero, add_zero]

theorem smul (hz : r.Paid z a)
    (hr : r.OK p) (he : e ≤ r.primary)
    (fz : z.1.Fits r.s.can e p) (t : K) :
    r.Paid (t • z) (t • a) where
  equation := by
    have h : r.s.ktMap (t • z.1) = t • r.s.ktMap z.1 :=
      (CellarTheory.exam hr.perfect.toReady he).out_smul false fz t
    simp only [← hz.equation, send, Prod.smul_fst, Prod.smul_snd,
      h, press_smul, ← inXL_apply, map_smul, smul_add]
  score_zero := by
    rw [Prod.smul_fst, ← scoreL_apply, map_smul, scoreL_apply, hz.score_zero, smul_zero]

end Paid

end Console
end Pr
end

/-! ## Joint liftability of the inverse -/

section
namespace Pr.Console
open ZoomCalc Mem
variable [Request] [Design] [Block] [Loom] [Through] [Tide]
variable {X R : Type} [Reps X R] {U : Set X} {u : X → Console}

/-- A family with uniform rank control and inverse interoperability.
The interface to internal choice is liftability of the KT inverse `back`. -/
structure Bundle (u : X → Console) (U : Set X) : Prop where
  joint : Joint u U
  ok (t) : t ∈ U → (u t).OK auxTop
  reach (t) : t ∈ U → (u t).Reach
  back {a : X → Aux} {q} : Aux.Joint a U → (∀ t ∈ U, Price q (a t)) →
    (∀ t ∈ U, (a t).Fits (u t).s.can (u t).primary auxTop) →
    Aux.Joint (fun t => (u t).back (a t)) U

namespace Bundle
variable (h : Bundle u U)
include h

theorem switch_live (k) : Angle.Patch U (fun t => (u t).Live k) := by
  rcases k with ⟨i, k⟩
  let f (t : X) := (u t).s.can.flag i
  have hf : LiftsOn f U := h.joint.s.flag.apply i
  have hi (t) (ht : t ∈ U) : IntK (f t) :=
    (h.ok t ht).perfect.deck.valid.basic.flag_int i
  have ha := (Angle.Patch.eq hf (.const 0) hi (fun _ _ => .zero)).not
  rcases k with _ | j
  · exact ha
  · refine ha.and (.eq hf.abs (.const _) (fun t ht => ?_) (fun _ _ => .natCast _))
    exact (abs_choice (f t)).elim (fun e => e.symm ▸ hi t ht) (fun e => e.symm ▸ (hi t ht).neg)

variable [FitKit.Core] [FloodLaw]

theorem response (k) : Aux.Joint (fun t => (u t).response k) U :=
  h.back (joint_inX (h.joint.chord h.ok k).negJ)
    (fun t ht => price_inX ((h.ok t ht).price_chord k).neg)
    (fun t ht => fits_inX ((h.ok t ht).fits_chord _ k).neg)

theorem matrix : LiftsOn (fun t => (u t).matrix) U := by
  classical
  exact LiftsOn.matrix fun i k => (h.switch_live i).ite
    (((liftsOn_score (h.response k)).apply i).mono fun _ h => h.1) (.const _)

theorem matrix_inv : LiftsOn (fun t => (u t).matrix⁻¹) U := by
  obtain ⟨g, hg⟩ := h.matrix
  refine ⟨fun t => (g t)⁻¹, fun t ht x hx => ?_⟩
  exact Reads.inv_mat (hg ht hx) ((h.ok t ht).det (h.reach t ht)).ne_zero

theorem ctrl {a : X → Aux} (ha : Aux.Joint a U) :
    LiftsOn (fun t => (u t).ctrl (a t)) U :=
  (h.matrix_inv.mulVec (liftsOn_score ha)).neg

theorem augment {b : X → Aux} {q} (hb : Aux.Joint b U) (hp : ∀ t ∈ U, Price q (b t))
    (hf : ∀ t ∈ U, (b t).Fits (u t).s.can (u t).primary auxTop) :
    Aux.Joint (fun t => ((u t).augment (b t)).1) U ∧
    LiftsOn (fun t => ((u t).augment (b t)).2) U := by
  have ha := h.back hb hp hf
  have hx := h.ctrl ha
  refine ⟨ha.add ?_, hx⟩
  unfold press
  induction (Finset.univ : Finset Key) using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact .zero
  | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact ((h.response k).smul (hx.apply k)).add ih

end Bundle

end Pr.Console
end

/-! ## Outputs and widths -/

section
open ZoomCalc Mem

variable [Request] [Design] [Block] [Loom] [Through]

theorem makeDoseComparison [KmanTheory] [CellarTheory] [HighCellarTheory] : DoseComparison where
  leak {s y} h ht hy py hl hw hg r := by
    have hs : s.Active 0 := (hy.lam (by rw [hl]; exact one_ne_zero)).1
    obtain ⟨hd, pd⟩ := ht.dose_stake hs
    have hj := h.narrow_dose ht hy hl hw hg
    have hv := HighCellarTheory.variations h.toReady le_rfl
    have e := (HighCellarTheory.variations ht.toReady le_rfl).dρ_add (hj.mono h.top) hd
    rw [sub_add_cancel, ← sub_eq_iff_eq_add] at e
    change Angle.Leak (fun n => (s.dρ y - s.dρ s.dose.y) (KS2.rotate r n))
    rw [e]
    refine ⟨(hv.dρ hj).reg.pre ?_ zero_le_one (Set.mapsTo_univ ..), ?_⟩
    · exact tightZ_ks2_rotate.comp₂_univ (.const r) .id
    · exact fun _ => ((hv.price hj (py.sub (pd.1.mono (by price [])))).2.1 _).mono (by price [])

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.makeDoseComparison

namespace Pr
open ZoomCalc Mem

variable [Request] [Design] [Block] [Loom] [Tide] [Through]

/-- Local outputs towards solving the equations: packet, radiation, mass and torque. -/
def Panel.ship (P : Panel) (v : Shift) (b : K) :=
  (P.cell v b, P.ρ v, P.σ v, P.axis v)

/-- Columns combined by a shift. -/
def Panel.toll (P : Panel) (v : Shift) : Sheaf :=
  (∑ i, v.ph i • P.phCol i) + press v.ctrl P.chord

theorem Panel.cell_eq (P : Panel) (v : Shift) (b) :
    P.cell v b = difZ Bud.G P.bud (v.data b) + P.toll v :=
  add_assoc ..

theorem Console.ship_eq (r : Console) (v : Shift) (b) :
    r.face.ship v b = (r.s.dG (v.data b) + r.face.toll v, r.s.dρ (v.data 0),
      r.s.dσ (v.data 0), press v.ctrl r.face.bell) := by
  rw [Panel.ship, Panel.cell_eq]; rfl

namespace Console.OK

variable {r : Console} {p} (hr : r.OK p) {v w : Shift}
include hr

variable [HighCellarTheory]

omit [Tide] in
theorem var : r.s.Variations false p :=
  HighCellarTheory.variations hr.perfect.toReady (Bool.false_le _)

theorem add (hv : v.Fits r.s.can false p) (hw : w.Fits r.s.can false p) (a b) :
    r.face.ship (v + w) (a + b) = r.face.ship v a + r.face.ship w b := by
  have e : (v + w).data 0 = v.data 0 + w.data 0 := by
    rw [← Shift.data_add, zero_add]
  rw [ship_eq, ship_eq, ship_eq, e, Shift.data_add, hr.var.dρ_add (hv.data _) (hw.data _),
    hr.var.dσ_add (hv.data _) (hw.data _), hr.var.dG_add (hv.data _) (hw.data _)]
  simp only [Panel.toll, Shift.add_ctrl, Shift.add_ph, Pi.add_apply, add_smul,
    Finset.sum_add_distrib, press_add]
  rw [add_add_add_comm (∑ _, _) _ (press _ _), add_add_add_comm (r.s.dG _)]
  rfl

theorem smul (hv : v.Fits r.s.can false p) (t b : K) :
    r.face.ship (t • v) (t • b) = t • r.face.ship v b := by
  have e : (t • v).data 0 = t • v.data 0 := by
    rw [← Shift.data_smul, smul_zero]
  rw [ship_eq, ship_eq, e, Shift.data_smul, hr.var.dρ_smul (hv.data _),
    hr.var.dσ_smul (hv.data _), hr.var.dG_smul (hv.data _)]
  simp only [Panel.toll, Shift.smul_ctrl, Shift.smul_ph, Pi.smul_apply,
    smul_assoc, ← Finset.smul_sum, press_smul, ← smul_add]
  rfl

variable [FitKit.Core]

theorem zero : r.face.ship 0 0 = 0 := by
  simpa only [zero_smul] using hr.smul .zero 0 0

omit [FitKit.Core] [Tide] in
theorem radiation (hv : v.Fits r.s.can false p) :
    EvenZ p (r.face.ρ v) :=
  hr.var.dρ (hv.data 0)

variable [CellarTheory] [FloodLaw]

omit [HighCellarTheory] in
theorem fits_toll : Sheaf.Fits r.s.can false p (r.face.toll v) := by
  have he := CellarTheory.exam hr.perfect.toReady (Bool.false_le _)
  refine Sheaf.Fits.add (Finset.sum_induction _ _ (fun _ _ => Sheaf.Fits.add) .zero ?_)
    (Finset.sum_induction _ _ (fun _ _ => Sheaf.Fits.add) .zero ?_)
  · exact fun i _ => (he.phCol i).smul _
  · exact fun k _ => (hr.fits_chord _ k).smul _

theorem price {b : K} {q} (hv : v.Fits r.s.can false p) (hp : Price q v) (hb : Price q b) :
    Price (q - c 27) (r.face.ship v b) := by
  rw [ship_eq]
  have he := CellarTheory.exam hr.perfect.toReady (Bool.false_le _)
  have h0 := (hr.var.price (hv.data 0) (Shift.price_data hp .zero)).2
  refine ⟨(hr.var.price (hv.data _) (Shift.price_data hp hb)).1.add ?_, h0.1, h0.2,
    (price_press hp.2.2.2 hr.price_bell).mono (by price [])⟩
  exact (Price.sum fun i _ => ((hp.2.2.1 i).smul (he.price.2.1 i)).mono (by price [])).add
    ((price_press hp.2.2.2 hr.price_chord).mono (by price []))

omit [HighCellarTheory] in
theorem fits_core {b : K} (he : r.face.cell v b = 0) :
    Sheaf.Fits r.s.can false p (r.s.dG (v.data b)) := by
  have e : r.s.dG (v.data b) = -r.face.toll v :=
    eq_neg_of_add_eq_zero_left ((r.face.cell_eq v b).symm.trans he)
  rw [e]
  exact hr.fits_toll.neg

omit [HighCellarTheory] in
theorem narrow {b : K} (hf : r.primary = false) (hv : v.Fits r.s.can false auxTop)
    (he : r.face.cell v b = 0) (hm : r.s.can.Mobile p v.lam) :
    v.Fits r.s.can false p :=
  have h : r.s.Perfect false p := hf ▸ hr.perfect
  ⟨(h.narrow (hv.data b) hm .zero (hr.fits_core he)).X, hm⟩

end Console.OK

namespace Console

variable [FitKit.Core] [FloodLaw] [HighCellarTheory]
variable {X R : Type} [Reps X R] {U : Set X} {w : X → Console}

omit [Tide] [FloodLaw] in
theorem Joint.ρ {p q} (hw : Joint w U) (h : ∀ t ∈ U, (w t).OK p)
    {v : X → Shift} (hv : Shift.Joint v U) (hf : ∀ t ∈ U, (v t).Fits (w t).s.can false p)
    (hp : ∀ t ∈ U, Price q (v t)) :
    LiftsOn (fun z : X × KS2 => (w z.1).face.ρ (v z.1) z.2) {z | z.1 ∈ U} :=
  (HighCellarTheory.joint
    (fun t ht => ⟨_, _, (h t ht).perfect.toReady, ((hf t ht).data _).extend (Bool.false_le _)⟩)
    hw.s (hv.data (.const 0)) (fun t ht => Shift.price_data (hp t ht) .zero)).2.1

omit [HighCellarTheory] in
theorem Joint.axis {p} (hw : Joint w U) (h : ∀ t ∈ U, (w t).OK p)
    {v : X → Shift} (hv : Shift.Joint v U) :
    LiftsOn (fun t => (w t).face.axis (v t)) U :=
  LiftsOn.sum fun k _ => (hv.ctrl.apply k).smul (hw.bell h k)

/-! ## Motion through an arc -/

structure Trace (g : K → Console) (p : ℝ) : Prop where
  ok : ∀ t ∈ delta, (g t).OK p
  primary (t) : (g t).primary = false
  probes (t) : (g t).probe = (g 0).probe
  arc : Arc (fun t => (g t).s)
  near : ∀ t ∈ delta, Price (c 30) ((g t).s.chart - (g 0).s.chart)

namespace Trace

variable {g : K → Console} {p} (h : Trace g p)
include h

omit [Tide] [FitKit.Core] [FloodLaw] [HighCellarTheory] in
theorem ready (t) (ht : t ∈ delta) : (g t).s.Ready false p :=
  h.primary t ▸ (h.ok t ht).perfect.toReady

variable {v : Shift} (hv : v.Fits (g 0).s.can false p)
include hv

omit [Tide] [FloodLaw] [HighCellarTheory] in
theorem fit (t) (ht : t ∈ delta) : v.Fits (g t).s.can false p :=
  hv.transport (h.ok 0 zero_mem_delta).buffer (h.ok t ht).buffer
    ((h.ready t ht).matched (h.ready 0 zero_mem_delta)
      ((h.near t ht).mono (by price []))).symm

variable [CellarTheory] {b : K} {q} (hp : Price q v) (hb : Price q b)
include hp hb

theorem ship : Arc (fun t => (g t).face.ship v b) := by
  have h0 := h.ok 0 zero_mem_delta
  have hch (k) : Arc (fun t => (g t).face.chord k) := by
    simp only [Panel.chord, face]
    refine (FloodLaw.testCol_arc (h0.test k) (fun t ht => (h.ok t ht).plain)
      h.arc.1.2.2.2.2.2).congr (fun t _ => ?_)
    rw [h.probes t]
  have hbell (k) : Arc (fun t => (g t).face.bell k) := by
    simp only [Panel.bell, face]
    refine (FloodLaw.torque_arc (h0.test k) (fun t ht => (h.ok t ht).plain)
      (lam := fun t => (g t).s.lam) h.arc.1.1 h.arc.1.2.2.2.2.2).congr (fun t _ => ?_)
    rw [h.probes t]
  have cols := (CellarTheory.travels le_rfl h.ready h.arc h.near).cols.2.1
  have core {x} (px : Price q x) :=
    HighCellarTheory.travel le_rfl h.ready h.arc h.near
      (fun t ht => (h.fit hv t ht).data x) (.const _) (fun _ _ => Shift.price_data hp px)
  simp only [ship_eq, Panel.toll]
  exact ⟨(core hb).1.gadd
    ((Arc.gsum fun i _ => .gsmul (.const _) (cols i)).gadd
      (Arc.gsum fun k _ => .gsmul (.const _) (hch k))),
    (core .zero).2.1, (core .zero).2.2, Arc.gsum fun k _ => .gsmul (.const _) (hbell k)⟩

theorem drift [ArcTheory] {t : K} {d} (ht : t ∈ delta) (hd : Price d t) :
    Price (q - c 27 + d) ((g t).face.ship v b - (g 0).face.ship v b) :=
  Gauze.price fun e => by
    rw [e.sub]
    exact (e.arc (h.ship hv hp hb)).price_sub
      (fun t ht => e.price ((h.ok t ht).price (h.fit hv t ht) hp hb))
      ht zero_mem_delta (by rwa [sub_zero])

end Trace

end Console

/-! ## Rotations -/

section
omit [Tide] [Through]

namespace Shift

def act (r : KS3) (α : Word) (v : Shift) : Shift :=
  { v with X := Sheaf.act r α v.X }

theorem data_act (r : KS3) (α : Word) (v : Shift) (b) :
    (v.act r α).data b = (v.data b).act r α :=
  Bud.ext rfl rfl (Matrix.mulVec_zero (KS3.rotate r)).symm rfl rfl rfl

variable [FitKit.Sheaves]

theorem Fits.act {v : Shift} {C : Canopy} {e p} (hv : v.Fits C e p)
    (hc : C.Buffered e p) (r α) : (v.act r α).Fits (C.rotate r) e p :=
  ⟨hv.X.act hc .., fun h => ⟨(hv.mobile h).1, (hv.mobile h).2.rotate r⟩⟩

theorem price_act {v : Shift} {q} (hv : Price q v) (r α) : Price q (v.act r α) :=
  ⟨Sheaf.price_act hv.1 r α, hv.2⟩

theorem Joint.act {X R : Type} [Reps X R] {U : Set X} {v : X → Shift} (hv : Joint v U)
    {r : X → KS3} {α : X → Word} (hr : LiftsOn r U) (ha : LiftsOn α U) :
    Joint (fun t => (v t).act (r t) (α t)) U :=
  { hv with X := hv.X.act hr ha }

end Shift
end

open scoped Matrix

namespace Console

def act (r : KS3) (α : Word) (w : Console) : Console where
  s := w.s.act r α
  primary := w.primary
  probe k := Tide.rot r (w.probe k)

namespace OK

variable {w : Console} {p} (hw : w.OK p)
include hw

section
omit [Tide]
variable [HighCellarTheory]

theorem σ_act {v} (hv : Shift.Fits w.s.can false p v) (r α) :
    (w.act r α).face.σ (v.act r α) = w.face.σ v := by
  rw [Panel.σ, Shift.data_act]
  exact hw.var.dσ_act (hv.data 0) r α

theorem ρ_act {v} (hv : Shift.Fits w.s.can false p v) (r α n) :
    (w.act r α).face.ρ (v.act r α) (KS2.rotate r n) = w.face.ρ v n := by
  rw [Panel.ρ, Shift.data_act]
  exact hw.var.dρ_act (hv.data 0) r α n

end

variable [FitKit.Core] [FloodLaw]

theorem chord_act (r α k) :
    (w.act r α).face.chord k = Sheaf.act r α (w.face.chord k) :=
  FloodLaw.testCol_act (hw.test k) hw.plain r α

theorem axis_az (v : Shift) (θ α) :
    (w.act (KS3.az θ) α).face.axis (v.act (KS3.az θ) α) =
      yaw θ *ᵥ w.face.axis v := by
  change press v.ctrl _ = (Matrix.toLin' (yaw θ)) (press v.ctrl _)
  simp only [press, map_sum, map_smul]
  exact Finset.sum_congr rfl fun k _ => congrArg _
    (FloodLaw.torque_az (hw.test k) hw.plain θ α w.s.lam)

theorem cell_act [HighCellarTheory] [CellarTheory] {v}
    (hv : Shift.Fits w.s.can false p v) (r α b) :
    (w.act r α).face.cell (v.act r α) b = Sheaf.act r α (w.face.cell v b) := by
  let M : Sheaf →ₗ[K] Sheaf :=
    ⟨⟨_, Sheaf.act_add r α⟩, fun a x => Sheaf.act_smul r α x a⟩
  change _ = M _
  have he := CellarTheory.exam hw.perfect.toReady (Bool.false_le _)
  simp only [Panel.cell, Shift.data_act, press, map_add, map_sum, map_smul]
  exact congrArg₂ _ (congrArg₂ _ (hw.var.dG_act (hv.data b) r α)
    (Finset.sum_congr rfl fun i _ => congrArg (v.ph i • ·) (he.phCol_act r α i)))
    (Finset.sum_congr rfl fun k _ => congrArg (v.ctrl k • ·) (hw.chord_act r α k))

end OK
end Console
end Pr

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

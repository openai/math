module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.State
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.MaxwellAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Data layout for the analytic system (Rf2)

* Background fields `Backdrop`: effective Cartan solution, gas and auxiliary
  currents, prescribed auxiliary stress tensor, minimum-scale guard parameter
  for cutting off the trace term.
* `Response`: type of the algebraic solve giving the temporal derivative of
  the auxiliary vector potential and all fluxes, based on prescribed stress
  tensor plus its symmetric gradient as stress variable (before trace reversal).
* Slots of the system in `layout`. We evolve on **spatial** increments of all
  the fields, weighted as in `State`. The temporal slots are read from the state
  by feedback, fixed PDOs (using background and Long). Differentiations in all
  slots are spatial only. Coefficient dependence is through the lower (order −1)
  fields, including the temporal connection.
* Extraction `extract` for H and stress emission `emit`.

Also `Long`, the longitudinal symbol, and `Canvas` (background and Long as
fields).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix VRing

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open scoped FastFD
sb_fix_matrix

open CEFE Micro

/-! ## Background and auxiliary response -/

def Backdrop := Raw × Current × Mat 4 4 × Current × ℝ
cefe_inst Backdrop as Raw × Current × Mat 4 4 × Current × ℝ

namespace Backdrop

/-- Effective Cartan fields with split potential zero. -/
def bg (b : Backdrop) := b.1
/-- Effective gas current. -/
def gas (b : Backdrop) := b.2.1
/-- Prescribed auxiliary tensor, symmetric. -/
def B (b : Backdrop) := b.2.2.1
/-- Effective auxiliary current (associated to `B`). -/
def aux (b : Backdrop) := b.2.2.2.1
/-- Threshold: where auxiliary current can be present, |Ω| stays
above this threshold even on nearby geometries. -/
def threshold (b : Backdrop) := b.2.2.2.2

def cof (b : Backdrop) := b.bg.cof

structure Regular (b : Backdrop) : Prop where
  frame : TimeFrame b.cof
  positive : 0 < b.cof.det
  adapted : tail (b.cof 0) = 0
  symmetric : b.B.IsSymm
  threshold : 0 < b.threshold

end Backdrop

/-- Input to auxiliary response. -/
def Request := Mat 4 4 × Sp3 (V 4) × V 4
cefe_inst Request as Mat 4 4 × Sp3 (V 4) × V 4

/-- Auxiliary response, depending on the coframe. Takes prescribed
symmetric tensor, spatial derivatives of the auxiliary potential,
and current time component. Returns temporal derivative of potential
and full current. Linear in request. -/
abbrev Response := Mat 4 4 → Request → V 4 × Current

def Backdrop.request (b : Backdrop) : Request := (b.B,0,b.aux 0)

def safeInv (r Ω : ℝ) : ℝ :=
  Ω / (Ω ^ 2 + Real.smoothTransition (r ^ 2 - Ω ^ 2))

theorem safeInv_ok {r Ω : ℝ} (hr : 0 < r) (h : r ≤ |Ω|) : safeInv r Ω = Ω⁻¹ := by
  have h₂ : r ^ 2 ≤ Ω ^ 2 := (sq_le_sq.mpr ((abs_of_pos hr).symm ▸ h))
  rw [safeInv, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h₂), add_zero,
    sq, ← div_div, div_self (abs_pos.mp (hr.trans_le h)), one_div]

theorem cd_safeInv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {r Ω : E → ℝ} (hr : ContDiffAt ℝ ∞ r x) (hΩ : ContDiffAt ℝ ∞ Ω x)
    (h : 0 < r x) : ContDiffAt ℝ ∞ (fun y => safeInv (r y) (Ω y)) x := by
  refine hΩ.div ((hΩ.pow _).add (Real.smoothTransition.contDiff.contDiffAt.comp x
    ((hr.pow _).sub (hΩ.pow _)))) ?_
  apply ne_of_gt
  by_cases h' : Ω x = 0
  · rw [h', zero_pow (by decide), zero_add, sub_zero]
    exact Real.smoothTransition.pos_of_pos (pow_pos h 2)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h') (Real.smoothTransition.nonneg _)

/-- Cutoff scalar replacing trace/Ω (also away from the support region). -/
def traceTerm (b : Backdrop) (u : Split) (Y : Current) : ℝ :=
  safeInv b.threshold u.I.Ω * traceSource u.e Y

/-! ## Canvas -/

open Ultra

abbrev LongValue := Sp3 (V 3) →L[ℝ] V 4

/-- Longitudinal coframe symbol at the positive null root.
Time-independent; the calculation also works with time dependence.
Its input polarization will have already been projected onto TT.
Argument `(x,ξ)` spatial coordinate and spatial frequency. -/
abbrev Long := PS 3 → LongValue

structure LongGood (l : Hy Long) : Prop where
  hom : Ev (∀ x ξ, ξ ≠ 0 → ∀ r : ℝ, 0 < r → l (x,r • ξ) = r⁻¹ • l (x,ξ))
  per : Ev (∀ ξ, ξ ≠ 0 → TPer (fun x => l (x,ξ)))
  jet (z : Hy (PS 3)) : Ev (eucl z.2 = 1) → AllJetAt sharp 1 l z

set_option genSizeOf false in
set_option genInjectivity false in
structure Canvas where
  /-- Given on all spacetime (may be smoothly time-frozen off the slab). -/
  base : V 4 → Backdrop
  long : Long

namespace Canvas

variable (c : Canvas)

def slice (t : ℝ) (x : V 3) := c.base (tx t x)
def bg (z : V 4) := (c.base z).bg
def gas (z : V 4) := (c.base z).gas
def aux (z : V 4) := (c.base z).aux

structure Effective (r : Response) (z : V 4) : Prop where
  splitEq : unsplitAt c.bg z (c.gas z + c.aux z) = 0
  scale (i) : ((c.bg z).A i).lam = 0
  reply : r (c.bg z).cof (c.base z).request = (0,c.aux z)
  conservation : consError (c.bg z).I (c.bg z).A (c.aux z)
    (traceTerm (c.base z) (c.bg z).toSplit (c.aux z)) (d₃ (parts c.aux z)) = 0

structure Valid (r : Response) (c : Hy Canvas) : Prop where
  long : LongGood c.long
  per : Ev (∀ t, TPer (c.slice t))
  jet (z : Hy (V 4)) : AllJetAt sharp 1 c.base z
  regular : ∃ K : Hy (Set Backdrop), Std 2 K ∧
    Ev (IsCompact K ∧ (∀ b ∈ K, b.Regular) ∧ (∀ z, c.base z ∈ K))
  effective : Ev (∀ z, z 0 ∈ Set.Icc (0:ℝ) 1 → c.Effective r z)

end Canvas

/-! ## Orders and slots -/

/-- Lower fields, order −1. -/
def Low := Tcr × Frm TAlg × V 4
cefe_inst Low as Tcr × Frm TAlg × V 4

/-- Order zero fields (includes momentum). -/
def HighFields := Two LorAlg × Frm LorAlg × V 4
cefe_inst HighFields as Two LorAlg × Frm LorAlg × V 4

def Low.I (l : Low) := l.1
def Low.U (l : Low) := l.2.1
def Low.potential (l : Low) := l.2.2
def Low.cof (l : Low) := legsMat (legs l.U)

def HighFields.b (h : HighFields) := h.1
def HighFields.a (h : HighFields) := h.2.1
def HighFields.momentum (h : HighFields) := h.2.2

def Low.spatial (l : Low) : LoSp := (l.I,tail l.U,l.potential)
def HighFields.spatial (h : HighFields) : HiSp := (h.b.2,tail h.a,h.momentum)

def fieldSplit (l : Low) (h : HighFields) : Split :=
  (l.I,l.U,h.b,h.a)

def Backdrop.perturb (b : Backdrop) (l : Low) (h : HighFields) : Split :=
  b.bg.toSplit + fieldSplit l h

theorem spatial_fieldSplit (l : Low) (h : HighFields) :
    (fieldSplit l h).spatial = splitSp (l.spatial,h.spatial) := rfl

def Low.cofL : Low →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := Low.cof
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem Backdrop.cof_perturb (b : Backdrop) (l : Low) (h : HighFields) :
    (b.perturb l h).cof = b.cof + l.cof := rfl

/-- Spatial derivatives of `Low`, and `HighFields`; all order zero. -/
def Mid := Sp3 Low × HighFields
cefe_inst Mid as Sp3 Low × HighFields

/-- Spatial derivatives of `HighFields`. -/
abbrev TopSlot := Sp3 HighFields

abbrev In₀ := Low × Mid
abbrev In₁ := In₀ × TopSlot

/-- Inputs to order-one outputs:
E, F, temporal derivative of potential, current for flux. -/
def Out₁ := Frm Tcr × Two TAlg × V 4 × Current
cefe_inst Out₁ as Frm Tcr × Two TAlg × V 4 × Current

/-- Inputs to order-zero outputs:
G, H (Maxwell extraction, spatial), momentum. -/
def Out₀ := Tri LorAlg × (MaxA × HP) × V 4
cefe_inst Out₀ as Tri LorAlg × (MaxA × HP) × V 4

abbrev layout : Indices where
  L := Idx Low
  U₀ := Idx In₀
  U₁ := Idx In₁
  V₀ := Idx Out₀
  V₁ := Idx Out₁
  Damp := Bool
  Energy := (Bool ⊕ Bool) × I
  Diss := Bool × I

/-- Solve factor for H equation, normalized on a time derivative of a. -/
def extract (m : Mat 4 4) (h : Tri HP) : MaxA :=
  timeSolve m (readAt m h)

def extractBoth (m : Mat 4 4) (h : Tri HP) : MaxA × HP :=
  (extract m h,h 0)

/-- The contribution of a source to G and H. -/
def emit (b : Backdrop) (Y : Current) : Out₀ :=
  (gSource b.bg.I Y,
   extractBoth b.cof (-hTarget b.bg.I.Ω Y),
   0)

/-! ## Linearity and regularity -/

variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {x : X} {k : ℕ∞ω}

theorem lin_id : Lin (fun x : X => x) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem lin_zero : Lin (fun _ : X => (0:Y)) :=
  ⟨fun _ _ => (zero_add _).symm, fun _ _ => (smul_zero _).symm⟩

theorem lin_fst : Lin (fun p : X × Y => p.1) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem lin_snd : Lin (fun p : X × Y => p.2) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

namespace Lin

variable {f g : X → Y} {h : X → Z}

theorem zero (hf : Lin f) : f 0 = 0 := map_zero (hf.mk' _)

theorem add (hf : Lin f) (hg : Lin g) : Lin (fun x => f x + g x) :=
  (hf.mk' _ + hg.mk' _).isLinear

theorem neg (hf : Lin f) : Lin (fun x => -f x) :=
  (-hf.mk' _).isLinear

theorem sub (hf : Lin f) (hg : Lin g) : Lin (fun x => f x - g x) :=
  (hf.mk' _ - hg.mk' _).isLinear

theorem smul (hf : Lin f) (c : ℝ) : Lin (fun x => c • f x) :=
  (c • hf.mk' _).isLinear

theorem pair (hf : Lin f) (hh : Lin h) : Lin (fun x => (f x,h x)) :=
  ((hf.mk' _).prod (hh.mk' _)).isLinear

def cl [FiniteDimensional ℝ X] (hf : Lin f) : X →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap (hf.mk' _)

theorem cl_apply [FiniteDimensional ℝ X] (hf : Lin f) (x : X) :
    hf.cl x = f x := rfl

theorem cd [FiniteDimensional ℝ Y] {b : Y → Z} (hb : Lin b) (hf : ContDiffAt ℝ k f x) :
    ContDiffAt ℝ k (fun t => b (f t)) x :=
  hf.continuousLinearMap_comp hb.cl

theorem mk (h : ∀ (x : X) (c : ℝ) (y : X), f (x + c • y) = f x + c • f y) : Lin f := by
  have ha (x y) : f (x+y) = f x + f y := by simpa only [one_smul] using h x 1 y
  exact ⟨ha, fun c x => add_left_cancel ((ha 0 _).symm.trans (h 0 c x))⟩

end Lin

structure Bi (b : Y → Z → W) : Prop where
  left (z) : Lin (fun y => b y z)
  right (y) : Lin (b y)

namespace Bi
variable [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] {b : Y → Z → W}

def cl (h : Bi b) : Y →L[ℝ] Z →L[ℝ] W :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => (h.right y).cl
    map_add' := fun _ _ => ContinuousLinearMap.ext fun z => (h.left z).map_add ..
    map_smul' := fun _ _ => ContinuousLinearMap.ext fun z => (h.left z).map_smul ..
  }

theorem cl_apply (h : Bi b) (y z) : h.cl y z = b y z := rfl

theorem cd {y : X → Y} {z : X → Z} (h : Bi b)
    (hy : ContDiffAt ℝ k y x) (hz : ContDiffAt ℝ k z x) :
    ContDiffAt ℝ k (fun t => b (y t) (z t)) x :=
  (hy.continuousLinearMap_comp h.cl).clm_apply hz

end Bi

theorem bi_gSource : Bi gSource := by
  constructor <;> intro <;> apply Lin.mk <;> intros <;> funext i <;> vring

theorem bi_hTarget : Bi hTarget := by
  constructor <;> intro <;> apply Lin.mk <;> intros <;> funext i <;> vring

namespace Backdrop

theorem lin_bg : Lin bg := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem lin_cof : Lin cof := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem lin_gas : Lin gas := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem lin_aux : Lin aux := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem lin_threshold : Lin threshold := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem lin_request : Lin request :=
  Lin.pair (show Lin B from ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
    (Lin.pair lin_zero (show Lin (fun b => aux b 0) from ⟨fun _ _ => rfl, fun _ _ => rfl⟩))

end Backdrop

theorem lin_eval {ι : Type} [Fintype ι] (i : ι) : Lin (fun x : ι → X => x i) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable [MaxwellAPI]

theorem lin_extract (m : Mat 4 4) : Lin (extract m) := by
  have := Lin.comp (MaxwellAPI.linear_timeSolve m) (MaxwellAPI.linear_readAt m)
  exact this

theorem lin_extractBoth (m : Mat 4 4) : Lin (extractBoth m) :=
  (lin_extract m).pair (lin_eval _)

theorem lin_emit (b : Backdrop) : Lin (emit b) :=
  (bi_gSource.right _).pair (((lin_extractBoth _).comp (bi_hTarget.right _).neg).pair lin_zero)

theorem cd_extract {m : X → Mat 4 4} {h : X → Tri HP}
    (hm : ContDiffAt ℝ k m x) (hh : ContDiffAt ℝ k h x)
    (hframe : TimeFrame (m x)) :
    ContDiffAt ℝ k (fun z => extract (m z) (h z)) x := by
  have h₁ := (MaxwellAPI.cd_readAt k (m x,h x) hframe.det).comp x (hm.prodMk hh)
  have h₂ := (MaxwellAPI.cd_timeSolve k (m x,readAt (m x) (h x)) hframe).comp x (hm.prodMk h₁)
  dsimp only [Function.comp_def] at h₂
  unfold extract
  exact h₂

theorem cd_extractBoth {m : X → Mat 4 4} {h : X → Tri HP}
    (hm : ContDiffAt ℝ k m x) (hh : ContDiffAt ℝ k h x)
    (hframe : TimeFrame (m x)) :
    ContDiffAt ℝ k (fun z => extractBoth (m z) (h z)) x :=
  (cd_extract hm hh hframe).prodMk ((lin_eval _).cd hh)

theorem cd_emit {b : X → Backdrop} {Y₀ : X → Current}
    (hb : ContDiffAt ℝ k b x) (hy : ContDiffAt ℝ k Y₀ x)
    (hf : TimeFrame (b x).cof) :
    ContDiffAt ℝ k (fun z => emit (b z) (Y₀ z)) x := by
  have hI : Lin (fun b : Backdrop => b.bg.I) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hΩ : Lin (fun b : Backdrop => b.bg.I.Ω) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have he := cd_extractBoth (Backdrop.lin_cof.cd hb) (bi_hTarget.cd (hΩ.cd hb) hy).neg hf
  exact (bi_gSource.cd (hI.cd hb) hy).prodMk (he.prodMk contDiffAt_const)

theorem extract_dt {m : Mat 4 4} (hm : TimeFrame m) (a : MaxA) :
    extract m (hWedge (colegs m) (a,0)) = a := by
  rw [extract, readAt_hWedge hm.det]
  exact MaxwellAPI.timeSolve_antiAt hm _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
